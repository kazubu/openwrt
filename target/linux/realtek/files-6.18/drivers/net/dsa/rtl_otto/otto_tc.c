// SPDX-License-Identifier: GPL-2.0-only

#include <net/dsa.h>
#include <linux/debugfs.h>
#include <linux/delay.h>
#include <linux/etherdevice.h>
#include <linux/if_bridge.h>
#include <linux/if_vlan.h>
#include <linux/inetdevice.h>
#include <net/ipv6.h>
#include <linux/math64.h>
#include <linux/netdevice.h>
#include <linux/regmap.h>
#include <net/flow_offload.h>
#include <net/psample.h>
#include <linux/rhashtable.h>
#include <asm/mach-rtl-otto/mach-rtl-otto.h>

#include "otto_mirror.h"
#include "otto_pie.h"
#include "otto_qos.h"
#include "otto_dsa.h"
#include "otto_stats.h"
#include "otto_tc.h"

struct rtl83xx_flow {
	unsigned long cookie;
	struct rhash_head node;
	struct rcu_head rcu_head;
	struct list_head list;
	struct otto_dsa_priv *priv;
	struct pie_rule rule;
	u32 flags;
	bool may_match_bcast;
	int port;		/* ingress port, -1 for any */
	u32 prio;
	u64 seq;
	/* packets counted before the rule last moved to another index */
	u32 pending_pkts;
};

/* What a flower rule is bound to. A rule on a port matches the frames that
 * come in on it. A rule on the bridge matches on every port, a VLAN ACL when
 * it names a VLAN. A rule on a VLAN device of the bridge is a router ACL: on
 * ingress it matches the frames of that VLAN that are addressed to the
 * device's MAC, the ones the switch routes or takes itself, and on egress
 * the frames the switch routes into that VLAN.
 */
struct otto_tc_bind {
	int port;		/* ingress port, -1 for any */
	int vid;		/* VLAN, -1 for none */
	const u8 *dmac;		/* destination MAC, NULL for none */
	bool egress;		/* of the VLAN, routed into it */
};

struct otto_tc_indr {
	struct list_head list;
	struct otto_dsa_priv *priv;
	struct net_device *dev;
	struct flow_block *block;	/* tc and nftables each bring their own */
	int vid;
	bool router;
	bool egress;
	u8 mac[ETH_ALEN];
};

static LIST_HEAD(otto_tc_indr_block_cb_list);

#define RTL930X_BANDWIDTH_CTRL_EGRESS(port)	(0x7660 + (port * 16))
#define RTL930X_BANDWIDTH_CTRL_INGRESS(port)	(0x8068 + (port * 4))
#define RTL930X_BANDWIDTH_CTRL_QUEUE_SET0(port, queue) \
						(0x3C60 + ((port) * 384) + ((queue) * 8))
#define RTL930X_BANDWIDTH_CTRL_QUEUE_SET1(port, queue) \
						(0xE300 + (((port) - 24) * 96) + ((queue) * 8))
#define RTL930X_EGBW_LB_CTRL			0x78EC
#define RTL930X_EGBW_LB_CTRL_TOKEN		GENMASK(31, 16)
#define RTL930X_BANDWIDTH_CTRL_INGRESS_BURST_HIGH_ON(port) \
						(0x80DC + (port * 8))
#define RTL930X_BANDWIDTH_CTRL_INGRESS_BURST_HIGH_OFF(port) \
						(0x80E0 + (port * 8))
#define RTL930X_BANDWIDTH_CTRL_INGRESS_BURST_MAX \
						GENMASK(30, 0)

#define RTL931X_BANDWIDTH_CTRL_EGRESS(port)	(0x2164 + (port * 8))
#define RTL931X_EGBW_LB_CTRL			0x2160
#define RTL931X_EGBW_LB_CTRL_TOKEN		GENMASK(15, 0)
#define RTL931X_EGR_Q_BW_WORDS			29
#define RTL931X_EGR_Q_BW_ENABLE(queue)		(28 + (queue))
#define RTL931X_EGR_Q_BW_RATE(queue)		(40 + (queue) * 20)
#define RTL931X_EGR_Q_BW_RATE_BITS		20
#define RTL931X_EGR_Q_BW_BURST(queue)		(280 + (queue) * 16)
#define RTL931X_EGR_Q_BW_BURST_BITS		16
#define RTL931X_BANDWIDTH_CTRL_INGRESS(port)	(0xe008 + (port * 8))

#define RTL93XX_BANDWIDTH_CTRL_RATE_MAX		GENMASK(19, 0)
#define RTL93XX_BANDWIDTH_CTRL_ENABLE		BIT(20)
#define RTL931X_BANDWIDTH_CTRL_MAX_BURST	GENMASK(15, 0)

#define RTL930X_INGRESS_FC_CTRL(port)		(0x81CC + ((port / 29) * 4))
#define RTL930X_INGRESS_FC_CTRL_EN(port)	BIT(port % 29)

#define RTL93XX_SFLOW_CTRL_SMPL_SEL		BIT(0)
#define RTL93XX_SFLOW_CTRL_CPU_SEL		BIT(1)
#define RTL93XX_SFLOW_PORT_CTRL(ctrl, port)	((ctrl) + 4 + ((port) * 4))
#define RTL93XX_SFLOW_PORT_RATE_INGRESS		GENMASK(15, 0)

/* Parse the flow rule for the matching conditions */
static int otto_tc_parse_flow_rule(struct otto_dsa_priv *priv,
				   struct flow_rule *rule, struct rtl83xx_flow *flow)
{
	struct flow_dissector *dissector = rule->match.dissector;
	struct flow_match_control control;
	u64 supported_keys;

	dev_dbg(priv->dev, "parsing flower match keys\n");
	/* KEY_CONTROL and KEY_BASIC are needed for forming a meaningful key */
	if ((dissector->used_keys & BIT(FLOW_DISSECTOR_KEY_CONTROL)) == 0 ||
	    (dissector->used_keys & BIT(FLOW_DISSECTOR_KEY_BASIC)) == 0) {
		dev_err(priv->dev, "cannot form a TC key: used_keys = 0x%llx\n", dissector->used_keys);
		return -EOPNOTSUPP;
	}

	supported_keys = BIT_ULL(FLOW_DISSECTOR_KEY_CONTROL) |
			 BIT_ULL(FLOW_DISSECTOR_KEY_BASIC) |
			 BIT_ULL(FLOW_DISSECTOR_KEY_ETH_ADDRS) |
			 BIT_ULL(FLOW_DISSECTOR_KEY_VLAN) |
			 BIT_ULL(FLOW_DISSECTOR_KEY_IPV4_ADDRS) |
			 BIT_ULL(FLOW_DISSECTOR_KEY_IPV6_ADDRS) |
			 BIT_ULL(FLOW_DISSECTOR_KEY_PORTS);
	if (dissector->used_keys & ~supported_keys) {
		dev_err(priv->dev, "unsupported TC keys: used_keys = 0x%llx\n",
			dissector->used_keys & ~supported_keys);
		return -EOPNOTSUPP;
	}

	if (flow_rule_match_key(rule, FLOW_DISSECTOR_KEY_BASIC)) {
		struct flow_match_basic match;

		dev_dbg(priv->dev, "match BASIC\n");
		flow_rule_match_basic(rule, &match);
		if (match.mask->n_proto) {
			if (match.mask->n_proto != htons(0xffff))
				return -EOPNOTSUPP;

			if (match.key->n_proto == htons(ETH_P_ARP)) {
				flow->rule.frame_type = 0;
			} else if (match.key->n_proto == htons(ETH_P_IP)) {
				flow->rule.frame_type = 2;
			} else if (match.key->n_proto == htons(ETH_P_IPV6)) {
				flow->rule.frame_type = 3;
			} else {
				flow->rule.frame_type = 1;
				flow->rule.ethertype = ntohs(match.key->n_proto);
				flow->rule.ethertype_m = ntohs(match.mask->n_proto);
			}
			flow->rule.frame_type_m = 3;
		}
		if (match.mask->ip_proto) {
			if (flow->rule.frame_type < 2 || match.mask->ip_proto != 0xff)
				return -EOPNOTSUPP;

			switch (match.key->ip_proto) {
			case IPPROTO_UDP:
				flow->rule.frame_type_l4 = 0;
				break;
			case IPPROTO_TCP:
				flow->rule.frame_type_l4 = 1;
				break;
			case IPPROTO_ICMP:
			case IPPROTO_ICMPV6:
				flow->rule.frame_type_l4 = 2;
				break;
			case IPPROTO_IGMP:
				flow->rule.frame_type_l4 = 3;
				break;
			default:
				return -EOPNOTSUPP;
			}
			flow->rule.frame_type_l4_m = 7;
		}
	}

	if (flow_rule_match_key(rule, FLOW_DISSECTOR_KEY_ETH_ADDRS)) {
		struct flow_match_eth_addrs match;

		dev_dbg(priv->dev, "match ETH_ADDR\n");
		flow_rule_match_eth_addrs(rule, &match);
		ether_addr_copy(flow->rule.dmac, match.key->dst);
		ether_addr_copy(flow->rule.dmac_m, match.mask->dst);
		ether_addr_copy(flow->rule.smac, match.key->src);
		ether_addr_copy(flow->rule.smac_m, match.mask->src);
	}

	if (flow_rule_match_key(rule, FLOW_DISSECTOR_KEY_VLAN)) {
		struct flow_match_vlan match;

		dev_dbg(priv->dev, "match VLAN\n");
		flow_rule_match_vlan(rule, &match);
		/* cls_flower fills vlan_eth_type for every rule with a VLAN:
		 * it says nothing the protocol of the rule does not.
		 */
		if (match.mask->vlan_priority || match.mask->vlan_dei)
			return -EOPNOTSUPP;
		/* cls_flower sets a full vlan_tpid mask for every VLAN-ethertype
		 * rule; only reject a TPID the PIE cannot match on.
		 */
		if (match.mask->vlan_tpid &&
		    match.key->vlan_tpid != htons(ETH_P_8021Q))
			return -EOPNOTSUPP;
		flow->rule.itag = match.key->vlan_id;
		flow->rule.itag_m = match.mask->vlan_id;
	}

	/* cls_flower keeps IPv4 and IPv6 addresses in one union, so an IPv4
	 * rule shows the IPv6 key in use too: the address type tells which
	 * one the rule holds, the key whether it matches on it at all.
	 */
	flow_rule_match_control(rule, &control);
	if (control.key->addr_type == FLOW_DISSECTOR_KEY_IPV4_ADDRS &&
	    flow_rule_match_key(rule, FLOW_DISSECTOR_KEY_IPV4_ADDRS)) {
		struct flow_match_ipv4_addrs match;

		dev_dbg(priv->dev, "match IPV4\n");
		flow_rule_match_ipv4_addrs(rule, &match);
		flow->rule.is_ipv6 = false;
		flow->rule.dip = match.key->dst;
		flow->rule.dip_m = match.mask->dst;
		flow->rule.sip = match.key->src;
		flow->rule.sip_m = match.mask->src;
	} else if (control.key->addr_type == FLOW_DISSECTOR_KEY_IPV6_ADDRS &&
		   flow_rule_match_key(rule, FLOW_DISSECTOR_KEY_IPV6_ADDRS)) {
		struct flow_match_ipv6_addrs match;

		dev_dbg(priv->dev, "match IPV6\n");
		flow->rule.is_ipv6 = true;
		flow_rule_match_ipv6_addrs(rule, &match);
		flow->rule.dip6 = match.key->dst;
		flow->rule.dip6_m = match.mask->dst;
		flow->rule.sip6 = match.key->src;
		flow->rule.sip6_m = match.mask->src;
	}

	if (flow_rule_match_key(rule, FLOW_DISSECTOR_KEY_PORTS)) {
		struct flow_match_ports match;

		dev_dbg(priv->dev, "match PORTS\n");
		flow_rule_match_ports(rule, &match);
		flow->rule.dport = match.key->dst;
		flow->rule.dport_m = match.mask->dst;
		flow->rule.sport = match.key->src;
		flow->rule.sport_m = match.mask->src;
	}

	/* TODO: ICMP */
	return 0;
}

static void otto_tc_flow_bypass_all(struct rtl83xx_flow *flow)
{
	flow->rule.bypass_sel = true;
	flow->rule.bypass_all = true;
	flow->rule.bypass_igr_stp = true;
	flow->rule.bypass_ibc_sc = true;
}

static int otto_tc_validate_flow_actions(struct flow_rule *rule)
{
	const struct flow_action_entry *act;
	bool drop = false, fwd = false;
	int i, count = 0;

	flow_action_for_each(i, act, &rule->action) {
		count++;
		switch (act->id) {
		case FLOW_ACTION_DROP:
		case FLOW_ACTION_ACCEPT:
			drop = true;
			break;
		case FLOW_ACTION_TRAP:
		case FLOW_ACTION_REDIRECT:
		case FLOW_ACTION_MIRRED:
			if (fwd)
				return -EOPNOTSUPP;
			fwd = true;
			break;
		default:
			/* FLOW_ACTION_VLAN_PUSH / _POP map to the ivid/ovid PIE
			 * action fields via the translation in otto_tc_add_flow(),
			 * which predates this offload and has never been exercised
			 * through it. Keep them - and every other action - rejected
			 * until that path is reviewed.
			 */
			return -EOPNOTSUPP;
		}
	}

	if (!count || (drop && count != 1))
		return -EOPNOTSUPP;

	return 0;
}

static int otto_tc_parse_fwd(struct otto_dsa_priv *priv,
			     const struct flow_action_entry *act, struct rtl83xx_flow *flow)
{
	struct net_device *dev = act->dev;
	int port;

	port = otto_dsa_port_from_netdev(dev, priv);
	if (port < 0) {
		netdev_info(dev, "not a DSA port on this switch\n");
		return -EINVAL;
	}

	flow->rule.fwd_sel = true;
	flow->rule.fwd_data = port;
	dev_dbg(priv->dev, "redirect/mirror to port %d\n", port);
	otto_tc_flow_bypass_all(flow);

	return 0;
}

static int otto_tc_add_flow(struct otto_dsa_priv *priv, struct flow_cls_offload *f,
			    struct rtl83xx_flow *flow)
{
	struct flow_rule *rule = flow_cls_offload_flow_rule(f);
	const struct flow_action_entry *act;
	int i, err, port;

	dev_dbg(priv->dev, "adding flower rule\n");

	if (flow_rule_match_has_control_flags(rule, f->common.extack))
		return -EOPNOTSUPP;

	/* nftables does not ask for a kind of statistics and leaves the field
	 * at zero, which the check takes for a caller's mistake.
	 */
	if (flow_action_has_entries(&rule->action) &&
	    flow_action_first_entry_get(&rule->action)->hw_stats &&
	    !flow_action_hw_stats_check(&rule->action, f->common.extack,
					FLOW_ACTION_HW_STATS_IMMEDIATE_BIT))
		return -EOPNOTSUPP;

	err = otto_tc_validate_flow_actions(rule);
	if (err)
		return err;

	err = otto_tc_parse_flow_rule(priv, rule, flow);
	if (err)
		return err;

	flow_action_for_each(i, act, &rule->action) {
		switch (act->id) {
		case FLOW_ACTION_DROP:
			dev_dbg(priv->dev, "action DROP\n");
			flow->rule.drop = true;
			otto_tc_flow_bypass_all(flow);
			return 0;

		case FLOW_ACTION_ACCEPT:
			/* A permit: the rule only keeps the ones after it from
			 * matching, which the lookup does for the rules of its
			 * block. Only RTL930x keeps its rules in order.
			 */
			if (priv->family_id != RTL9300_FAMILY_ID)
				return -EOPNOTSUPP;
			dev_dbg(priv->dev, "action ACCEPT\n");
			flow->rule.fwd_sel = true;
			flow->rule.fwd_act = PIE_ACT_PERMIT;
			return 0;
		case FLOW_ACTION_TRAP:
			dev_dbg(priv->dev, "action TRAP\n");
			flow->rule.fwd_sel = true;
			flow->rule.fwd_data = priv->r->cpu_port;
			flow->rule.fwd_act = PIE_ACT_REDIRECT_TO_PORT;
			otto_tc_flow_bypass_all(flow);
			break;

		case FLOW_ACTION_MANGLE:
			dev_err(priv->dev, "unsupported action: MANGLE\n");
			return -EOPNOTSUPP;

		case FLOW_ACTION_ADD:
			dev_err(priv->dev, "unsupported action: ADD\n");
			return -EOPNOTSUPP;

		case FLOW_ACTION_VLAN_PUSH:
			dev_dbg(priv->dev, "action VLAN_PUSH\n");
/*			TODO: act->vlan.proto */
			flow->rule.ivid_act = PIE_ACT_VID_ASSIGN;
			flow->rule.ivid_sel = true;
			flow->rule.ivid_data = htons(act->vlan.vid);
			flow->rule.ovid_act = PIE_ACT_VID_ASSIGN;
			flow->rule.ovid_sel = true;
			flow->rule.ovid_data = htons(act->vlan.vid);
			flow->rule.fwd_mod_to_cpu = true;
			break;

		case FLOW_ACTION_VLAN_POP:
			dev_dbg(priv->dev, "action VLAN_POP\n");
			flow->rule.ivid_act = PIE_ACT_VID_ASSIGN;
			flow->rule.ivid_data = 0;
			flow->rule.ivid_sel = true;
			flow->rule.ovid_act = PIE_ACT_VID_ASSIGN;
			flow->rule.ovid_data = 0;
			flow->rule.ovid_sel = true;
			flow->rule.fwd_mod_to_cpu = true;
			break;

		case FLOW_ACTION_CSUM:
			dev_err(priv->dev, "unsupported action: CSUM\n");
			return -EOPNOTSUPP;

		case FLOW_ACTION_REDIRECT:
			dev_dbg(priv->dev, "action REDIRECT\n");
			err = otto_tc_parse_fwd(priv, act, flow);
			if (err)
				return err;
			flow->rule.fwd_act = PIE_ACT_REDIRECT_TO_PORT;
			break;

		case FLOW_ACTION_MIRRED:
			dev_dbg(priv->dev, "action MIRRED\n");
			if (!priv->r->pie_mirror_group) {
				err = otto_tc_parse_fwd(priv, act, flow);
				if (err)
					return err;
				flow->rule.fwd_act = PIE_ACT_COPY_TO_PORT;
				break;
			}
			port = otto_dsa_port_from_netdev(act->dev, priv);
			if (port < 0) {
				netdev_info(act->dev, "not a DSA port on this switch\n");
				return -EINVAL;
			}
			/* A copy through the forwarding action would take over the
			 * forwarding decision of the L3 rules in later blocks.
			 */
			err = otto_mirror_group_get(priv, port);
			if (err < 0) {
				if (err == -ENOSPC)
					NL_SET_ERR_MSG_MOD(f->common.extack,
							   "all four mirror groups are in use");
				return err;
			}
			flow->rule.mir_sel = true;
			flow->rule.mir_data = err;
			break;

		default:
			dev_err(priv->dev, "unsupported action: %d\n", act->id);
			return -EOPNOTSUPP;
		}
	}

	return 0;
}

static const struct rhashtable_params tc_ht_params = {
	.head_offset = offsetof(struct rtl83xx_flow, node),
	.key_offset = offsetof(struct rtl83xx_flow, cookie),
	.key_len = sizeof(((struct rtl83xx_flow *)0)->cookie),
	.automatic_shrinking = true,
};

static int otto_tc_indr_setup_cb(struct net_device *dev, struct Qdisc *sch, void *cb_priv,
				 enum tc_setup_type type, void *type_data, void *data,
				 void (*cleanup)(struct flow_block_cb *block_cb));
static void otto_tc_indr_release(void *cb_priv);

#define OTTO_TC_DROPS_POLL_INTERVAL	msecs_to_jiffies(50)

static void otto_tc_drops_poll(struct work_struct *work)
{
	struct otto_dsa_priv *priv = container_of(to_delayed_work(work),
						  struct otto_dsa_priv, drops_work);

	guard(mutex)(&priv->reg_mutex);

	for (int port = 0; port < priv->r->cpu_port; port++)
		if (priv->drops_ports & BIT_ULL(port))
			priv->r->qos_queue_drops_update(priv, port);

	if (priv->drops_ports)
		queue_delayed_work(priv->wq, &priv->drops_work, OTTO_TC_DROPS_POLL_INTERVAL);
}

static int otto_tc_mask6_len(const struct in6_addr *mask)
{
	int len = 0;

	for (int i = 0; i < ARRAY_SIZE(mask->s6_addr); i++)
		len += hweight8(mask->s6_addr[i]);

	return len;
}

/* debugfs: the flower rules as the hardware holds them, in matching order */
static int otto_tc_rules_show(struct seq_file *m, void *v)
{
	struct otto_dsa_priv *priv = m->private;
	struct rtl83xx_flow *flow;

	seq_puts(m, "IDX PREF PORT VLAN DMAC SMAC TYPE PROTO SRC DST SPORT DPORT ACTION PACKETS\n");

	guard(mutex)(&priv->tc_flow_lock);

	if (!priv->tc_initialized)
		return 0;

	list_for_each_entry(flow, &priv->tc_flow_list, list) {
		static const char * const types[] = { "arp", "l2", "ip4", "ip6" };
		static const char * const l4[] = { "udp", "tcp", "icmp", "igmp" };
		struct pie_rule *pr = &flow->rule;
		struct in6_addr a6, m6;
		u32 pkts = flow->pending_pkts;
		u32 prio = flow->prio;
		__be32 a4;

		if (pr->id < 0)
			continue;

		/* tc keeps the preference in the upper half, nftables has the chain priority */
		if (prio > 0xffff)
			prio >>= 16;
		seq_printf(m, "%d %u ", pr->id, prio);

		if (pr->spn_m)
			seq_printf(m, "%d ", pr->spn);
		else
			seq_puts(m, "any ");

		if (pr->fwd_vid_m)
			seq_printf(m, "out:%d ", pr->fwd_vid & VLAN_VID_MASK);
		else if (pr->itag_m)
			seq_printf(m, "%d ", pr->itag & VLAN_VID_MASK);
		else
			seq_puts(m, "- ");

		if (!is_zero_ether_addr(pr->dmac_m))
			seq_printf(m, "%pM ", pr->dmac);
		else if (pr->dmac_hit_sw_m)
			seq_puts(m, "router ");
		else
			seq_puts(m, "- ");

		if (!is_zero_ether_addr(pr->smac_m))
			seq_printf(m, "%pM ", pr->smac);
		else
			seq_puts(m, "- ");

		if (pr->frame_type_m)
			seq_printf(m, "%s ", types[pr->frame_type & 3]);
		else
			seq_puts(m, "any ");

		if (pr->frame_type_l4_m)
			seq_printf(m, "%s ", l4[pr->frame_type_l4 & 3]);
		else
			seq_puts(m, "- ");

		if (pr->is_ipv6) {
			a6 = pr->sip6;
			m6 = pr->sip6_m;
			if (!ipv6_addr_any(&m6))
				seq_printf(m, "%pI6c/%d ", &a6, otto_tc_mask6_len(&m6));
			else
				seq_puts(m, "- ");
			a6 = pr->dip6;
			m6 = pr->dip6_m;
			if (!ipv6_addr_any(&m6))
				seq_printf(m, "%pI6c/%d ", &a6, otto_tc_mask6_len(&m6));
			else
				seq_puts(m, "- ");
		} else {
			a4 = (__force __be32)pr->sip;
			if (pr->sip_m)
				seq_printf(m, "%pI4/%d ", &a4,
					   inet_mask_len((__force __be32)pr->sip_m));
			else
				seq_puts(m, "- ");
			a4 = (__force __be32)pr->dip;
			if (pr->dip_m)
				seq_printf(m, "%pI4/%d ", &a4,
					   inet_mask_len((__force __be32)pr->dip_m));
			else
				seq_puts(m, "- ");
		}

		if (pr->sport_m)
			seq_printf(m, "%u ", ntohs((__force __be16)pr->sport));
		else
			seq_puts(m, "- ");

		if (pr->dport_m)
			seq_printf(m, "%u ", ntohs((__force __be16)pr->dport));
		else
			seq_puts(m, "- ");

		if (pr->drop)
			seq_puts(m, "drop ");
		else if (pr->mir_sel)
			seq_puts(m, "mirror ");
		else if (pr->log_only || (pr->fwd_sel && pr->fwd_act == PIE_ACT_PERMIT))
			seq_puts(m, "permit ");
		else if (pr->fwd_sel && pr->fwd_act == PIE_ACT_REDIRECT_TO_PORT &&
			 pr->fwd_data == priv->r->cpu_port)
			seq_puts(m, "trap ");
		else if (pr->fwd_sel && pr->fwd_act == PIE_ACT_REDIRECT_TO_PORT)
			seq_printf(m, "redirect:%d ", pr->fwd_data);
		else if (pr->fwd_sel && pr->fwd_act == PIE_ACT_COPY_TO_PORT)
			seq_printf(m, "copy:%d ", pr->fwd_data);
		else
			seq_puts(m, "other ");

		if (pr->packet_cntr >= 0 && priv->r->packet_cntr_read) {
			mutex_lock(&priv->reg_mutex);
			pkts += priv->r->packet_cntr_read(priv, pr->packet_cntr);
			mutex_unlock(&priv->reg_mutex);
		}
		seq_printf(m, "%u\n", pkts);
	}

	return 0;
}
DEFINE_SHOW_ATTRIBUTE(otto_tc_rules);

static int otto_tc_block_used(struct otto_dsa_priv *priv, int block)
{
	int used = 0;

	for (int i = block * PIE_BLOCK_SIZE; i < (block + 1) * PIE_BLOCK_SIZE; i++)
		used += test_bit(i, priv->pie_use_bm);

	return used;
}

/* The rows in use in each PIE block, whoever took them, and on RTL930x what
 * otto_pie_930x_init() made the block for: the flower rules with IPv4
 * addresses or none go to the first six of sixteen, those on the egress of a
 * VLAN device to the next and those with IPv6 addresses to the two after it.
 * A rule takes two rows where it matches on more than one template of its
 * blocks holds, see otto_pie_930x_rule_add().
 */
static int otto_tc_usage_show(struct seq_file *m, void *v)
{
	struct otto_dsa_priv *priv = m->private;
	int blocks = priv->r->n_pie_blocks;
	const char *use;

	seq_puts(m, "BLOCK USED SIZE USE\n");
	for (int b = 0; b < blocks; b++) {
		use = "-";
		if (priv->family_id == RTL9300_FAMILY_ID)
			use = b < RTL930X_PIE_EGRESS_BLOCK ? "ipv4" :
			      b < RTL930X_PIE_IP6_BLOCK ? "egress" :
			      b < RTL930X_PIE_FLOWER_BLOCKS ? "ipv6" : "other";

		seq_printf(m, "%d %d %d %s\n", b,
			   otto_tc_block_used(priv, b),
			   PIE_BLOCK_SIZE, use);
	}

	return 0;
}
DEFINE_SHOW_ATTRIBUTE(otto_tc_usage);

int otto_tc_init(struct otto_dsa_priv *priv)
{
	int err;

	if (priv->tc_initialized)
		return 0;

	if (priv->r->sflow_ctrl) {
		err = regmap_clear_bits(priv->map, priv->r->sflow_ctrl,
					RTL93XX_SFLOW_CTRL_SMPL_SEL | RTL93XX_SFLOW_CTRL_CPU_SEL);
		if (err)
			return err;
	}

	err = rhashtable_init(&priv->tc_ht, &tc_ht_params);
	if (err)
		return err;

	mutex_init(&priv->tc_flow_lock);
	INIT_LIST_HEAD(&priv->tc_flow_list);
	INIT_LIST_HEAD(&priv->tc_indr_list);
	INIT_DELAYED_WORK(&priv->drops_work, otto_tc_drops_poll);
	priv->tc_initialized = true;

	priv->tc_dbgfs = debugfs_create_dir("realtek_otto_acl", NULL);
	debugfs_create_file("rules", 0400, priv->tc_dbgfs, priv, &otto_tc_rules_fops);
	debugfs_create_file("usage", 0400, priv->tc_dbgfs, priv, &otto_tc_usage_fops);

	/* Rules on the bridge and its VLAN devices need the rules in order */
	if (priv->family_id == RTL9300_FAMILY_ID && priv->r->pie_cls_flower) {
		err = flow_indr_dev_register(otto_tc_indr_setup_cb, priv);
		if (err)
			dev_warn(priv->dev, "no flower offload on bridge and VLAN devices: %d\n", err);
		else
			priv->tc_indr_registered = true;
	}

	return 0;
}

/* Zero a PIE rule's LOG-table packet counter */
static void otto_tc_packet_cntr_clear(struct otto_dsa_priv *priv, int counter)
{
	if (counter < 0 || !priv->r->packet_cntr_clear)
		return;

	mutex_lock(&priv->reg_mutex);
	priv->r->packet_cntr_clear(priv, counter);
	mutex_unlock(&priv->reg_mutex);
}

/* A flow's counter on its way out: zeroed, and handed back to the allocator
 * where it came from there. On RTL930x the counter id is the PIE rule id
 * itself: the rule owns it and pie_rule_rm() releases it.
 */
static void otto_tc_packet_cntr_put(struct otto_dsa_priv *priv, int counter)
{
	otto_tc_packet_cntr_clear(priv, counter);
	if (!priv->r->pie_rule_id_is_log_counter)
		otto_stats_packet_cntr_free(priv, counter);
}

static void otto_tc_flow_free(void *ptr, void *arg)
{
	struct rtl83xx_flow *flow = ptr;
	struct otto_dsa_priv *priv = arg;

	list_del(&flow->list);
	priv->r->pie_rule_rm(priv, &flow->rule);
	otto_tc_packet_cntr_put(priv, flow->rule.packet_cntr);
	if (flow->rule.mir_sel)
		otto_mirror_group_put(priv, flow->rule.mir_data);

	/* Readers may still hold an RCU-protected reference after the
	 * object has been removed from the hash table.
	 */
	kfree_rcu(flow, rcu_head);
}

void otto_tc_cleanup(struct otto_dsa_priv *priv)
{
	if (!priv->tc_initialized)
		return;

	cancel_delayed_work_sync(&priv->drops_work);

	debugfs_remove_recursive(priv->tc_dbgfs);
	priv->tc_dbgfs = NULL;

	if (priv->tc_indr_registered) {
		flow_indr_dev_unregister(otto_tc_indr_setup_cb, priv, otto_tc_indr_release);
		priv->tc_indr_registered = false;
	}

	/* Hold tc_flow_lock like the add/del/stats callbacks do: any
	 * callback that slipped in before teardown must finish before the
	 * table and rules are torn down, otherwise it can walk a half-freed
	 * flow or run pie_rule_rm() against a rule this path already removed.
	 */
	mutex_lock(&priv->tc_flow_lock);
	rhashtable_free_and_destroy(&priv->tc_ht, otto_tc_flow_free, priv);
	priv->tc_initialized = false;
	mutex_unlock(&priv->tc_flow_lock);

	rcu_barrier();
	mutex_destroy(&priv->tc_flow_lock);
}

static bool otto_tc_flower_may_match_bcast(struct flow_cls_offload *cls)
{
	struct flow_rule *rule = flow_cls_offload_flow_rule(cls);
	struct flow_match_eth_addrs eth;
	int i;

	if (!flow_rule_match_key(rule, FLOW_DISSECTOR_KEY_ETH_ADDRS))
		return true;

	flow_rule_match_eth_addrs(rule, &eth);

	for (i = 0; i < ETH_ALEN; i++)
		if (~eth.key->dst[i] & eth.mask->dst[i])
			return false;

	return true;
}

/* Put the flow where its priority has it in the list, behind the flows of
 * the same priority that came before it.
 */
static void otto_tc_flow_link(struct otto_dsa_priv *priv, struct rtl83xx_flow *flow)
{
	struct rtl83xx_flow *pos;

	list_for_each_entry(pos, &priv->tc_flow_list, list) {
		if (pos->prio > flow->prio) {
			list_add_tail(&flow->list, &pos->list);
			return;
		}
	}
	list_add_tail(&flow->list, &priv->tc_flow_list);
}

/* The blocks that share one pair of templates, see otto_pie_930x_init() */
static int otto_tc_flow_region(const struct rtl83xx_flow *flow)
{
	int block = flow->rule.id / PIE_BLOCK_SIZE;

	return (block >= RTL930X_PIE_EGRESS_BLOCK) + (block >= RTL930X_PIE_IP6_BLOCK);
}

/* The rule at the lowest index wins, and a new rule takes the first free
 * index of the first block whose template holds its fields. True when the
 * rules of every block follow each other the way the list has them. Rules in
 * blocks of different templates have no order between them.
 */
static bool otto_tc_flows_ordered(struct otto_dsa_priv *priv)
{
	struct rtl83xx_flow *flow, *next;

	list_for_each_entry(flow, &priv->tc_flow_list, list) {
		next = flow;
		list_for_each_entry_continue(next, &priv->tc_flow_list, list) {
			if (flow->rule.id < 0 || next->rule.id < 0)
				continue;
			if (next->rule.id < flow->rule.id &&
			    otto_tc_flow_region(next) == otto_tc_flow_region(flow))
				return false;
		}
	}

	return true;
}

/* Take every rule out and write them back in the order of the list. Until
 * the last one is back, frames pass that a missing rule would have taken.
 */
static void otto_tc_flows_repack(struct otto_dsa_priv *priv)
{
	struct rtl83xx_flow *flow;
	u32 total;
	int err;

	list_for_each_entry(flow, &priv->tc_flow_list, list) {
		if (flow->rule.id < 0)
			continue;
		if (flow->rule.packet_cntr >= 0) {
			mutex_lock(&priv->reg_mutex);
			total = priv->r->packet_cntr_read(priv, flow->rule.packet_cntr);
			mutex_unlock(&priv->reg_mutex);
			flow->pending_pkts += total - flow->rule.last_packet_cnt;
			flow->rule.last_packet_cnt = 0;
		}
		priv->r->pie_rule_rm(priv, &flow->rule);
		otto_tc_packet_cntr_clear(priv, flow->rule.packet_cntr);
		flow->rule.packet_cntr = -1;
	}

	list_for_each_entry(flow, &priv->tc_flow_list, list) {
		if (flow->rule.id < 0)
			continue;
		err = priv->r->pie_rule_add(priv, &flow->rule);
		if (err) {
			dev_err(priv->dev, "flower rule %lx lost while reordering: %d\n",
				flow->cookie, err);
			flow->rule.id = -1;
			continue;
		}
		flow->rule.packet_cntr = flow->rule.id;
		otto_tc_packet_cntr_clear(priv, flow->rule.packet_cntr);
	}
}

/* The ports whose frames a flow takes: its own, or every port for a rule of
 * the bridge or of a VLAN device.
 */
static bool otto_tc_flow_on_port(int flow_port, int port)
{
	return flow_port < 0 || flow_port == port;
}

static int otto_tc_bind_check(struct otto_dsa_priv *priv, const struct otto_tc_bind *bind,
			      bool may_match_bcast, struct netlink_ext_ack *extack)
{
	struct dsa_port *dp;

	dsa_switch_for_each_user_port(dp, priv->ds) {
		struct otto_dsa_port *p = &priv->ports[dp->index];

		if (!otto_tc_flow_on_port(bind->port, dp->index))
			continue;

		if (p->sample_cookie) {
			NL_SET_ERR_MSG_MOD(extack, "the port samples its frames");
			return -EBUSY;
		}

		if (may_match_bcast && p->storm_bcast) {
			NL_SET_ERR_MSG_MOD(extack, "the port polices broadcast frames");
			return -EBUSY;
		}
	}

	return 0;
}

static void otto_tc_flow_account(struct otto_dsa_priv *priv, const struct rtl83xx_flow *flow,
				 int n)
{
	struct dsa_port *dp;

	dsa_switch_for_each_user_port(dp, priv->ds) {
		struct otto_dsa_port *p = &priv->ports[dp->index];

		if (!otto_tc_flow_on_port(flow->port, dp->index))
			continue;

		p->pie_rules += n;
		if (flow->may_match_bcast)
			p->pie_bcast += n;
	}
}

static int otto_tc_configure_flower(struct otto_dsa_priv *priv,
				    struct flow_cls_offload *f,
				    const struct otto_tc_bind *bind)
{
	struct rtl83xx_flow *flow;
	bool may_match_bcast;
	int err = 0;

	dev_dbg(priv->dev, "configuring flower rule\n");

	if (!priv->r->packet_cntr_read || !priv->r->packet_cntr_clear)
		return -EOPNOTSUPP;

	dev_dbg(priv->dev, "cookie %08lx\n", f->cookie);

	mutex_lock(&priv->tc_flow_lock);

	/* otto_tc_cleanup() clears this under the lock before it destroys
	 * tc_ht; a callback that was parked on the lock must bail rather than
	 * walk the freed table.
	 */
	if (!priv->tc_initialized) {
		err = -ENODEV;
		goto out_unlock;
	}

	/* A router ACL takes frames for the MAC of its device, and on egress
	 * the ones the switch routed: no broadcast frame is among them
	 */
	may_match_bcast = !bind->dmac && !bind->egress && otto_tc_flower_may_match_bcast(f);
	err = otto_tc_bind_check(priv, bind, may_match_bcast, f->common.extack);
	if (err)
		goto out_unlock;

	flow = rhashtable_lookup_fast(&priv->tc_ht, &f->cookie, tc_ht_params);
	if (flow) {
		dev_dbg(priv->dev, "cookie already offloaded\n");
		err = -EEXIST;
		goto out_unlock;
	}
	dev_dbg(priv->dev, "new flow\n");

	flow = kzalloc(sizeof(*flow), GFP_KERNEL);
	if (!flow) {
		err = -ENOMEM;
		goto out_unlock;
	}

	flow->cookie = f->cookie;
	flow->priv = priv;
	flow->may_match_bcast = may_match_bcast;
	flow->port = bind->port;
	flow->prio = f->common.prio;
	flow->seq = priv->tc_flow_seq++;
	INIT_LIST_HEAD(&flow->list);
	/* kzalloc() leaves this at 0, a valid counter id; -1 means "none". */
	flow->rule.packet_cntr = -1;

	err = rhashtable_insert_fast(&priv->tc_ht, &flow->node, tc_ht_params);
	if (err) {
		dev_err(priv->dev, "could not insert new rule\n");
		goto out_free;
	}

	err = otto_tc_add_flow(priv, f, flow);
	if (err)
		goto out_remove;

	if (bind->port >= 0) {
		flow->rule.spn = bind->port;
		flow->rule.spn_m = 0x7f;
	} else {
		/* not what the CPU port sends */
		flow->rule.igr_normal_port = true;
		flow->rule.igr_normal_port_m = true;
	}

	if (bind->vid >= 0) {
		if (flow->rule.itag_m) {
			NL_SET_ERR_MSG_MOD(f->common.extack, "the device gives the VLAN");
			err = -EOPNOTSUPP;
			goto out_remove;
		}
		if (!bind->egress) {
			flow->rule.itag = bind->vid;
			flow->rule.itag_m = VLAN_VID_MASK;
		}
	}

	if (bind->egress) {
		/* What the switch routes into the VLAN: addressed to the router
		 * and forwarded in the VLAN. The rule can drop or let pass.
		 */
		if (!is_zero_ether_addr(flow->rule.dmac_m)) {
			NL_SET_ERR_MSG_MOD(f->common.extack, "no destination MAC on egress");
			err = -EOPNOTSUPP;
			goto out_remove;
		}
		if (!flow->rule.drop &&
		    !(flow->rule.fwd_sel && flow->rule.fwd_act == PIE_ACT_PERMIT)) {
			NL_SET_ERR_MSG_MOD(f->common.extack, "only drop and pass on egress");
			err = -EOPNOTSUPP;
			goto out_remove;
		}
		flow->rule.is_egress = true;
		flow->rule.phase = PHASE_IACL;
		flow->rule.dmac_hit_sw = true;
		flow->rule.dmac_hit_sw_m = true;
		flow->rule.fwd_vid = bind->vid;
		flow->rule.fwd_vid_m = VLAN_VID_MASK;
	} else if (bind->dmac) {
		if (!is_zero_ether_addr(flow->rule.dmac_m)) {
			NL_SET_ERR_MSG_MOD(f->common.extack, "the device gives the destination MAC");
			err = -EOPNOTSUPP;
			goto out_remove;
		}
		if (flow->rule.is_ipv6) {
			/* No room for a MAC next to an IPv6 address. The fixed
			 * part of a rule knows a frame that is for the router.
			 */
			flow->rule.phase = PHASE_IACL;
			flow->rule.dmac_hit_sw = true;
			flow->rule.dmac_hit_sw_m = true;
		} else {
			ether_addr_copy(flow->rule.dmac, bind->dmac);
			eth_broadcast_addr(flow->rule.dmac_m);
		}
	}

	/* A frame can match a rule on egress and one on ingress with IPv6
	 * addresses, which the hardware looks up side by side: a drop of
	 * either stands, unless the other one's action is to forward. So a
	 * permit of these has no action. It still is the one rule of its
	 * blocks that matches, which is all a permit is for.
	 */
	if (priv->family_id == RTL9300_FAMILY_ID &&
	    (flow->rule.is_egress || flow->rule.is_ipv6) && flow->rule.fwd_sel &&
	    flow->rule.fwd_act == PIE_ACT_PERMIT) {
		flow->rule.fwd_sel = false;
		flow->rule.log_only = true;
	}

	/* Where the PIE rule ID is also the LOG table counter ID (RTL930x), the
	 * counter is implied by the rule and only known once pie_rule_add() has
	 * assigned the ID. That range is kept out of otto_stats_packet_cntr_alloc(),
	 * so the implied LOG entry cannot alias an L3 route PIE rule's counter.
	 * Elsewhere the rule logs into a counter of its own from the allocator.
	 */
	flow->rule.log_sel = true;
	if (!priv->r->pie_rule_id_is_log_counter) {
		flow->rule.packet_cntr = otto_stats_packet_cntr_alloc(priv);
		if (flow->rule.packet_cntr < 0) {
			err = -ENOSPC;
			goto out_remove;
		}
		flow->rule.log_data = flow->rule.packet_cntr;
	}

	err = priv->r->pie_rule_add(priv, &flow->rule);
	if (err)
		goto out_remove;

	if (priv->r->pie_rule_id_is_log_counter)
		flow->rule.packet_cntr = flow->rule.id;
	dev_dbg(priv->dev, "using PIE rule counter %d\n", flow->rule.packet_cntr);
	otto_tc_packet_cntr_clear(priv, flow->rule.packet_cntr);
	otto_tc_flow_account(priv, flow, 1);

	otto_tc_flow_link(priv, flow);
	if (priv->family_id == RTL9300_FAMILY_ID && !otto_tc_flows_ordered(priv))
		otto_tc_flows_repack(priv);

	mutex_unlock(&priv->tc_flow_lock);
	return 0;

out_remove:
	rhashtable_remove_fast(&priv->tc_ht, &flow->node, tc_ht_params);
	otto_tc_packet_cntr_put(priv, flow->rule.packet_cntr);
	if (flow->rule.mir_sel)
		otto_mirror_group_put(priv, flow->rule.mir_data);
	/* published in tc_ht above; a concurrent reader may still hold a ref */
	kfree_rcu(flow, rcu_head);
	goto out_err;
out_free:
	kfree(flow);
out_err:
	dev_err(priv->dev, "flower rule setup failed: %d\n", err);
out_unlock:
	mutex_unlock(&priv->tc_flow_lock);

	return err;
}

static int otto_tc_delete_flower(struct otto_dsa_priv *priv,
				 struct flow_cls_offload *cls_flower)
{
	struct rtl83xx_flow *flow;
	int err;

	dev_dbg(priv->dev, "deleting flower rule\n");

	mutex_lock(&priv->tc_flow_lock);

	/* see otto_tc_configure_flower(): bail if teardown already ran */
	if (!priv->tc_initialized) {
		err = -ENODEV;
		goto out_unlock;
	}

	flow = rhashtable_lookup_fast(&priv->tc_ht, &cls_flower->cookie, tc_ht_params);
	if (!flow) {
		err = -ENOENT;
		goto out_unlock;
	}

	err = rhashtable_remove_fast(&priv->tc_ht, &flow->node, tc_ht_params);
	if (err)
		goto out_unlock;

	list_del(&flow->list);
	priv->r->pie_rule_rm(priv, &flow->rule);
	otto_tc_flow_account(priv, flow, -1);
	otto_tc_packet_cntr_put(priv, flow->rule.packet_cntr);
	if (flow->rule.mir_sel)
		otto_mirror_group_put(priv, flow->rule.mir_data);

	kfree_rcu(flow, rcu_head);

out_unlock:
	mutex_unlock(&priv->tc_flow_lock);

	return err;
}

static int otto_tc_stats_flower(struct otto_dsa_priv *priv,
				struct flow_cls_offload *cls_flower)
{
	struct rtl83xx_flow *flow;
	unsigned long lastused = 0;
	u32 total_packets, new_packets = 0;
	int err = 0;

	dev_dbg(priv->dev, "reading flower rule stats\n");

	mutex_lock(&priv->tc_flow_lock);

	/* see otto_tc_configure_flower(): bail if teardown already ran */
	if (!priv->tc_initialized) {
		err = -ENODEV;
		goto out_unlock;
	}

	flow = rhashtable_lookup_fast(&priv->tc_ht, &cls_flower->cookie, tc_ht_params);
	if (!flow) {
		err = -ENOENT;
		goto out_unlock;
	}

	/* tc_flow_lock keeps the flow alive for the duration of the sleeping
	 * counter read, so it is safe to dereference it here.
	 */
	if (flow->rule.packet_cntr >= 0) {
		mutex_lock(&priv->reg_mutex);
		total_packets = priv->r->packet_cntr_read(priv, flow->rule.packet_cntr);
		mutex_unlock(&priv->reg_mutex);
		dev_dbg(priv->dev, "total packets: %u\n", total_packets);

		new_packets = total_packets - flow->rule.last_packet_cnt;
		flow->rule.last_packet_cnt = total_packets;
	}
	new_packets += flow->pending_pkts;
	flow->pending_pkts = 0;

	/* We have no byte counter, report packets only */
	flow_stats_update(&cls_flower->stats, 0, new_packets, 0, lastused,
			  FLOW_ACTION_HW_STATS_IMMEDIATE);

out_unlock:
	mutex_unlock(&priv->tc_flow_lock);

	return err;
}

/* Flower blocks on the bridge and on its VLAN devices. These devices have no
 * ndo_setup_tc(), so the block reaches the driver as an indirect one, from tc
 * and from an nftables netdev chain alike.
 */
static int otto_tc_indr_block_cb(enum tc_setup_type type, void *type_data, void *cb_priv)
{
	struct flow_cls_offload *cls = type_data;
	struct otto_tc_indr *indr = cb_priv;
	struct otto_tc_bind bind = {
		.port = -1,
		.vid = indr->vid,
		.dmac = indr->router ? indr->mac : NULL,
		.egress = indr->egress,
	};

	if (type != TC_SETUP_CLSFLOWER)
		return -EOPNOTSUPP;

	switch (cls->command) {
	case FLOW_CLS_REPLACE:
		if (cls->common.chain_index) {
			NL_SET_ERR_MSG_MOD(cls->common.extack, "only chain 0 is offloaded");
			return -EOPNOTSUPP;
		}
		return otto_tc_configure_flower(indr->priv, cls, &bind);
	case FLOW_CLS_DESTROY:
		return otto_tc_delete_flower(indr->priv, cls);
	case FLOW_CLS_STATS:
		return otto_tc_stats_flower(indr->priv, cls);
	default:
		return -EOPNOTSUPP;
	}
}

static void otto_tc_indr_release(void *cb_priv)
{
	struct otto_tc_indr *indr = cb_priv;

	list_del(&indr->list);
	kfree(indr);
}

static bool otto_tc_bridge_is_ours(struct otto_dsa_priv *priv, const struct net_device *br)
{
	for (int i = 0; i < priv->r->cpu_port; i++) {
		const struct dsa_port *dp = priv->ports[i].dp;

		if (dp && dsa_port_bridge_dev_get(dp) == br)
			return true;
	}

	return false;
}

static struct otto_tc_indr *otto_tc_indr_find(struct otto_dsa_priv *priv,
					      const struct net_device *dev,
					      const struct flow_block *block)
{
	struct otto_tc_indr *indr;

	list_for_each_entry(indr, &priv->tc_indr_list, list)
		if (indr->dev == dev && indr->block == block)
			return indr;

	return NULL;
}

static int otto_tc_indr_setup_cb(struct net_device *dev, struct Qdisc *sch, void *cb_priv,
				 enum tc_setup_type type, void *type_data, void *data,
				 void (*cleanup)(struct flow_block_cb *block_cb))
{
	struct flow_block_offload *f = type_data;
	struct otto_dsa_priv *priv = cb_priv;
	struct flow_block_cb *block_cb;
	struct otto_tc_indr *indr;
	bool router = false, egress;
	int vid = -1;

	if (!dev || type != TC_SETUP_BLOCK)
		return -EOPNOTSUPP;

	egress = f->binder_type == FLOW_BLOCK_BINDER_TYPE_CLSACT_EGRESS;
	if (!egress && f->binder_type != FLOW_BLOCK_BINDER_TYPE_CLSACT_INGRESS)
		return -EOPNOTSUPP;

	/* What leaves the bridge itself is no one set of frames in hardware */
	if (egress && !is_vlan_dev(dev))
		return -EOPNOTSUPP;

	if (is_vlan_dev(dev)) {
		if (!otto_tc_bridge_is_ours(priv, vlan_dev_real_dev(dev)))
			return -EOPNOTSUPP;
		vid = vlan_dev_vlan_id(dev);
		router = true;
	} else if (!netif_is_bridge_master(dev) || !otto_tc_bridge_is_ours(priv, dev)) {
		return -EOPNOTSUPP;
	}

	f->driver_block_list = &otto_tc_indr_block_cb_list;

	switch (f->command) {
	case FLOW_BLOCK_BIND:
		if (otto_tc_indr_find(priv, dev, f->block))
			return -EBUSY;

		indr = kzalloc(sizeof(*indr), GFP_KERNEL);
		if (!indr)
			return -ENOMEM;

		indr->priv = priv;
		indr->dev = dev;
		indr->block = f->block;
		indr->vid = vid;
		indr->router = router;
		indr->egress = egress;
		ether_addr_copy(indr->mac, dev->dev_addr);

		block_cb = flow_indr_block_cb_alloc(otto_tc_indr_block_cb, indr, indr,
						    otto_tc_indr_release, f, dev, sch, data,
						    priv, cleanup);
		if (IS_ERR(block_cb)) {
			kfree(indr);
			return PTR_ERR(block_cb);
		}

		list_add(&indr->list, &priv->tc_indr_list);
		flow_block_cb_add(block_cb, f);
		list_add_tail(&block_cb->driver_list, &otto_tc_indr_block_cb_list);
		return 0;
	case FLOW_BLOCK_UNBIND:
		indr = otto_tc_indr_find(priv, dev, f->block);
		if (!indr)
			return -ENOENT;

		block_cb = flow_block_cb_lookup(f->block, otto_tc_indr_block_cb, indr);
		if (!block_cb)
			return -ENOENT;

		flow_indr_block_cb_remove(block_cb, f);
		list_del(&block_cb->driver_list);
		return 0;
	default:
		return -EOPNOTSUPP;
	}
}

static int otto_tc_pie_cls_flower_add(struct otto_dsa_priv *priv, int port,
				      struct flow_cls_offload *cls, bool ingress)
{
	if (!ingress || !priv->r->pie_cls_flower)
		return -EOPNOTSUPP;

	/* No goto chain is offloaded, so in hardware a rule of another chain
	 * would see frames that never reach it in software.
	 */
	if (cls->common.chain_index) {
		NL_SET_ERR_MSG_MOD(cls->common.extack, "only chain 0 is offloaded");
		return -EOPNOTSUPP;
	}

	return otto_tc_configure_flower(priv, cls, &(struct otto_tc_bind){ port, -1, NULL });
}

static int otto_tc_pie_cls_flower_del(struct otto_dsa_priv *priv,
				      struct flow_cls_offload *cls, bool ingress)
{
	if (!ingress || !priv->r->pie_cls_flower)
		return -ENOENT;

	return otto_tc_delete_flower(priv, cls);
}

static int otto_tc_pie_cls_flower_stats(struct otto_dsa_priv *priv,
					struct flow_cls_offload *cls, bool ingress)
{
	if (!ingress || !priv->r->pie_cls_flower)
		return -ENOENT;

	return otto_tc_stats_flower(priv, cls);
}

static const struct flow_action_entry *
otto_tc_rate_policy_extract(struct flow_cls_offload *cls)
{
	struct flow_rule *rule = flow_cls_offload_flow_rule(cls);

	/* only simple rules with a single action are supported */
	if (!flow_offload_has_one_action(&rule->action))
		return NULL;

	/* Anything that is not a policer is offloaded to PIE. Bail out before
	 * flow_action_basic_hw_stats_check() so it does not stamp a "HW stats
	 * type unsupported" extack onto a rule the PIE path accepts.
	 */
	if (rule->action.entries[0].id != FLOW_ACTION_POLICE)
		return NULL;

	if (!flow_action_basic_hw_stats_check(&rule->action, cls->common.extack))
		return NULL;

	return &rule->action.entries[0];
}

static bool otto_tc_flower_uses_only(struct flow_cls_offload *cls, u64 keys)
{
	struct flow_rule *rule = flow_cls_offload_flow_rule(cls);
	struct flow_match_control control;
	struct flow_match_basic basic;

	if (cls->common.chain_index || cls->common.protocol != htons(ETH_P_ALL))
		return false;

	keys |= BIT_ULL(FLOW_DISSECTOR_KEY_CONTROL) | BIT_ULL(FLOW_DISSECTOR_KEY_BASIC);
	if (rule->match.dissector->used_keys & ~keys)
		return false;

	if (flow_rule_match_key(rule, FLOW_DISSECTOR_KEY_BASIC)) {
		flow_rule_match_basic(rule, &basic);
		if (basic.mask->n_proto || basic.mask->ip_proto)
			return false;
	}

	if (flow_rule_match_key(rule, FLOW_DISSECTOR_KEY_CONTROL)) {
		flow_rule_match_control(rule, &control);
		if (control.mask->addr_type || control.mask->flags)
			return false;
	}

	return true;
}

static bool otto_tc_flower_is_bcast_storm(struct flow_cls_offload *cls,
					  const struct flow_action_entry *act)
{
	struct flow_rule *rule = flow_cls_offload_flow_rule(cls);
	struct flow_match_eth_addrs eth;

	if (!act || !act->police.rate_pkt_ps || act->police.rate_bytes_ps ||
	    act->police.avrate || act->police.mtu != U32_MAX ||
	    act->police.exceed.act_id != FLOW_ACTION_DROP ||
	    act->police.notexceed.act_id != FLOW_ACTION_ACCEPT)
		return false;

	if (!otto_tc_flower_uses_only(cls, BIT_ULL(FLOW_DISSECTOR_KEY_ETH_ADDRS)) ||
	    !flow_rule_match_key(rule, FLOW_DISSECTOR_KEY_ETH_ADDRS))
		return false;

	flow_rule_match_eth_addrs(rule, &eth);

	return is_zero_ether_addr(eth.mask->src) && is_broadcast_ether_addr(eth.key->dst) &&
	       is_broadcast_ether_addr(eth.mask->dst);
}

static bool otto_tc_port_rate_police_validate(const struct flow_action_entry *act)
{
	if (!act)
		return false;

	/* only allow action which just limit rate with by dropping packets */
	if (act->id != FLOW_ACTION_POLICE)
		return false;

	if (act->police.rate_pkt_ps > 0)
		return false;

	if (act->police.exceed.act_id != FLOW_ACTION_DROP)
		return false;

	if (act->police.notexceed.act_id != FLOW_ACTION_ACCEPT)
		return false;

	return true;
}

int otto_tc_930x_port_rate_police_add(struct dsa_switch *ds, int port,
				      const struct flow_action_entry *act,
				      bool ingress)
{
	struct otto_dsa_priv *priv = ds->priv;
	u32 burst;
	u64 rate;
	u32 addr;
	int err;

	/* rate has unit 16000 bit */
	rate = div_u64(act->police.rate_bytes_ps, 2000);
	rate = min_t(u64, rate, RTL93XX_BANDWIDTH_CTRL_RATE_MAX);
	rate |= RTL93XX_BANDWIDTH_CTRL_ENABLE;

	if (ingress)
		addr = RTL930X_BANDWIDTH_CTRL_INGRESS(port);
	else
		addr = RTL930X_BANDWIDTH_CTRL_EGRESS(port);

	if (ingress) {
		burst = min_t(u32, act->police.burst, RTL930X_BANDWIDTH_CTRL_INGRESS_BURST_MAX);

		/* the linux kernel only provides a single burst value. But the
		 * realtek HW needs two. And to get flow control correctly
		 * working, the realtek default ratio of 1:2 seems to work
		 * reasonable well
		 */
		err = regmap_write(priv->map, RTL930X_BANDWIDTH_CTRL_INGRESS_BURST_HIGH_ON(port),
				   burst);
		if (err)
			return err;
		err = regmap_write(priv->map, RTL930X_BANDWIDTH_CTRL_INGRESS_BURST_HIGH_OFF(port),
				   burst / 2);
		if (err)
			return err;

		/* Enable ingress bandwidth flow control to improve TCP throughput and avoid
		 * the drops behavior of the RTL930x ingress rate limiter which seem to not
		 * play well with any congestion control algorithm
		 */
		err = regmap_write_bits(priv->map, RTL930X_INGRESS_FC_CTRL(port),
					RTL930X_INGRESS_FC_CTRL_EN(port),
					RTL930X_INGRESS_FC_CTRL_EN(port));
		if (err)
			return err;
	} else {
		/* the bucket is 16 bit wide and has to hold the burst and one frame */
		burst = min_t(u32, act->police.burst, U16_MAX - priv->r->max_frame);

		err = regmap_write(priv->map, addr + 4, burst);
		if (err)
			return err;
	}

	return regmap_write(priv->map, addr, rate);
}

int otto_tc_930x_port_rate_police_del(struct dsa_switch *ds, int port,
				      struct flow_cls_offload *cls,
				      bool ingress)
{
	struct otto_dsa_priv *priv = ds->priv;
	u32 addr;
	int err;

	if (ingress)
		addr = RTL930X_BANDWIDTH_CTRL_INGRESS(port);
	else
		addr = RTL930X_BANDWIDTH_CTRL_EGRESS(port);

	err = regmap_write_bits(priv->map, addr, RTL93XX_BANDWIDTH_CTRL_ENABLE, 0);
	if (err)
		return err;

	if (ingress)
		return regmap_write_bits(priv->map, RTL930X_INGRESS_FC_CTRL(port),
					 RTL930X_INGRESS_FC_CTRL_EN(port), 0);

	return 0;
}

/* A queue below 0 is the shaper of the whole port and a rate of 0 switches the shaper off */
int otto_tc_930x_egress_shaper_set(struct otto_dsa_priv *priv, int port, int queue,
				   u64 rate_bytes_ps, u32 burst)
{
	u64 rate = div_u64(rate_bytes_ps, 2000);
	u32 addr, lb_ctrl;

	if (queue < 0)
		addr = RTL930X_BANDWIDTH_CTRL_EGRESS(port);
	else if (port < 24)
		addr = RTL930X_BANDWIDTH_CTRL_QUEUE_SET0(port, queue);
	else
		addr = RTL930X_BANDWIDTH_CTRL_QUEUE_SET1(port, queue);

	if (!rate_bytes_ps)
		return regmap_clear_bits(priv->map, addr, RTL93XX_BANDWIDTH_CTRL_ENABLE);

	/* the 16 bit bucket has to hold the burst and one frame, which tc_max_burst leaves room
	 * for, and the burst at least three of the tokens the bucket is refilled with
	 */
	regmap_read(priv->map, RTL930X_EGBW_LB_CTRL, &lb_ctrl);
	if (!rate || burst < 3 * FIELD_GET(RTL930X_EGBW_LB_CTRL_TOKEN, lb_ctrl))
		return -EINVAL;

	rate = min_t(u64, rate, RTL93XX_BANDWIDTH_CTRL_RATE_MAX);

	regmap_write(priv->map, addr + 4, burst);
	regmap_write(priv->map, addr, rate | RTL93XX_BANDWIDTH_CTRL_ENABLE);

	return 0;
}

/* The first word of a table entry holds its highest bits */
static void otto_tc_931x_q_bw_set(u32 *entry, int lsb, int bits, u32 val)
{
	for (int bit = 0; bit < bits; bit++) {
		u32 *word = &entry[RTL931X_EGR_Q_BW_WORDS - 1 - (lsb + bit) / 32];
		u32 mask = BIT((lsb + bit) % 32);

		*word = (*word & ~mask) | (val & BIT(bit) ? mask : 0);
	}
}

int otto_tc_931x_egress_shaper_set(struct otto_dsa_priv *priv, int port, int queue,
				   u64 rate_bytes_ps, u32 burst)
{
	u32 addr = RTL931X_BANDWIDTH_CTRL_EGRESS(port);
	u64 rate = div_u64(rate_bytes_ps, 2000);
	u32 entry[RTL931X_EGR_Q_BW_WORDS];
	u32 lb_ctrl;
	int ret;

	if (rate_bytes_ps) {
		regmap_read(priv->map, RTL931X_EGBW_LB_CTRL, &lb_ctrl);
		if (!rate || burst < 8 * FIELD_GET(RTL931X_EGBW_LB_CTRL_TOKEN, lb_ctrl))
			return -EINVAL;

		rate = min_t(u64, rate, RTL93XX_BANDWIDTH_CTRL_RATE_MAX);
	}

	if (queue < 0) {
		if (!rate_bytes_ps)
			return regmap_clear_bits(priv->map, addr, RTL93XX_BANDWIDTH_CTRL_ENABLE);

		regmap_write(priv->map, addr + 4, burst);
		return regmap_write(priv->map, addr, rate | RTL93XX_BANDWIDTH_CTRL_ENABLE);
	}

	ret = otto_table_read(RTL9310_TBL_EGR_Q_BW, port, &entry);
	if (ret)
		return ret;

	if (rate_bytes_ps) {
		otto_tc_931x_q_bw_set(entry, RTL931X_EGR_Q_BW_RATE(queue),
				      RTL931X_EGR_Q_BW_RATE_BITS, rate);
		otto_tc_931x_q_bw_set(entry, RTL931X_EGR_Q_BW_BURST(queue),
				      RTL931X_EGR_Q_BW_BURST_BITS, burst);
	}

	otto_tc_931x_q_bw_set(entry, RTL931X_EGR_Q_BW_ENABLE(queue), 1, !!rate_bytes_ps);

	return otto_table_write(RTL9310_TBL_EGR_Q_BW, port, &entry);
}

int otto_tc_931x_port_rate_police_add(struct dsa_switch *ds, int port,
				      const struct flow_action_entry *act,
				      bool ingress)
{
	struct otto_dsa_priv *priv = ds->priv;
	u32 burst;
	u64 rate;
	u32 addr;
	int err;

	/* rate has unit 16000 bit */
	rate = div_u64(act->police.rate_bytes_ps, 2000);
	rate = min_t(u64, rate, RTL93XX_BANDWIDTH_CTRL_RATE_MAX);
	rate |= RTL93XX_BANDWIDTH_CTRL_ENABLE;

	burst = min_t(u32, act->police.burst, RTL931X_BANDWIDTH_CTRL_MAX_BURST);

	if (ingress)
		addr = RTL931X_BANDWIDTH_CTRL_INGRESS(port);
	else
		addr = RTL931X_BANDWIDTH_CTRL_EGRESS(port);

	err = regmap_write(priv->map, addr + 4, burst);
	if (err)
		return err;

	return regmap_write(priv->map, addr, rate);
}

int otto_tc_931x_port_rate_police_del(struct dsa_switch *ds, int port,
				      struct flow_cls_offload *cls,
				      bool ingress)
{
	struct otto_dsa_priv *priv = ds->priv;
	u32 addr;

	if (ingress)
		addr = RTL931X_BANDWIDTH_CTRL_INGRESS(port);
	else
		addr = RTL931X_BANDWIDTH_CTRL_EGRESS(port);

	return regmap_write_bits(priv->map, addr, RTL93XX_BANDWIDTH_CTRL_ENABLE, 0);
}

static void otto_tc_qdisc_stats(struct otto_dsa_priv *priv, int port, int queue,
				struct otto_dsa_qdisc_stats *base,
				struct tc_qopt_offload_stats *stats, bool overlimits)
{
	struct net_device *user = dsa_to_port(priv->ds, port)->user;
	u64 drops = 0, bytes = base->tx_bytes, packets = base->tx_packets;
	struct otto_dsa_port *pp = &priv->ports[port];
	struct rtnl_link_stats64 hw, sw;
	struct Qdisc *root;

	if (!priv->r->qos_queue_drops_update)
		return;

	priv->r->qos_queue_drops_update(priv, port);
	for (int q = 0; q < MAX_PRIOS; q++)
		if (queue < 0 || q == queue)
			drops += pp->queues[q].drops;

	if (queue < 0) {
		otto_stats_get64(priv->ds, port, &hw);
		dev_get_tstats64(user, &sw);
		bytes = hw.tx_bytes - sw.tx_bytes;
		packets = hw.tx_packets - sw.tx_packets;
	}

	if (stats) {
		if ((s64)(bytes - base->tx_bytes) < 0 || (s64)(packets - base->tx_packets) < 0) {
			bytes = base->tx_bytes;
			packets = base->tx_packets;
		}

		/* the kernel updates these counters under the lock of the root qdisc */
		root = rtnl_dereference(netdev_get_tx_queue(user, 0)->qdisc_sleeping);
		spin_lock_bh(qdisc_lock(root));
		stats->qstats->drops += drops - base->drops;
		if (overlimits)
			stats->qstats->overlimits += drops - base->drops;
		_bstats_update(stats->bstats, bytes - base->tx_bytes, packets - base->tx_packets);
		spin_unlock_bh(qdisc_lock(root));
	}

	base->drops = drops;
	base->tx_bytes = bytes;
	base->tx_packets = packets;
}

static void otto_tc_drops_track(struct otto_dsa_priv *priv, int port)
{
	struct otto_dsa_port *pp = &priv->ports[port];
	bool track = pp->tbf.offloaded || pp->red.offloaded || pp->ets_offloaded;

	if (!priv->r->qos_queue_drops_update)
		return;

	for (int queue = 0; queue < MAX_PRIOS; queue++)
		track |= pp->queue_tbf[queue].offloaded || pp->queue_red[queue].offloaded;

	if (track)
		priv->drops_ports |= BIT_ULL(port);
	else
		priv->drops_ports &= ~BIT_ULL(port);

	if (priv->drops_ports)
		queue_delayed_work(priv->wq, &priv->drops_work, OTTO_TC_DROPS_POLL_INTERVAL);
}

static void otto_tc_tbf_apply(struct otto_dsa_priv *priv, int port, int queue, bool allowed)
{
	struct otto_dsa_port *pp = &priv->ports[port];
	struct otto_dsa_tbf *tbf = queue < 0 ? &pp->tbf : &pp->queue_tbf[queue];
	bool offload = allowed && tbf->handle && tbf->rate_bytes_ps && !tbf->child;

	if (offload)
		offload = !priv->r->tc_egress_shaper_set(priv, port, queue, tbf->rate_bytes_ps,
							 tbf->burst);
	if (!offload && tbf->offloaded)
		priv->r->tc_egress_shaper_set(priv, port, queue, 0, 0);
	if (offload && !tbf->offloaded)
		otto_tc_qdisc_stats(priv, port, queue, &tbf->stats, NULL, false);

	tbf->offloaded = offload;
	otto_tc_drops_track(priv, port);
}

static bool otto_tc_flower_is_sample(struct flow_cls_offload *cls)
{
	struct flow_rule *rule = flow_cls_offload_flow_rule(cls);

	return flow_offload_has_one_action(&rule->action) &&
	       rule->action.entries[0].id == FLOW_ACTION_SAMPLE;
}

static int otto_tc_sample_set(struct otto_dsa_priv *priv, int port, u32 rate)
{
	return regmap_update_bits(priv->map, RTL93XX_SFLOW_PORT_CTRL(priv->r->sflow_ctrl, port),
				  RTL93XX_SFLOW_PORT_RATE_INGRESS, rate);
}

static int otto_tc_sample_add(struct otto_dsa_priv *priv, int port,
			      struct flow_cls_offload *cls, bool ingress)
{
	struct flow_rule *rule = flow_cls_offload_flow_rule(cls);
	const struct flow_action_entry *act = &rule->action.entries[0];
	struct otto_dsa_port *p = &priv->ports[port];
	int err;

	if (!IS_REACHABLE(CONFIG_PSAMPLE) || !ingress || !cls->common.skip_sw ||
	    !priv->r->sflow_ctrl || !otto_tc_flower_uses_only(cls, 0) ||
	    !flow_action_basic_hw_stats_check(&rule->action, cls->common.extack))
		return -EOPNOTSUPP;

	if (!IS_BUILTIN(CONFIG_NET_DSA_RTL83XX) || !IS_BUILTIN(CONFIG_NET_RTL838X)) {
		NL_SET_ERR_MSG_MOD(cls->common.extack,
				   "sampling needs the switch and ethernet drivers built in");
		return -EOPNOTSUPP;
	}

	if (act->sample.rate > FIELD_MAX(RTL93XX_SFLOW_PORT_RATE_INGRESS)) {
		NL_SET_ERR_MSG_MOD(cls->common.extack, "the rate can be at most 65535");
		return -EOPNOTSUPP;
	}

	guard(mutex)(&priv->tc_flow_lock);
	guard(mutex)(&priv->reg_mutex);

	if (p->sample_cookie) {
		NL_SET_ERR_MSG_MOD(cls->common.extack, "the port has a sample rule already");
		return -EBUSY;
	}

	if (p->pie_rules || p->rate_police_ingress || p->ingress_mirrors || p->storm_bcast) {
		NL_SET_ERR_MSG_MOD(cls->common.extack,
				   "another rule of the port acts on its frames");
		return -EBUSY;
	}

	err = otto_tc_sample_set(priv, port, act->sample.rate);
	if (err)
		return err;

	psample_group_take(act->sample.psample_group);
	p->sample_rate = act->sample.rate;
	p->sample_trunc = act->sample.truncate ? act->sample.trunc_size : U32_MAX;
	p->sample_user_cookie_len = 0;
	if (act->user_cookie) {
		memcpy(p->sample_user_cookie, act->user_cookie->cookie,
		       act->user_cookie->cookie_len);
		p->sample_user_cookie_len = act->user_cookie->cookie_len;
	}
	p->sample_cookie = cls->cookie;
	rcu_assign_pointer(p->sample_group, act->sample.psample_group);

	return 0;
}

static int otto_tc_sample_del(struct otto_dsa_priv *priv, int port,
			      struct flow_cls_offload *cls)
{
	struct otto_dsa_port *p = &priv->ports[port];
	struct psample_group *group;

	if (!IS_REACHABLE(CONFIG_PSAMPLE))
		return -ENOENT;

	scoped_guard(mutex, &priv->tc_flow_lock) {
		guard(mutex)(&priv->reg_mutex);

		if (p->sample_cookie != cls->cookie)
			return -ENOENT;

		otto_tc_sample_set(priv, port, 0);
		group = rcu_replace_pointer(p->sample_group, NULL,
					    lockdep_is_held(&priv->reg_mutex));
		p->sample_cookie = 0;
	}

	synchronize_rcu();
	psample_group_put(group);

	return 0;
}

void otto_tc_sample_rx(struct net_device *conduit, int port, struct sk_buff *skb)
{
	struct dsa_port *cpu_dp = conduit->dsa_ptr;
	struct psample_metadata md = {};
	struct psample_group *group;
	struct otto_dsa_priv *priv;
	struct otto_dsa_port *p;
	u16 vlan_tci;

	if (!IS_REACHABLE(CONFIG_PSAMPLE) || !cpu_dp)
		return;

	priv = cpu_dp->ds->priv;
	if (port >= priv->r->cpu_port)
		return;

	p = &priv->ports[port];

	guard(rcu)();

	group = rcu_dereference(p->sample_group);
	if (!group || !p->dp || !p->dp->user)
		return;

	md.trunc_size = p->sample_trunc;
	md.in_ifindex = p->dp->user->ifindex;
	if (p->sample_user_cookie_len) {
		md.user_cookie = p->sample_user_cookie;
		md.user_cookie_len = p->sample_user_cookie_len;
	}
	skb->protocol = eth_type_trans(skb, p->dp->user);
	skb_push(skb, ETH_HLEN);
	if (eth_type_vlan(skb->protocol) && __skb_vlan_pop(skb, &vlan_tci))
		return;
	psample_sample_packet(group, skb, p->sample_rate, &md);
}

static int otto_tc_storm_bcast_add(struct otto_dsa_priv *priv, int port,
				   struct flow_cls_offload *cls,
				   const struct flow_action_entry *act)
{
	struct otto_dsa_port *p = &priv->ports[port];
	u32 burst = act->police.burst_pkt;
	struct dsa_port *dp;
	u64 rate;
	int err;

	rate = div_u64(min_t(u64, act->police.rate_pkt_ps, U32_MAX) * 1000,
		       priv->r->storm_milli_pkts);
	if (!rate || rate > priv->r->storm_max_rate) {
		NL_SET_ERR_MSG_MOD(cls->common.extack,
				   "the rate is outside the range of the broadcast limiter");
		return -EOPNOTSUPP;
	}

	if (!burst || burst > priv->r->storm_max_burst) {
		NL_SET_ERR_MSG_MOD(cls->common.extack,
				   "the burst is outside the range of the broadcast limiter");
		return -EOPNOTSUPP;
	}

	guard(mutex)(&priv->tc_flow_lock);
	guard(mutex)(&priv->reg_mutex);

	if (p->storm_bcast || p->pie_bcast || p->rate_police_ingress || p->ingress_mirrors ||
	    p->sample_cookie) {
		NL_SET_ERR_MSG_MOD(cls->common.extack,
				   "another rule of the port acts on broadcast frames");
		return -EBUSY;
	}

	dsa_switch_for_each_user_port(dp, priv->ds) {
		struct otto_dsa_port *other = &priv->ports[dp->index];

		if (other->storm_bcast && other->storm_bcast_police == act->hw_index) {
			NL_SET_ERR_MSG_MOD(cls->common.extack,
					   "the police action is shared with another port");
			return -EBUSY;
		}
	}

	err = priv->r->storm_bcast_set(priv, port, rate, burst);
	if (!err) {
		p->storm_bcast = cls->cookie;
		p->storm_bcast_police = act->hw_index;
	}

	return err;
}

static int otto_tc_storm_bcast_del(struct otto_dsa_priv *priv, int port,
				   struct flow_cls_offload *cls)
{
	struct otto_dsa_port *p = &priv->ports[port];
	int err;

	guard(mutex)(&priv->tc_flow_lock);
	guard(mutex)(&priv->reg_mutex);

	if (p->storm_bcast != cls->cookie)
		return -ENOENT;

	err = priv->r->storm_bcast_set(priv, port, 0, 0);
	if (!err)
		p->storm_bcast = 0;

	return err;
}

int otto_tc_cls_flower_add(struct dsa_switch *ds, int port,
			   struct flow_cls_offload *cls, bool ingress)
{
	struct otto_dsa_priv *priv = ds->priv;
	struct otto_dsa_port *p = &priv->ports[port];
	const struct flow_action_entry *act;
	int ret;

	if (otto_tc_flower_is_sample(cls))
		return otto_tc_sample_add(priv, port, cls, ingress);

	/* a single rate/bandwidth limiter action on all frames is handled as port policing */
	act = otto_tc_rate_policy_extract(cls);

	if (ingress && priv->r->storm_bcast_set && otto_tc_flower_is_bcast_storm(cls, act))
		return otto_tc_storm_bcast_add(priv, port, cls, act);

	/* everything else is offloaded to the PIE engine */
	if (!otto_tc_port_rate_police_validate(act) || !otto_tc_flower_uses_only(cls, 0))
		return otto_tc_pie_cls_flower_add(priv, port, cls, ingress);

	if (!priv->r->port_rate_police_add)
		return -EOPNOTSUPP;

	mutex_lock(&priv->reg_mutex);

	/* only allow one offloaded police for ingress/egress */
	if (ingress && p->rate_police_ingress) {
		ret = -EOPNOTSUPP;
		goto unlock;
	}

	if (ingress && p->sample_cookie) {
		NL_SET_ERR_MSG_MOD(cls->common.extack, "the port samples its frames");
		ret = -EBUSY;
		goto unlock;
	}

	if (ingress && p->storm_bcast) {
		NL_SET_ERR_MSG_MOD(cls->common.extack, "the port polices broadcast frames");
		ret = -EBUSY;
		goto unlock;
	}

	if (!ingress && (p->rate_police_egress || p->tbf.handle)) {
		ret = -EOPNOTSUPP;
		goto unlock;
	}

	ret = priv->r->port_rate_police_add(ds, port, act, ingress);
	if (ret < 0)
		goto unlock;

	if (ingress)
		p->rate_police_ingress = cls->cookie;
	else
		p->rate_police_egress = cls->cookie;

unlock:
	mutex_unlock(&priv->reg_mutex);

	return ret;
}

int otto_tc_cls_flower_del(struct dsa_switch *ds, int port,
			   struct flow_cls_offload *cls, bool ingress)
{
	struct otto_dsa_priv *priv = ds->priv;
	struct otto_dsa_port *p = &priv->ports[port];
	int ret;

	/* PIE flower rules are ingress only. Try to remove a PIE rule first;
	 * if none exists for this cookie, fall back to port rate policing.
	 */
	if (ingress) {
		ret = otto_tc_pie_cls_flower_del(priv, cls, ingress);
		if (ret != -ENOENT)
			return ret;

		ret = otto_tc_sample_del(priv, port, cls);
		if (ret != -ENOENT)
			return ret;
	}

	if (ingress && priv->r->storm_bcast_set) {
		ret = otto_tc_storm_bcast_del(priv, port, cls);
		if (ret != -ENOENT)
			return ret;
	}

	if (!priv->r->port_rate_police_del)
		return -EOPNOTSUPP;

	mutex_lock(&priv->reg_mutex);

	if ((ingress ? p->rate_police_ingress : p->rate_police_egress) != cls->cookie) {
		ret = -ENOENT;
		goto unlock;
	}

	ret = priv->r->port_rate_police_del(ds, port, cls, ingress);
	if (ret < 0)
		goto unlock;

	if (ingress) {
		p->rate_police_ingress = 0;
	} else {
		p->rate_police_egress = 0;
		otto_tc_tbf_apply(priv, port, -1, true);
	}

unlock:
	mutex_unlock(&priv->reg_mutex);

	return ret;
}

int otto_tc_cls_flower_stats(struct dsa_switch *ds, int port,
			     struct flow_cls_offload *cls, bool ingress)
{
	struct otto_dsa_priv *priv = ds->priv;
	int ret;

	/* only PIE flower rules provide per-rule statistics, and only ingress */
	if (!ingress)
		return 0;

	ret = otto_tc_pie_cls_flower_stats(priv, cls, ingress);
	if (ret == -ENOENT)
		return 0;

	return ret;
}

static bool otto_tc_red_usable(const struct otto_dsa_red *red)
{
	return red->handle && !red->params.is_ecn && !red->child &&
	       red->params.limit >= red->params.max;
}

static void otto_tc_red_apply(struct otto_dsa_priv *priv, int port, bool queues)
{
	const struct tc_red_qopt_offload_params *params[MAX_PRIOS] = {};
	struct otto_dsa_port *pp = &priv->ports[port];
	bool root = otto_tc_red_usable(&pp->red);
	int ret;

	if (!priv->r->qos_red_set)
		return;

	for (int queue = 0; queue < MAX_PRIOS; queue++) {
		if (root)
			params[queue] = &pp->red.params;
		else if (queues && otto_tc_red_usable(&pp->queue_red[queue]))
			params[queue] = &pp->queue_red[queue].params;
	}

	ret = priv->r->qos_red_set(priv, port, params);

	if (root && !ret && !pp->red.offloaded)
		otto_tc_qdisc_stats(priv, port, -1, &pp->red.stats, NULL, true);
	pp->red.offloaded = root && !ret;

	for (int queue = 0; queue < MAX_PRIOS; queue++) {
		struct otto_dsa_red *red = &pp->queue_red[queue];
		bool offloaded = !root && params[queue] && !ret;

		if (offloaded && !red->offloaded)
			otto_tc_qdisc_stats(priv, port, queue, &red->stats, NULL, true);
		red->offloaded = offloaded;
	}

	otto_tc_drops_track(priv, port);
}

static bool otto_tc_ets_offloaded(struct otto_dsa_port *pp)
{
	if (!pp->ets_offloadable || pp->ets_children)
		return false;

	for (int queue = 0; queue < MAX_PRIOS; queue++)
		if ((pp->queue_tbf[queue].handle && !pp->queue_tbf[queue].offloaded) ||
		    (pp->queue_red[queue].handle && !pp->queue_red[queue].offloaded))
			return false;

	return true;
}

static void otto_tc_ets_apply(struct otto_dsa_priv *priv, int port)
{
	struct otto_dsa_port *pp = &priv->ports[port];
	bool offload = pp->ets_offloadable && !pp->ets_children;

	for (int queue = 0; queue < MAX_PRIOS; queue++)
		otto_tc_tbf_apply(priv, port, queue, offload);
	otto_tc_red_apply(priv, port, offload);

	offload = otto_tc_ets_offloaded(pp);
	if (!offload)
		otto_tc_red_apply(priv, port, false);

	for (int queue = 0; queue < MAX_PRIOS; queue++) {
		if (!offload)
			otto_tc_tbf_apply(priv, port, queue, false);
		else if (pp->queues[queue].ets_weight)
			priv->r->qos_queue_sched_set(priv, port, queue,
						     pp->queues[queue].ets_weight, false);
		else
			priv->r->qos_queue_sched_set(priv, port, queue, 1, true);

		if (offload && (priv->red_ports & BIT_ULL(port)) && !pp->red.offloaded &&
		    !pp->queue_red[queue].offloaded)
			dev_warn_once(priv->dev,
				      "port %d: queues without RED may drop bursts earlier\n",
				      port);
	}

	if (!offload)
		otto_qos_queue_sched_reset(priv, port);

	if (offload && !pp->ets_offloaded)
		otto_tc_qdisc_stats(priv, port, -1, &pp->ets_stats, NULL, false);
	pp->ets_offloaded = offload;
	otto_tc_drops_track(priv, port);
}

/* the qdiscs on the bands of another ETS cannot be matched to a queue */
static void otto_tc_ets_clear_bands(struct otto_dsa_port *pp)
{
	pp->ets_children = 0;
	for (int queue = 0; queue < MAX_PRIOS; queue++) {
		pp->queue_tbf[queue].handle = 0;
		pp->queue_tbf_prev[queue].handle = 0;
		pp->queue_red[queue].handle = 0;
		pp->queue_red_prev[queue].handle = 0;
	}
}

static void otto_tc_ets_save(struct otto_dsa_port *pp)
{
	struct otto_dsa_ets *prev = &pp->ets_prev;

	prev->handle = pp->ets_handle;
	prev->children = pp->ets_children;
	prev->offloadable = pp->ets_offloadable;
	prev->offloaded = pp->ets_offloaded;
	for (int queue = 0; queue < MAX_PRIOS; queue++)
		prev->weights[queue] = pp->queues[queue].ets_weight;
	prev->stats = pp->ets_stats;
	memcpy(prev->queue_tbf, pp->queue_tbf, sizeof(prev->queue_tbf));
	memcpy(prev->queue_red, pp->queue_red, sizeof(prev->queue_red));
}

static void otto_tc_ets_restore(struct otto_dsa_port *pp)
{
	struct otto_dsa_ets *prev = &pp->ets_prev;

	pp->ets_handle = prev->handle;
	pp->ets_children = prev->children;
	pp->ets_offloadable = prev->offloadable;
	pp->ets_offloaded = prev->offloaded;
	for (int queue = 0; queue < MAX_PRIOS; queue++)
		pp->queues[queue].ets_weight = prev->weights[queue];
	pp->ets_stats = prev->stats;
	memcpy(pp->queue_tbf, prev->queue_tbf, sizeof(pp->queue_tbf));
	memcpy(pp->queue_red, prev->queue_red, sizeof(pp->queue_red));
	prev->handle = 0;
}

/* Band 0 is the band ETS serves first and queue 7 the queue the hardware serves first.
 * The hardware maps priority n to queue n for the whole switch, so only the priomap
 * that says the same can be offloaded.
 */
static int otto_tc_setup_qdisc_ets(struct otto_dsa_priv *priv, int port,
				   struct tc_ets_qopt_offload *qopt)
{
	struct tc_ets_qopt_offload_replace_params *p = &qopt->replace_params;
	struct otto_dsa_port *pp = &priv->ports[port];
	unsigned int band;
	u32 child;

	if (!priv->r->qos_queue_sched_set || qopt->parent != TC_H_ROOT)
		return -EOPNOTSUPP;

	switch (qopt->command) {
	case TC_ETS_REPLACE:
		if (pp->ets_handle != qopt->handle) {
			otto_tc_ets_save(pp);
			otto_tc_ets_clear_bands(pp);
			pp->ets_offloaded = false;
		}
		pp->ets_children &= GENMASK(p->bands - 1, 0);
		pp->ets_handle = qopt->handle;
		pp->ets_offloadable = p->bands == MAX_PRIOS;
		for (int band = 0; pp->ets_offloadable && band < MAX_PRIOS; band++) {
			int queue = MAX_PRIOS - 1 - band;

			pp->ets_offloadable = p->priomap[queue] == band &&
					      (!p->quanta[band] || p->weights[band]);
			pp->queues[queue].ets_weight = p->quanta[band] ? p->weights[band] : 0;
		}
		break;
	case TC_ETS_DESTROY:
		if (pp->ets_prev.handle == qopt->handle) {
			pp->ets_prev.handle = 0;
			return 0;
		}
		if (pp->ets_handle != qopt->handle)
			return 0;
		if (pp->ets_prev.handle) {
			otto_tc_ets_restore(pp);
			break;
		}
		pp->ets_handle = 0;
		pp->ets_offloadable = false;
		otto_tc_ets_clear_bands(pp);
		break;
	case TC_ETS_STATS:
		scoped_guard(mutex, &priv->reg_mutex) {
			if (pp->ets_handle != qopt->handle || !pp->ets_offloaded)
				return -EOPNOTSUPP;
			otto_tc_qdisc_stats(priv, port, -1, &pp->ets_stats, &qopt->stats, false);
		}
		return 0;
	case TC_ETS_GRAFT:
		if (pp->ets_handle != qopt->handle)
			return -EOPNOTSUPP;
		/* the kernel keeps a refused child, so the qdisc stays out of the hardware
		 * while any band has one, other than a TBF or RED on the queue of the band
		 */
		band = qopt->graft_params.band;
		child = qopt->graft_params.child_handle;
		if (child && (band >= MAX_PRIOS ||
			      (child != pp->queue_tbf[MAX_PRIOS - 1 - band].handle &&
			       child != pp->queue_red[MAX_PRIOS - 1 - band].handle)))
			pp->ets_children |= BIT(band);
		else
			pp->ets_children &= ~BIT(band);
		break;
	default:
		return -EOPNOTSUPP;
	}

	scoped_guard(mutex, &priv->reg_mutex)
		otto_tc_ets_apply(priv, port);

	return (otto_tc_ets_offloaded(pp) || qopt->command == TC_ETS_DESTROY) ? 0 : -EOPNOTSUPP;
}

static int otto_tc_setup_qdisc_red(struct otto_dsa_priv *priv, int port,
				   struct tc_red_qopt_offload *qopt)
{
	unsigned int band = TC_H_MIN(qopt->parent);
	struct otto_dsa_port *pp = &priv->ports[port];
	struct otto_dsa_red *red, *prev;
	int queue = -1;

	if (!priv->r->qos_red_set)
		return -EOPNOTSUPP;

	if (qopt->parent == TC_H_ROOT) {
		red = &pp->red;
		prev = &pp->red_prev;
	} else if (pp->ets_handle && TC_H_MAJ(qopt->parent) == pp->ets_handle &&
		   band && band <= MAX_PRIOS) {
		queue = MAX_PRIOS - band;
		red = &pp->queue_red[queue];
		prev = &pp->queue_red_prev[queue];
	} else {
		return -EOPNOTSUPP;
	}

	switch (qopt->command) {
	case TC_RED_REPLACE:
		if (red->handle != qopt->handle) {
			*prev = *red;
			red->offloaded = false;
		}
		if (red->handle != qopt->handle || qopt->set.limit)
			red->child = false;
		red->handle = qopt->handle;
		red->params = qopt->set;
		break;
	case TC_RED_DESTROY:
		if (prev->handle == qopt->handle) {
			prev->handle = 0;
			return 0;
		}
		if (red->handle != qopt->handle)
			return 0;
		*red = *prev;
		prev->handle = 0;
		break;
	case TC_RED_STATS:
		scoped_guard(mutex, &priv->reg_mutex) {
			if (red->handle != qopt->handle || !red->offloaded)
				return -EOPNOTSUPP;
			otto_tc_qdisc_stats(priv, port, queue, &red->stats, &qopt->stats, true);
		}
		return 0;
	case TC_RED_XSTATS:
		if (red->handle != qopt->handle || !(priv->red_ports & BIT_ULL(port)))
			return -EOPNOTSUPP;
		return red->offloaded ? 0 : -EOPNOTSUPP;
	case TC_RED_GRAFT:
		if (red->handle != qopt->handle)
			return -EOPNOTSUPP;
		/* a refused or deleted child stays in the kernel, deleted as the noop qdisc */
		red->child = true;
		break;
	default:
		return -EOPNOTSUPP;
	}

	scoped_guard(mutex, &priv->reg_mutex) {
		if (queue < 0 && !pp->ets_handle)
			otto_tc_red_apply(priv, port, false);
		else
			otto_tc_ets_apply(priv, port);
	}

	return (red->offloaded || qopt->command == TC_RED_DESTROY) ? 0 : -EOPNOTSUPP;
}

static int otto_tc_setup_qdisc_tbf(struct otto_dsa_priv *priv, int port,
				   struct tc_tbf_qopt_offload *qopt)
{
	const struct psched_ratecfg *rate = &qopt->replace_params.rate;
	unsigned int band = TC_H_MIN(qopt->parent);
	struct otto_dsa_port *pp = &priv->ports[port];
	struct otto_dsa_tbf *tbf, *prev;
	bool replaced = false;
	bool offloaded;
	u32 max_size = 0;
	int queue = -1;

	if (!priv->r->tc_egress_shaper_set)
		return -EOPNOTSUPP;

	if (qopt->parent == TC_H_ROOT) {
		tbf = &pp->tbf;
		prev = &pp->tbf_prev;
	} else if (pp->ets_handle && TC_H_MAJ(qopt->parent) == pp->ets_handle &&
		   band && band <= MAX_PRIOS) {
		queue = MAX_PRIOS - band;
		tbf = &pp->queue_tbf[queue];
		prev = &pp->queue_tbf_prev[queue];
	} else {
		return -EOPNOTSUPP;
	}

	switch (qopt->command) {
	case TC_TBF_REPLACE:
		replaced = tbf->handle != qopt->handle;
		if (replaced) {
			*prev = *tbf;
			tbf->child = false;
		}
		tbf->handle = qopt->handle;
		/* the limiters know no overhead, minimum size or ATM cells, so a TBF that
		 * uses them gets no rate and stays in software
		 */
		if (rate->overhead || rate->mpu || rate->linklayer == TC_LINKLAYER_ATM)
			tbf->rate_bytes_ps = 0;
		else
			tbf->rate_bytes_ps = rate->rate_bytes_ps;
		max_size = qopt->replace_params.max_size;
		tbf->burst = min(max_size, priv->r->tc_max_burst);
		break;
	case TC_TBF_DESTROY:
		if (prev->handle == qopt->handle) {
			prev->handle = 0;
			return 0;
		}
		if (tbf->handle != qopt->handle)
			return 0;
		/* offloaded tells the apply below what the hardware holds now */
		offloaded = tbf->offloaded;
		*tbf = *prev;
		tbf->offloaded = offloaded;
		prev->handle = 0;
		break;
	case TC_TBF_STATS:
		scoped_guard(mutex, &priv->reg_mutex) {
			if (tbf->handle != qopt->handle || !tbf->offloaded)
				return -EOPNOTSUPP;
			otto_tc_qdisc_stats(priv, port, queue, &tbf->stats, &qopt->stats, false);
		}
		return 0;
	case TC_TBF_GRAFT:
		if (tbf->handle != qopt->handle)
			return -EOPNOTSUPP;
		/* a refused or deleted child stays in the kernel, deleted as the noop qdisc */
		tbf->child = true;
		break;
	default:
		return -EOPNOTSUPP;
	}

	scoped_guard(mutex, &priv->reg_mutex) {
		bool was_offloaded = tbf->offloaded;

		/* the egress police uses the shaper of the port */
		if (queue < 0)
			otto_tc_tbf_apply(priv, port, queue, !pp->rate_police_egress);
		else
			otto_tc_ets_apply(priv, port);

		if (replaced && was_offloaded && tbf->offloaded)
			otto_tc_qdisc_stats(priv, port, queue, &tbf->stats, NULL, false);
		else if (qopt->command == TC_TBF_DESTROY && prev->offloaded && tbf->offloaded)
			tbf->stats = prev->stats;
	}

	if (tbf->offloaded && max_size > tbf->burst)
		dev_info(priv->dev, "port %d: TBF burst limited to %u bytes (requested %u)\n",
			 port, tbf->burst, max_size);

	return (tbf->offloaded || qopt->command == TC_TBF_DESTROY) ? 0 : -EOPNOTSUPP;
}

int otto_tc_port_setup_tc(struct dsa_switch *ds, int port, enum tc_setup_type type,
			  void *type_data)
{
	struct otto_dsa_priv *priv = ds->priv;

	switch (type) {
	case TC_SETUP_QDISC_RED:
		return otto_tc_setup_qdisc_red(priv, port, type_data);
	case TC_SETUP_QDISC_TBF:
		return otto_tc_setup_qdisc_tbf(priv, port, type_data);
	case TC_SETUP_QDISC_ETS:
		return otto_tc_setup_qdisc_ets(priv, port, type_data);
	default:
		return -EOPNOTSUPP;
	}
}
