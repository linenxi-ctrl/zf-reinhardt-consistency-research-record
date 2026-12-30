# Lead 独立核对笔记（第 13 轮缺口的初步分析）

> 本文件是 lead 自己的草稿，待队友结论回来后合并；其中的"已证"均指从原文定义出发的纸面推导。

## 0. 记号

- $\kappa=\operatorname{crit}(j)$，$\kappa_i=j^i(\kappa)$，$\delta=\sup_{i<\omega}\kappa_i$。
- $\Gamma$ 是 $j$ 的不动点（极限），$Q_i=j^i(j\restriction V_\Gamma)$。
- 合格图：$V_\tau$（$\tau$ 极限基数）的初等自嵌入 $q$，满足 $q(\delta)=\delta$，$\operatorname{crit}(q)<\delta$。
- $h$：AdaptiveCover §2 定义的"使 $\{q(h):q\text{ 合格图}\}$ 无界的最小序数"，且 $h>\delta$。

## 1. $Q_i$ 的精确含义（待 audit-q 复核）

把 $j\restriction V_\Gamma$ 看作集合 $\{(x,j(x)):x\in V_\Gamma\}$。$j^i$ 作用于它：

$$j^i(j\restriction V_\Gamma)=\{(j^i(x),j^i(j(x))):x\in V_\Gamma\}=j^i(j)\restriction V_\Gamma.$$

因此：

- $Q_i=j^i(j)\restriction V_\Gamma$，而 **不是** $(j\restriction V_\Gamma)^i=j^i\restriction V_\Gamma$，也**不是** $j^{i+1}\restriction V_\Gamma$。
- 由初等性，$\operatorname{crit}(j^i(j))=j^i(\operatorname{crit}(j))=\kappa_i$（因为"$\kappa$ 是 $j$ 移动的最小序数"被 $j^i$ 送到"$j^i(\kappa)$ 是 $j^i(j)$ 移动的最小序数"）。
- 推论：$Q_i$ 逐点固定所有 $\alpha<\kappa_i$，所以每个 $\alpha<\delta$ 对充分大的 $i$ 被 $Q_i$ 固定——这正是原文能保证的部分。
- **FixedHeightAudit §1 写"$Q_i$ 在 $V_\Gamma$ 内就是 $j^{i+1}$ 的限制"，与"$\alpha<\delta$ 最终固定"自相矛盾**（若 $Q_i=j^{i+1}$，临界点恒为 $\kappa$，$\alpha=\kappa$ 永不被固定）。这是审计文本的笔误，不改审计的结论方向，但需要更正。
- 同理 TestChain.md 末尾"固定性审计注记"里的 "$Q_i(\alpha)=j^{i+1}(\alpha)$" 也需要更正为 "$Q_i(\alpha)=j^i(j)(\alpha)$"。

## 2. $h$ 其实由 $\delta$ 一阶可定义

AdaptiveCover §2 的定义只用了 $\delta$（合格图的定义：$V_\tau$ 初等自嵌入、固定 $\delta$、$\operatorname{crit}<\delta$；以及"$q(h)$ 无界"）。

- 该定义是纯集合语言中带参数 $\delta$ 的一阶公式 $\varphi(h,\delta)$，且 $h$ 是满足它的最小序数，唯一。
- $j$ 对纯集合语言初等，且 $j(\delta)=\delta$（$\delta=\sup_n\kappa_n$，$j(\delta)=\sup_n\kappa_{n+1}=\delta$）。
- 所以 $V\models\varphi(h,\delta)\Rightarrow V\models\varphi(j(h),\delta)$，由唯一性 $j(h)=h$。

**若此步成立**（待 audit-q 严格核对"极限基数""无界"的可一阶化），则：

- $j^i(h)=h$ 对所有 $i$，且 $Q_i(h)=j^i(j)(h)=j^i(j)(j^i(h))=j^i(j(h))=j^i(h)=h$。
- 也就是说：**$h$ 本身就是 $j$ 的不动点，$Q_i(h)=h$ 对所有 $i$ 成立**；FixedHeightAudit §3 "除非另外证明 $j(h)=h$" 的那半句可以补上。

## 3. 【已更正 2026-12-27 晚】"$[\delta,h)$ 中的非 $j$-不动点"不是缺口

> 下面这段是我在子智能体回报前的错误猜测，保留原样仅作记录。**经 audit-q（work/01_Qi_audit.md 定理 T）与 repair-high（work/02_repair_direction1.md 引理 F）两套独立论证，以及 lead 本人复验：$Q_i=j^i(F)$（$F=j\restriction V_\Gamma$）是取值迭代（不是复合 $j^{i+1}$），$j(Q_i)=Q_{i+1}$ 使 $j$ 作用于序列 $\langle Q_i\rangle$ 得到其尾序列，于是 TestChain §2 的最小反例论证给出**
> $$\forall\alpha<\Gamma\ \exists N<\omega\ \forall i\ge N\quad Q_i(\alpha)=\alpha.$$
> **因此 $[\delta,h)$ 中的非 $j$-不动点同样被 $Q_i$ 最终固定（反例校正：$\delta+\kappa$ 被 $j$ 移动，但 $Q_i(\delta+\kappa)=\delta+\kappa$ 对 $i\ge1$）。第 13 轮"高度固定性缺口"是假缺口，源于把 $Q_i$ 误读成 $j^{i+1}\restriction V_\Gamma$（那样 $\operatorname{crit}$ 恒为 $\kappa$，与原文自相矛盾）。** 以下原始猜测段落仅存档：

- ~~对 $\alpha\in[\delta,h)$ 且 $j(\alpha)>\alpha$，$Q_i(\alpha)$ 不会最终等于 $\alpha$~~（错）。
- ~~需要精确回答：各证明里到底用到……~~（已由定理 T 一次性解决：有限多个给定的 $\alpha<\Gamma$ 被同一 $Q_i$ 最终固定；$E_l$ 可数完备给尾交 $F_{Q_i}\in E_l$。）
- 另：~~TestChain §2 的尾列论证搬到 $t=j\restriction V_\Gamma$ 上会得到 $s_i=j^{i+1}$（复合），并不是 $Q_i$~~（错：$t^i(t)$ 与 $j^i(F)$ 同为"取值迭代"，$j$ 对序列 $s=\langle Q_i\rangle$ 的像正是尾序列，论证一字不差地适用）。

## 4. 交给队友的问题

- audit-q：核对 §1、§2、§3 的事实，更正所有引用句；确认 $Q_i(h)=h$ 是否成立；分清"$[\delta,h)\subseteq\operatorname{Fix}(j)$"与"只需 $\operatorname{Fix}(Q_i)\in E_l$"。
- repair-high：方向一（$h$ 取 $j$ 不动点 + 新共同限制引理），重点审 FixedHeightAudit §6 的障碍是否可绕过。
- repair-low：方向二（测试只用 $\delta$ 以下参数），逐项列出所需固定参数并尝试改写。
- dep-map：给出全项目的影响清单与最小重证集合。
- literature：查外部结果与替代路线。
- lean-audit：Lean 层是否编码了缺口前提。

## 5. 当前策略判断（等队友结果后更新）

1. 先确认 $Q_i$ 的解释与 $h$ 的可定义性（这是最高杠杆：若成立，审计的一半问题消掉）。
2. 再判断"$[\delta,h)$ 的固定性"是必要还是可弱化；据此选方向一/方向二。
3. 以 dep-map 的"最小重证集合"为骨架，组织一次文档更正（README/FixedHeightAudit/TestChain/AdaptiveCover 的注记）。
