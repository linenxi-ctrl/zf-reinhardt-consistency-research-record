# 第三十六轮总结　合并可数多项测试的两个检验

> **第三十七轮更新。** [短交证明](SimultaneousTraces.md)排除了下文的可数交反例。[长交定理](LongIntersections.md)进一步确定精确长度，并给出边界反例。以下保留第三十六轮当时的结论。

2026-12-28　[项目状态](../STATUS.md) · [上一轮](Round35Summary.md) · [交接](../HANDOFF.md)

**简报。** 上轮证明了每项测试都能完整重现同一份变化记录，任意有限多项还能共用一个对象。这一轮研究可数无穷多项能否也共用一个对象。已经证明，若合并失败，同样的问题必须反复出现在更小的范围里，而且在每个这样的范围里都要牵涉无穷多项不同的测试。尚未找到反例，也未排除全部反例。项目总问题仍未解决。

## 1　沿用的假设与目标

在 $\mathsf{ZF}(j)$ 中，取[第三十三轮第 5 节](WellorderedBounds.md)给出的固定奇异极限基数 $\eta=\sup_n\eta_n$，$\delta=\eta^+$ 正则，$\Theta(V_\eta)=\delta$。用[小投影第 1 节](SmallProjection.md)的 $\delta$ 完备超滤子和 $V_{\eta+1}$ 中可良序子集的基数界。$\kappa=\operatorname{crit}(j)$。

取 $\delta$ 上一张任意序数长度 $\gamma$ 的闭无界集表 $\vec C$，给定 $s:\omega\to j(\gamma)$，记 $C'_i=j(\vec C)(s(i))$，$D=\bigcap_i C'_i$。问题是给定 $x<\delta$ 后，在 $D$ 内任意晚处，能否找到一个可数共尾度的 $y$，使

$$
\forall\beta<\gamma'<\eta\qquad
S_{\gamma'}(y)<S_\beta(y)\ \Longleftrightarrow\ S_{\gamma'}(x)<S_\beta(x).
$$

上轮的[全记录定理](AllRecords.md)涵盖每个成员、所有有限交和有共同局部高度界的短交。这里不要求共同高度界。若答案肯定，同一个 $y$ 在每种采样方式下都会重现 $x$ 的变化阶段。

## 2　可以统一给出各初段的表时，合并成立

[共尾拼表定理](CofinalTables.md)对任意一族 $\mathcal X\subseteq\mathcal P(\delta)$ 成立。固定非空 $Z\subseteq V_\eta$。存在一张源表 $B:Z\to\mathcal P(\delta)$，使 $\mathcal X\subseteq\operatorname{ran}(j(B))$，当且仅当在共尾多个 $\alpha<\delta$ 处，能给出一整列 $B_\alpha:Z\to\mathcal P(\alpha)$，使每个 $X\cap j(\alpha)$ 都在相应像表值域内。

这些局部表不必彼此相容。对每个固定的 $\beta$，取所有较晚源表在 $\beta$ 上的限制。可良序的不同限制少于 $\delta$ 个，故有唯一一种在超滤子意义下几乎处处出现。它们两两相容，可拼成整表。最后按首次分歧取界，得到每个目标集合的一份共同输入。

若 $\mathcal X$ 是闭无界集族，拼成的表还给出**同一个**闭无界集 $E$，使 $j(E)\subseteq\bigcap\mathcal X$。对给定的可数列像成员，取 $Z=V_\eta$ 时，逐个初段单独给出局部表总能做到，仍缺少共尾多个初段上已经给出的整列。该区别还给出[像滤子成员的等价检验和单射表的索引判据](CofinalTables.md)。

## 3　若合并失败，小层必须满足的条件

假设 $D$ 漏掉了上式中的一份记录。先将这份记录的一个见证压到 $\eta$ 以下。对每个充分大的、被 $j$ 固定的正则基数 $\tau<\eta$，写 $\tau=\aleph_\zeta$、$\Lambda_\tau=\aleph_{\zeta+\kappa}$。

1. **反复出现。** [限制到小层第 2–4 节](TraceReflection.md)证明，在一个共同闭无界集内的每个共尾度为 $\tau$ 的端点，沿任意连续严格递增共尾映射拉回测试，上述遗漏仍成立。拉回后的源表无法用少于 $\Lambda_\tau$ 个闭无界集从尾段细化。特别地，必有单射 $\Lambda_\tau\hookrightarrow\mathcal P(\tau)$。一旦有一个符合大小要求的 $\tau$ 排除这张单射，相应记录就不会遗漏。
2. **只看新出现的限制。** [第 5 节](TraceReflection.md)在源端先列出各较短初段的全部最早代表，再用对角交处理。忽略已处理的输出后，至少还要有 $\Lambda_\tau$ 种不同限制。
3. **固定小层也需要无穷多个不同的成员。** [第 6–7 节](TraceReflection.md)先同时处理任意一批有共同局部高度界的成员，再改变端点和共尾映射。令 $U_i=\{A\subseteq\gamma:s(i)\in j(A)\}$。只保留满足如下条件的 $i$。存在 $\Lambda_\tau\le\nu<\Theta(\mathcal P(\tau))$ 和 $p:\gamma\to\nu$，使 $p_*(U_i)$ 是 $\nu$ 上的均匀超滤子。保留下来的成员的最小局部高度仍必须在 $\eta$ 中共尾。这里允许不同 $i$ 使用不同的映射与 $\nu$。

反过来，对固定 $i$，[小投影定理](SmallProjection.md)却把所有这些 $\nu$ 同时压在某个 $\mu_i<\eta$ 以下。因此每一项只在有界的一段小层中可能出问题，每一个足够大的小层却需要无共同高度界的许多项。$\operatorname{cf}(\eta)=\omega$，这两个要求仍可相容。

## 4　下一项检验和验证范围

优先检验一个具体问题。对固定的小层 $\tau$，能否用原表的结构给拉回表找到长度小于 $\Lambda_\tau$ 的尾段细化族？可以改变端点和共尾映射，只要找到一对适用参数即可反驳该处的遗漏。也可转向上述超滤子投影所需要的多个基数区间。现阶段没有依据假设任一小层的幂集满足特定大小界。

* 取交与拼表只用已给出的列、最小序数和唯一限制。合并未指定的短列见证使用 Goldberg [推论 2.22](https://arxiv.org/pdf/2106.05916#page=11)。超滤子来自[定理 3.13 的证明](https://arxiv.org/pdf/2106.05916#page=16)。没有添加 AC、DC、正规性或任意后继基数正则的假设。
* [CofinalTables.lean](../05_Lean形式化/CofinalTables.lean) 的 7 条命题验证相容、拼表、分歧界与共同命中。[检查日志](../05_Lean形式化/cofinal-tables.log)
* [TraceReflection.lean](../05_Lean形式化/TraceReflection.lean) 的 9 条命题验证拉回、交、短表排除及各项量词关系。[检查日志](../05_Lean形式化/trace-reflection.log)
* 新增 16 条抽象命题的 `#print axioms` 均显示无公理依赖。全部 34 个 Lean 文件均通过 Lean 4.33.1 的 `-DwarningAsError=true` 检查。[有限检验](../work/37_trace_check.cjs)核对了 256 组相容拼表、327,680 次逆像检验和 41,313 组投影条件，并找到 2,448 个只分别处理低处成员而无法同时处理的有限例子。[第三十四轮](../work/35_finite_check.cjs)和[第三十五轮](../work/36_pattern_check.cjs)的回归检验也通过。
* Lean 接收明确列出的输入条件。局部表示、超滤子、初等嵌入、正则层和基数论部分仍为纸面证明，需独立核查。有限例子不构成集合论反例。未作首创性判断。
