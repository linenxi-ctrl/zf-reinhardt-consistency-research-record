# 第十一轮　不预设共尾度的截段合并

[上一轮的充分条件](BoundedProfiles.md) · [应用到真实后继](MatchedSuccessors.md) · [项目索引](../README.md)

沿用 $\mathsf{ZF}(j)$，$\kappa=\operatorname{crit}(j)$，$\delta=\sup_n j^n(\kappa)$，$h>\delta$ 是[第三轮 §2](../01_主线/AdaptiveCover.md)的第一处无界外移高度。记 $H=H(h)$，$I=[h,H)$，$\nu=\operatorname{cf}^V h$。以下只在 $V$ 中选取某条共尾列证明数量估计，不把该列加入预测器，也不要求它属于 HOD。

## 1　共尾度能直接得到什么

$\delta$ 是 $j$ 不动点。第一处无界外移的定义只用 $\delta$ 及纯集合语言，所以 $j(h)=h$，从而 $j(\nu)=\nu$。任何 $\xi\in[\kappa,\delta)$ 都会被 $j$ 移动，因为存在 $n$ 使 $j^n(\kappa)\le\xi<j^{n+1}(\kappa)$。所以
$$
\boxed{\quad\nu<\kappa\quad\text{或}\quad\nu\ge\delta.\quad} \tag{BA}
$$
事实上 $\nu$ 是正则基数，而 $\delta$ 是不可数且在 $V$ 中共尾度为 $\omega$，故第二种情形有 $\nu>\delta$。

第一种情形还有一个下界。对任何实际外移图 $d$，$d(h)>h$ 而 $d[h]\subseteq h$，因此 $\nu\ge\operatorname{crit}(d)$。否则取一条从 $\nu$ 到 $h$ 的共尾列，$d$ 的像仍逐项落在 $h$ 以下，不能共尾于 $d(h)$。这里选择源高度有足够余量的 $d$。特别地 $\nu>\omega$。若 $\nu<\kappa$，任何这样的 $d$ 都须有严格小于 $\kappa$ 的临界点。尚未证明这不可能。

下一节说明两种情形都足够进行**经重新分类后的**合并。没有证明任意给定的递减非空集合族都有非空交。

## 2　计数对象

对固定的父秩 $u$ 令 $X_u=\{D\in\mathcal W_h:\rho_h(D)=u\}$。给每个序数指标 $z$ 一个集合 $W_z$，并给每个 $w\in W_z$ 一个父项 $D_z(w)\in X_u$ 和一张记录 $T_z(w)\subseteq V_h$。允许 $W_z$ 为空。假定全部数据按 $z$ 一致序数可定义，指标取自某个序数集。目标是控制不同整表
$$
\mathcal R_z=\{(D_z(w),T_z(w)):w\in W_z\}
$$
的数量。用 $z$ 的最小代表来计数，不要求 $\mathcal R_z$ 的个别元素属于 HOD。

对 $W_z$ 使用如下假设。给定任意 $b<\delta$，可选一张足够高的 $Q_i$，临界点在 $(b,\delta)$，同时固定 $W_z$ 和 $X_u$ 这两个集合并逐点固定其成员。$Q_i$ 为[第二轮](../01_主线/TestChain.md)所用的 $j^i(j\restriction V_\Gamma)$，可先把 $\Gamma$ 选得足以容纳所有下述计算。应用中 $W_z$ 是所有左右投影秩为 $u,y$ 的联合超滤子，或其中一个序数可定义的子集。固定 $u,y$ 及子集的定义参数后，由[引理 G](../03_辅助/Marginal.md)和比较秩保护逐点固定联合超滤子。若子集在全宇宙中定义，先对这一定义反射并固定反射高度。这里只需对每个单独的 $z$ 选图。

按[引理 AT](AtomOracle.md)，$\Theta(W_z)<\delta$。且对每个 $\sigma<\delta$，有
$$
\Theta\big(\mathcal P(X_u\times\mathcal P(W_z\times\sigma))\big)<\delta. \tag{1}
$$
理由是取临界点超过 $\sigma$ 的上述图，它逐点固定因子，继而逐点固定这些有限乘积与幂集。若某个子集满射到临界点加一，按该满射构造预良序，关系及其唯一的商序号函数固定，临界点也必须固定，矛盾。该论证不要求满射本身可定义。

## 3　先按所有有界截段分组

记
$$
\mathcal R_z^\xi=\{(D_z(w),T_z(w)\cap V_\xi):w\in W_z\},\qquad \xi<h.
$$
把全部 $\mathcal R_z^\xi$ 编码成 $X_u\times V_h$ 的一个子集，使用 $(D,(\xi,B))$ 表示 $(D,B)\in\mathcal R_z^\xi$。可行是因为 $B\subseteq V_\xi$，编码的秩仍小于 $h$。由[第十轮第 1 节](BoundedProfiles.md)，不同编码的最小代表在 HOD 中至多有 $\tau=(2^h)^{\mathrm{HOD}}$ 个。以下固定编码相同的一组指标 $G$，取最小指标 $z_0$，记 $W_0=W_{z_0}$。

注意这里要求相同的是**同一后继能实现的整张有界记录**，包括哪些测试失败。仅仅知道每一项测试分别能否通过，不足以说明同一后继同时给出哪些答案。

## 4　两种共尾度下的不同论证

**大共尾度。** 若 $\nu\ge\delta$，则组内所有 $\mathcal R_z$ 完全相同。取 $(D,T)\in\mathcal R_z$，对另一指标 $z'$，令
$$
B_\xi=\{w\in W_{z'}:D_{z'}(w)=D,\ T_{z'}(w)\cap V_\xi=T\cap V_\xi\}.
$$
由分组条件每一层非空，且递减。若全交为空，以每个成员首次离开的层数定义函数，其值域在 $h$ 中无界，故序型至少 $\nu$，与 $\Theta(W_{z'})<\delta$ 矛盾。全交中任意一项即给 $(D,T)\in\mathcal R_{z'}$。交换两侧可得等号。

**小共尾度。** 若 $\nu<\delta$，不能照搬上一段。固定一条严格递增共尾函数 $f:\nu\to h$。对组内出现的任一完整记录 $T$，定义
$$
C(T)=\{(w,i)\in W_0\times\nu:T_{z_0}(w)\cap V_{f(i)}=T\cap V_{f(i)}\}.
$$
对每个 $i$，该集合的第 $i$ 列都非空，因为组内每个有界截段的整表都相同。无需选取一列代表。若 $C(T)=C(T')$，对任意给定 $i$ 取该列中的某个 $w$，就有
$$
T\cap V_{f(i)}=T_{z_0}(w)\cap V_{f(i)}=T'\cap V_{f(i)} .
$$
由共尾性 $T=T'$。从而
$$
\mathcal R_z\longmapsto
\{(D,C(T)):(D,T)\in\mathcal R_z\}
\in\mathcal P(X_u\times\mathcal P(W_0\times\nu))
$$
为单射。由 (1) 组内不同完整表的最小代表序型严格小于 $\delta$。即使 $f$ 不在 HOD 中，这个上界依然成立，因为 (1) 排除的是任意部分满射。最小代表集由完整表相等这一关系定义，不需要 $f$ 作参数，因而属于 HOD；其序型在 HOD 与 $V$ 中相同。

**定理 BB。** 在第 2 节假设下，所有不同完整表的最小代表指标集在 HOD 中大小至多 $\tau=(2^h)^{\mathrm{HOD}}$，对 $\nu$ 无额外假设。

证明。组数至多 $\tau$，每组至多有 $\delta$ 个完整表。两步的最小代表以及组内的序号均为序数可定义，故可在 HOD 内统一计数，$\tau\cdot\delta$ 的基数仍为 $\tau$。证毕。

## 5　修正合并目标

在小共尾度情形，组内不同完整表确实可能需要再次区分。定理 BB 给出的是重新按完整表细分后的数量界，不能把结论改写成“任意两个各层表相同的指标，其完整表自然相同”。它允许重做第十轮分支计数，使选出的候选**从一开始就有相同的完整表**。新的候选列表未必是上轮事先选定的那张列表。

[下一篇](MatchedSuccessors.md)把 $w$ 取为实际的下一超滤子。这里的 $T_z(w)$ 记录固定这个超滤子以后，哪些有界截段仍能由完整见证实现。

