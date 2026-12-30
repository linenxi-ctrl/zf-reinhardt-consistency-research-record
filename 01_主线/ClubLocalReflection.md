# 在一个闭无界集的每个端点都有局部矩形

第四十一轮　2026-12-28　[上一轮](Round40Summary.md) · [矩形判据](ClubRectangles.md) · [局部拼合](LocalRectangles.md) · [本轮总结](Round41Summary.md)

> [第四十二轮](GlobalProjection.md)进一步在 $\delta$ 本身得到全局矩形。本文保留独立的反射证明，第 4 节还用于非序数参数的[局部像条件](LocalImageFilter.md)。

## 1　结论

在 $\mathsf{ZF}(j)$ 中沿用[指定层](SmallProjection.md)。$\eta=\sup_{n<\omega}\eta_n$ 是奇异的 almost supercompact 基数，$\delta=\eta^+$ 正则，$j(\eta)=\eta$，$j(\delta)=\delta$，$\Theta(V_{\eta_n})<\eta_{n+1}$。$\Theta(Y)$ 是不能由 $Y$ 的子集满射到的最小序数。给定任意序数 $\gamma>0$ 和 $\xi<j(\gamma)$，置 $U=\{A\subseteq\gamma:\xi\in j(A)\}$。

**定理 A。** 设 $R\subseteq\gamma\times\delta$，$D_z=\{a:R(a,z)\}$，$B=\{z:D_z\in U\}$ 无界。则存在闭无界集 $L\subseteq\delta$，其中每个 $\alpha$ 都是非零极限序数且满足

$$
G_R(\alpha)\ \Longleftrightarrow\
\exists H\subseteq\alpha\quad
H\text{ 在 }\alpha\text{ 中无界},\qquad
\{a:\forall z\in H\ R(a,z)\}\in U .
\tag{1}
$$

这里的断言是对每个 $\alpha\in L$ 有 $G_R(\alpha)$。可在开始时把 $B$ 换成任一给定的无界子集 $X\subseteq B$ 并要求 $H\subseteq X$，方法是把 $R$ 限制到 $\gamma\times X$。不要求各行闭，也不需要正规测度。

**原表的推论。** 设 $C_a$ 是 $\delta$ 上的闭无界集，$R(a,z)$ 表示 $z\in C_a$，$C'=j(\vec C)(\xi)$。由[矩形判据第 1 节](ClubRectangles.md)，$B$ 无界。把 (1) 的 $H$ 在 $\alpha$ 内取闭包，原来包含它的行仍包含闭包。对某个闭无界 $L$ 有

$$
\forall\alpha\in L\quad \exists E\subseteq\alpha\quad
E\text{ 在 }\alpha\text{ 中闭无界},\qquad j(E)\subseteq C'.
\tag{2}
$$

这由 $j(E)\subseteq C'\iff\{a:E\subseteq C_a\}\in U$ 得到，不要求 $j(\alpha)=\alpha$。所以[第三十八轮第 4 节](LocalRectangles.md)中外部正规测度几乎处处都没有局部矩形的一支被排除。对固定正则小层上任意给出的其他表，没有据此断言它们都成功。

## 2　先在高共尾度处取得无界第二边

把[同一个小投影](SmallProjection.md)记作 $\pi:\gamma\to\mu$，$0<\mu<\eta$，置 $W_\pi=\pi_*U$。令 $\chi=\max(\omega,\Theta(\mathcal P(\mu)))<\eta$。这个界与 $\alpha$ 无关。

若 $\alpha\in\operatorname{acc}(B)$ 且 $\operatorname{cf}(\alpha)>\chi$，则 $G_R(\alpha)$。只在当前 $\alpha$ 处把 $a$ 送到 $X_a=\{z<\alpha:R(a,z)\}$。一张单射 $\alpha\to\eta$ 说明这些值能编码到 $V_{\eta+1}$。小投影给出 $T:\mu\to\mathcal P(\alpha)$，使

$$
A_0=\{a:X_a=T(\pi(a))\}\in U.
$$

对 $z\in B\cap\alpha$ 以 $b_z=\{i<\mu:z\in T(i)\}$ 着色。因为 $A_0\cap D_z\subseteq\pi^{-1}(b_z)$，每个 $b_z$ 都在 $W_\pi$ 中。若每种颜色的纤维均有界，则把每个实际颜色送至其纤维中各 $z+1$ 的上确界，得到从 $\mathcal P(\mu)$ 的子集到 $\alpha$ 的共尾映射。沿一条长度为 $\operatorname{cf}(\alpha)$ 的共尾列取首次越过的位置，再逆枚举无界值域，就与 $\Theta$ 的界矛盾。

故某个 $b$ 的纤维 $H$ 无界，$A_0\cap\pi^{-1}(b)\in U$，且该集合与 $H$ 的乘积包含在 $R$ 中。整个证明只为一个端点取一张 $T$。它还给出一个局部描述。对任意 $H\subseteq\alpha$，其共同行集属于 $U$ 当且仅当 $\{i:H\subseteq T(i)\}\in W_\pi$，这里直接在 $A_0$ 上比较两个谓词。

## 3　平稳反射引理

**引理。** 设 $\tau<\eta$ 为无限正则基数，$r<\eta$。每个平稳集 $S\subseteq\{\zeta<\delta:\operatorname{cf}(\zeta)=\tau\}$ 都在某个 $\beta<\delta$ 处反射，且 $\operatorname{cf}(\beta)>\max(r,\tau,\omega)$。反射指 $S\cap\beta$ 与 $\beta$ 中的每个闭无界集相交。

**证明。** 取无限基数 $b<\eta$ 严格超过 $r,\tau,\omega$。假设有反例。在 $V_{\delta+\omega}$ 内，由于 $\delta$ 是最大无限基数，以下只用参数 $b,\tau$ 的纯集合断言成立。

> 最大无限基数 $\theta$ 正则且大于 $b$。存在平稳集 $S_0\subseteq\theta$，其点的共尾度都为 $\tau$，在 $\theta$ 以下任何共尾度大于 $b$ 的地方都不反射。

这里选 $b$ 大于原反射下限，故一个原反例也会见证该断言。对 $\theta\le\delta$ 所需的函数图、子集、闭无界性与平稳性都在上述秩余量内正确计算。

由 [Goldberg 的 almost supercompact 定义](https://arxiv.org/pdf/2106.05916#page=6)，取

$$
e:V_{\bar\nu}\longrightarrow V_{\delta+\omega},\qquad
\bar\nu<\eta,\qquad e(b+\tau)=b+\tau .
$$

一个固定参数足够。目标结构没有最大序数，由初等性源高度也为极限。两段都含有计算 $b+\tau$ 的基数和余段序型所需的所有双射及同构，因这些图只增加有限秩。两边都把 $b$ 算作 $b+\tau$ 的基数，把 $\tau$ 算作删去初段 $b$ 后的序型。将这两个唯一的定义沿 $e$ 搬运，得到 $e(b)=b$，$e(\tau)=\tau$。

把框内的**存在断言**移到源端，取其中一个见证 $\bar S$。最大无限基数记为 $\bar\delta$，则 $e(\bar\delta)=\delta$，$b<\bar\delta<\eta$。所有检验 $\bar\delta$ 的正则性与 $\bar S$ 的平稳性所需的外部见证都属于 $V_{\bar\nu}$，故 $\bar\delta$ 在 $V$ 中正则，$\bar S$ 在 $V$ 中平稳。$e(\bar S)$ 在目标中满足同一不反射条件，它可以与最初的 $S$ 不同。

令 $\beta=\sup e\,''\bar\delta$。由 $\delta$ 正则及 $\bar\delta<\delta$ 得 $\beta<\delta$。映射 $e\restriction\bar\delta$ 严格递增共尾，故 $\operatorname{cf}(\beta)=\bar\delta>b$。若有更短的共尾列，把每项送至首次严格越过它的下标即矛盾。

任取 $\beta$ 中闭无界集 $K$。在非零极限 $\zeta<\bar\delta$ 处令 $d(\zeta)=\sup e\,''\zeta$。该函数严格递增、连续，值域共尾于 $\beta$。因 $\bar\delta$ 正则不可数，满足 $d(\zeta)\in K$ 的这些 $\zeta$ 在 $\bar\delta$ 中闭无界。具体地，$d$ 的值域与 $K$ 交替取更大点并取可数上确界就给出无界性，闭性由连续性给出。

在这个逆像中取 $\zeta\in\bar S$。对这一点取一条严格递增共尾列 $s:\tau\to\zeta$。由于 $e(\tau)=\tau$，$e\,''\tau$ 在 $\tau$ 中共尾。因此

$$
e(\zeta)=\sup_{i<\tau}e(s)(e(i))
        =\sup e\,''\zeta=d(\zeta)\in K\cap e(\bar S).
$$

这证明了 $e(\bar S)$ 在 $\beta$ 处反射，与目标端的断言矛盾。$\square$

**假设检查。** 这里没有要求 $\operatorname{crit}(e)>\tau$，也未要求给定的 $S$ 在 $e$ 的值域内。只须固定一个小于 $\eta$ 的序数 $b+\tau$。由 $\tau<b$ 且 $b$ 为无限基数，$b+\tau<b^+\le\eta$。未向沿用的 almost supercompact 定义增加更强的临界点条件。

## 4　从高共尾度下降到闭无界多个端点

设 $P$ 是非零极限序数上的性质，满足

1. 存在 $r<\eta$ 和闭无界集 $K\subseteq\delta$，其中共尾度大于 $r$ 的每一点都满足 $P$。
2. 只要 $P(\beta)$ 且 $\operatorname{cf}(\beta)>\omega$，就有一个 $\beta$ 中的闭无界集，其非零极限点都满足 $P$，或者直接有一个全由 $P$ 点组成的闭无界集。

则 $P$ 包含一个 $\delta$ 中的闭无界集。否则坏的非零极限点与 $K$ 的交平稳。按外部共尾度分层，每一层的指标小于 $\eta$，因为每个 $\alpha<\eta^+$ 的共尾度至多为 $\eta$ 且 $\eta$ 奇异。由[非平稳理想对小于 $\delta$ 项并封闭](LimitReflection.md)可取一个平稳的固定共尾度层 $S$。这一步不在 $V$ 中选择一列闭无界集。

第 3 节把 $S$ 反射到 $\operatorname{cf}(\beta)>\max(r,\omega)$ 的 $\beta$。反射保证 $\beta$ 是 $K$ 的极限点，因而有 $P(\beta)$。由条件 2 和不可数共尾度，$\beta$ 内有闭无界多个 $P$ 点，与 $S\cap\beta$ 平稳矛盾。

应用于 (1)，取 $K=\operatorname{acc}(B)$，第 2 节给出条件 1。若 $H$ 在 $\beta$ 处见证 (1)，则每个 $\alpha\in\operatorname{acc}_\beta(H)$ 都由 $H\cap\alpha$ 见证 (1)。当 $\operatorname{cf}(\beta)>\omega$ 时这个极限点集在 $\beta$ 中闭无界，给出条件 2。定理 A 和式 (2) 得证。$\square$

## 5　量词的界限

$L$ 是一个集合。式 (2) 仍不提供一列 $E_\alpha$。若全局矩形失败，在任何[第三十八轮允许的内模型](CommutingMeasures.md)中，对其正规测度几乎处处都没有内部见证。在外部，式 (2) 使每一个扩张闭无界滤子的测度都看见局部存在。把该内模型中的正规测度取自外部正规化的限制，再加上 $L$ 的序数编码作谓词，两个判断可以在同一批端点上对照。相对 HOD 中的选择公理只适用于它能看到的见证。

对不同的 $R$ 可有不同的 $L$。这一推导也没有从任一局部矩形反推出原问题在 $\delta$ 处已有肯定答案。允许多项同时取交与非良序编号的加强见[局部像条件](LocalImageFilter.md)。
