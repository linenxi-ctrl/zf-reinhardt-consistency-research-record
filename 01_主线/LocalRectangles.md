# 正规测度下的局部矩形可拼成全局矩形

第三十八轮至第四十轮　2026-12-28　[交换定理](CommutingMeasures.md) · [幂集下界](PowerGaps.md) · [第二边宽度](SelectorWidth.md) · [族宽度](FamilyWidth.md) · [本轮总结](Round40Summary.md)

> **第四十二轮更新。** 第 4 节为原有条件分析。[第四十一轮](ClubLocalReflection.md)排除了外部局部失败。[第四十二轮](GlobalProjection.md)又给出源端全局见证，在极限点集截短即得一列局部见证。

## 1　局部检验只要求无界，不要求相容

本节在 ZFC 内独立证明。令 $D$ 是非零序数 $\gamma$ 上的超滤子，$N$ 是正则不可数 $\delta$ 上的非主正规测度，且两种迭代次序[交换](CommutingMeasures.md)。给定任意 $R\subseteq\gamma\times\delta$，不要求每行闭无界。对 $0<\alpha\le\delta$，定义

$$
G(\alpha)\quad\Longleftrightarrow\quad
\exists A\in D\ \exists H\subseteq\alpha\quad
H\text{ 在 }\alpha\text{ 中无界且 } A\times H\subseteq R .
$$

在极限序数处，无界表示每个下界以上都有严格更大的点。在下面只检验非零极限序数。

**定理。** 有

$$
G(\delta)\quad\Longleftrightarrow\quad
\{\alpha<\delta:\alpha\text{ 为非零极限且 }G(\alpha)\}\in N.
\tag{1}
$$

从左向右只需取 $H$ 的极限点集。因其闭无界，属于 $N$。反向，令右侧集合为 $S$，在 ZFC 内为每个 $\alpha\in S$ 取一对见证 $A_\alpha,H_\alpha$。仅需一列 $H_\alpha$，因为可把 $A_\alpha$ 取成所有包含 $H_\alpha$ 的行的指标集。定义

$$
A=\{a:\{\alpha\in S:a\in A_\alpha\}\in N\},
\qquad
H=\{z:\{\alpha\in S:z\in H_\alpha\}\in N\}.
\tag{2}
$$

所有 $A_\alpha\in D$，交换性给出 $A\in D$。若 $a\in A,z\in H$，两个相应的 $N$ 成员相交，取交中的任意 $\alpha$ 便有 $(a,z)\in R$。因此 $A\times H\subseteq R$。

对于给定 $l<\delta$，在 $S$ 的尾段上令 $p(\alpha)=\min(H_\alpha\setminus(l+1))$。它严格小于 $\alpha$，由正规性，几乎处处等于某个 $z>l$。于是 $z\in H$，即 $H$ 无界。$\square$

**量词核查。** 对给定一列局部矩形，(2) 及后续证明在 ZF 中也成立。若只有每个 $\alpha$ 分别存在，前面选出一整列是额外步骤。本轮应用只在有选择公理的内模型中作这一步。测度正规性用于保留无界性，仅用完备性取逐位极限可能得到空集。交换性专门用于保留第一边属于 $D$。两种条件的作用不同。

## 2　对原表的直接后果

回到 $\mathsf{ZF}(j)$ 与[矩形判据](ClubRectangles.md)。令 $M$ 为[交换定理第 4 节](CommutingMeasures.md)中的任一相对 HOD，$D=U_0$，$N$ 为 $M$ 内正规化得到的测度。无论原表是否给出全局失败，只要 $M$ 中有 $N$ 正的端点族使 $G(\alpha)$ 成立，就能在 $V$ 中得到 $C'\in\mathcal F_j$。因为 $N$ 是超滤子，正集为成员，在 $M$ 内用 (1)，再把得到的一个矩形拿回 $V$ 即可。这个检验允许各端点使用完全不同的 $A_\alpha$ 和 $H_\alpha$。

**失败时的反射。** 若 $C'\notin\mathcal F_j$，在每个这样的 $M$ 内都有

$$
\text{对 }N\text{ 几乎所有 }\alpha<\delta,\qquad
\forall A\in U_0\quad \alpha\cap\bigcap_{a\in A} C_a
\text{ 在 }\alpha\text{ 内有界}.
\tag{3}
$$

这里可要求 $\alpha$ 同时是强不可达基数且 $i_{U_0}(\alpha)=\alpha$，见[幂集下界第 3 节](PowerGaps.md)。而且对 $N$ 几乎所有 $\alpha$，

$$
J_\alpha=\{a<\gamma:C_a\cap\alpha\text{ 在 }\alpha\text{ 中闭无界}\}\in U_0.
\tag{4}
$$

因为每个 $C_a$ 的极限点集属于 $N$，对这个关系交换两种迭代次序即得。故在同一个 $\alpha$ 处，$U_0$ 意义下几乎每一行都闭无界，但任意一个 $U_0$ 成员上的共同行交却有界。可把 $J_\alpha$ 以外的行补成全集 $\alpha$，(3) 仍成立。验证时将任一 $A$ 和 $J_\alpha$ 相交即可。

**更强的宽度下界。** 对这样的 $\alpha$，在 $M$ 内把刚得到的 $\alpha$ 上的表任意逐行缩小为闭无界集。若存在 $A\in U_0$ 使其在 $A$ 上只有少于 $\alpha$ 个不同输出，它们的交仍闭无界，违反 (3)。因此最小行数至少为 $\alpha$。再用[幂集下界第 2 节](PowerGaps.md)对这张局部表取最小值和相应投影，得到每次缩小后的最小行数都至少为 $\alpha^{+c}$，其中 $c=\operatorname{crit}(i_{U_0})$。这里可以先选端点，再任意缩小。无需这些局部缩小来自给定全局表的同一修改。

## 3　怎样在外部选择端点

上篇构造的正规化也可从 $V$ 中的一条确定映射理解。在 $M$ 中取 $p$ 使 $N=p_*W_0$，把同一个 $p$ 用到原来的 $W$，得 $\widehat N=p_*W$。它扩张 $N$ 在 $M$ 中已作出的判断，并与 $U$ 交换。这里不要求它对 $V$ 中的所有退缩函数正规。

若 $p$ 在 $V$ 中也完成了正规化，则对一整列外部给出的局部矩形也可直接用第 1 节。即使如此，在外面逐端点成立的 $G(\alpha)$ 仍未给出整列。下面给出一个无需假定正规化绝对的版本。

由[指定后继补证第 4 节](SuccessorMeasure.md)的细超滤子及 [Goldberg 引理 3.6](https://arxiv.org/pdf/2106.05916#page=13)，$W$ 本身良基。确实该引理可用于 $\eta$ 完备滤子 $W$，并给出一个良基的超滤子扩张。因 $W$ 已是超滤子，此扩张等于 $W$。因此在 $V$ 中也可对 $\delta\to\delta$ 取超过所有常值函数的最小等价类，固定一个代表 $p$。与[交换定理第 5 节](CommutingMeasures.md)同样的退缩函数证明给出 $\widehat N=p_*W$ 在 $V$ 中正规。只选择这一个函数即可。把 $p$ 加入 $M$ 的额外谓词，则 $p\in M$，$N=\widehat N\cap M$ 在 $M$ 中也正规，并与 $U_0$ 交换。

进一步，$j(W)=W$ 意味着 $j(p)$ 仍代表模同一 $W$ 的最小类。因此 $j(p)=p$ 在 $W$ 的一个成员上成立，$j(\widehat N)=\widehat N$。$W$ 集中在 $j$ 的固定点，故在 $W$ 的一个成员上有 $j(p(z))=j(p)(j(z))=p(z)$，即 $\widehat N$ 也集中在固定点。这一外部版本供下一节使用。

## 4　外部端点的两种可能

设 $C'\notin\mathcal F_j$。用第 3 节最后取得的 $\widehat N$。它包含每个 $V$ 中的闭无界集，且集中在 $j$ 的固定点。对 $\widehat N$ 几乎所有 $\alpha$，$\alpha$ 是 $C'$ 的极限点且由 $j$ 固定。因此 $C'\cap\alpha$ 是 $\alpha$ 中的闭无界集。要从这里得到外部矩形，需额外论证，不能只把 $C'$ 截短。

对每个 $\alpha<\delta$，令 $t(\alpha)=\operatorname{cf}^V(\alpha)$。$\widehat N$ 几乎处处有 $\alpha>\eta$，于是 $t(\alpha)\le\eta<\alpha$。正规性使 $t$ 几乎处处等于某一固定的无限正则 $\tau<\eta$，这里 $\eta$ 奇异。因 $j(\widehat N)=\widehat N$，该唯一的 $\tau$ 满足 $j(\tau)=\tau$。

若 $\tau<\kappa$，原表在 $V$ 中对 $\widehat N$ 几乎所有 $\alpha$ 都有 $G(\alpha)$，其第一边用 $U$。确实 $B=\{z:D_z\in U\}$ 无界，$\alpha$ 可取为 $B$ 的极限点。对单个 $\alpha$ 沿长度 $\tau$ 的共尾列取 $B\cap\alpha$ 中的共尾子列 $H$，对 $z\in H$ 取 $D_z$ 的交，用 $U$ 的 $\kappa$ 完备性即可。

对其余 $\tau$，可以把局部失败压成一张更小的表，甚至固定其目标索引。取[小投影](SmallProjection.md)所给的 $0<\mu<\eta$、$\pi:\gamma\to\mu$，令 $u=j(\pi)(\xi)$。这些量不依赖端点。对任一不可数正则且 $j(\tau)=\tau$ 的 $\tau<\eta$，令

$$
\tau=\aleph_\zeta,\qquad \Lambda_\tau=\aleph_{\zeta+\kappa},\qquad
\mathcal F_{j,\tau}=\{Y\subseteq\tau:\exists E\subseteq\tau
\text{ 闭无界},\ j(E)\subseteq Y\}.
$$

**降到小表。** 取任一满足 $j(\alpha)=\alpha,\ \operatorname{cf}(\alpha)=\tau,\ \alpha\in\operatorname{acc}(C')$ 的 $\alpha<\delta$。若在 $V$ 中 $G(\alpha)$ 失败，便有一张 $\tau$ 上的闭无界集表 $T$，长度为 $\mu$，满足

$$
j(T)(u)\notin\mathcal F_{j,\tau}.
\tag{5}
$$

事实上，在这一个端点取严格递增连续共尾的 $d:\tau\to\alpha$。令 $J=\{a:\alpha\in\operatorname{acc}(C_a)\}$。由 $j(\alpha)=\alpha$ 和 $\alpha\in\operatorname{acc}(C')$，有 $J\in U$。对 $a\in J$ 取 $F_a=d^{-1}[C_a]$，其余取 $F_a=\tau$。因 $\tau>\omega$，两个闭无界集 $C_a\cap\alpha$ 和 $\operatorname{ran}(d)$ 仍共尾相交，故每个 $F_a$ 都闭无界。用 $F_a\in V_{\eta+1}$，得到取值于原值域的 $T$，使 $F_a=T(\pi(a))$ 模 $U$ 成立。因此 $j(T)(u)=j(\vec F)(\xi)$。若有闭无界 $E\subseteq\tau$ 使 $j(E)\subseteq j(T)(u)$，则由[矩形判据式 (1)](ClubRectangles.md)，$A=J\cap\{a:E\subseteq F_a\}\in U$。这与 $H=d\,''E$ 给出 $G(\alpha)$，矛盾。$\square$

[短表定理第 2 节](ImageClubFilter.md)对 $\tau$ 同样适用。该节纯序数版本只用正则、不可数和固定性。具体地，长度至多 $\tau$ 时，取源表的对角交，取像后越过目标索引即可。若更长的表失败，最短失败长度是被移动的初始序数，而 $[\tau,\Lambda_\tau)$ 中没有这种基数。因此 (5) 要求

$$
\mu\ge\Lambda_\tau,\qquad \Lambda_\tau\hookrightarrow\mathcal P(\tau).
\tag{6}
$$

第二式由按首次出现去重得到。对给定的 $T$ 还可直接用 $(\pi_*U)$ 在 $\mu$ 上限制到一个成员后再去重。结论对每个这样的限制都适用，因为目标索引 $u$ 在该成员的像中。作为对照，若 $\mu<\tau$，在 $J$ 的一个 $U$ 大子集上只需对至多 $|\mu|$ 个 $F_a$ 取交，已经足够。

**结论。** 在外部全局失败的假设下，恰有以下两种互斥情况。

* $\widehat N$ 几乎处处都有外部局部矩形，但在任何 $\widehat N$ 成员上都不能同时选出其第二边。否则第 1 节直接产生全局矩形。若 $\tau<\kappa$，或 $\tau>\omega$ 且 (6) 有一项不成立，就必属这种情况。
* $\widehat N$ 几乎处处连外部局部矩形都没有。此时 $\tau>\omega$ 且满足 (6)，并且在同一个 $\tau$、同一个 $\mu$ 和同一个 $u$ 处已经有 (5) 的反例。只要取一个合格端点即可构造，无须在测度大集上选共尾列。由于 $j$ 固定 $\tau$，且 $\kappa$ 及其有限次迭代像在 $\lambda$ 下共尾，这时 $\tau\ge\lambda$。事实上 $\lambda$ 奇异，故 $\tau>\lambda$。

这里使用的是外部 $U,\widehat N$。第 2 节只保证内模型看不到局部矩形。不能以此排除第一种情况，也没有从一个较小 $\tau$ 处的失败反推 $\delta$ 处的失败。

[第三十九轮勘误](SelectorWidth.md)说明任意序数长的预先给定规则库均可逐端点取最小有效下标。少于 $\delta$ 项的限制用于集中至固定规则。

第四十轮的[族宽度定理](FamilyWidth.md)不再要求预先给出规则库。它把全部局部合格第二边产生的规范第一边组成定义族。若该族没有子集满射到 $\delta$，矩形判据仍可直接拼出全局矩形。
