# 在后继层以下任意长的交仍有共同极限点

第三十七轮　2026-12-28　[短交的共同像段](SimultaneousTraces.md) · [同时超过整列函数](StationaryEscape.md) · [本轮总结](Round37Summary.md)

> **本轮后续。** [长交定理](LongIntersections.md)使用第 2 节的分割界，另行得到有界像段和全部记录。第 3–4 节的比较关系论证独立保留，适用于每个不可数正则 $\tau<\eta$，无需 $\tau>\Theta(V_{\eta_0})$。

## 1　较长清单能保留什么

沿用[指定层](SmallProjection.md)，$\kappa=\operatorname{crit}(j)$，$\lambda=\sup_n j^n(\kappa)<\eta$，$\delta=\eta^+$。给定非空指标集 $I$，假设

$$
\delta\not\hookrightarrow\mathcal P(I\times I).
\tag{1}
$$

特别可以取 $I$ 为任一小于 $\delta$ 的序数，或者取 $I=V_\eta$。前者可单射进 $\eta$，后者的有序对仍在 $V_\eta$，均由[小投影第 1 节](SmallProjection.md)的 $\delta\not\hookrightarrow V_{\eta+1}$ 得到 (1)。

给定一族 $\delta$ 上的闭无界集 $C_i$，每项都满足[局部序数表条件 (2)](SimultaneousTraces.md)。令 $D=\bigcap_{i\in I}C_i$。由 (1)，$I$ 的任何子集不能满射到 $\delta$，否则取各纤维的对角线就给出被排除的单射。因此 $D$ 闭无界。

**极限点定理。** 任取不可数正则基数 $\tau<\eta$ 和 $\zeta<\delta$，在 $\delta$ 中有平稳多个 $\alpha$ 满足

$$
\operatorname{cf}(\alpha)=\tau,\qquad j\,''\alpha\subseteq\alpha,\qquad
\alpha\in\operatorname{acc}(D),\qquad j(\alpha)\in\operatorname{acc}(D).
\tag{2}
$$

若 $\tau<j(\tau)$，还可同时要求

$$
\alpha+\zeta<j(\alpha).
\tag{3}
$$

$\operatorname{acc}(D)$ 表示 $D$ 的非零极限点集。特别地，在 (3) 下可取 $u\in D$ 使 $\alpha+\zeta<u<j(\alpha)$。这会给出[上界问题](StationaryEscape.md)的精确长度结论。证明只需要小族的共同像段，不要求 $D$ 本身已知有一条共同像段。

## 2　给定共尾度上，平稳出现的比较方式很少

固定 $\tau$。记 $S=\{\alpha<\delta:\operatorname{cf}(\alpha)=\tau\}$。以下两条用于任意给出的序数着色。

**不能在 $S$ 内列出 $\lambda$ 个两两不交的平稳集。** 取足够高的 $j$ 固定极限高度 $\Gamma>\delta+\omega$。置 $Q_n=j^n(j\restriction V_\Gamma)$，这里是对图连续取值像。由[尾固定定理](../work/01_Qi_audit.md)，某个 $k=Q_n$ 固定 $\tau$，也固定 $\delta$，临界点为 $\kappa_n=j^n(\kappa)<\lambda$。$k$ 是 $V_\Gamma$ 的自初等嵌入。该高度完整计算所涉及的共尾度、闭无界性和平稳性。

若有这样的列，截取其前 $\kappa_n$ 项，先把截短后未覆盖的 $S$ 中各点都并入第零项，记所得分割为 $\vec A$。由初等性，像列 $k(\vec A)$ 的第 $\kappa_n$ 项是 $S$ 的平稳子集。取 $\alpha$ 属于这一项，并满足 $k\,''\alpha\subseteq\alpha$。由 $k(\tau)=\tau$ 和共尾度计算，$k(\alpha)=\alpha$。它属于修改后的原列某项 $i<\kappa_n$，取像后也属于新像列第 $k(i)=i$ 项，矛盾。这是带固定共尾度的分割论证。不能在 $\tau$ 被原来的 $j$ 移动时直接用 $j$ 代替 $k$。

**少于 $\delta$ 个非平稳集的并仍非平稳。** 对每个非平稳集取所有避开它的闭无界集组成的非空集合。用一次单射把指标重排至 $\eta$，由[小投影第 2 节](SmallProjection.md)取一张按 $V_\eta$ 的子集编号的表命中各见证集。删去多余输出后取交，因 $\Theta(V_\eta)=\delta$ 且 $\delta$ 正则而仍闭无界。此交避开所有给定非平稳集。这一步没有同时选出原序列的逐项见证。

**推论。** 若给 $S$ 的任一子集上每个 $\alpha$ 指定一个关系 $P_\alpha\subseteq I\times I$，因各关系按首次出现可良序，由 (1) 不同关系的序型小于 $\delta$。删去某个非平稳集后，实际出现的关系少于 $\lambda$ 种。确实，先删去所有非平稳纤维的并，余下的纤维是两两不交的平稳集，应用第一条。只对已经给出的关系表作此论证。

## 3　把极限点失败压成一张低秩索引的清单

令 $A=\{\alpha\in S:j(\alpha)\notin\operatorname{acc}(D)\}$。因 $\operatorname{cf}(j(\alpha))=j(\tau)>\omega$，对每个 $\alpha\in A$，存在 $y<j(\alpha)$ 满足

$$
\sup_{i\in I}\min\big(j(\alpha),\,\min(C_i\setminus(y+1))\big)=j(\alpha).
\tag{4}
$$

若每个 $y$ 都有严格小于 $j(\alpha)$ 的上确界，则从任意起点开始把 $y$ 更新为这个上确界加一。每个集合的下一点都在 $j(\alpha)$ 内，可数步的极限仍小于 $j(\alpha)$，并属于所有 $C_i$。这违反 $\alpha\in A$。因此可以取 (4) 中最小的 $y_\alpha$。

记 (4) 中第 $i$ 项为 $v_\alpha(i)$，取比较关系

$$
P_\alpha(i,k)\quad\Longleftrightarrow\quad v_\alpha(i)\le v_\alpha(k).
$$

由第 2 节，存在闭无界集 $B_1$，使 $A\cap B_1$ 上出现的关系只有 $\xi<\lambda$ 种。对每种关系 $P$，有一个以 $Z=V_{\eta_m}$ 为域的函数 $t:Z\to I$ 满足

$$
\forall i\in I\quad\exists z\in Z\qquad P(i,t(z)),
\tag{5}
$$

其中 $m$ 预先选到 $\eta_m>\max(\lambda,j(\tau))$。

为证此处的逐个存在性，在该关系的一次出现处工作。若值域有最大值，常值选一个取到最大值的指标即可。否则由 (4)，值域共尾于 $j(\alpha)$。取一条长度 $j(\tau)$ 的共尾列，对每个位置考虑值超过该处的所有指标。这些集合非空。由 [Goldberg 推论 2.22](https://arxiv.org/pdf/2106.05916#page=11) 在 $\eta_m$ 处得到以 $Z$ 的子集编号的一张命中表，删掉无关输出后给空位补同一个固定指标即可。它满足 (5)，而 (5) 只涉及比较关系，因而在该关系的整个纤维上有效。

再对 $\xi$ 种关系的所有合格 $t$ 组成的见证集用一次同一推论，得到按 $Z$ 的子集编号的函数表。用固定的常值函数补齐，组成 $p:Z\times Z\to I$。若没有这样的关系，直接取常值函数即可。这样不需要选择 $\xi$ 条共尾列或 $\xi$ 张命中表。

令 $D_*=\bigcap_{z\in Z\times Z}C_{p(z)}$。对任意 $\alpha\in A\cap B_1$，由 (5) 和 (4)，选中各项的 $v_\alpha$ 值的上确界仍为 $j(\alpha)$。因此 $D_*$ 在 $(y_\alpha,j(\alpha))$ 内没有点。否则该点会严格低于 $j(\alpha)$，又同时给所有选中的下一点作上界。取逆否就得到

$$
\alpha\in S\cap B_1,\quad j(\alpha)\in\operatorname{acc}(D_*)
\quad\Longrightarrow\quad j(\alpha)\in\operatorname{acc}(D).
\tag{6}
$$

这里没有把 $D_*$ 和 $D$ 当作相等的集合。压缩保留的是相应端点处的无界性检验。

## 4　选回原端点

给定任意闭无界集 $B\subseteq\delta$。取源闭无界集 $B_0$ 为 $B$、$B_1$、$\operatorname{acc}(D)$、$j\restriction\delta$ 的非零极限闭合点集和所有 $(\zeta+1)\cdot v$（$v<\delta$）组成的集合的交。最后一项闭无界，因为左乘非零序数是正规函数，两个小于 $\eta^+$ 的序数的乘积仍小于 $\eta^+$。

由于 $Z\times Z\in V_\eta$，对第 3 节的清单使用[共同像段定理](SimultaneousTraces.md)，得正规 $e:\eta+1\to B_0$，满足 $\operatorname{ran}(j(e))\subseteq D_*$。令 $\alpha=e(\tau)$。则 $\alpha\in B\cap S\cap B_1$，且 $j(\alpha)=j(e)(j(\tau))$ 是 $D_*$ 的极限点。由 (6) 得到 (2)。

若 $\tau<j(\tau)$，令 $w=\sup j\,''\tau$。因 $j(\tau)$ 正则，$w+1<j(\tau)$。由 $\alpha$ 的闭合性及 $e\,''\tau$ 共尾于 $\alpha$，

$$
j(e)(w)=\sup_{v<\tau}j(e(v))=\alpha.
$$

$e$ 的相邻值至少相隔 $\zeta+1$，故 $j(e)(w+1)\ge\alpha+j(\zeta+1)>\alpha+\zeta$。又 $j(e)(w+1)<j(\alpha)$，得 (3)。$B$ 任意，证明完毕。$\square$

**注意。** 此处 $j(e)(w+1)$ 只保证属于 $D_*$。需要 $D$ 内的点时，要在 (6) 已经应用后，利用 $D\cap j(\alpha)$ 的无界性另取一点。把两个点直接认同会错误地扩大共同像段定理的范围。

## 5　还得到哪些记录信息

给定 $b<\eta$。按[固定空隙第 1–2 节](FixedGaps.md)取被移动的正则 $\tau<\eta$，使 $\tau>\max(b,\Theta(\mathcal P(b)))$。对 (2) 给出的每个 $\alpha$，任选一条正规共尾映射 $d:\tau\to\alpha$。则 $j(d)(w)=\alpha$，且 $j(d)$ 的值域与 $D$ 的交在 $j(\alpha)$ 中闭无界。

因此共尾多个 $y\in D\cap(\alpha,j(\alpha))$ 有可数共尾度，且

$$
S_\beta(y)=j(\alpha)\quad(\beta\le b),\qquad
S_{j(\tau)}(y)=y.
\tag{7}
$$

第一式对该开区间内的每个点都成立。若 $j(f)(j\,''b)<j(\alpha)$，则把 $f$ 在不小于 $\alpha$ 的位置改为零。修改后的值域在 $\alpha$ 内有界，因为 $\operatorname{cf}(\alpha)=\tau>\Theta(\mathcal P(b))$。这个上界的像小于 $\alpha$，故 $H_b$ 不碰 $[\alpha,j(\alpha))$。另一个端点本来就在 $H_0$ 中。第二式对 $j(d)$ 值域内的点成立，因为每个 $z<j(\tau)$ 都在 $H_{j(\tau)}$ 内，用 $v\mapsto\operatorname{otp}(v\cap z)$ 即可读出 $z$，再与 $d$ 复合。可数共尾度的点由在上述闭无界交内反复取下一个点并取上确界得到。

还能取单个 $L<\delta$，使给定下界 $l$ 后，对**每个** $b<\eta$ 都有这样的 $y\in D\cap(l,L)$。逐个 $b$ 取满足上述存在断言的最小 $y>l$，再用 $\delta$ 正则性即可。因而任意采样的首次下降都能推迟到任意指定的采样位置以后。这里尚未控制中间各高度如何下降，完整记录另由[长交定理](LongIntersections.md)给出。
