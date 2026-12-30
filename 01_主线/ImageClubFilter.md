# 哪些测试可以沿用原来的时点

第三十四轮　2026-12-28　[基本设定](WellorderedBounds.md) · [闭无界集与子列](ClubSampling.md) · [本轮摘要](Round34Summary.md)

## 1　把问题放在一个滤子里

在 $\mathsf{ZF}(j)$ 中取[第三十三轮第 5 节](WellorderedBounds.md)的指定层。记 $\kappa=\operatorname{crit}(j)$，$\delta=\eta^+$ 正则，$j(\eta)=\eta$，$j(\delta)=\delta$，$\Theta(V_\eta)=\delta$。$\eta_n$ 是共尾于 $\eta$ 的严格递增 almost supercompact 基数列。只有第 3 节合并未指定见证时用到最后这一条。

对 $A,B\subseteq\delta$，$A\subseteq^*B$ 表示 $A\setminus B$ 有界。定义

$$
\mathcal F_j=\{A\subseteq\delta:\exists D\subseteq\delta\
              (D\text{ 闭无界且 }j(D)\subseteq^* A)\}.
$$

可用集合 $j\restriction\mathcal P(\delta)$ 作参数。下文不对含类符号的公式使用初等性。它是包含全部尾段的真滤子，有限交可将源端的闭无界集先交再取像。注意 $\mathcal F_j$ 包含于通常的闭无界滤子，包含方向来自每个 $j(D)$ 本身闭无界。

固定任意[采样](FiniteDepthBound.md)，记 $P(x)$ 为严格下降的到达阶段组成的有限集。若某个具有可数共尾度的 $z$ 实现 $P(z)=p$，则

$$
T_p=\{x<\delta:\operatorname{cf}(x)=\omega,\ P(x)=p\}
$$

与每个 $A\in\mathcal F_j$ 共尾相交。给定下界，先把见证 $D$ 截到足够高的尾段，再取它的连续递增枚举 $h$。由[上界交换公式](OrdinalHulls.md)，$j(h)(z)$ 具有同一共尾度和完全相同的 $P$，并落在所需尾段。这里保留的是每一次变化的时点，比只保留次数强。由[任意采样的精确次数定理](FiniteDepthBound.md)，每一种有限次数都有这样的 $p$。

该滤子严格小于通常的闭无界滤子。$J\,''\delta$ 的闭包在可数共尾度处只含零次下降的点，故不属于 $\mathcal F_j$。没有从上述相交性质推出在 $V$ 中平稳。

## 2　有序表能长到哪里

写 $\delta=\aleph_\zeta$，故 $j(\zeta)=\zeta$。令

$$
\Lambda=\aleph_{\zeta+\kappa}.
$$

**定理 1。** 若 $\vec C=\langle C_i:i<\gamma\rangle$ 是 $\delta$ 上的闭无界集表，且 $\gamma<\Lambda$，则
$\operatorname{ran}(j(\vec C))\subseteq\mathcal F_j$。对任意 $Y$ 满足不存在从其子集到 $\delta$ 的满射，表长还可扩为 $\gamma\times Y$。原采样对这些表全部有效，无需抽取子列。

**证明。** 假设有反例，先处理纯序数索引。取一切反例的最小长度 $\gamma$。它必为初始序数，否则拉回较短的表即可。由[对角交](ClubSampling.md)知 $\gamma>\delta$。

若 $j\,''\gamma$ 在 $j(\gamma)$ 内共尾，取坏索引 $\xi<j(\gamma)$。有 $\rho<\gamma$ 满足 $\xi<j(\rho)$。把表截到 $\rho$，其像在 $\xi$ 处仍给出同一成员，违反最小性。故

$$
\sup j\,''\gamma\leq \xi<j(\gamma).
\tag{1}
$$

另一方面，对所有 $\delta\leq\gamma<\Lambda$ 的初始序数，有 $\gamma=\aleph_{\zeta+\nu}$，$\nu<\kappa$，故 $j(\gamma)=\gamma$。因为 $j(\alpha)\geq\alpha$，(1) 不可能。这里没有用到这些中间基数的正则性。

对额外索引 $Y$，逐行取 $D_i=\bigcap_{y\in Y}C_{i,y}$，空行补为 $\delta$。这是闭无界集，因为任一给定下界之上，各列首个更大点的上确界小于 $\delta$，重复可数次即可。$j(\vec D)$ 的每一行都包含于对应行的每一列，沿用纯序数情形。$\square$

**端点。** $\Lambda$ 是 $\delta$ 以上第一个被 $j$ 移动的初始序数。$j$ 在 $\Lambda$ 确实不连续，因为 $\sup j\,''\Lambda=\Lambda<j(\Lambda)$。第一式由其下共尾多个固定基数得到。这只说明上面的截短法到此为止，未给出长度为 $\Lambda$ 的反例。若存在任意长度的最短反例 $\gamma$，则除了 (1)，还有
$\sup j\,''\operatorname{cf}(\gamma)<j(\operatorname{cf}(\gamma))$，否则搬运一条共尾映射即可。

## 3　把许多分别存在的见证合成一个

**定理 2。** $\mathcal F_j$ 对长度严格小于 $\delta$ 的序数交封闭，也对按 $V_\eta$ 编号的交封闭。因此定理 1 可用于任意上述长度的**已给出**的成员序列的交，即使各项来自不同的表，也不需要预先给出见证序列。

**长度 $\rho<\eta$。** 给定 $\langle A_i:i<\rho\rangle\subseteq\mathcal F_j$。令
$W_i=\{D\subseteq\delta:D\text{ 闭无界},\ j(D)\subseteq^*A_i\}$。
每一项非空。取 $\eta_n>\rho$。按 [Goldberg 对 almost supercompact 的定义](https://arxiv.org/pdf/2106.05916#page=6)，$\eta_n$ 满足 [Corollary 2.22](https://arxiv.org/pdf/2106.05916#page=11) 在 $\rho$ 所需的条件。故有一个集合 $T$ 命中每个 $W_i$，且 $\operatorname{scott}^*(T)\leq\eta_n$，即 $T$ 是 $V_{\eta_n}$ 的部分满射像。[对偶 Scott 秩的定义](https://arxiv.org/pdf/2106.05916#page=5)

把 $T$ 和 $\bigcup_iW_i$ 相交。其成员全部是源端的闭无界集，且 $T$ 的任何子集都不能满射到 $\delta$。因此 $D=\bigcap T$ 闭无界。对每个 $i$，由单次命中可知 $j(D)\subseteq^*A_i$。各差集的最小界唯一，由正则性可同时取界，于是 $j(D)\subseteq^*\bigcap_i A_i$。空族按全集处理。此处不需要把命中集变成选择函数，也不声称 $J\in j(T)$。

**长度 $\eta$ 及其余小于 $\delta$ 的序数。** 对给定的 $\eta$ 序列，先对各个 $\eta_n$ 长初段直接取交，再对这些交取可数交。中间的交集是唯一的，无须同时挑出相应的 $D$。任意其余长度 $\rho<\eta^+$ 可用一张单射 $\rho\to\eta$ 重新编号，空位填全集。

**集合索引。** 给定 $\langle A_x:x\in V_{\eta_n}\rangle$。每个 $\alpha<\delta$ 有一个模式
$B_\alpha=\{x\in V_{\eta_n}:\alpha\notin A_x\}$。
所有出现的模式都在 $V_\eta$，按首次出现的次序可良序，因而其序型小于 $\delta$。每个非空模式所在的整块都包含在某一个 $\delta\setminus A_x$ 中，其补集属于滤子。对这些补集取小于 $\delta$ 项的交即得 $\bigcap_x A_x$。这是 [Goldberg 引理 3.5](https://arxiv.org/pdf/2106.05916#page=13) 的模式证明。最后按 $n$ 取交即得到 $V_\eta$ 情形。$\square$

**第三十七轮更新。** **不**对 $\delta$ 项的对角交封闭。对逐项像 $j(T_i)$ 取对角交即可得到反例，其中 $T_i$ 是严格超过 $i$ 的尾段。见[长交第 6–8 节](LongIntersections.md)。第 2 节是先在源端取对角交再取像，量词次序不同。

## 4　等价的函数问题

对任意序数 $\gamma$，以下两个断言等价。

1. 每张 $\gamma$ 长的闭无界集表，其像的每个成员都在 $\mathcal F_j$ 内。
2. 每张 $\gamma$ 长的函数表 $\vec f$，各项为 $\delta\to\delta$，其像的每个成员 $g$ 都有某个 $b:\delta\to\delta$ 使 $g\leq^*j(b)$。

**从 1 到 2。** 给每个 $f$ 配闭无界集 $C_f=\{\xi<\delta:f\,''\xi\subseteq\xi\}$。若 $j(D)\subseteq^* C_g$，令 $b(\alpha)$ 为 $D$ 中严格超过 $\alpha$ 的最小点。充分大时 $j(b)(\alpha)\in C_g$ 且超过 $\alpha$，给出 $g(\alpha)<j(b)(\alpha)$。

**从 2 到 1。** 给每个闭无界集配取下一个严格更大点的函数。对目标端的这类函数 $g$ 取 $g\leq^*j(b)$。取 $D$ 为 $b$ 的非零极限闭合点集合。每个充分大的 $\xi\in j(D)$ 以下，$g$ 在从例外界到 $\xi$ 的区间中把各点送到更大的、仍小于 $\xi$ 的原闭无界集成员。因此 $\xi$ 是该成员集的极限点，闭性给出所需包含。

特别地，表长小于 $\Lambda$ 时，即使给出少于 $\delta$ 个这样的 $g$，也有**同一个** $j(b)$ 最终压住它们，统一起点也可取。对各 $C_g$ 用第 3 节再用第一方向即可。定理 1 的额外 $Y$ 索引同样适用。此处 $b$ 可依赖给出的整批函数。没有给长度至少为 $\delta$ 的整张表许诺共同上界。

[第三十三轮非支配定理](WellorderedBounds.md)对任意长度只排除 $J\restriction\delta\leq^*g$。本节的 $g\leq^*j(b)$ 在已证范围内蕴含该排除结论，反向没有得到。即便找到不被任何 $j(b)$ 最终压住的 $g$，也不能由此声称 $g$ 最终支配 $J\restriction\delta$。

对任意表长，[公共时点检验](CommonPatterns.md)给出一项更弱的充分条件。所需覆盖只涉及一列可数索引。

**后续进展。** [第三十五轮全记录定理](AllRecords.md)直接证明每项闭无界测试都保留全部实际记录。第三十六轮给出[滤子成员的等价检验](CofinalTables.md)以及[可数交遗漏记录的低层必要条件](TraceReflection.md)。第三十七轮[确定同时取交的精确长度](LongIntersections.md)。第三十八轮得到[单项矩形判据](ClubRectangles.md)、[不限制表长的初段检验](PowerGaps.md)和[反例的乘积后果](CommutingMeasures.md)。[第四十二轮](GlobalProjection.md)已证明任意序数长度的表的像成员都属于 $\mathcal F_j$。给出的若干成员只要少于 $\delta$ 项，就能应用第 3 节。
