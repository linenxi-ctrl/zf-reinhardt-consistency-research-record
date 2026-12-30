# 全局像滤子问题等价于在给定的表里找一个矩形

第三十八轮　2026-12-28　[像滤子](ImageClubFilter.md) · [超滤子的两个乘积](CommutingMeasures.md) · [本轮总结](Round38Summary.md)

> **第四十二轮更新。** [全局投影第 4 节](GlobalProjection.md)对原表直接给出第 1 节的矩形以及第 2 节的逐点界。

## 1　先固定一张表和一个目标索引

工作于 $\mathsf{ZF}(j)$，沿用[指定层](SmallProjection.md)。$\kappa=\operatorname{crit}(j)$，$\lambda=\sup_n j^n(\kappa)<\eta$，$\eta=\sup_n\eta_n$，$\delta=\eta^+$ 正则，$j(\delta)=\delta$。给定非零序数 $\gamma$ 和 $\xi<j(\gamma)$，令

$$
U=U_\xi=\{A\subseteq\gamma:\xi\in j(A)\}.
$$

这是 $\gamma$ 上的 $\kappa$ 完备超滤子。给定 $\delta$ 上的闭无界集表 $\vec C=\langle C_a:a<\gamma\rangle$，令

$$
C'=j(\vec C)(\xi),\quad R=\{(a,z):z\in C_a\},\quad
D_z=\{a<\gamma:z\in C_a\},\quad B=\{z<\delta:D_z\in U\}.
$$

**矩形判据。** 以下四项等价。

1. $C'\in\mathcal F_j$，即包含某个源闭无界集的像的尾段。
2. 存在闭无界集 $E\subseteq\delta$，使 $j(E)\subseteq C'$。
3. 存在 $A\in U$ 和无界 $H\subseteq\delta$，使 $A\times H\subseteq R$。
4. 有无界 $H\subseteq B$，使 $\bigcap_{z\in H}D_z\in U$。

只需在源端截去足够长的初段即可从 1 得 2。对任何给定的 $E$，纯集合初等性给出

$$
j(E)\subseteq C'\quad\Longleftrightarrow\quad
\{a<\gamma:E\subseteq C_a\}\in U.
\tag{1}
$$

于是 2 蕴涵 3。反之，3 给出 $E=\bigcap_{a\in A}C_a$。它闭且包含无界的 $H$，故闭无界。由 (1) 得 2。3 与 4 的等价只用向上封闭。这同时证明只要能找到一个矩形，就能把其第二边扩大到一个闭无界集。$\square$

若 $W$ 是 $\delta$ 上任意扩张闭无界滤子且含全部尾段的超滤子，则 3 还等价于存在 $A\in U,H\in W$ 满足 $A\times H\subseteq R$。一个方向由扩大到 $E$，另一个方向由 $W$ 的每个成员无界。

**检验序列本身很长。** 逐点有 $z\in B$ 当且仅当 $j(z)\in C'$。将 $C'$ 与 $j\restriction\delta$ 的极限闭合点集相交，其中共尾度为 $\omega$ 的点都固定，故都在 $B$ 内。因此 $B$ 无界，其序型为 $\delta$。若 1 失败，将 $D_z$ 按 $z\in B$ 递增排列，就得到一列 $U$ 的 $\delta$ 个成员，任意含 $\delta$ 项的子列的交均不在 $U$ 内。这给出超滤子不满足 $(\delta,\delta)$-cohesiveness 的特定见证。术语参见 [Benhamou 第 4 节](https://arxiv.org/pdf/2410.06275#page=17)。反向使用上述**指定的列**，没有把任意不满足该性质的列都当作闭无界集表。

## 2　给定函数表时可以直接在源端检验

令 $f_a:\delta\to\delta$，$g=j(\vec f)(\xi)$。以下各项等价。

* 存在 $b:\delta\to\delta$ 使 $g\leq^* j(b)$。
* 存在 $A\in U$ 和 $l<\delta$，使 $\sup_{a\in A}f_a(z)<\delta$ 对每个 $z\ge l$ 成立。
* 存在 $A\in U$ 使 $\sup_{a\in A}f_a(z)<\delta$ 对每个 $z<\delta$ 成立。

由第一项，取 $l$ 使 $j(l)$ 越过例外界。把源端对所有 $z\ge l$ 有 $f_a(z)\le b(z)$ 的判据取像，得第二项。反向由第三项取逐点上确界作为 $b$，甚至给出 $g\le j(b)$。

第二项推出第三项只需注意 $q(a)=\sup_{z<l}(f_a(z)+1)<\delta$。由 $j(q)(\xi)<\delta$ 取 $\rho<\delta$ 使 $j(q)(\xi)<j(\rho)$。将 $A$ 与 $\{a:q(a)<\rho\}$ 相交即可。这里不能简单把第二项中每一行的起点留作不同的序数而不取界。

将函数表改为各自的闭合点集表，或将闭无界集表改为求下一个严格更大点的函数表，回到[像滤子第 4 节](ImageClubFilter.md)。所以全局问题也等价于**每个这样的函数表都能在某个 $U$ 成员上逐坐标有界**。

## 3　反例会给出怎样的具体函数

若第 1 节失败，定义在 $U$ 上的序数值函数

$$
b(A)=\sup\{z+1:z<\delta,\ A\subseteq D_z\}<\delta.
\tag{2}
$$

$A$ 缩小时 $b(A)$ 不减。对每个 $i<\delta$，存在 $A\in U$ 使 $b(A)>i$，直接取 $B$ 中某个 $z>i$ 的 $D_z$。所以得到了 $U$ 按反包含排序到 $\delta$ 的一张单调共尾映射。

这张映射没有给出从底集 $\gamma$ 到 $\delta$ 的均匀超滤子投影。对任意 $p:\gamma\to\delta$，都有 $\rho<\delta$ 使 $j(p)(\xi)<j(\rho)$，从而 $\{a:p(a)<\rho\}\in U$。两个定义域的区别在[内模型检验](InternalWidths.md)中仍然保留。

另外，由[长交定理](LongIntersections.md)，给定任意 $l<\delta$ 和源闭无界集 $B_0$，可以找到正规 $e:\eta+1\to B_0\setminus(l+1)$，使 $j(e)$ 的值域在 $C'$ 中。对 $E=\operatorname{ran}(e)$ 使用 (1) 即知

$$
\bigcap_{z\in E} D_z\in U.
$$

因此在反例里，仍能在任意指定的源闭无界集内取任意晚的、序型为 $\eta+1$ 的闭集，使相应整段的交属于 $U$。失败只可能发生在试图把这样的闭集扩大到无界时。

## 4　足够排除反例的部分覆盖

设 $\mathcal A\subseteq U$。只要 $\{z:\exists A\in\mathcal A,\ A\subseteq D_z\}$ 无界，且没有从 $\mathcal A$ 的子集到 $\delta$ 的满射，便有全局结论。否则 (2) 在 $\mathcal A$ 上无界，将值域逆枚举得到这样的满射。特别地，有按 $V_\eta$ 或任意 $\rho<\delta$ 编号的一张表，在无界多个位置从下方命中 $D_z$ 就够用。它不需要生成整个 $U$。

若允许给出 $\delta$ 个候选，表 $\langle D_z:z\in B\rangle$ 本身就足够命中。单纯存在这样一张长表没有完成压缩。
