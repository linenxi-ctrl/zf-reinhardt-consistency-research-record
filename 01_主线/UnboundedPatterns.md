# 任意无界集上的正次数与精确参数层数

第三十五轮　2026-12-28　[闭无界集](ExactPatterns.md) · [局部表示](LocalClubCodes.md) · [本轮总结](Round35Summary.md)

本篇去掉对测试集闭性的要求。代价是零次可能缺失。所用的 $L_b$ 只要求各初段分别有表示，不涉及统一选择。

## 1　主要结论

设 $X\subseteq\delta$ 无界，满足某个 $b<\eta$ 的 $L_b(X)$。则

$$
\forall l<\delta\ \exists L\in(l,\delta)\ \forall\vec\beta\
\forall n\in\omega\setminus\{0\}\ \exists y\in X\cap(l,L)
\qquad N_{\vec\beta}(y)=n.
\tag{1}
$$

固定采样后，[精确记录定理](ExactPatterns.md)的同一个无限集 $R$ 仍然适用。去掉一个只依赖 $b$ 和采样的有限初段，每一份**非空**有限记录均出现在 $X\cap(l,L)$ 中。若 $X$ 本身仅含可数共尾度点，所得见证当然有可数共尾度。对一般无界集不要求输出的共尾度。

这包括任意可良序无界集族的像中的任一成员，因其满足某个 $L_b$。先前[有限次数的序型界](FiniteDepthBound.md)给出次数无界，(1) 进一步逐个指定正整数。

## 2　如何处理不连续的枚举

令 $g:\delta\to X$ 为严格递增枚举。由 $\delta$ 正则，其定义域确实为 $\delta$。置

$$
k(x)=\sup_{a<x}(g(a)+1).
$$

$k$ 连续且严格递增，$k(0)=0$，并且

$$
k(x)\le g(x)< k(x+1)=g(x)+1.
\tag{2}
$$

对 $y<\delta$ 令 $d(y)=\max\{z:k(z)\le y\}$。最大值存在，且 $d(g(x))=x$。

当 $\beta\ge t=j(\Theta(V_b))$ 时，$H_\beta$ 对 $g,k,d$ 同时封闭。证明同[局部表示第 2 节](LocalClubCodes.md)。给定 $x\in H_\beta$，选 $j(\alpha)>g(x)$。从 $x$ 和 $X\cap j(\alpha)$ 可算出这三个值。对 $d(x)$，只需检查 $z\le x$，因为 $k(z)\ge z$。对 $k$ 及 $d$ 使用[上界交换公式](EventualClosure.md)，得 $S_\beta(k(x))=k(S_\beta(x))$。

对 $g$ 应使用两种读法。写 $s=S_\beta(x)$。有

$$
S_\beta(g(x))=
\begin{cases}
g(x) & s=x,\\
k(s) & x<s .
\end{cases}
\tag{3}
$$

若 $s=x$，由封闭性即得。若 $x<s$，则 $k(s)\ge k(x+1)>g(x)$，并且 $k(s)\in H_\beta$。对任意候选 $z\in H_\beta$ 且 $z\ge g(x)$，有 $d(z)\ge x$，而 $d(z)\in H_\beta$，所以 $d(z)\ge s$，进而 $z\ge k(d(z))\ge k(s)$。这就给出了第二行。没有假定不连续的 $g$ 在极限点取上确界。

## 3　全部采样高度上的计数

对 $k$ 用[固定区间定理](FixedGaps.md)，取该文的 $[\rho,j(\rho)]$。若 $\rho\le x<j(\rho)$，由 (2) 和 $k$ 固定两个端点得

$$
\rho\le k(x)\le g(x)< k(x+1)\le j(\rho).
$$

对 $\beta<t$，区间内两点 $x,g(x)$ 的上界都是 $j(\rho)$，这正是 (3) 的第二行，因为 $k(j(\rho))=j(\rho)$。因此在该左闭右开区间上 (3) 对所有 $\beta$ 成立。

固定 $x$，将 $[x,\delta)$ 上的 $x$ 送到 $g(x)$，每个 $s>x$ 送到 $k(s)$。所得函数严格递增，在第一个比较处用到 $g(x)<k(x+1)$。所以 (3) 使两次读数的严格大小与相等关系全部保持，得到

$$
P_{\vec\beta}(g(x))=P_{\vec\beta}(x).
\tag{4}
$$

现在直接使用[有限系数构造第 3–4 节](ExactPatterns.md)，把那里由 $j(d)$ 送进开区间的点作为 $x$，再用 $g(x)$ 作为输出。这里该文的 $d$ 是辅助闭无界集的枚举，与本篇第 2 节的向下逆函数无关。由 (4) 及区间上界的统一性，得到 (1) 和记录结论。$\square$

## 4　低参数定义出来的所有无界集

允许有限个序数参数、有限个来自 $j$ 值域的集合参数，再加一个 $y\in V_\eta$，只用纯集合语言。每个由这些资料定义的 $X\subseteq\delta$ 都满足某个 $L_b(X)$。

把值域参数合为 $j(p)$。取固定层 $\eta_n$ 使 $y\in V_{\eta_n}$，取足够大的序数 $\sigma$ 使所有序数参数组成的元组属于 $j(\sigma)^k$。在源端按同一公式用 $p$、$\vec a\in\sigma^k$、$v\in V_{\eta_n}$ 构造子集表，非唯一或不合格时填空集。有限序数组可按字典序用一个序数 $\gamma$ 编号。因此有一张表 $F$ 使

$$
X=j(F)(\xi,y),\qquad \xi<j(\gamma).
$$

固定 $\alpha<\delta$。对每个 $i<\gamma$ 考察整行 $v\mapsto F(i,v)\cap\alpha$。用一张单射 $\alpha\to\eta$ 将该行编码为 $V_{\eta_n}\times\eta$ 的子集，因而可注入 $V_{\eta+1}$。行族按首次索引可良序。[小投影定理](SmallProjection.md)对 $\xi$ 给出与 $\alpha$ 无关的 $\mu,u$，并为这一段给出一张源表 $B$ 使

$$
X\cap j(\alpha)=j(B)(u,y),\qquad u<j(\mu).
$$

取 $b>\max(\mu,\eta_n)+\omega$ 且 $b<\eta$，把二元输入合并，在其余位置补空集，即得 (1) 所需的局部条件。上面的表要求在每一段只使用一份编码，未对 $\delta$ 多段同时取双射。

**推论。** 任意给定采样下，每一种正次数都与每个这样定义的无界集共尾相交。甚至任取若干正整数组成的非空真子集 $I\subsetneq\omega\setminus\{0\}$，只要采用 $N(x)\in I$ 和 $N(x)\notin I$ 分成两部分，两部分都与每个这样的无界集共尾相交。两部分本身都不能包含任何这样的无界集。

## 5　两个精确边界

**漏掉正次数。** 允许前述序数和值域参数，并将额外参数放在 $V_\rho$。对任意采样和任意给定的 $n\ge1$，定义一个无界集使它在某个尾段不出现次数 $n$，所需最小 $\rho$ 恰为 $\eta+1$。下界由第 4 节。上界用 $r=J\restriction V_\eta$ 恢复 $J\restriction\delta$，取 $J\,''\delta$ 即可。[恢复论证](LowHullRecovery.md)

对闭无界集，只要求它在可数共尾度处漏掉给定的 $n\ge1$，最小值也为 $\eta+1$。下界取其所有可数共尾度点组成的无界集，上界用 $J\,''\delta$ 的闭包。这把上轮“次数有统一上界”的要求降为“漏掉一个给定的正整数”。

**零次例外。** 固定采样，取[首个遗漏](LowHullRecovery.md) $q=\min(\eta\setminus H_{\beta_0})$。它是非零极限，且 $q+\omega<\eta$ 也不在 $H_{\beta_0}$，否则取严格较小的最大非零极限即可恢复 $q$。令

$$
X=\{\eta\cdot a+(q+\omega):a<\delta\}.
$$

这是只用序数参数定义的无界集，所有点共尾度都是 $\omega$。若其中一点在 $H_{\beta_0}$，取对 $\eta$ 的余数就得到 $q+\omega$，矛盾。零次等价于属于 $H_{\beta_0}$，所以 $X$ 完全避开零次。此例也可放入一张由余数编号的可良序表的像，不能把 (1) 的正整数直接改成全体自然数。

关于同一次数可以连续出现多少项，见[长度界和共同输入](BlockSpectrum.md)。
