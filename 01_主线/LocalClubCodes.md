# 什么时候还可以同时取交

> **第三十七轮更新。** 对可良序表的像成员，[短交定理](SimultaneousTraces.md)已排除第 4–6 节设想的遗漏。[长交定理](LongIntersections.md)给出精确的清单长度。这里关于 $L_b$ 与低参数表示本身的检验仍然适用。

第三十五轮　2026-12-28　[精确次数](ExactPatterns.md) · [上轮的可数索引问题](CommonPatterns.md) · [摘要](Round35Summary.md)

## 1　一个不需要同时选编码的条件

在[指定层](SmallProjection.md)上，给定 $C\subseteq\delta$ 和 $b<\eta$，记 $L_b(C)$ 表示

$$
\forall\alpha<\delta\quad\exists F:V_b\to\mathcal P(\alpha)\
\exists y\in V_{j(b)}\qquad C\cap j(\alpha)=j(F)(y).
\tag{1}
$$

这里 $b$ 一次选定，$F,y$ 可以各自依赖 $\alpha$。可将 $b$ 向上增大，源表在新位置补空集即可。

**像成员满足条件。** 若 $\vec C$ 是任意序数长的子集表，$C=j(\vec C)(\xi)$，则存在 $b<\eta$ 使 $L_b(C)$ 成立。给定 $\alpha<\delta$，将源端每一项截到 $\alpha$。取一张单射 $\alpha\to\eta$ 后，各行都能编码为 $V_\eta$ 的子集。由[同一小投影](SmallProjection.md)，有 $B:\mu\to\mathcal P(\alpha)$ 使 $C\cap j(\alpha)=j(B)(u)$，其中 $u<j(\mu)$，$\mu<\eta$ 与 $\alpha$ 无关。把 $B$ 补成定义在 $V_\mu$ 上的表即可。

**一个对照。** 若 $C$ 整体就是 $j(F)(y)$，其中 $F:V_b\to\mathcal P(\delta)$、$y\in V_{j(b)}$，而且 $C$ 闭无界，则可在源端把不合格输出替换为 $\delta$，然后取所有源输出的交，得到某个 $D$ 使 $j(D)\subseteq C$。单有 (1) 时没有这样一张全局源表。

## 2　局部条件已经足够

**命题。** 若 $L_b(C)$ 且 $C$ 闭无界，则 $C$ 的连续递增枚举 $h$ 从某个只依赖 $b$ 的高度开始与全部上界交换。因此[任意采样定理及无限阶段集 $R$ 的结论](ExactPatterns.md)都适用于 $C$。进一步，[全记录定理](AllRecords.md)使用本节的交换式和第 1 节的局部表示，证明 $C$ 在每个尾段保留每一份实际记录。

写 $\theta=\Theta(V_b)<\eta$，取 $t=j(\theta)<\eta$。给定 $\beta\ge t$、$\beta<\eta$ 和 $x=j(f)(a_\beta)\in H_\beta$。取 $\alpha<\delta$ 使 $x,h(x)<j(\alpha)$。$h(x)$ 及 $h_\downarrow(x)$ 两个值都可以仅从 $x$ 和 $C\cap j(\alpha)$ 计算。前者按序型选第 $x$ 个元素，后者在不超过 $x$ 的元素中取最后一个的位置，不适用时输出零。对可能作为输入的其他集合，若最后一个元素不存在也填零。

固定其中一种运算 $G$，并选 (1) 给出的 $F,y$。对 $v\in\mathcal P(\beta)$，在源端考察

$$
B_v=\{G(f(v),F(z)):z\in V_b\}.
$$

它是 $\delta$ 的子集，序型严格小于 $\theta$。令 $T(v,i)$ 为第 $i$ 个元素，无此元素则取零，$i<\theta$。所有这些表由给定输入唯一确定。目标端所求的值属于 $j(\langle B_v\rangle)(a_\beta)$，所以等于 $j(T)(a_\beta,i)$，其中 $i<j(\theta)\le\beta$。这个 $i$ 可由 $a_\beta$ 读出，使用 $v\mapsto\operatorname{otp}(v\cap i)$，在源端若不小于 $\theta$ 就填零。故所求值在 $H_\beta$ 内。

这分别给出 $h$ 和向下逆运算的封闭性，[上界交换第 3 节](EventualClosure.md)完成证明。这里只读出目标结果在一组可能值中的序数位置，并未假定任意 $y\in V_{j(b)}$ 都能由一个序数编码。

## 3　有共同界的交

**定理。** 设 $\rho<\eta$，$\langle C_i:i<\rho\rangle$ 为已给出的序列，且存在同一个 $b<\eta$ 使所有 $L_b(C_i)$ 成立。则有 $c<\eta$ 使

$$
L_c\left(\bigcap_{i<\rho}C_i\right).
\tag{2}
$$

**证明。** 取 $\eta_n>\max(\rho,b,\omega)$，令 $c=\eta_n+\omega<\eta$。固定 $\alpha<\delta$，令 $W_i$ 是 (1) 中对 $C_i$ 合格的所有源表 $F$ 的集合。用 [Goldberg 推论 2.22](https://arxiv.org/pdf/2106.05916#page=11)在 $\eta_n$ 处得到以 $V_{\eta_n}$ 的子集为域的表，命中每个 $W_i$。将空位补为常空集函数，记为 $v\mapsto F_v$。没有要求同时选择所有 $F_i$。

设 $Q(v,z)=F_v(z)$。在目标端取**所有**满足下列条件的有序对 $(v,z)$，组成 $Y$。

$$
v\in V_{j(\eta_n)},\quad z\in V_{j(b)},\quad
j(Q)(v,z)\in\{C_i\cap j(\alpha):i<\rho\}.
$$

由命中，每种所需的输出至少出现一次。确实，若 $F_{v_0}\in W_i$，则可用 $v=j(v_0)$ 和某个适用的 $z$。由定义没有其余种类的输出。有限配对和取集增加的秩小于预留的 $\omega$，故 $Y\in V_{j(c)}$。

在源端定义 $G:V_c\to\mathcal P(\alpha)$，$G(X)$ 为 $\alpha$ 中对每个属于 $X$ 且在 $Q$ 定义域内的有序对，都属于对应输出的点集。于是

$$
j(G)(Y)=\bigcap_{i<\rho}(C_i\cap j(\alpha)).
$$

空族按全集处理。$c$ 与 $\alpha$ 无关，得到 (2)。整个构造对每个 $\alpha$ 分别进行。$\square$

若所有 $C_i$ 闭无界，因 $\rho<\delta$，已经给出的这列闭无界集的交仍闭无界。从任意界出发，反复越过这列集合分别在该界以上的第一个点，取可数步上确界即可。故第 2 节适用。

## 4　剩余可数交问题的必要条件

对满足某个 $L_b$ 的集合记 $\ell(C)=\min\{b<\eta:L_b(C)\}$。若一列来自任意可良序闭无界集表的像成员 $C_i$（$i<\omega$）的交，在某个尾段的可数共尾度点上遗漏了某个精确次数，则必须有

$$
\sup_{i<\omega}\ell(C_i)=\eta.
\tag{3}
$$

否则对其共同界使用第 3 节和第 2 节即可。即使整列来自不同的表，此推理也成立。

进一步，出现上述遗漏也排除了把这些 $C_i$ 的交写成包含某个满足 (1) 的闭无界集尾段的集合。特别地，设其中一些成员已属于[第三十四轮的滤子](ImageClubFilter.md)，它们的交包含一个 $j(D)$ 的尾段，可以用这个单一的 $j(D)$ 替换该部分，再对余下成员检验 (3)。替换后的交在足够高处包含于原交，故原有的遗漏依旧成立。

由于 $\operatorname{cf}(\eta)=\omega$，(3) 本身没有矛盾。若只知道每个集合都有一份局部界，不能把这些界的上确界默认为小于 $\eta$。本轮解决了整张表各成员共用原采样的问题，可数多个成员的**同一个交集**是更强的条件。

## 5　把高索引换成一条低序数列

仍设各 $C_i$ 来自可良序表的像，$i<\omega$。可以对每个 $i$ 取同一个适用于全部初段的序数 $u_i<\eta$，使

$$
\forall\alpha<\delta\quad\exists B:\eta\to\mathcal P(\alpha)
\qquad C_i\cap j(\alpha)=j(B)(u_i).
\tag{4}
$$

第 1 节中的 $B$ 在 $\mu$ 以后补空集即可。各取满足 (4) 的最小序数，便得到一列 $\vec u$，无需选取各 $\alpha$ 的表。以下适用于满足 (4) 的任意一列。写 $D=\bigcap_{i<\omega}C_i$，$c=\eta_0+\omega$。有

$$
\forall\alpha<\delta\quad\exists F:({}^\omega\eta)\times V_c\to\mathcal P(\alpha)\
\exists Y\in V_{j(c)}
\qquad D\cap j(\alpha)=j(F)(\vec u,Y).
\tag{5}
$$

固定 $\alpha$。用[推论 2.22](https://arxiv.org/pdf/2106.05916#page=11)在 $\eta_0$ 处给出 $G:V_{\eta_0}\to{}^\eta\mathcal P(\alpha)$，命中各 $i$ 在 (4) 中的合格表集，空位补成常空集表。取

$$
Y=\{(i,v)\in\omega\times V_{\eta_0}:j(G)(v)(u_i)=C_i\cap j(\alpha)\}.
$$

每个 $i$ 至少有一个适用的 $v$，因为源端的合格表若为 $G(v_0)$，在目标端可用 $j(v_0)$。在源端令 $F(s,Z)$ 对 $Z$ 中所有合法的 $(i,v)$ 取 $G(v)(s(i))$ 的交，空交按 $\alpha$ 处理。这给出 (5)。其中 $F,Y$ 随 $\alpha$ 变化，$\vec u$ 和 $c$ 都不变。

**一条序列何时能由较低的参数给出。** 对任意 $\vec u\in{}^\omega\eta$，下列两项等价。

1. 有 $b<\eta$ 使每个 $u_i\in H_b$。
2. 有 $a<\eta$、$T:V_a\to{}^\omega\eta$ 和 $v\in V_{j(a)}$ 使 $\vec u=j(T)(v)$。

由 2 推 1，对每个 $i$ 枚举 $\{T(z)(i):z\in V_a\}$。序型严格小于 $\theta=\Theta(V_a)$，可在 $\theta$ 长的枚举末尾补零。因 $j(i)=i$，$u_i$ 是相应像枚举在某个小于 $j(\theta)$ 的位置处的值。该位置在 $H_{j(\theta)}$ 中，逐点复合给出 $u_i\in H_{j(\theta)}$。这里 $\theta<\eta$，同一个高度适用于全列。

由 1 推 2，各 $i$ 都有代表 $f:\mathcal P(b)\to\eta$，在 $a_b=j\,''b$ 处满足 $j(f)(a_b)=u_i$。原代表的值若不小于 $\eta$ 就改为零。用上述命中论证取得 $G:V_{\eta_0}\to{}^{\mathcal P(b)}\eta$，其值域包含每一项的至少一份代表。取

$$
Z=\{(i,w)\in\omega\times V_{\eta_0}:j(G)(w)(a_b)=u_i\}.
$$

对足够大的固定 $\eta_p>\max(b,\eta_0)$，有 $(a_b,Z)\in V_{j(\eta_p)}$。在源端让 $T$ 对输入 $(A,E)$ 的第 $i$ 项输出所有合法 $(i,w)\in E$ 给出的 $G(w)(A)$ 中的最小序数，空集或无效输入时填零。在目标参数 $(a_b,Z)$ 处，每一项的候选值集合都是单点，故得 2。$\square$

若 (4) 中有一列满足 1，把 $j(T)(v)$ 代入 (5)，再把 $(v,Y)$ 合为一个秩低于 $j(a')$ 的输入，取 $\max(a,c)+\omega<a'<\eta$ 即可。源表对无效输入补空集。于是 $L_{a'}(D)$ 成立。故若 $D$ 在某尾段的可数共尾度点上漏掉一个正次数，则对**每一列**满足 (4) 的 $\vec u$ 都有

$$
\forall b<\eta\quad\exists i<\omega\quad u_i\notin H_b.
\tag{6}
$$

(6) 对一般的低序数列可以发生。逐项对 $b=\eta_i$ 取[固定空隙第 2 节](FixedGaps.md)中最小可用的 $\tau$，令该项为 $w_\tau$ 即可。这没有给出满足 (4) 且只能使用这类序列的闭无界集族，更没有给出遗漏次数的交集。

## 6　只漏一个次数也能排除覆盖

若各项来自同一张表，$C_i=j(\vec C)(s(i))$，且 $D$ 在某尾段的可数共尾度点上漏掉一个正次数 $n$，则[共同记录式 (3)](CommonPatterns.md)的索引覆盖仍不可能。否则沿用该文第 3 节的对角交，得到某个 $j(\vec E)(v)$ 的尾段包含在 $D$ 内。[精确次数定理](ExactPatterns.md)在这个尾段给出恰为 $n$ 的可数共尾度点，矛盾。

这一步把旧证明中“次数无界”替换为“包含指定次数”。旧文由次数有界推出逐点支配的论证仍需原有假设，单独漏掉一个次数没有给出该支配结论。

**全记录版本。** 使用[全记录定理](AllRecords.md)后，第 4–6 节的必要条件同样适用于交集只遗漏一份实际出现的记录的情形。第 3 节在有共同高度界时给出交集的局部表示，第 6 节的对角表在假设覆盖存在时也给出一个满足局部表示的闭无界集。两者都能用全记录定理直接反驳遗漏。
