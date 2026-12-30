# 闭无界测试保留全部变化时点

> **第三十七轮更新。** [长交定理](LongIntersections.md)解决第 5 节留下的像表成员合并问题，同时取交的长度可为任意 $\xi<\delta$。只知各项分别满足某个 $L_b$ 时，仍须区别序数域和一般的集合域。

第三十五轮补强　2026-12-28　[局部表示](LocalClubCodes.md) · [早先的精确次数定理](ExactPatterns.md) · [本轮总结](Round35Summary.md)

## 1　结论和量词

在[指定层](SmallProjection.md)上，取任意闭无界集 $C\subseteq\delta$，假设它满足[局部表示条件](LocalClubCodes.md) $L_b(C)$，其中 $b<\eta$。定义

$$
\mathcal R(x)=\{(\beta,\gamma):\beta<\gamma<\eta,\ S_\gamma(x)<S_\beta(x)\}.
$$

该关系记录任意两个高度之间有没有严格下降。由于读数不增，它也决定何时相等。

**全记录定理。** 对每个 $l<\delta$ 都有 $l<L<\delta$，使

$$
\forall x<\delta\quad\exists y\in C\cap(l,L)\quad
\operatorname{cf}(y)=\omega,\qquad \mathcal R(y)=\mathcal R(x).
\tag{1}
$$

因此给定 $x$ 后可以**先选同一个 $y$，再任意选择采样**。两者在每条采样上的 $P$ 完全相同。这里比较的是变化时点，不要求两者的序数读数相同。

所有可良序闭无界集表的像成员都满足某个 $L_b$，无论表有多长。故对任意固定采样，[第三十四轮的共同记录族](CommonPatterns.md) $\mathcal A$ 等于在整个 $\delta$ 上实际出现的记录族（表非空）。表的每项均可使用同一份记录，见证点可随成员变化。有限交及有共同局部界、长度小于 $\eta$ 的交也满足 (1)。

以下证明有两个步骤。先把任意记录降到 $\eta$ 以内，再在 $C$ 中找一段能接收所有低处记录的连续枚举的像。

## 2　每个对象的全部读数都能一起降到低处

**压缩引理。** 对每个 $x<\delta$，有 $q<\eta$，使 $\mathcal R(q)=\mathcal R(x)$。还可要求 $q$ 有可数共尾度。

由[上界集合的并与稳定性](OrdinalHulls.md)，整族 $S_\beta(x)$（$\beta<\eta$）只有有限多个值，末值就是 $x$。这一步未选采样。取 $\eta\le\alpha<\delta$ 使 $j(\alpha)>S_0(x)$，仅为该 $\alpha$ 取一张满射 $s:\eta\to\alpha$。由于每个 $\eta_n$ 固定，集合

$$
T_n=j(s)\,''\eta_n=j(s\,''\eta_n)
$$

递增且并为 $j(\alpha)$。有一个 $n$ 使 $T_n$ **同时包含 $x$ 和每个 $S_\beta(x)$**。只要有限个读数各自出现过，就可取最大的首次出现下标。

令 $d$ 是 $s\,''\eta_n$ 的严格递增枚举。其序型小于 $\eta$，因为可用每个值的首次出现位置单射进 $\eta_n$。$D=j(d)$ 枚举 $T_n$，定义域 $\theta<\eta$。取 $q_0=D^{-1}(x)$。则

$$
S_\beta(x)=D(S_\beta(q_0))\qquad(\beta<\eta).
\tag{2}
$$

固定 $\beta$，令 $p=D^{-1}(S_\beta(x))$。$H_\beta$ 对 $D$ 和它在值域上的逆函数封闭，因为可在源端将 $d$ 和其逆函数补成 $\delta\to\delta$ 的函数，再用[逐点复合](EventualClosure.md)。因此 $p\in H_\beta$ 且 $p\ge q_0$，给出 $S_\beta(q_0)\le p<\theta$。反向，$D(S_\beta(q_0))$ 属于 $H_\beta$ 且至少为 $x$，于是 $S_\beta(x)\le D(S_\beta(q_0))\le D(p)=S_\beta(x)$。这证明 (2)。$D$ 无需连续，所有受检上界都属于它的值域是关键。

最后令 $q=Bq_0+\omega$，$B=\eta_0>\omega$，乘加均为序数运算。$q<\eta$，因为乘积及该和的基数都不超过 $\max(B,|q_0|,\aleph_0)<\eta$。有

$$
S_\beta(q)=
\begin{cases}
Bq_0+\omega & S_\beta(q_0)=q_0,\\
B\,S_\beta(q_0)&S_\beta(q_0)>q_0 .
\end{cases}
\tag{3}
$$

第一行由封闭性得到。第二行右侧是合格上界，若有更低的候选，取对 $B$ 的左除商就会违反 $S_\beta(q_0)$ 的最小性。对固定的 $q_0$，(3) 在所有可能的读数上严格保序，因为 $Bq_0+\omega<B(q_0+1)$。故 $\mathcal R(q)=\mathcal R(q_0)=\mathcal R(x)$，且 $\operatorname{cf}(q)=\omega$。$\square$

## 3　每个测试内有一条长度为 $\eta+1$ 的像枚举

**局部包含引理。** 对每个 $l<\delta$，存在连续严格递增 $e:\eta+1\to\delta$ 使

$$
\operatorname{ran}(j(e))\subseteq C\setminus(l+1).
\tag{4}
$$

**先确定一列高共尾度端点。** 令 $h$ 为 $C$ 的连续严格递增枚举。由[局部表示第 2 节](LocalClubCodes.md)有阈值 $t<\eta$，从该高度起 $h$ 与上界交换。按[固定端点第 4 节](FixedGaps.md)用 $h,l$ 得到辅助枚举 $d$，写 $A=\eta^\omega$。递归选严格递增的正则基数 $\tau_n<\eta$，要求 $\tau_n<j(\tau_n)$ 以及

$$
\tau_n>\max\big(\eta_n,t,\Theta(\mathcal P(t)),\Theta(V_b),\Theta(V_{\eta_0})\big).
$$

每次取满足条件的最小者，由该文第 1 节存在。令 $\rho_n=d(A\tau_n)$，$\rho_*=\sup_n\rho_n<\delta$。则

$$
l<\rho_n,\qquad
\operatorname{cf}(\rho_n)=\tau_n,\qquad
h(j(\rho_n))=j(\rho_n).
\tag{5}
$$

共尾度等式来自 $\xi\mapsto d(A\xi)$ 在 $\tau_n$ 处严格递增且连续，最后一式是固定端点公式，那里控制低高度的参数取 $t$。因 $j(\rho_n)$ 是极限序数且 $h$ 在这里连续，$C\cap j(\rho_n)$ 闭无界于 $j(\rho_n)$。另外 $j(\rho_*)=\sup_n j(\rho_n)<\delta$ 也属于 $C$。

**每一段有一张合格的源表。** 令 $l_0=l$，$l_{n+1}=\rho_n$。设 $W_n$ 是所有满足下列条件的集合 $E$ 组成的集合。

$$
E\subseteq(l_n,\rho_n),\qquad
E\text{ 在 }\rho_n\text{ 中闭无界},\qquad j(E)\subseteq C.
$$

由 $L_b(C)$ 对 $\alpha=\rho_n$ 的实例，存在 $F:V_b\to\mathcal P(\rho_n)$ 和 $y\in V_{j(b)}$，使 $j(F)(y)=C\cap j(\rho_n)$。把 $F$ 中不闭无界的输出都替换为 $\rho_n$，记作 $F'$。目标处 $y$ 的输出保持不变。对所有 $v\in V_b$ 取 $F'(v)$ 的交，再截到 $(l_n,\rho_n)$，得到 $E$。它的像包含于 $j(F')(y)$，并且 $E$ 闭无界于 $\rho_n$，故 $W_n\ne\varnothing$。

这里用到一个取交事实。若 $\operatorname{cf}(\rho)=\tau>\max(\omega,\Theta(Z))$，对已给出的、按 $Z$ 的子集编号的 $\rho$ 中闭无界集取交，结果仍闭无界。固定任一下界。若各集合在下界以上的首个更大点无界于 $\rho$，就会给出从 $Z$ 的子集到 $\tau$ 的满射，方法是将各点对应到一条给定共尾列中的第一个更大位置，再逆枚举所得到的无界位置集。因此各首点有共同的严格上界小于 $\rho$。每次取所有首点的上确界再加一，迭代可数次取极限即得交中的点。空族的交为 $\rho$。此处取 $Z=V_b$，下一步取 $Z=V_{\eta_0}$。

**不用可数选择合并各段。** 用 [Goldberg 推论 2.22](https://arxiv.org/pdf/2106.05916#page=11)在 $\eta_0$ 处取得一个命中每个 $W_n$ 的集合 $T$，它有从 $V_{\eta_0}$ 的子集出发的满射。令

$$
E_n=\bigcap(T\cap W_n).
$$

由 (5) 和前述取交事实，$E_n$ 闭无界于 $\rho_n$。$T\cap W_n$ 非空，故 $j(E_n)\subseteq C$，验证时逐个 $n$ 用其中任一成员即可。整列 $E_n$ 已由定义唯一确定。$W_n$ 的定义可用固定的集合参数 $j\restriction\mathcal P(\delta)$ 写出，无须对带类符号的公式使用初等性。

现在取

$$
E=\bigcup_{n<\omega}\big(E_n\cup\{\rho_n\}\big)\ \cup\ \{\rho_*\}.
$$

每段在相应端点以下闭合，且已补入所有端点和它们的上确界，故 $E$ 闭有界于 $\delta$。每段序型至少为 $\tau_n$，$\sup_n\tau_n=\eta$，而 $E$ 有最大元，所以 $\operatorname{otp}(E)\ge\eta+1$。由于 $j$ 固定 $\omega$ 及每个自然数，$j(E)$ 恰为对应像段和像端点的并，包含于 $C$ 且全在 $l$ 以上。取 $E$ 的前 $\eta+1$ 项作为 $e$ 即得 (4)。$\square$

这一步只构造有界的一段。没有要求同时为 $\delta$ 多个下界选出这样的 $e$，也没有得到某个长度为 $\delta$ 的闭无界集的像的尾段。

## 4　把全部低处记录放进同一个区间

取 (4) 的 $e$，令 $h_*=j(e)$，$L=h_*(\eta)+1<\delta$。对每个 $q<\eta$，$S_\beta(q)<\eta$，因为 $H_0$ 中的固定点 $\eta_n$ 在 $\eta$ 中共尾。于是

$$
S_\beta(h_*(q))=h_*(S_\beta(q)).
\tag{6}
$$

右边由封闭性是合格上界。若有更小的候选 $z$，对 $h_*$ 取向下逆运算 $\max\{i\le\eta:h_*(i)\le z\}$。连续性保证最大值存在，空集时约定为零。该运算由源端对应运算取像得到，故它把 $z$ 送到 $H_\beta$ 中一个不小于 $q$ 且严格小于 $S_\beta(q)$ 的位置，矛盾。

对给定 $x$，取第 2 节有可数共尾度的 $q$，再令 $y=h_*(q)$。由 (4) 有 $y\in C\cap(l,L)$。连续严格递增保证 $y$ 的共尾度为 $\omega$，由 (6) 和 (2)–(3) 有 $\mathcal R(y)=\mathcal R(x)$。这就证明 (1)。$\square$

## 5　解决的问题和仍需区分的条件

* 上一轮的共同记录问题已全部解决。固定任意表和采样，不会有某份实际出现的记录被任一成员的某个尾段排除。[共同记录第 1 节](CommonPatterns.md)按每份记录选择坏索引的前提不成立。
* 这也适用于仅用有限个序数、像参数和一个 $V_\eta$ 参数定义的闭无界集，见[低参数的局部表示](UnboundedPatterns.md)。对一般无界集，缺少闭性，不能直接使用第 3 节。
* **仍可单独问**一列任意给定的 $C_i$ 的交是否保留每份记录。即使每个成员都有某个满足 (4) 的有界像段，也没有给出这列成员共用的一段。若该交遗漏某份实际记录，按[局部表示第 3–6 节](LocalClubCodes.md)及本篇 (1)，必无共同局部高度界，且[对角表覆盖](CommonPatterns.md)不可能。遗漏一份记录、遗漏一个次数、次数有界是三个不同条件。
* 第三十六轮在[低层检验第 6 节](TraceReflection.md)加强了 (4)，可以同时把源枚举 $e$ 的值域限制在任意指定的源闭无界集之内。[共尾拼表定理](CofinalTables.md)另给出可数交的一种充分条件。
* 机器验证范围见[抽象次序证明](../05_Lean形式化/RecordTransfer.lean)及[本轮总结](Round35Summary.md)。
