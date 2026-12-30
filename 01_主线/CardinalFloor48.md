# 第 48 轮　良序限制给出的后继基数下界

2026-12-29　[方向 K、L](../work/48_directions.md) · [回读定理](SeedRecovery48.md) · [上游记号](SingularSeedRank.md)

## 1　公理和适用范围

**已证。** 第 2 节仅用 ZF 加给定的正则列和含全部尾段的良序商。第 3–4 节在完整 $T_{\rm set}^j$ 的指定层上用纯初等性、含 $j$ 的分离与替代以及第 45 轮判据。最后的高共尾度下界沿用指定层的外部输入。全篇不用 AC、DC、可数选择、商截面或未证明的后继正则性。结论在两支通用，涉及 $\beta=\kappa$ 的限制来自独立的良序码引理。

设 $\kappa$ 为无限极限初始序数，$\langle r_i:i<\kappa\rangle$ 是严格递增的正则基数列，$\kappa<r_0$，
$$
M=\sup_{i<\kappa}r_i,\qquad m_i=\sup_{v<i}r_v,\qquad P=\prod_{i<\kappa}r_i .
$$
$M$ 是极限基数。每个 $m_i$ 均为基数，允许 $m_0=0$。由 $i<r_i$ 和正则性，$m_i<r_i$。

## 2　只对一份良序码取所有初段

**命题 1。** 若 $D$ 是 $\kappa$ 上含全部尾段的超滤子，$P/D$ 为良序，则
$$
\boxed{\qquad M^+\le\operatorname{otp}(P/D).\qquad}
\tag{1}
$$

**证明。** 任取 $\zeta<M^+$。由良序基数的定义，存在 $A\subseteq M$ 及 $A$ 上序型为 $\zeta$ 的严格良序 $\prec$。固定这一份码。对每个 $x\in A$ 定义
$$
f_x(i)=\operatorname{otp}\big(\{t\in A\cap m_i:t\prec x\},\prec\big).
$$
每个右侧的良序域均含于 $m_i$，序型 $<m_i^+\le r_i$，因此 $f_x\in P$。若 $x\prec y$，则在 $m_i>x$ 的尾段上，$x$ 本身出现在 $y$ 的前段中，$x$ 的前段是其严格初段。故 $[f_x]_D<[f_y]_D$。这就把 $\zeta$ 序嵌入 $P/D$。任意 $\zeta<M^+$ 均可如此处理，$M^+$ 为极限序数，得 (1)。$\square$

对每个 $\zeta$ 各取一次良序码足够。没有从 $\zeta\mapsto$ 所有良序码取截面。它也没有建立 $M^+$ 个实际函数的单射。即使 $M^+$ 奇异，以上逐界论证仍然成立。

## 3　首次下降的两个后果

回到原指定层，以 $U_b=\{A\subseteq\kappa:b\in j(A)\}$，$\kappa\le b<\kappa_1$。因较低下标固定，$U_b$ 含全部尾段。由种子求值得良序，故
$$
M^+\le\chi_b\le r_b\qquad(\kappa\le b<\kappa_1).
\tag{2}
$$
记 $R=r_\kappa$，即 $M$ 以上首个正则基数。于是
$$
\boxed{\quad M^+\text{ 正则}\quad\Longrightarrow\quad
M^+=R=\chi_\kappa\quad\Longrightarrow\quad \beta>\kappa .\quad}
\tag{3}
$$
第二个箭头用第 47 轮二分。不能反向从 $\chi_\kappa=R$ 断言 $R=M^+$。若 $\beta=\kappa$，则 $M^+\le\chi_\kappa<R$，从而 $M^+$ 必奇异。

**更精确的秩等式。** 若 $R>M^+$，令 $p(i)=m_i^+$。允许作为取像前的集合函数，初始行按通常有限基数后继处理。将 $p(i)\ge r_i$ 的位置改成零，记新表为 $p'$。因为 $j(\vec m)(\kappa)=M$，有 $j(p)(\kappa)=M^+<R$，故 $p'=_{U_\kappa}p$。命题 1 的每个 $f_x$ 在同一个大集上严格低于 $p'$，所以
$$
M^+\le q_\kappa(p')\le j(p')(\kappa)=M^+ .
$$
即 $q_\kappa(p')=M^+$，且 $\ell_\kappa(M^+)=M^+$。特别地，
$$
\begin{array}{ll}
R=M^+ &\Longrightarrow\quad \chi_\kappa=M^+,\\
R>M^+ &\Longrightarrow\quad M^+<\chi_\kappa\le R .
\end{array}
\tag{4}
$$
在第二种情形，$M^+$ 是实际的商秩，未给出整个商的长度。

## 4　若 $M^+$ 奇异，可以读出哪一层

在项目所用 $\eta=\sup_n\eta_n$ 上，每个 $\eta_n$ 是 almost supercompact。由 [Goldberg 推论 2.18](https://arxiv.org/html/2106.05916v3) 在这些 $\eta_n$ 处的后继共尾度下界，$\operatorname{cf}(M^+)\ge\eta_n$ 对每个 $n$ 成立。该共尾度正则，不能等于奇异的 $\eta$。若 $R>M^+$，则
$$
\delta\le\tau:=\operatorname{cf}(M^+)<M .
$$
最后的严格界因 $M$ 是奇异基数，$\tau<M^+$ 为正则基数。故 $\tau=\delta$ 或 $\tau=r_\nu$（$\nu<\kappa$），从而 $j(\tau)=\tau$。由 $j(\vec m)(\kappa)=M$，在 $U_\kappa$ 大集上同时有
$$
m_i^+<r_i,\qquad \operatorname{cf}(m_i^+)=\tau .
\tag{5}
$$
[临界商命题 1](QuotientCofinality48.md) 用于真初段 $M^+<\chi_\kappa$，甚至给出一张长度 $\tau$ 的实际函数表，商秩严格低于 $M^+$ 且在其中共尾。此句只需“所有秩严格低于上端”，表本身允许重复。它没有给出一族把这些商秩同时编码为 $M$ 上良序的函数。若能给出那样的编码，按每个码的唯一秩映射汇合，会得到 $\tau\times M$ 到 $M^+$ 的部分满射，违背 $|\tau\times M|=M$。所以即使取到了这个真初段的实际函数表，也不能直接从函数表读出整列良序码。

本篇没有从 $\eta_n$ 的反射输入推出 $M$ 自身 almost supercompact，也没有从 (5) 推出矛盾。
