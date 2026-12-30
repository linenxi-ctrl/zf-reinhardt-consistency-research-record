# 第 48 轮　分层求值像的连续性与共尾映射的参数

2026-12-29　[方向 P、AE1](../work/48_directions.md) · [第 45 轮分层定义](SeedCardinality.md) · [共尾种子](CofinalMeasures48.md)

## 1　公理与范围

**状态。** 完整 $T_{\rm set}^j$ 上的必要条件，未得到整个极限序型的低参数定义。使用 ZF、含 $j$ 的分离替代、纯初等性、指定层的 $\Theta$ 界及命中引理、[回读的高共尾度计算](SeedRecovery48.md)和首个缺口判据。不使用 AC、DC、可数选择或商截面。只对单个给定参数或已给出的表进行运算。

把指定序列 $\eta_n$ 取到 $\kappa_1$ 以上的尾段，记为 $\nu_n$。令
$$
H_n=\{j(f)(v):f:\nu_n\to M,\ v<\nu_n\}\cap C,\quad
t_n=\operatorname{otp}(H_n),\quad
e_n:t_n\to H_n
$$
为唯一递增枚举。第 45 轮已得 $H_n\subseteq H_{n+1}\subseteq s$，$\bigcup_n H_n=s$，$t_n<s$。每个 $H_n$ 含共尾的 $L_\beta$，所以 $\operatorname{cf}(t_n)=\theta=\operatorname{cf}(s)$。本轮已证 $\theta=r_\gamma\ge R$。对 $n\le m$ 令 $p_{nm}=e_m^{-1}\circ e_n$。这些是严格递增共尾映射。$t_n$ 和任一单独的 $p_{nm}$ 都能由允许参数定义：用 $d_m=j\restriction V_{\nu_m+\omega}$ 判断两种表的比较及低于 $C$ 的标记，再用唯一序秩转译。这里不需要 $e_n$ 本身是允许参数。

## 2　固定高共尾度的序数已有一张允许的共尾映射

**引理。** 若 $x<s$，$\tau=\operatorname{cf}(x)\ge\delta$，则有一张严格递增、连续、共尾的 $h:\tau\to x$ 可用[点判据](SeedHOD.md)允许的参数定义。

取一个 $n$ 及 $f:\nu_n\to M,\ v<\nu_n$，使 $j(f)(v)=x$。令 $d(i)=\operatorname{cf}(f(i))$，并仅在 $d(i)\ge\delta$ 时求递增共尾列，在其余位置用占位符。取 $\eta_m>\nu_n$，用命中引理取一份 $V_{\eta_m}$ 子集编号的表，命中每个所需的共尾列集合。逐 $i$ 逐位置取本行合格输出值的上确界。每个上确界仍低于 $f(i)$，因为该点的共尾度不小于 $\delta>\Theta(V_{\eta_m})$。所得每行单调不减且共尾。可按长度 $d(i)$ 递归，在后继位置取严格超越先前值和当时要求的最小序数，非零极限位置取前段之并，零处可取零。由 $d(i)=\operatorname{cf}(f(i))$ 且 $f(i)$ 为极限，全程留在 $f(i)$ 内，得到连续严格递增的表 $G(i)$。无效行填空集。由 $j(d)(v)=\tau$，$h=j(G)(v)$ 有所需性质。$j(G)$ 和 $v$ 允许，未使用参数 $s$。

特别地，可取一张这样的 $h:\theta\to\chi_\beta$，也可分别求得 $\theta\to t_n$ 的映射。不能直接把引理应用于 $x=s$。

## 3　高共尾度处的内部连续性和外部闭合性

**命题 1。** 对非零极限 $\xi<t_n$，
$$
\operatorname{cf}(\xi)\ge\delta\quad\Longleftrightarrow\quad
\operatorname{cf}(e_n(\xi))\ge\delta .
$$
此时两个共尾度相等，且 $e_n$ 在 $\xi$ 连续。因而
$$
\begin{aligned}
y<s,\quad\operatorname{cf}(y)\ge\delta
\quad\Longrightarrow\quad
y\in H_n\ \Longleftrightarrow\ \sup(H_n\cap y)=y .
\end{aligned} \tag{1}
$$
每个 $p_{nm}$ 在共尾度不小于 $\delta$ 的位置也连续且保该共尾度。

**证明。** 对 $y=e_n(\xi)$ 取 $f,v$ 使 $y=j(f)(v)$。$H_n$ 对后继及非零后继的前驱封闭，因 $M$ 为极限且只须在一张表上逐点运算。故 $y$ 是非零极限。若 $d=\operatorname{cf}(y)\ge\delta$，在 §2 中对这个 $f,v$ 得 $j(G)(v)$。若 $d=\delta$，则 $j\,''\delta$ 在 $\delta$ 共尾。若 $d>\delta$，则 $d=r_b< C$，$b<\beta$，故 $L_b$ 在 $d$ 共尾。两种情形都已有一族用长度 $\le\nu_n$ 的表和低于 $\nu_n$ 的下标求得的输入，且这些输入在 $d$ 共尾。把它们与 $v$ 配对，逐个代入 $j(G)(v)$，即可得 $H_n\cap y$ 共尾。配对可用 $\nu_n$ 上固定的序数配对，其取像仍编码所有目标输入。源端无效输入填零。于是 $\operatorname{cf}(\xi)=d$，且有连续性。

反过来，若 $\operatorname{cf}(y)<\delta$，则该共尾度小于 $\eta$，因为 $\eta$ 是奇异初始序数。取一个 $\eta_m>\nu_n,\operatorname{cf}(y)$。在 $i<\nu_n$ 且 $f(i)$ 为非零极限、$\operatorname{cf}(f(i))<\eta_m$ 的行上，用一次更高固定层 $V_{\eta_k}$ 的命中表命中这些共尾列。把本行所有合格列的值域取并，输入为表位置和小于 $\eta_m$ 的位置，故该并的序型小于 $\eta$。用递增枚举和补零形成各行域为 $\eta$ 的共尾映射 $G(i)$。在 $v$ 处取像后得到从 $\eta$ 到 $y$ 的共尾映射。

这里有一个额外问题。$t<\eta$ 的任意输入未必小于 $\nu_n$，所以不能直接说 $j(G)(v)(t)\in H_n$。但每个 $z=j(g)(w)\in H_n\cap y$ 在这张共尾映射中都有一个最小的严格越过下标 $t_z<\eta$。这个下标由 $j(G),j(g),v,w$ 纯定义，故本身有同层的表表示。用它再求值，$j(G)(v)(t_z)$ 也在 $H_n\cap y$。因此保留所有能这样得到的下标，并按其本身的良序枚举，可得一个大小至多 $\eta$ 的共尾子集。$\operatorname{cf}(\xi)<\delta$。没有选择 $z$ 的代表列。

若右侧闭合条件成立，则 $\xi=\operatorname{otp}(H_n\cap y)<t_n$，因 $H_n$ 在 $s$ 共尾且 $y<s$。$\operatorname{cf}(\xi)=\operatorname{cf}(y)\ge\delta$，由连续性 $e_n(\xi)=y$，得 (1)。对 $p_{nm}$，把 $y$ 同时放入两层并用 $e_m\circ p_{nm}=e_n$ 即得。$\square$

## 4　共尾推前只能读出哪些信息

对 $x$ 的共尾度为 $\theta$ 时，记 $Z_x=\{A\subseteq x:\sup j\,''x\in j(A)\}$。由[共尾种子 §4–5](CofinalMeasures48.md)，$Z_x$ 是任一从 $\theta$ 到 $x$ 的连续严格递增共尾映射对 $Z_\theta$ 的推前。$Z_x$ 集中于共尾度大于 $\delta$ 的点，因为 $\operatorname{cf}(\sup j\,''x)=\theta>j(\delta)$。若 $p:x\to x'$ 严格递增共尾且在共尾度至少 $\delta$ 处连续，则
$$
j(p)(\sup j\,''x)=\sup j\,''x',\qquad p_* Z_x=Z_{x'} .
$$
事实上 $j(p)$ 在 $\sup j\,''x$ 连续，且 $j\,''x$ 在此共尾。于是
$$
(p_{nm})_* Z_{t_n}=Z_{t_m},\qquad
(e_n)_* Z_{t_n}=Z_s,\qquad
(\ell_\beta)_* Z_{\chi_\beta}=Z_s. \tag{2}
$$
最后一式用[回读定理 §3](SeedRecovery48.md)的高共尾度连续性，$s$ 作为值域上界。对 §2 的 $h:\theta\to\chi_\beta$ 有 $(\ell_\beta\circ h)_*Z_\theta=Z_s$。这给出共尾映射在测度上的统一比较，却没有给出坐标上从较小宽度到较大宽度的变换。

**未决。** 单张 $p_{nm}$ 的可定义性没有产生包含全部 $p_{nm}$ 的一个允许参数。推前测度甚至不区分同一对序数间的不同连续共尾映射。不能从 (2) 还原所有像点，也不能据此将无界多个位置的代表同时取出。
