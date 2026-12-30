# 第 49 轮　公共闭点的下一点与完整函数商的上界

2026-12-29　[方向 B、D、F](../work/49_directions.md) · [见证引理](ClubWitness49.md) · [商良基性](CanonicalLift48.md) · [正则乘积](CofinalitySpectrum48.md)

## 1　输入与状态

**下列命题是完整目标在指定层的必要条件。** 用 $T_{\rm set}^j$ 的 ZF、含 $j$ 的分离替代、临界点与带集合参数的纯公式初等性。另用此前从该理论取得的指定层、低秩命中、首个缺口、像分量及其函数商良基性。不用 AC、DC、可数选择、商截面、一般超积初等性或未给定的后继正则性。没有在 $H_1$ 中重新推导这些输入。

记 $\kappa_1=j(\kappa)$，$\kappa_2=j(\kappa_1)$，$r_i$ 从零起枚举 $\delta=\eta^+$ 以上的正则基数。$M=\sup_{i<\kappa}r_i$，$R=r_\kappa$，$C=r_\beta=|s|^+$，$\operatorname{cf}(s)=\theta=r_\gamma$。有
$$
\kappa\le\gamma<\beta<\kappa_1,\qquad R<\chi_\beta<s<C<j(M).
$$
$s$ 是 $j(M)$ 中首个无短支撑点。沿用[见证引理](ClubWitness49.md)的允许参数、$E_y$、$N=E_s$、公共闭集 $D_0$ 和允许函数值集 $J_y$。本文将 $y<s$ 时的 $E_y$ 定为 $C$ 上 $y$ 处主超滤子。仅 $y\ge s$ 时使用均匀性。

## 2　允许序数及一个总能定义的上界

用符号 $\mathcal O$ 指有序数输入表示的序数，即形如 $j(F)(u)$，其中 $F$ 是非零序数 $\nu<\eta$ 上的序数值函数，$u<j(\nu)$。在任一给定序数界以下，这些对象构成集合。具体地取常数界 $B$ 足够大令 $j(B)$ 超过所需范围，源端超界值改为零，按所有 $F:\nu\to B$ 及一张集合限制图分离即可。

**引理 1。** 一个序数允许当且仅当它在 $\mathcal O$ 中。因而对每个 $\alpha$ 可用
$$
p(\alpha)=\operatorname{otp}(\mathcal O\cap\alpha)
$$
作外部的序数比较。$p$ 在 $\mathcal O$ 上严格递增。

正向把给定的有限多个像参数和低参数改写成一张 $G:V_{\eta_n}\to B$ 的像的某个值，正如[点判据 §1](SeedHOD.md)。$\operatorname{ran}(G)$ 是序数集，序型小于 $\Theta(V_{\eta_n})<\eta$。取源端值域的递增枚举，像枚举覆盖该目标值，故有序数输入。反向是直接求值。若 $\alpha<\alpha'$ 都在 $\mathcal O$ 中，则 $\alpha$ 自身给出严格增加。这里没有说 $p$ 这张图允许，也没有说任意允许集合都有序数输入。

**引理 2。** 若 $a\in\mathcal O$ 为非零极限序数，令 $\tau=\operatorname{cf}(a)$，则
$$
 \operatorname{cf}(p(a))=\operatorname{cf}(p(\tau)).
 \tag{1}
$$
$\tau\in\mathcal O$ 由唯一运算给出。由[见证引理 1](ClubWitness49.md)有一张允许的严格递增共尾映射 $f:\tau\to a$。对 $t\in\mathcal O\cap\tau$，有 $f(t)\in\mathcal O\cap a$。对 $z\in\mathcal O\cap a$，使 $z<f(t)$ 的最小下标也是允许序数，于是 $f\,''(\mathcal O\cap\tau)$ 在 $\mathcal O\cap a$ 中共尾。取两边的递增枚举得 (1)。证明只对一份 $a$ 取一张 $f$，且 $f$ 仅须允许。

**定理 3。** 存在唯一 $Q\in\mathcal O$ 满足 $p(Q)=C$，并且
$$
  C<Q\le j(C),\qquad Q\text{ 是正则基数}.
  \tag{2}
$$

因 $j\,''(C+1)\subseteq\mathcal O\cap(j(C)+1)$，该有序集至少有 $C+1$ 项，取从零计第 $C$ 项。由 $p(C)=s<C$ 和 $C\in\mathcal O$ 得严格下界。若 $Q$ 为后继，则前驱允许，$p(Q)$ 为后继，矛盾。若 $\tau=\operatorname{cf}(Q)<Q$，则 $\tau\in\mathcal O$，所以 $p(\tau)<C$，与 (1) 及 $C$ 正则冲突。于是 $\operatorname{cf}(Q)=Q$。此处 $Q$ 是**单个序数**，不依赖是否有无界的 $J_y$。

## 3　完整函数商与实际求值

记
$$
 \Lambda_y=\operatorname{otp}({}^C C/E_y),\qquad
 q_y:{}^C C\longrightarrow\Lambda_y
$$
为按模 $E_y$ 严格次序算得的序型和秩函数。此处用[商良基性](CanonicalLift48.md) §5，主超滤子时直接求值。$C,E_y$ 有序数输入，因而 $\Lambda_y\in\mathcal O$。

**定理 4。** 有唯一的序同构
$$
    J_y\longrightarrow\mathcal O\cap\Lambda_y,\qquad
    g(y)\longmapsto q_y(g)\quad(g:C\to C\text{ 允许}).
    \tag{3}
$$
因此对全部 $y<C$，
$$
 \boxed{\quad \operatorname{otp}(J_y)=p(\Lambda_y),\quad
 C\le\Lambda_y\le Q,\quad
 \sup J_y=C\iff\Lambda_y=Q.\quad} \tag{4}
$$

对两张允许函数，相等及严格比较集合均允许，点判据正给出保序、反映次序及良定义。秩由允许参数唯一确定，所以属于 $\mathcal O$。反之对一个 $\xi\in\mathcal O\cap\Lambda_y$，参数 $(C,E_y,\xi)$ 有序数输入，纯公式“存在一张函数，其商秩为 $\xi$”有见证。见证引理给出一个允许见证，因此 (3) 满。也可以只定义关系 $(\xi,t)$ 为有允许函数使 $q_y(g)=\xi,\ g(y)=t$，它是单值的。没有构造 $\xi\mapsto g_\xi$。$C$ 个常值函数给下界，$J_y\subseteq C$ 给 $p(\Lambda_y)\le C$，用 (2) 和严格单调性得上界。最后用 $C$ 正则将无界与序型等于 $C$ 互换。

$y<s$ 时 $J_y=s$ 且 $\Lambda_y=C$。$y\ge s$ 时，常值之后还有恒等函数的类，因为 $E_y$ 均匀，故 $\Lambda_y>C$。这核对了下端的边界。

## 4　若公共闭集有界，最大点之后全部商序型相同

令 $u(y)=\sup J_y$。有精确的下一点公式
$$
 u(y)=\min\big((D_0\setminus(y+1))\cup\{C\}\big). \tag{5}
$$
确实，$J_y$ 含 $y$ 且对后继封闭，故无最大值。若 $t\in D_0$ 且 $t>y$，则任一允许函数的闭合点集包含 $t$，所以 $u(y)\le t$。反过来，若 $u(y)<C$，任取允许闭无界 $D$，函数 $g_D(x)=\min(D\setminus(x+1))$ 允许。对每个 $x\in J_y$，由复合封闭，有 $x<g_D(x)\in J_y\cap D$。故 $u(y)\in D$，证明 (5)。这里不需要同时枚举闭无界集。

从而恰有下列两种可能。

* $D_0$ 无界。每个 $\Lambda_y<Q$，且 $\{y\ge s:E_y=N\}\in N$。
* $D_0$ 有界。由非空及闭性可取 $z=\max D_0$，并有
  $$
   \{y<C:\Lambda_y=Q\}=[z,C),\qquad
   E_z\text{ 包含全部闭无界集}. \tag{6}
  $$
  这里 $z$ 可以等于 $s$。若 $z>s$，则 $\Lambda_s<Q$。尚无理由说最后点一定在 $S_\theta^C$。

这比只说“某一点无界”多出整个尾段。第一项的测度断言及第二项的闭无界检验用[见证引理的定理 2 和 §4](ClubWitness49.md)。

## 5　把 $Q$ 放回正则乘积

由 (2)，有唯一 $\beta<b\le j(\beta)<\kappa_2$ 满足 $Q=r_b$。对任意 $c<\kappa_2$ 定义
$$
 P^{(1)}=\prod_{i<\kappa_1}r_i,\quad
 U^{(1)}_c=\{A\subseteq\kappa_1:c\in j(A)\},\quad
 L^{(1)}_c=\{j(f)(c):f\in P^{(1)}\},\quad
 \chi^{(1)}_c=\operatorname{otp}(L^{(1)}_c).
$$
使用的仍是原来的 $j$，没有把它换成 $k=j(j\restriction V_L)$。$\kappa_1<\eta$，故 $L^{(1)}_c\subseteq\mathcal O\cap r_c$。它在该集合中共尾。给定 $x\in\mathcal O\cap r_c$，取一张表表示它，记源端值域为 $A$，则 $|A|<\eta$ 且 $x\in j(A)$。取 $f(i)=\sup\{v+1:v\in A\cap r_i\}$，正则性给 $f\in P^{(1)}$，且 $x<j(f)(c)$。这可同时用于单个 $\kappa$ 长乘积及其适用的 $c<\kappa_1$。

因 $\mathcal O\cap Q$ 的序型为正则的 $C$，在其中共尾的子集序型也等于 $C$。若 $c<b$，则 $p(r_c)<C$。于是
$$
 \boxed{\quad b=\min\{c<\kappa_2:\chi^{(1)}_c\ge C\},\qquad
 \chi^{(1)}_b=C.\quad} \tag{7}
$$
若 $b<\kappa_1$，在 $c=b$ 处短、长两种乘积求值像相同，按限制或补零即可。因此这时还有
$$
 \chi_b=C,\qquad d(b)=\beta,\qquad \chi_b<r_b .
 \tag{8}
$$
若 $b\ge\kappa_1$，(8) 中的旧符号在 $b$ 处没有定义。

一个可单独检验的限制是 $b\ge\kappa_1$ 且 $b=j(a)$ 时必有 $a=\beta$。此时 $a\le\beta<\kappa_1$，$U^{(1)}_b$ 是 $a$ 处主超滤子，所以 $\chi^{(1)}_b=r_a$，由 (7) 即得。

## 6　利用第二嵌入排除一种组合

取足够高的固定极限秩段，令 $k=j(j\restriction V_L)$。由纯公式初等性在集合满足关系上的应用，$k$ 是该秩段的初等自嵌入，固定 $C,\delta$ 及每个 $r_a$（$a<\kappa_1$），并有 $k(j(M))=j(j(M))>j(C)$。故
$$
 \exists y<C\ (k(E_y)=E_y\ \land\ \Lambda_y=Q)
 \quad\Longrightarrow\quad Q<j(M).
 \tag{9}
$$
确实，足够高的段能正确形成全部相关函数商、秩图和所涉序数，固定 $C,E_y$ 必固定 $\Lambda_y$。而 $[j(M),j(C)]$ 中的序数一律被 $k$ 移到 $j(C)$ 以上。

若 (6) 成立且 $k(\operatorname{cf}(z))=\operatorname{cf}(z)$，则 (9) 适用。在 $k\restriction C$ 的闭合点且共尾度为 $\operatorname{cf}(z)$ 处，$k$ 固定该点。该层由允许参数定义，因为共尾度是小于 $C$ 的正则基数，从而小于 $s$。由点判据，$E_z$ 集中于此层。$k(E_z)$ 也含此层及一切闭无界集。故两者都有同一固定点大集，逐个 $A\subseteq C$ 比较 $A$ 与 $k(A)$ 即得 $k(E_z)=E_z$。特别地，若 $z=s$，或 $\operatorname{cf}(z)\ge\delta$，或 $\operatorname{cf}(z)<\kappa_1$，必有 (8)。取 $y=s$ 而不假设 (6)，也有 $\Lambda_s<j(M)$，因为 $k(N)=N$ 且 $\Lambda_s\le j(C)$。

**尚未证明。** (7) 不蕴含有任一 $E_y$ 达到 $Q$。若 $Q\ge j(M)$ 且 (6) 成立，当时只能推出 $\kappa_1\le\operatorname{cf}(z)<\eta$ 且该共尾度被 $k$ 移动。不能用 $N$ 几乎处处的共尾度代替这个单点的共尾度。没有从 (8) 或 (9) 排除 $\beta>\kappa$。

## 7　相邻点的共尾度有统一下界

[方向 H](../work/49_directions.md)。除前文外，只用[长度 $\eta$ 的命中](SmallProjection.md)与[小支撑合并的构造](ShortSupportLift.md)。这是完整目标的必要条件，不附加选择。

**命题 5。** 对每个 $y<C$，有
$$
 \operatorname{cf}(\Lambda_y)\ge\delta,\qquad
 \operatorname{cf}(u(y))=\operatorname{cf}(p(\Lambda_y))\ge\delta .
 \tag{10}
$$

$\Lambda_y$ 无末项，因为逐点取后继仍是 $C$ 值函数。若其共尾度小于 $\delta=\eta^+$，取一张长度至多 $\eta$ 的共尾秩表，对其各秩的非空函数纤维取一张域包含于 $V_\eta$ 的命中表。对每个 $x<C$，表中全部合格函数在 $x$ 处的后继值组成序型 $<\Theta(V_\eta)=\delta$ 的集合。由 $C$ 正则，该集合的上确界小于 $C$。按 $x$ 排成的函数在每一个位置都严格超过每个被命中的函数，商秩就严格超过共尾秩表，矛盾。

令 $\tau=\operatorname{cf}(\Lambda_y)\in\mathcal O$。若 $p(\tau)$ 的共尾度小于 $\delta$，取大小至多 $\eta$、在 $\mathcal O\cap\tau$ 内共尾的子集 $B$。取足够大序数 $X$ 使 $\tau<j(X)$。每个 $t\in B$ 在 $X$ 上有一个大小小于 $\eta$ 的支撑，因可将序数输入表示的源表越界项改为零再取值域。按 $B$ 的一份至多 $\eta$ 长枚举用命中表，合并所有输出支撑，得到 $A\subseteq X$、$|A|\le\eta$ 且 $B\subseteq j(A)$。合并只用序数集的唯一递增枚举及 $\Theta(V_\eta)=\delta$。于是
$$
 \sup\{t+1:t\in j(A)\cap\tau\}<\tau
$$
是允许序数，严格超过 $B$ 的每项，违反共尾性。此处用 $\tau\ge\delta$ 正则、$|j(A)|\le\eta$，并没有把 $\eta$ 大小的支撑改成小于 $\eta$。由 (1)、(3) 和 $J_y$ 无末项得 (10)。

因此每个在 $D_0$ 中有紧邻前驱的点，其共尾度至少为 $\delta$。最小点 $s$ 也有此性质。结合 (9) 有更窄的例外范围
$$
 \begin{aligned}
 Q\ge j(M),\quad D_0\text{ 有界}
 \quad\Longrightarrow\quad&
 z=\max D_0\text{ 是 }D_0\text{ 的真极限点},\\
 &\kappa_1\le\operatorname{cf}(z)<\eta,\qquad
 k(\operatorname{cf}(z))>\operatorname{cf}(z).
 \end{aligned} \tag{11}
$$
没有把“每个相邻区间的右端共尾度高”扩展到极限点。闭集的极限点可以有小共尾度。
