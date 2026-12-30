# 首个缺口在外部不是基数，右端点是可测后继

第四十五轮　2026-12-29　[乘积判据](SingularSeedRank.md) · [参数判据](SeedHOD.md) · [审计](../04_审计/Round45Audit.md)

**定理。** 沿用 $\Gamma=M$、$s=\min(j(M)\setminus H)$、$C=r_\beta$。在 $V$ 中记 $\rho=|s|$，则
$$
M\le\rho<s<C=\rho^+ .
$$
$C$ 可测。对第 43 轮最小索引的分解，$W$ 几乎所有 $c_i$ 都是可测后继基数，且它们在 $M$ 中共尾。

这里“不是基数”指 $s$ 在外部 $V$ 不是初始序数。[第 43 轮](SeedHOD.md)所说的强不可达性在允许的相对 HOD 中计算，二者不冲突。

## 1　逐层恢复求值像的序型

记 $\nu_n=\eta_n$，只取 $\nu_n>\kappa_1=j(\kappa)$ 的尾段。为方便下标从零起算，可将这个给定的尾段重编。固定点列本身是像参数，因为各项均固定且索引是 $\omega$。由[首个缺口定理](FirstUnsupportedSeed.md)，$H\cap C=s$、$\operatorname{cf}(s)\ge\delta$。以下使用[参数判据 §1](SeedHOD.md)的两个结论。允许参数为有限多个像集合、$V_\eta$ 中的元素及小于 $s$ 的序数。

1. 若小于 $C$ 的序数可由允许参数唯一定义，则它小于 $s$。
2. 对由允许参数定义的 $B\subseteq C$，有 $s\in B\iff B\in N$，其中 $N$ 是 $C$ 上的正规非主 $C$ 完备测度。

定义
$$
H_n=\{j(f)(v): f:\nu_n\to M,\ v<\nu_n\}\cap C,\qquad
t_n=\operatorname{otp}(H_n).
$$
把较短函数延长并补零得 $H_n\subseteq H_{n+1}$。每个函数值域都是短支撑。反过来，把任一非空短支撑按递增次序枚举，枚举长度小于 $\eta$，故可以在某个 $\nu_n$ 内补齐。取像后，原枚举长度的像仍小于 $\nu_n$。于是
$$
\bigcup_{n<\omega} H_n=s .
\tag{1}
$$

**只给定低秩参数如何算 $t_n$。** 固定 $n$，令 $T_n$ 为全部二元组 $(f,v)$，其中 $f:\nu_n\to M$、$v<\nu_n$。在源端定义
$$
B_{fg}=\{(x,y)\in\nu_n^2:f(x)<g(y)\}.
$$
$B_{fg}\in V_{\nu_n+\omega}$，不一定在 $V_{\nu_n}$。因此使用以下留有秩余量的集合参数
$$
d_n=j\restriction V_{\nu_n+\omega}\in V_\eta .
$$
对两个项定义 $(f,v)\prec_n(g,w)$ 当且仅当 $(v,w)\in d_n(B_{fg})$。其真值恰为 $j(f)(v)<j(g)(w)$。两向均不严格即为等价。

将 $\vec r=\langle r_\alpha:\alpha<\kappa\rangle$ 补零延长为 $r^*_n:\nu_n\to M$。标记项 $(r^*_n,\beta)$ 的求值为 $j(\vec r)(\beta)=C$。故把严格低于标记的项按等价关系取商，其序型就是 $t_n$。这是集合上的良序计算，无需选择代表。因 $j(\nu_n+\omega)=\nu_n+\omega$ 且 $\nu_n+\omega+\omega<\eta$，图 $d_n$ 确在 $V_\eta$。公式只需 $d_n,\nu_n,\delta,\kappa,\beta$，其中 $M,\vec r$ 从 $\delta,\kappa$ 纯定义。$\beta<\kappa_1<\eta$。不需要知道整张 $j$ 或 $H_n$ 的实际枚举。

因 $H_n\subseteq s$，有 $t_n\le s<C$。对 $t_n$ 使用参数判据，得到
$$
t_n<s \quad(n<\omega).
\tag{2}
$$
也可用[乘积判据](SingularSeedRank.md)核查每层的共尾性。将 $P$ 中的函数补零至 $\nu_n$ 并在 $\beta$ 处求值，得到同一个共尾集 $L_\beta\subseteq H_n$。因此 $\operatorname{cf}(t_n)=\operatorname{cf}(s)$。

## 2　由序型界得到基数结论

由 (2) 和 $\operatorname{cf}(s)>\omega$，有
$$
t=\sup_{n<\omega}(t_n+1)<s.
$$
对 $y<s$ 令 $n(y)=\min\{n:y\in H_n\}$。映射
$$
y\longmapsto
\bigl(n(y),\operatorname{otp}(H_{n(y)}\cap y)\bigr)
$$
是从 $s$ 到 $\omega\times t$ 的单射。$t$ 无限，故 $|s|\le |t|$，又 $t<s$，得 $|s|=|t|<s$。只在已经良序的集合上使用无限基数的有限乘法。没有把可数个交错子序的序型相加。

现在 $\rho=|s|<s$ 已是允许的序数参数。$C$ 是大于 $s$ 的初始序数，所以 $s<\rho^+\le C$。若 $\rho^+<C$，它由 $\rho$ 纯定义，参数判据会给出 $\rho^+<s$，矛盾。故
$$
\boxed{C=\rho^+.}
$$
这里只判定这个后继的正则性和可测性，依据均为第 43 轮对 $C$ 的证明。

## 3　传回各纤维

在[纤维记号](SingularSeedRank.md)下 $C=j(\vec c)(u)$，$W$ 由 $u$ 导出。对“该基数是后继基数”的纯公式取像，得到
$$
\{i:c_i\text{ 是后继基数}\}\in W .
$$
与有效行集相交，在这些行唯一地写 $c_i=\rho_i^+$，其余处补零。于是 $j(\vec\rho)(u)=\rho$。因 $s\in[\rho,C)$，在 $s$ 处读回 $x\ge\rho_{\pi(x)}$，再由分解知 $D_i$ 几乎处处集中于 $[\rho_i,c_i)$。这些点的基数都是 $\rho_i$。由[第 43 轮的共尾性](SupportThreshold.md)，每个 $W$ 大集的有效行里都有共尾于 $M$ 的可测后继基数。对任何给定的 $\zeta<M$，取 $\zeta^+<M$，在 $c_i>\zeta^+$ 的大集上 $\rho_i>\zeta$。

特别地，在 $V$ 中可列出长度为 $\kappa$ 的严格递增共尾列及相应正规测度。沿 $\alpha<\kappa$ 递归取最小的有效行号，使 $c_i$ 高于 $r_\alpha$ 与此前各 $c_i$ 的上确界。上确界小于 $M$ 用 $\operatorname{cf}(M)=\kappa$。测度取自已给的同一列 $\vec D$，不需逐基数寻找新的测度。

## 4　整列参数恰好多用一层

给定 $d=j\restriction V_\eta$。其图是 $V_\eta$ 的子集，故 $d\in V_{\eta+1}$。对全部 $n$ 的项加上层号，比较 $(n,f,v)$ 与 $(m,g,w)$ 时使用
$$
B^{nm}_{fg}=\{(x,y)\in\nu_n\times\nu_m:f(x)<g(y)\}\in V_\eta .
$$
在 $d(B^{nm}_{fg})$ 处测试 $(v,w)$。以第零层的 $(r^*_0,\beta)$ 作同一标记，取严格低于它的等价类良序，序型由 (1) 恰为 $s$。这个计算只用一个 $V_{\eta+1}$ 参数及原来允许的参数。若只准 $V_\eta$ 参数，即使加上原来允许的有限个像参数及小序数，也不能定义 $s$，否则违反序数判据。因此这一计算的最低附加参数层是 $\eta+1$。

**可核查的满射下界。** 令 $F(d')$ 对任意 $d'\in V_{\eta+1}$ 使用同一比较公式。要求读到的关系给出合法的严格比较，按互不严格所得等价类的商为良序，标记以下序型小于 $C$。无效时填零。可直接用“$(B,A)\in d'$ 的唯一输出 $A$”解释求值，不要求判定 $d'$ 是否来自某个类嵌入。所有其他参数均允许。于是 $B=\operatorname{ran}(F)\subseteq C$ 只由允许参数定义，且 $s=F(d)\in B$。由点判据 $B\in N$。它在正则 $C$ 内无界，序型等于 $C$。沿唯一的递增枚举反解即可得到 $V_{\eta+1}$ 到 $C$ 的满射。没有从中取一个截面。

令 $\Upsilon=\Theta(V_{\eta+1})$，其中 $\Theta$ 采用项目的部分满射约定。刚才得到 $C<\Upsilon$。由于 $\Upsilon$ 由固定的 $\eta$ 纯定义，$j(\Upsilon)=\Upsilon$，故每个 $j^n(M)<\Upsilon$。事实上
$$
\sup_{n<\omega}j^n(M)<\Upsilon .
\tag{3}
$$
若相等，对每个 $n$，从 $V_{\eta+1}$ 的子集到 $j^n(M)$ 的所有满射组成一个非空集合。用[命中表](SmallProjection.md)处理这列集合，得到按 $V_\eta$ 的子集编号的一批部分满射，删去多余输出。把表输入 $v\in V_\eta$ 和部分满射输入 $x\subseteq V_\eta$ 编成
$\{(0,v)\}\cup\{(1,z):z\in x\}\in V_{\eta+1}$，并按相应部分满射求值。这样就有了到 $\Upsilon$ 的部分满射，矛盾。

**为何不能直接把整列降回低参数。** 对每个 $n$，令 $X_n$ 为所有延长 $d_n$ 的函数 $V_\eta\to V_\eta$ 的图，置 $B_n=F[X_n]$。各 $B_n$ 仍可用允许参数定义并含 $s$，故 $\bigcap_n B_n\in N$。但同时延长所有 $d_n$ 且以 $V_\eta$ 为定义域的函数图只有 $d$。故有
$$
F\,''\!\left(\bigcap_n X_n\right)=\{s\},\qquad
\bigcap_n (F\,''X_n)\in N .
$$
右端甚至含大于 $s$ 的值。逐层有代码实现同一个值，并不保证存在一张共同代码。这一反例在本项目的实际种子判据下成立。
