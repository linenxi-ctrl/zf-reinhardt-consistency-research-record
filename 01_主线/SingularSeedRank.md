# 奇异分支的首个缺口与正则基数的函数商

第四十五轮　2026-12-29　[独立复核](../04_审计/Round44IndependentReview.md) · [外部基数与参数](SeedCardinality.md) · [本轮总结](Round45Summary.md)

**结论。** 同一个乘积按不同的种子比较，可以读出首个缺口右侧的正则基数 $C$ 及左端 $s$ 的共尾度。固定 $\delta,\kappa$ 后，求这两个读数只需要 $j$ 在 $\mathcal P(\kappa)$ 上的限制。商序型与求值像的上确界必须分开。

## 1　起点

工作于项目的 $\mathsf{ZF}(j)$。允许含 $j$ 的分离和替代，初等性只用于带集合参数的纯公式。记 $\kappa=\operatorname{crit}(j)$，$\kappa_1=j(\kappa)$。沿用[指定层 §5](WellorderedBounds.md)的 $\eta=\sup_n\eta_n>\kappa_1$、$\delta=\eta^+$，各 $\eta_n,\eta,\delta$ 均由 $j$ 固定。$\langle r_\alpha\rangle$ 从零起列举严格超过 $\delta$ 的正则基数。写
$$
\vec r=\langle r_\alpha:\alpha<\kappa\rangle,\qquad
M=\sup_{\alpha<\kappa}r_\alpha,\quad
R=r_\kappa,\quad j(M)=\sup_{b<\kappa_1}r_b.
$$

[第 44 轮排除证明](ShortSupportLift.md)已由[独立会话](../04_审计/Round44IndependentReview.md)复核。合用[第 43 轮下界](SupportThreshold.md)，$\Gamma=M$。定义
$$
H=\bigcup\{j(A):A\subseteq M,\ |A|<\eta\},\qquad
s=\min(j(M)\setminus H).
$$
本文的 $s$ 始终在 $j(M)$ 以下。对 $X<M$ 取 $X<r_\alpha<M$，则任意有限次 $j^n(X)<r_\alpha$。于是 $\sup j\,''M=M$，而 $j(M)>R$。复核中的短支撑传播不能直接越过这个极限。

由[首个索引 §§1–5](FirstUnsupportedSeed.md)，$C$ 是严格超过 $s$ 的首个正则基数，$C$ 可测，且
$$
M\le s<C<j(M),\qquad H\cap C=s,\qquad
\delta\le\operatorname{cf}(s)<s.
\tag{1}
$$
最后一个严格不等式也见[相对 HOD §3](SeedHOD.md)。事实上 $M<s$。$M$ 是 $j(\vec r)\restriction\kappa$ 的值域上确界，从像参数和低序数 $\kappa$ 定义。由[该文 §1](SeedHOD.md)的序数判据，它小于 $s$。也可把 $\alpha\mapsto\sup_{\xi<\alpha}r_\xi$ 在 $\kappa$ 处取像，直接得到 $M\in H$。

令 $\beta$ 为 $C=r_\beta$ 的唯一序号。由 (1) 有 $\kappa\le\beta<\kappa_1$。

## 2　同一乘积在每个种子上的行为

定义
$$
P=\prod_{\alpha<\kappa}r_\alpha,\qquad
U_b=\{A\subseteq\kappa:b\in j(A)\}\quad(b<\kappa_1).
$$
这里 $U_b$ 是 $\kappa$ 上的种子超滤子，未假定正规。用 $U_b$ 判断两函数相等、严格小于的坐标集合。求值
$$
e_b:P/U_b\longrightarrow r_b,\qquad [f]\longmapsto j(f)(b)
$$
良定义且严格保序，并反映等号与严格次序。这只用 $j(\vec r)(b)=r_b$ 和给定比较集合的取像。因此函数商是良序，记其序型为 $\chi_b$，记求值像为 $L_b$。

**引理。** 对每个 $b<\kappa_1$，有 $L_b\subseteq H\cap r_b$，且对每个 $y\in H\cap r_b$ 都有 $z\in L_b$ 使 $y<z$。

$f\in P$ 的值域大小至多 $\kappa<\eta$，故 $j(f)(b)\in H$。反向只为给定的 $y$ 取一个短支撑 $A$。定义
$$
f_A(\alpha)=\sup\{x+1:x\in A\cap r_\alpha\}.
$$
$r_\alpha$ 正则且大于 $\eta$，故 $f_A\in P$。转移这条纯集合定义即得
$$
y<j(f_A)(b)=\sup\{v+1:v\in j(A)\cap r_b\}.
$$
这里用 $y\in j(A)\cap r_b$，没有在 $b$ 处反解任何原像，也没有给全部 $y$ 同时选择支撑。$\square$

## 3　首次严格下降判据

对 $b<\beta$，$r_b<s$，所以 (1) 给出 $H\cap r_b=r_b$。引理保证 $L_b$ 共尾于正则基数 $r_b$，其序型恰为 $r_b$。在 $b=\beta$ 处，引理和 (1) 给出 $L_\beta\subseteq s$ 且共尾，故 $\chi_\beta\le s<C$。

还有严格界 $\chi_\beta<s$。$P$ 只从 $\delta,\kappa$ 定义，$U_\beta\in V_\eta$。因此 $\chi_\beta$ 是可由[首个缺口的参数判据](SeedHOD.md)所允许的参数定义的小于 $C$ 的序数，必小于 $s$。不需要把求值映射 $e_\beta$ 本身放入相对 HOD。

综上，
$$
\boxed{\beta=\min\{b<\kappa_1:\chi_b<r_b\},\qquad
       \operatorname{cf}(\chi_\beta)=\operatorname{cf}(s).}
\tag{2}
$$
共尾度相同可沿 $L_\beta$ 的唯一递增枚举和逐项最小越过位置双向验证。对每个 $x<M$，取 $f_x(\alpha)=x$ 若 $x<r_\alpha$，否则填零。因 $j(x)<M<C$，$j(f_x)(\beta)=j(x)$。从而
$$
M+1\le\chi_\beta<s .
$$
左端的额外一个位置来自第 1 节产生 $M$ 的函数，它的求值在所有 $j(x)$ 之后。该函数属于 $P$，因为 $\alpha<\kappa<r_\alpha$ 且 $r_\alpha$ 正则。

给定集合图 $d=j\restriction\mathcal P(\kappa)$，从 $d(\kappa)=\kappa_1$ 及 $d(A)$ 可以逐一定义 $U_b$。由 (2)，在 $V$ 中仅从 $\delta,\kappa,d$ 即可算出 $\beta,C,\operatorname{cf}(s)$。当 $b>\beta$ 时本文不宣称 $\chi_b$ 继续严格下降。

## 4　回到第 43 轮的纤维

取 $U=U_s$ 为 $M$ 上从 $s$ 导出的超滤子，$\pi:M\to\mu=\eta_n$，$u=j(\pi)(s)$，$W=\pi_*U$。取[分解](SeedDisintegration.md)给出的 $D_i$ 和[最小非恒定投影基数](FirstUnsupportedSeed.md) $c_i$。在有效大集上唯一地写成 $c_i=r_{a(i)}$，$a(i)<\kappa$，例外处 $a(i)=0$。因 $j(\vec c)(u)=C$，有
$$
j(a)(u)=\beta,\qquad a_*W=U_\beta .
\tag{3}
$$
第二式逐个检验 $X\subseteq\kappa$，用 $u\in j(a^{-1}[X])\iff\beta\in j(X)$。若 $\beta=\kappa$ 才直接得到临界点的正规测度。这里没有推断 $W$ 正规。

以下可把有效行集缩小一个模 $W$ 的零集。对有效行，$D_i$ 限制到 $c_i$ 是正规非主测度，且集中于共尾度大于 $\eta$ 的点。$c_i$ 以下的正则基数有界于 $c_i$，因为超过 $\delta$ 的部分仅有 $a(i)<\kappa$ 项。故在一段尾部，$x\mapsto\operatorname{cf}(x)$ 退缩。每行遂有唯一的集中值 $\tau_i$，满足 $\eta<\tau_i<c_i$。其余行令 $\tau_i=\delta$，使 $\vec\tau$ 定义在整个 $\mu$ 上。由逐行集中与分解，对 $\operatorname{cf}(x)=\tau_{\pi(x)}$ 取像，得
$$
\theta:=\operatorname{cf}(s)=j(\vec\tau)(u).
$$
若 $\theta<M$，则 $\theta=\delta$ 或为某个下标小于 $\kappa$ 的 $r_\gamma$，故 $j(\theta)=\theta$，$\tau_i=\theta$ 在一个 $W$ 大集上成立。若 $\theta\ge M$，则 $\theta$ 正则，故 $\theta=r_\gamma$，$\kappa\le\gamma<\beta$。在 $\delta<\tau_i<c_i$ 的有效行上唯一地写 $\tau_i=r_{h(i)}$，其余行令 $h(i)=0$。于是有 $j(h)(u)=\gamma$ 和 $h(i)<a(i)$ 几乎处处。因为 $u\in j(\{i:\delta<\tau_i<c_i\})$，该行集与有效行集的交仍属于 $W$。此时 (2) 给出 $\chi_\gamma=\theta=\operatorname{cf}(\chi_\beta)$。

## 5　什么样的代表足以产生矛盾

取 $\theta=\operatorname{cf}(\chi_\beta)$。由共尾度定义可取一列按商序严格递增且共尾的商类 $\langle Q_\xi:\xi<\theta\rangle$。给定商的唯一秩同构即可得到这些类。此处没有给出一列 $f_\xi\in Q_\xi$。

**小共尾度。** 若 $\theta<M$，对任意这一长度的已给函数列 $\langle f_\xi:\xi<\theta\rangle\subseteq P$，在 $r_\alpha>\theta$ 处令
$$
g(\alpha)=\sup_{\xi<\theta}(f_\xi(\alpha)+1),
$$
其余填零。正则性给出 $g\in P$，而 $U_\beta$ 含每个尾段，故 $[g]$ 严格超过所有 $[f_\xi]$。于是上述共尾商类列没有同时代表。事实上，若命中全部 $Q_\xi$ 的某族函数由 $X$ 的子集满射给出且 $\Theta(X)<M$，同样逐点取界也会矛盾。将表的全部输出都用于取界，无需为每个 $\xi$ 选择一个输出。在 $r_\alpha>\Theta(X)$ 的尾段，每个坐标的实际值域都具有小于 $\Theta(X)$ 的序型。

**大共尾度。** 令 $m$ 是严格超过 $M$ 的最小可测基数，它存在且 $m\le C$。若 $\theta\ge m$，一列严格递增共尾商类的同时代表会把 $m$ 单射进 $P$，经函数图的固定配对再单射进 $\mathcal P(M)$。无限初始序数的有限次配对在 ZF 中成立。给定 $m$ 完备非主测度，对 $M$ 个位置分别取唯一测度大的比特值，再取交，单射在一个大集上恒定，矛盾。

因此即使额外取得一条严格递增共尾的实际代表列，也只可能有 $R\le\theta<m$。如果 $m=R$，所有可能共尾度都排除同时代表。这些是对代表的限制，不能据此否定商类列或 $\Gamma=M$。

**变动下标的检验。** 若 $\theta=r_\gamma$ 且 $\kappa\le\gamma<\beta$，用种子 $(\beta,\gamma)$ 在 $\kappa\times\kappa$ 上取超滤子 $D$。它集中于 $\ell<i$，两个边缘分别是 $U_\beta,U_\gamma$。按商秩可从 $P/U_\gamma$ 递增共尾地映到 $P/U_\beta$。任何这样的映射 $T$ 都不能满足下面的统一表示。

> 有一张表 $F(i,\ell,t)<r_i$，其中 $\ell<i$、$t<r_\ell$。对每个 $f\in P$ 都有 $g\in T([f]_{U_\gamma})$，使 $g(i)\le F(i,\ell,f(\ell))$ 在 $D$ 几乎处处成立。

否则 $G(i)=\sup_{\ell<i,\ t<r_\ell}(F(i,\ell,t)+1)$ 属于 $P$。先对 $r_\ell<r_i$ 个值取界，再对 $i<\kappa<r_i$ 个界取界。对每个给定 $f$，由第一边缘得 $[g]_{U_\beta}<[G]_{U_\beta}$，与共尾性冲突。此处不需同时选择所有 $g$。反过来，对任何值域有严格上界 $[G]$ 的映射，都可以临时取一个这样的 $G$，以 $F(i,\ell,t)=G(i)$ 得到表。故就这一形式而言，表的存在已经等价于有界，不能把它当作无代价的中间步骤。

这两个共尾度情形均有可检验的反证前提。目前没有从 $\mathsf{ZF}(j)$ 导出相应代表或统一表。
