# 第 48 轮　正规测度下的局部求值和重复问题

2026-12-29　[方向 X、Y](../work/48_directions.md) · [高完备测度的编号](MeasureCodes48.md) · [缺口的外部基数](SeedCardinality.md) · [分解](SeedDisintegration.md)

## 1　公理、范围与二分

**状态。** 完整 $T_{\rm set}^j$ 指定层上的已证二分，开放的是两侧能否单独排除。原始公理为 ZF、带集合参数的纯初等性、含 $j$ 的分离替代和临界点。使用指定层的命中、分解、首个缺口及点判据。不用 AC、DC、可数选择、商截面或一般超积初等性。

设 $s$ 是 $j(M)$ 中首个无短支撑的序数，$H\cap C=s$，$C=r_\beta=\rho^+$，$\rho=|s|<s$，$\theta=\operatorname{cf}(s)=r_\gamma$，$N$ 是 $C$ 上的[点判据](SeedHOD.md)正规非主 $C$ 完备测度。对 $y\in[s,C)$ 定义
$$
U^y=\{A\subseteq M:y\in j(A)\},\qquad
J_y=\{j(f)(y):f:M\to M\},\qquad
m(y)=\min(J_y\cap[s,y]).
$$
最后一个闭区间包含 $y$ 自身，用恒等函数即可。映射 $m$ 来自一张 $j$ 的集合限制图及参数 $s$。这两者在普通集合构造中可用，却没有作为点判据的允许参数。以下二者恰有一个成立。

1. $\{y\in[s,C):U^y=U^s\}\in N$。此时 $m(y)=y$ 在 $N$ 几乎处处成立。
2. 有单个 $z\in[s,C)$，$m(z)=z$，使得在 $N$ 几乎所有 $y$ 上，$m(y)=z<y$。特别地
   $$
   \{y\in(z,C):\exists f:M\to M\;\ j(f)(y)=z\}\in N. \tag{1}
   $$
   但对任何一个固定的 $f:M\to M$，$\{y\in(z,C):j(f)(y)=z\}\notin N$。

第 2 项允许 $z=s$。即使 (1) 成立，也没有索引 $y\mapsto f_y$ 的一张选择表。第 1 项只要求导出的测度相等，实际求值未必相等，恒等函数本身就能区别两个点。

## 2　分量都集中在正确的底集上

先只处理一个给定的 $y\in[s,C)$，$\operatorname{cf}(y)=\theta$。这些点构成 $N$ 大集。取 $U^y$ 的[分解](SeedDisintegration.md) $\pi:M\to\mu$、$W=\pi_*U^y$、$\langle D_i:i<\mu\rangle$。这些符号只在固定 $y$ 的论证内使用，不宣称同时选择了所有分解。

对 $x<M$，$|x|^+<M$，因为 $M$ 是共尾于严格递增初始序数列的极限基数。令 $a(x)$ 在 $|x|^+=r_\alpha$ 时取该 $\alpha$，否则填零。$a:M\to\kappa$。因为 $|y|=\rho$，在 $y$ 处读到
$$
j(a)(y)=\beta,\qquad |y|^+=C=j(\vec r)(j(a)(y)).
$$
由分解和 $\delta^+$ 完备性，对 $W$ 几乎所有 $i$，$D_i$ 集中于相应纤维和
$$
\{x<M: |x|^+=r_{a_i},\ \operatorname{cf}(x)>\delta\}
$$
的交，其中 $a_i<\kappa$ 唯一。设 $b_i=r_{a_i}$。各 $D_i$ 因而集中于初段 $b_i$。这里 **$b_i$ 暂时只是由基数后继确定的宽度**，不能把它等同于允许非恒定投影的最小基数。

**引理 1。** $W$ 几乎所有 $D_i$ 限制到 $b_i$ 后均匀。

若否，对坏集 $I\in W$ 的每个 $i$，因 $b_i$ 正则，取 $w_i<b_i$ 为最小的 $D_i$ 大初段，其他行补零。令 $p(x)=w_{\pi(x)}$。在 $U^y$ 大集有 $x<p(x)<r_{a(x)}$，故 $y<j(p)(y)<C$。但 $p$ 值域的大小至多 $\mu<\eta$，所以 $j(p)(y)\in H\cap C=s$，矛盾。$\square$

## 3　何时没有较小的无支撑读数

**引理 2。** 对这样的 $y$ 及上述任一分解，
$$
m(y)=y
\quad\Longleftrightarrow\quad
W\text{ 几乎所有 }D_i\restriction b_i\text{ 弱正规}. \tag{2}
$$
弱正规只指模测度退缩蕴含模测度有界。

若弱正规性失败在一个大集上成立，每个坏行有一张退缩且在 $b_i$ 中模该行测度无界的函数。在非零点把未退缩处改成零，域外补零。像[共尾种子 §2](CofinalMeasures48.md)一样，对这些至多 $\mu$ 行用一次低秩命中表。在有效纤维、$x<b_i$、$\operatorname{cf}(x)>\delta$ 处，取命中本行的全部见证在 $x$ 处的上确界，其余填零，得到 $q:M\to M$。每个这样的上确界小于 $x$，因为表域含于某个 $V_{\eta_n}$，$\Theta(V_{\eta_n})<\eta$。故 $j(q)(y)<y$。每行仍无界，任意 $|A|<\eta$ 的 $A\subseteq M$ 在 $b_i$ 内有界，故 $q^{-1}(A)\notin U^y$，于是 $s\le j(q)(y)$。

反之，若 $j(q)(y)<y$，转回得 $q(x)<x$ 在 $U^y$ 大集上成立。对每个有效且弱正规的行，取 $w_i<b_i$ 为满足 $q(x)<w_i$ 在 $D_i$ 大集成立的最小值，其他行补零。于是 $j(q)(y)<j(p)(y)<C$，其中 $p(x)=w_{\pi(x)}$。$p$ 的值域大小小于 $\eta$，故 $j(p)(y)<s$，证明 (2)。$\square$

这里须在有效大集上同时要求退缩性。严格说反向所取的行是 $D_i$ 含 $\{x:q(x)<x\}$ 且满足前文有效性与弱正规性的行，这个集合属于 $W$。

## 4　从局部性质到 $N$ 大集

设 $G=\{y\in[s,C):\operatorname{cf}(y)=\theta,\ m(y)=y\}$。对每个 $y\in G$，引理 1、2 保证对应的有效分量扩张闭无界滤子，证明见[共尾种子 §2](CofinalMeasures48.md)。所以它们属于 $\mathcal A_{a_i}$。固定一张[编号表](MeasureCodes48.md)，用一对小于 $\kappa$ 的序数记下宽度和测度编号。把每个编号 $d<\kappa$ 对应的测度扩张回 $M$，得 $E_d$，无效编号补同一主超滤子。令
$$
T(A)=\{d<\kappa:A\in E_d\}\quad (A\subseteq M).
$$
对每个 $y\in G$ 存在一个 $\kappa$ 上超滤子 $Q$ 使 $A\in U^y\iff T(A)\in Q$。给定一次分解，沿其行编号推前即可。因而
$$
B_y=\{T(A):A\in U^y\}\subseteq\mathcal P(\kappa)
$$
可以唯一恢复 $U^y$。不能由此认定每个 $B_y$ 自身都是整个 $\mathcal P(\kappa)$ 上的超滤子。这里既不同时选各 $Q$，也不同时选各分解。

若 $G\in N$，映射 $y\mapsto B_y$ 的值域按首次出现良序，序型小于 $\kappa_1$，因 $\kappa_1$ 不注入 $\mathcal P(\mathcal P(\kappa))$，见[重复种子 §2](RepeatedSeeds48.md)。由 $C$ 完备性有一条 $N$ 大的常值纤维，故 $U^y$ 也在其上取某个常值 $D$。对每个给定 $A\subseteq M$，$j(A)\cap C$ 是允许参数定义的测试，所以
$$
A\in D\iff j(A)\cap C\in N\iff s\in j(A)\iff A\in U^s.
$$
由外延 $D=U^s$。没有对所有 $A$ 沿 $N$ 取交。

如果 $U^y=U^s$，对给定 $j(f)(y)<y$，有 $j(f)(s)<s$。取一个短支撑 $A$ 使 $j(f)(s)\in j(A)$。由 $f^{-1}(A)\in U^s=U^y$，$j(f)(y)\in j(A)\cap C\subseteq s$，即 $m(y)=y$。这说明当 $G\notin N$ 时，第 1 项必不成立，此时在一个 $N$ 大集上有 $m(y)<y$。用正规性得到第 2 项中的 $z$，且 $m(z)=z$，因为 $z=j(f)(y)$ 时 $J_z\subseteq J_y$，由函数复合即可。

最后，若对某个单独的 $f$，$j(f)(y)=z<y$ 在 $N$ 大集成立，则 $j(f)(s)<s$，这里仅对退缩测试用点判据。设 $w=j(f)(s)$，因 $w<s$ 可再对 $\{y<C:j(f)(y)=w\}$ 用点判据，推出 $z=w<s$，矛盾。这一步没有把 $z$ 当成允许参数。

## 5　未决口

第 2 项把可能的障碍缩成一个固定序数 $z$ 的可达性。由 (1) 不能直接选出一个固定函数，因为 $(M^M,\in)$ 没有给出大小小于 $C$ 的枚举。若读数集只用某个已经给出的长度小于 $C$ 的函数列产生，就可用 $C$ 完备性和第 2 项的后一句排除。这一附加假设尚未证明。即便证明第 1 项，也仍要另证该重复行为为何不可能。

