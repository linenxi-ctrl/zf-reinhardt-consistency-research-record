# 第 48 轮　正则共尾种子的分解、统一编码和沿极限点的提升

2026-12-29　[方向 Q、U、V](../work/48_directions.md) · [小编号](MeasureCodes48.md) · [分解](SeedDisintegration.md) · [允许参数](SeedHOD.md)

## 1　范围和使用的公理

**已证的必要条件。** 在完整 $T_{\rm set}^j$ 的指定层上工作。使用 ZF、带集合参数的纯初等性、含 $j$ 的分离与替代、指定层命中、短支撑和分解。第 5 节的推前独立性只需 ZF 加给定的含闭无界滤子的超滤子。禁止附加的 AC、DC、可数选择、商截面，在此均不用。以下对任意 $\kappa\le b<\kappa_1$ 同时成立，特别可用 $b=\gamma$ 及 $b=\beta$。有意区分两个种子 $s$ 与 $d_\theta$。

记 $T=r_b$，$j(T)=r_{j(b)}>T$，因为 $j(b)\ge\kappa_1>b$。令
$$
d_T=\sup j\,''T,\qquad Z_T=\{A\subseteq T:d_T\in j(A)\}.
$$
$j(T)$ 正则且严格超过 $T$，故 $d_T<j(T)$，$\operatorname{cf}(d_T)=T$。$Z_T$ 是 $\kappa$ 完备、含全部尾段的均匀超滤子，且包含每个闭无界集。对闭无界集 $D$，$j\,''D$ 在 $d_T$ 共尾且包含于 $j(D)$，故 $d_T\in j(D)$。若 $f:T\to T$ 在 $Z_T$ 大集上退缩，则 $j(f)(d_T)<d_T$，可取 $w<T$ 使 $j(f)(d_T)<j(w)$，因此 $f$ 模 $Z_T$ 有界。本文称这个“退缩则有界”的性质为弱正规性。

## 2　每个有效分量的性质

对 $(T,d_T)$ 应用[第 43 轮分解](SeedDisintegration.md)，得 $\pi:T\to\mu=\eta_n$，$u=j(\pi)(d_T)<\mu$，$W=\pi_*Z_T$ 及 $\langle D_i:i<\mu\rangle$。每个 $D_i$ 是 $T$ 上 $\delta^+$ 完备超滤子，$W$ 几乎所有集中在对应纤维。以下陈述都允许先去掉一个 $W$ 零集。

**命题 1。** $W$ 几乎所有 $D_i$ 均匀、弱正规、包含全部闭无界集，且在某个 $\tau_i=r_{h(i)}$ 处集中，其中 $h(i)<\kappa$。此外
$$
j(h)(u)=b,\qquad h_*W=U_b . \tag{1}
$$

**均匀性。** 若在 $I\in W$ 上不均匀，因 $T$ 正则，每个 $i\in I$ 有一个 $D_i$ 大的有界集。取最小的 $w_i<T$ 使初段 $w_i\in D_i$，其余置零。因 $\mu<T$，有 $\sup_i w_i<T$，给出 $Z_T$ 大的有界集，矛盾。

**共尾度集中。** $Z_T$ 集中于 $\operatorname{cf}(x)>\delta$ 的点，因为 $\operatorname{cf}(d_T)=T>j(\delta)$。借分解，$W$ 几乎所有 $D_i$ 也如此。可能的共尾度由 $\{r_a:a<b\}$ 给出，$b<\kappa_1<\delta$。补集取交即得唯一的 $a(i)<b$。所以 $Z_T$ 集中于满足 $\operatorname{cf}(x)=r_{a(\pi(x))}$ 的点。将此纯集合关系取像，代入 $d_T$，用 $j(\delta)=\delta$ 得 $j(a)(u)=b$。因 $b<j(\kappa)$，有 $a(i)<\kappa$ 在 $W$ 大集成立。其余位置补零得 $h$，从而 (1) 成立。特别地，虽然 $T$ 移动，所有有效 $\tau_i$ 都固定。

**弱正规性。** 设有 $I\in W$，其上均匀性、纤维集中和上述共尾度集中均成立，但每个 $D_i$ 有退缩且模 $D_i$ 无界的函数。把每个见证在非零点不退缩处改成零，零处也填零，不损失无界性。取 $\eta_m>\mu$，由[低秩命中](SmallProjection.md)所用的 Goldberg 推论 2.22，得一张定义域包含于 $V_{\eta_m}$ 的表，命中每个 $i\in I$ 的见证集。只保留有效输出。在 $i=\pi(x)\in I$ 且 $\operatorname{cf}(x)>\delta$ 处，令 $f(x)$ 为输出中属于该行见证集的所有值在 $x$ 处的上确界，其余位置补零。$\Theta(V_{\eta_m})<\eta<\operatorname{cf}(x)$ 保证 $f(x)<x$。在每个有效纤维上 $f$ 支配本行至少一个见证，故模每个 $D_i$ 无界。用分解逐个检验给定的界，就与 $Z_T$ 的弱正规性冲突。

**包含闭无界集。** 对任一闭无界 $D\subseteq T$，在其补集的非零尾段上，$x\mapsto\sup(D\cap x)$ 退缩。如果该补集在某个有效 $D_i$ 中，则此退缩函数模 $D_i$ 无界，因为 $D$ 无界且 $D_i$ 含所有尾段，矛盾。故每个这样的 $D_i$ 都属于[小编号](MeasureCodes48.md)中的 $\mathcal A_b$。$\square$

没有从这里推出 $D_i$ 为 $T$ 完备，也没有把模测度有界改写成模测度常值。旧的 $T=R,\ \Gamma=R$ 论证能得到更强的完备性，但本轮 $\Gamma=M<R$，故须独立处理。

## 3　完备性首个失败处与首个缺口

令 $c_i$ 是 $D_i$ 允许非恒定投影的最小序数。由[支撑阈值 §2](SupportThreshold.md)，它可测，$D_i$ 为 $c_i$ 完备，$\delta<c_i\le T$。令 $c^*=j(\vec c)(u)$。下面两步给出
$$
\boxed{\qquad C\le c^*\le j(T),\qquad
             \{i:\tau_i<c_i\}\in W\quad\text{若 }T=\theta=r_\gamma .\qquad} \tag{2}
$$

若 $c_i\ge M$ 在大集上成立，就有 $c^*\ge j(M)>C$。否则在大集上 $c_i<M$。这时对每个有效 $i$ 考虑 $f:T\to c_i$ 模 $D_i$ 无界的见证。与 §2 的命中处理相同，逐纤维对本行合格输出的值取上确界，得到 $p:T\to M$，在有效纤维上有 $p(x)<c_{\pi(x)}$ 且模对应的 $D_i$ 无界于 $c_i$。这里只需 $c_i$ 正则且大于 $\eta$。因此 $j(p)(d_T)<c^*$。若 $A\subseteq M$ 且 $|A|<\eta$，每个 $A\cap c_i$ 在 $c_i$ 内有界，故 $p^{-1}(A)\notin Z_T$。于是
$$
s\le j(p)(d_T)<c^*.
$$
$c^*$ 是正则基数，$C$ 是严格高于 $s$ 的第一个正则基数，故仍有 $c^*\ge C$。另一方面，$j(\vec\tau)(u)=T$。若 $T=\theta<C$，则 $T<c^*$，在种子处读回正得 (2) 的第二项。实际上这对每个 $T<C$ 都成立。

对 $T=R$，$c_i$ 只有 $c_i<M$ 或 $c_i=R$ 两类。后一类占大集时，对这些行弱正规性与 $R$ 完备性合起来给出正规性。前一类占大集时，$c_i=r_{a(i)}$，$j(a)(u)\ge\beta$。没有证据表明只可能出现后一类。

## 4　同时恢复整段正则种子测度

由[小编号 §3](MeasureCodes48.md)，有允许参数 $j(\vec e)$，使 $j(\vec e)(b)$ 在某个 $t'_b<\kappa_1$ 上无重复列出 $\mathcal A_b$。令
$$
G_b(A)=\{i<t'_b: A\in j(\vec e)(b)(i)\}
\quad(A\subseteq r_b).
$$
这里 $G_b$ 只用允许参数。由命题 1 的分解，对每个 $b$ 存在 $t'_b$ 上的超滤子 $Q_b$，使
$$
A\in Z_{r_b}\quad\Longleftrightarrow\quad G_b(A)\in Q_b. \tag{3}
$$
确实把每个有效行号送到其测度在那份枚举中的唯一位置，令 $Q_b$ 为 $W$ 的推前。这只用一次给定的分解。无须同时为每个 $b$ 选一份分解。

要取得整张表，应避免把上句的存在量词直接换序。改用
$$
\mathcal R_b=\{G_b(A):A\in Z_{r_b}\}\subseteq\mathcal P(\kappa_1).
$$
从 (3) 得 $A\in Z_{r_b}\iff G_b(A)\in\mathcal R_b$。这是唯一指定的集合，未主张 $\mathcal R_b$ 是整个幂集上的超滤子。以 $j$ 的一张足够大的限制图作替代，形成 $\langle\mathcal R_b:\kappa\le b<\kappa_1\rangle$。该表属于 $V_\eta$，因为只比 $\kappa_1$ 高有限秩。故
$$
\boxed{\quad \langle Z_{r_b}:\kappa\le b<\kappa_1\rangle
       \text{ 可由一个像参数和低秩参数同时定义。}\quad} \tag{4}
$$
式 (4) 恢复的是超滤子。它不直接提供 $\langle d_{r_b}\rangle$、$j\restriction r_b$ 或某个商类的代表。

## 5　向共尾度相同的点推前

取 $x$ 为共尾度 $T$ 的非零极限序数。任一严格递增、连续、共尾的 $h:T\to x$ 都有
$$
j(h)(d_T)=d_x:=\sup j\,''x<j(x).
$$
因为 $j\,''T$ 共尾于 $d_T$，且 $j(h)$ 在此非零极限点连续。故
$$
Z_x:=\{A\subseteq x:d_x\in j(A)\}=h_*Z_T . \tag{5}
$$
这里无需选择一族 $h$。对任一包含所有闭无界集的超滤子 $E$，$h_*E$ 也独立于 $h$。两条这种映射的相等点构成闭无界集。无界性可从给定下标开始交替取使两列分别超过对方当前值的最小新下标，取可数步极限。$T$ 不可数正则，极限仍在域内，两列连续且在该处相等。闭性同理由连续性得。故“存在一条这样的 $h$ 给出该推前”是唯一值关系。

由 (4)–(5)，在允许参数下可以统一定义 $x<C$、$\operatorname{cf}(x)=\theta$ 的全部 $Z_x$。此处只恢复统一的推前，没得到一列共尾映射。令 $N$ 为[点判据](SeedHOD.md)的 $C$ 上正规测度，$S=\{x<C:\operatorname{cf}(x)=\theta\}$。$\theta<s$ 可作参数，$s\in S$，故 $S\in N$。定义
$$
A\in F\quad\Longleftrightarrow\quad
 \{x\in S:A\cap x\in Z_x\}\in N,\qquad A\subseteq C .
$$
$F$ 是含尾段、包含闭无界集的 $\kappa$ 完备超滤子。含闭无界集用 $N$ 包含其极限点集及 $Z_x$ 包含 $x$ 的每个闭无界子集。对允许参数定义的 $A$，点判据给
$$
\boxed{\qquad A\in F\iff A\cap s\in Z_s\iff d_s\in j(A).\qquad} \tag{6}
$$
这里 $Z_s$ 的底集是 $s$，其种子是 $d_s$，不同于底集 $M$ 上以 $s$ 为种子的 $U^s$。式 (6) 不能对任意 $A\subseteq C$ 使用。取含参数 $s$ 的尾段 $A=(s,C)$，左侧真，右侧假。

再对 $T=\theta$ 的每个有效分量 $D_i$ 作 (5) 的唯一推前，记为 $D_{i,x}$。令 $F_i$ 为它们沿 $N$ 的上述极限。每个 $F_i$ 包含所有闭无界集，$\delta^+$ 完备，集中在共尾度 $\tau_i$ 的层。这最后一点用连续共尾映射在每个非零极限下标处保持共尾度。且
$$
F=W\text{-}\lim_i F_i.
$$
对给定的 $A$，逐个 $i$ 用 $N$ 判定对应的 $x$ 集或其补集，交至多 $\mu<C$ 项，便得到大集上恒定的整组判断，故可交换两个测度的量词。无效行位置任选同一固定占位超滤子即可。这个等式并不声称 $F$ 正规。事实上，让 $g(y)$ 在 $\operatorname{cf}(y)=r_i,\ i<\kappa$ 时取 $i$，其余填零，则 $g_*F=U_\gamma$ 由 (1) 得到。故 $F$ 甚至不是 $\kappa^+$ 完备的。

