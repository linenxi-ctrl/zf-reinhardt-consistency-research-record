# 不要求共同局部高度的短交保留全部记录

第三十七轮　2026-12-28　[反射引理](ReflectedBounds.md) · [上一轮的检验](TraceReflection.md) · [本轮总结](Round37Summary.md)

> **本轮后续。** [长交定理](LongIntersections.md)以本篇为基础，把同时取交的序数长度提高到所有 $\xi<\delta$，并在 $\delta$ 处给出反例。本篇末节说明直接编号法在哪一步用到较短的长度。

## 1　结论

采用[指定层](SmallProjection.md)的假设。在 $\mathsf{ZF}(j)$ 中，$\eta=\sup_{n<\omega}\eta_n$，$\delta=\eta^+$ 正则，$\eta_n,\eta,\delta$ 均由 $j$ 固定。称严格递增且在非零极限处连续的序数函数为正规函数。给定 $\delta$ 上的一族闭无界集 $C_i$，令 $D=\bigcap_{i\in I} C_i$，空交取 $\delta$。

**共同像段定理。** 下列情形中，任意给定源闭无界集 $B_0\subseteq\delta$ 和下界 $l<\delta$，都有正规函数 $e:\eta+1\to\delta$ 使

$$
\operatorname{ran}(e)\subseteq B_0\setminus(l+1),\qquad
\operatorname{ran}(j(e))\subseteq D\setminus(l+1).
\tag{1}
$$

* **同一张表。** 给定任意序数 $\gamma$ 和一张 $\delta$ 上的闭无界集表 $\vec C=\langle F_a:a<\gamma\rangle$。每个 $C_i\in\operatorname{ran}(j(\vec C))$，且 $\Theta(I)<\eta$。包括上一轮任意给定的 $s:\omega\to j(\gamma)$，也包括任意序数长度 $\xi<\eta$ 的外部索引列。
* **各自仅有局部序数表。** $I\in V_\eta$，并且对每个 $i\in I$ 及 $\alpha<\delta$，分别存在某一序数 $\gamma$、$F:\gamma\to\mathcal P(\alpha)$ 和 $u<j(\gamma)$，满足

$$
C_i\cap j(\alpha)=j(F)(u).
\tag{2}
$$

第二种情形不要求给出各个见证组成的序列，也不要求序数表长有共同上界。第 4 节给出稍强的指标条件。

取任意 $\xi<\eta$。若每个 $C_i$ 分别来自某张可良序表的像，则限制源表立即得到 (2)。即使各项来自不同的表，或所用的[局部高度](LocalClubCodes.md)在 $\eta$ 中共尾，长度 $\xi$ 的交也满足 (1)。式 (2) 要求序数域。一般的 $V_b$ 域未必可良序，不能把任意逐项变化的 $L_b$ 直接代入。

**全记录推论。** 使用[读数](OrdinalHulls.md) $S_\beta$ 和[全记录](AllRecords.md) $\mathcal R(x)=\{(\beta,\gamma):\beta<\gamma<\eta,\ S_\gamma(x)<S_\beta(x)\}$。在以上情形中，

$$
\forall l<\delta\quad\exists L\in(l,\delta)\quad
\forall x<\delta\quad\exists y\in D\cap(l,L)\quad
\operatorname{cf}(y)=\omega,\qquad\mathcal R(y)=\mathcal R(x).
\tag{3}
$$

同一个 $y$ 同时通过所有给定的测试，且选好 $y$ 后允许任意改变采样。区间的上界 $L$ 不依赖 $x$。

## 2　先固定一个共同枚举

先设 $D$ 已知闭无界。第一种情形中这由 $\Theta(I)<\delta$ 及 $\delta$ 正则得到，第二种情形同理。一般地，若 $\tau$ 正则不可数，$\Theta(Z)<\tau$，给定一族按 $Z$ 的子集编号的 $\tau$ 上闭无界集，其交闭无界。从任意下界出发，分别取每项严格超过下界的第一个点。这些序数有界，否则将无界值域逆枚举便给出到 $\tau$ 的部分满射。取它们的上确界再加一，重复可数次取极限即可。若指标是序数 $t<\tau$，直接用正则性即可，无须假设 $\Theta(t)<\tau$。

令 $B$ 为 $B_0$ 与以下三个集合的交。

* $D$ 的极限点集。
* 满足 $j\,''\rho\subseteq\rho$ 的非零极限序数 $\rho<\delta$ 组成的集合。
* $\delta\setminus(l+1)$。

三者均闭无界。第二项用集合 $j\restriction\delta$ 取闭合点即可。取 $h:\delta\to B$ 为连续严格递增枚举。**只取一次 $h$**，下文改变 $\chi,\tau$ 时都沿用它。记 $h'=j(h)$。

任给 $j$ 固定的不可数正则基数 $\tau<\eta$，令 $\rho=h(\tau)$。则

$$
\operatorname{cf}(\rho)=\tau,\qquad
h'(\tau)=j(\rho)=\sup j\,''\rho=\rho.
\tag{4}
$$

因为 $j\,''\tau$ 在 $j(\tau)=\tau$ 中共尾，$h'$ 在这些索引上的值共尾于 $j(\rho)$。它们全小于 $\rho$，且 $j$ 不减少序数。由 $\rho\in B$，$D\cap\rho$ 闭无界于 $\rho$。$h'\,''\tau$ 也闭无界于 $\rho$。两者之交闭无界，因为 $\operatorname{cf}(\rho)>\omega$，交替取更大点后取上确界即可。于是每个

$$
R_i(\tau)=\{z<\tau:h'(z)\in C_i\}
\tag{5}
$$

都在 $\tau$ 内闭无界。这正是[上轮第 3 节](TraceReflection.md)的端点计算。下文也对别的高度沿用 $R_i$ 记号，不预设它们在那里闭无界。

## 3　同表情形先去重，后截短

**局部目标。** 对每个 $\zeta<\eta$，找到固定的正则 $\tau\in(\zeta,\eta)$ 及 $\tau$ 内的闭无界集 $E$，满足

$$
h'\,''j(E)\subseteq D.
\tag{6}
$$

由[反射引理](ReflectedBounds.md)取 $\chi<\eta$，使 $j(\chi)=\chi$，$\operatorname{cf}(\chi)>\max(\zeta,\Theta(I),\omega)$，$\chi^+\not\hookrightarrow\mathcal P(\chi)$，且固定正则基数在其下共尾。

在源端对整张表作一次限制，记 $A_a=\{z<\chi:h(z)\in F_a\}$。所有不同的 $A_a$ 按首次出现可良序。若其基数大于 $\chi$ 就会有被排除的单射。故只需取一次编号，得到

$$
T:\chi\to\mathcal P(\chi),\qquad p:\gamma\to\chi,\qquad
T(p(a))=A_a.
$$

空位补空集。**在这里保留实际限制，不把非闭无界输出换成全集。** 由初等性，每个 $R_i(\chi)$ 是 $j(T)$ 的一项。若 $C_i=j(\vec C)(s(i))$，可直接用 $j(p)(s(i))$。一般可取给出该项的最小编号 $r_i<\chi$。

有 $t<\chi$ 使每个 $r_i<t$。若无界，沿 $\chi$ 的一条共尾列取越过各 $r_i$ 的首个位置，再对所得无界位置集逆枚举，会给出从 $I$ 的子集到 $\operatorname{cf}(\chi)$ 的满射。矛盾。空族可取 $t=0$。

现取**任意**满足 $\max(\zeta,t,\omega)<\tau<\chi$ 的固定正则基数。对 $X\subseteq\chi$ 记

$$
N_\tau(X)=
\begin{cases}
X\cap\tau & \text{若它在 }\tau\text{ 内闭无界},\\
\tau & \text{其余情形}.
\end{cases}
\qquad
E=\bigcap_{u<t} N_\tau(T(u)).
\tag{7}
$$

因 $t<\tau$，$E$ 闭无界。纯集合公式给出 $j(E)=\bigcap_{u<j(t)}N_\tau(j(T)(u))$。对每个 $i$，有 $r_i<t\le j(t)$，并且

$$
j(T)(r_i)\cap\tau=R_i(\chi)\cap\tau=R_i(\tau).
$$

由 (5) 这一项不会被替换，故 $j(E)\subseteq R_i(\tau)$。这就证明 (6)。$\square$

上轮问整张小层源表是否有短细化族。这里实际只需使**选中的目标限制**都出现在一张短源表的像中。未选中的行不必有任何共同细化。也没有假设 $r_i$ 在 $j\,''\chi$ 中。

## 4　各项仅有局部表时如何避免同时选择

假设 (2)。这一节的充分条件是 $D$ 闭无界，且所有实际出现的非空集合

$$
P_y=\{i\in I:y\notin C_i\}\qquad(y<\delta)
$$

按首次出现排序的序型 $\xi<\eta$。若 $I\in V_\eta$，则 $I,\mathcal P(I)$ 都可放入某个 $V_{\eta_k}$，因而 $\Theta(I),\Theta(\mathcal P(I))<\eta$，两项要求自动成立。若 $I$ 为任意集合且 $\xi<\eta$，事实上闭无界性也可由下文的补充论证获得。

按上述次序列出不同的非空模式 $P$。取 $\eta_m>\xi$，置 $Z=V_{\eta_m}$。给定 $\zeta<\eta$，同第 3 节取 $\chi$，这次要求 $\operatorname{cf}(\chi)>\max(\zeta,\Theta(Z),\xi,\omega)$。

对每个 $i$，只用 (2) 在 $\alpha=h(\chi)$ 的一次实例。将源表各行沿 $h\restriction\chi$ 拉回到 $\chi$，同第 3 节去重，得到某张表 $T:\chi\to\mathcal P(\chi)$ 使 $R_i(\chi)\in\operatorname{ran}(j(T))$。确实 $h'\,''\chi\subseteq j(h(\chi))$，因为 $j(\chi)=\chi$。此处不要求选出所有 $i$ 的表。

对每个非空模式 $P$ 令

$$
W_P=\{T:\chi\to\mathcal P(\chi):
\ \exists i\in P\ \exists r<\chi\quad j(T)(r)=R_i(\chi)\}.
$$

这些是同一个函数集的非空子集，可用 $j$ 在该函数集上的限制统一形成。由 [Goldberg 推论 2.22](https://arxiv.org/pdf/2106.05916#page=11) 在 $\eta_m$ 处获得一张 $Z$ 的子集编号的表，值域命中每个 $W_P$。只保留所需类型的输出，空位填常空表，记为 $Q=\langle T_v:v\in Z\rangle$。对每个 $P$，取最小的 $r_P<\chi$，使

$$
\exists w\in j(Z)\ \exists i\in P\qquad j(Q)(w)(r_P)=R_i(\chi).
\tag{8}
$$

命中时若 $T_v\in W_P$，可用 $w=j(v)$，故最小编号确实存在。无须选取一列 $w$ 或 $i$。

取 $t<\chi$ 严格超过所有 $r_P$，再取任意固定正则 $\tau$ 使 $\max(\zeta,t,\Theta(Z),\omega)<\tau<\chi$。令

$$
E=\bigcap_{v\in Z}\ \bigcap_{u<t}N_\tau(T_v(u)).
$$

先用 $t<\tau$，再用 $\Theta(Z)<\tau$，得到 $E$ 闭无界。若 $z\in j(E)$ 但 $y=h'(z)\notin D$，则 $P_y$ 非空。只对这个模式用一次 (8)。由 $r_{P_y}<j(t)$，且所得 $R_i(\tau)$ 闭无界，知 $z\in R_i(\tau)$，即 $y\in C_i$。这和 $i\in P_y$ 矛盾。因此仍有 (6)。$\square$

**补充。** 即使只知 $\xi<\eta$，也可先验证 $D$ 闭无界。对每个非空模式 $P$，令 $A_P=\{y:P_y=P\}$。每个 $i\in P$ 都给出一个与 $A_P$ 不交的闭无界集 $C_i$。对所有这样的闭无界集组成的非空见证集按 $P$ 用同一次命中推论，删去非见证，取余下所有输出的交。因 $\Theta(Z)<\delta$，这给出 $D$ 的闭无界子集，且 $D$ 本身闭。若没有非空模式，$D=\delta$。

## 5　从局部闭无界集得到一个共同像段

对 $n<\omega$，依次取严格超过 $\eta_n,\Theta(V_{\eta_0}),\omega$ 及已取各项的最小固定正则 $\tau_n<\eta$，要求有 $\tau_n$ 中的闭无界集 $E$ 满足 (6)。第 3 或第 4 节保证存在。只选最小序数，暂不取相应的 $E$。记所有这样的 $E$ 组成的非空集合为 $W_n$。

再次用 [Goldberg 推论 2.22](https://arxiv.org/pdf/2106.05916#page=11)，这次在 $\eta_0$ 处获得 $V_{\eta_0}$ 的部分满射像 $T$ 命中所有 $W_n$。令

$$
E_n=\bigcap(T\cap W_n).
$$

按第 2 节，$E_n$ 在 $\tau_n$ 中闭无界。由于 $T\cap W_n$ 非空，取其中任意一项验证包含即可得到 $h'\,''j(E_n)\subseteq D$。各 $E_n$ 由同一个 $T$ 确定。令 $E_0^*=E_0$，$E_{n+1}^*=E_{n+1}\setminus(\tau_n+1)$，并置

$$
E^*=\bigcup_{n<\omega}\big(E_n^*\cup\{\tau_n\}\big)\ \cup\ \{\eta\}.
$$

每段在其端点以下闭合，补入各端点和它们的上确界后 $E^*$ 闭。由于 $E_n^*$ 的序型为 $\tau_n$，而 $\sup_n\tau_n=\eta$，$E^*\cap\eta$ 作为 $\eta$ 的子集恰有序型 $\eta$。故 $E^*$ 的序型为 $\eta+1$。

取 $e=h\circ\operatorname{enum}(E^*)$，其中 $\operatorname{enum}$ 为递增枚举。$j$ 固定 $\omega$ 和所有自然数，$j(E^*)$ 正是各像段及对应端点的并。各 $\tau_n$ 及 $\eta$ 均固定。$h'(\tau_n)$ 是 $h'\,''j(E_n^*)$ 的上确界，$h'(\eta)$ 是这些端点的上确界，均由闭性落在 $D$ 中。$h$ 的值全在 $B_0$ 且严格超过 $l$，$h'$ 的值严格超过 $j(l)\ge l$，得到 (1)。$\square$

## 6　验证记录与界限

由[全记录第 2 节](AllRecords.md)，对每个 $x<\delta$ 有 $q<\eta$ 使 $\operatorname{cf}(q)=\omega$，$\mathcal R(q)=\mathcal R(x)$。固定上面同一条 $e$，置 $L=j(e)(\eta)+1<\delta$。因为 $S_\beta(q)\le S_0(q)<\eta$，[全记录第 4 节](AllRecords.md)的向下逆运算给出

$$
S_\beta(j(e)(q))=j(e)(S_\beta(q))\qquad(\beta<\eta).
$$

因此 $y=j(e)(q)$ 见证 (3)。严格递增保持全部比较，连续性保持可数共尾度。取 $q$ 为满足条件的最小者还可以同时定义 $x\mapsto y$。这排除了[上轮第 1 节式 (1)](TraceReflection.md)的全部反例。

**精确界限。** 上述构造给的是一个有界像段。尚未得到 $\delta$ 中某个源闭无界集的像的整个尾段。也不能把 $\eta$ 个测试分成可数批后重复本定理，因为每批的交未必有 (2) 那样的局部序数表示。第 3 节中的关键是所有选中编号在同一个 $\chi$ 中有界。达到 $\eta$ 项时，此条件不再由项数保证。
