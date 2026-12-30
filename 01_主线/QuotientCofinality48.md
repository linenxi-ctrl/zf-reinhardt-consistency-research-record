# 第 48 轮　临界商在高共尾度处的连续性

2026-12-29　[方向登记 E](../work/48_directions.md) · [第 45 轮商序](SingularSeedRank.md) · [第 47 轮二分](Round47Summary.md)

## 1　公理、范围和记号

**状态。** 以下为完整 $T_{\rm set}^j$ 在项目指定层上的推论。前两节不预设 $\beta$，第 3 节单列 $\beta>\kappa$ 的用途。命中表依据[指定层与命中引理](SmallProjection.md)所用的 Goldberg 推论 2.22。只用 ZF、含 $j$ 的分离与替代、带集合参数的纯初等性。不用 AC、DC、可数选择、一般超幂的 Łoś 定理或商截面。

取 $\kappa=\operatorname{crit}(j)$，$\kappa_1=j(\kappa)<\eta$，$\delta=\eta^+$，$j(\eta)=\eta,\ j(\delta)=\delta$。记 $r_\alpha$ 为从零起严格超过 $\delta$ 的第 $\alpha$ 个无限正则基数。令
$$
M=\sup_{\alpha<\kappa}r_\alpha,\qquad R=r_\kappa,\qquad
P=\prod_{\alpha<\kappa}r_\alpha,\qquad
U=\{A\subseteq\kappa:\kappa\in j(A)\}.
$$
$U$ 正规，所有 $r_\nu$（$\nu<\kappa$）固定。令 $q(f)$ 为 $[f]_U$ 在 $P/U$ 的秩，从零开始，$\chi=\operatorname{otp}(P/U)=\chi_\kappa$。用每个商类的唯一求值定义严格递增函数
$$
\ell:\chi\to R,\qquad \ell(q(f))=j(f)(\kappa).
$$
$\ell$ 是第 45 轮 $e_\kappa$ 与秩同构之逆的复合，其定义不选代表。

**命中表的确切强度。** 对 $\kappa$ 列非空集，固定 $\eta_n>\kappa_1$，可用一张定义域 $L\subseteq V_{\eta_n}$ 的表命中每个集合，且 $\Theta(V_{\eta_n})<\eta$。其中 $\Theta(X)$ 是不能由 $X$ 的子集满射到的首个序数。可在各行元素上加行号，删掉无效输出。每个从该行表位置到序数的函数，其像的序型小于 $\eta$。同一结论也适用于表位置与小于 $\eta_n$ 的序数的有序对，因为 $\eta_n$ 为极限序数。

## 2　单个初段的计算

**命题 1。** 对每个非零极限 $\xi<\chi$，
$$
\operatorname{cf}(\xi)\ge\delta
\quad\Longleftrightarrow\quad
\operatorname{cf}(\ell(\xi))\ge\delta .
\tag{1}
$$
两侧高共尾度时，有同一个 $\tau\in\{\delta\}\cup\{r_\nu:\nu<\kappa\}$ 满足
$$
\operatorname{cf}(\xi)=\operatorname{cf}(\ell(\xi))=\tau,\qquad
\ell(\xi)=\sup_{\zeta<\xi}\ell(\zeta).
\tag{2}
$$
还存在一张长度 $\tau$ 的实际函数表，在 $\xi$ 以下的商初段共尾。该表只对这个已给的真初段断言存在。

**证明。** 固定 $\xi$，只取一次 $h\in P$，$q(h)=\xi$。$h(i)$ 在 $U$ 几乎处处为非零极限序数。若零值集大，则 $\xi=0$。若后继值集大，定义 $h^-$ 为相应的前驱，在其余位置补零，则 $q(h^-)$ 为 $\xi$ 的直接前驱。三种情况是有限划分。这也说明 $\ell(\xi)$ 为非零极限。

记 $d(i)=\operatorname{cf}(h(i))$。对这个序数值集合函数的定义取像，有
$$
\operatorname{cf}(\ell(\xi))=j(d)(\kappa).
\tag{3}
$$
考虑两种互补情形。

**低共尾度。** 在 $I\in U$ 上 $d(i)<\delta$，且 $h(i)$ 为非零极限。因 $d(i)$ 正则，而 $\eta$ 奇异、$\delta=\eta^+$，故 $d(i)<\eta$。还可使 $d(i)<\eta_n$ 在某个 $U$ 大集上同时成立，取足够大的 $n$ 令 $\eta_n>\kappa_1$。否则所有这些不等式的补集按给定的可数列取交，与 $\sup_n\eta_n=\eta$ 冲突。缩小 $I$ 后由 (3) 得 $\operatorname{cf}(\ell(\xi))<j(\eta_n)=\eta_n$。

用 §1 的表对 $i\in I$ 命中所有从 $d(i)$ 到 $h(i)$ 的递增共尾列组成的非空集。域外用固定占位符。令 $D_i$ 为命中的本行所有列的值域的并。它在 $h(i)$ 中共尾，且能由 $V_{\eta_n}$ 的子集满射，输入为表位置和列位置。所以 $\operatorname{otp}(D_i)<\eta$。以唯一递增枚举加域外补零形成 $v_i:\eta\to h(i)$，其像共尾。在 $I$ 外令 $v_i$ 恒为零，以序数为值即可。

对 $a:\kappa\to\eta$ 定义 $g_a(i)=v_i(a(i))$。则 $g_a\in P$ 且 $q(g_a)<\xi$。任给 $q(g)<\xi$，在 $I\cap\{i:g(i)<h(i)\}$ 上取满足 $g(i)<v_i(t)$ 的最小 $t<\eta$，域外补零，给出某个 $a$ 使 $q(g)<q(g_a)$。函数 $[a]_U\mapsto q(g_a)$ 良定义，因为在 $U$ 大集上相同的输入给出在该大集上相同的输出。它的定义域 $\eta^\kappa/U$ 通过 $[a]_U\mapsto j(a)(\kappa)$ 序嵌入 $j(\eta)=\eta$。故 $\xi$ 有长度至多 $\eta$ 的共尾映射，$\operatorname{cf}(\xi)<\delta$。这里没有为这些输入商类选择代表。

**高共尾度。** 在 $I\in U$ 上 $d(i)\ge\delta$。若等于 $\delta$ 的部分不大，缩到 $d(i)>\delta$ 的部分。由 $d(i)\le h(i)<r_i$，在该部分可唯一写为 $d(i)=r_{a(i)}$，其中 $a(i)<i$。用 $U$ 正规性可再缩到 $a(i)$ 恒定的一个大集。因此无论哪种情况，都有一个 $U$ 大集 $I$ 和一个固定的 $\tau\in\{\delta\}\cup\{r_\nu:\nu<\kappa\}$，使 $d(i)=\tau$ 对 $i\in I$ 成立。由 (3) 和 $j(\tau)=\tau$ 得 $\operatorname{cf}(\ell(\xi))=\tau$。

用 §1 的同一强度对各行命中递增共尾列。对 $i\in I,\ t<\tau$，令 $v_i(t)$ 为命中的本行全部列在 $t$ 处取值的上确界。值集的序型小于 $\eta<\tau=\operatorname{cf}(h(i))$，故 $v_i(t)<h(i)$。这条列单调不减，压住本行至少一条共尾列，所以共尾。域外仍补零。令 $g_t(i)=v_i(t)$，$\vec g=\langle g_t:t<\tau\rangle$，则 $q(g_t)<\xi$。由纯初等性，
$$
\langle j(\vec g)(u)(\kappa):u<j(\tau)\rangle
$$
单调且共尾于 $j(h)(\kappa)$，因为 $\kappa\in j(I)$。又 $j\,''\tau$ 在 $j(\tau)=\tau$ 中共尾，且 $j(\vec g)(j(t))=j(g_t)$。于是
$$
\sup_{t<\tau}\ell(q(g_t))=\ell(\xi).
$$
严格递增性保证 $q(g_t)$ 共尾于 $\xi$，故 $\operatorname{cf}(\xi)\le\tau$。若 $\xi$ 另有更短的共尾列，沿 $\ell$ 送出便与 $\operatorname{cf}(\ell(\xi))=\tau$ 冲突。得 (1)–(2)。$\square$

## 3　$\beta>\kappa$ 的闭无界检验

**推论 2。** 若 $\beta>\kappa$，则有闭无界集 $D\subseteq R$ 使
$$
x\in D,\quad\operatorname{cf}(x)\ge\delta
\quad\Longrightarrow\quad
\ell(x)=x .
\tag{4}
$$
因此对每个 $\delta\le\tau<R$ 的正则基数，$L_\kappa=\ell\,''R$ 包含 $D\cap S^R_\tau$，这里 $S^R_\tau=\{x<R:\operatorname{cf}(x)=\tau\}$。若某个 $R$ 上正规非主 $R$ 完备超滤子集中在共尾度至少 $\delta$ 的点，则 $\ell$ 在该测度下几乎处处为恒等。并未假设这类测度事先存在。

**证明。** 由第 47 轮二分 $\chi=R$，且 $R$ 为不可数正则基数。取 $D$ 为 $\ell:R\to R$ 的非零极限闭合点集。它闭。任一起点以上反复取严格超过已有初段全部函数值的序数，取 $\omega$ 步极限即证无界，正则性保证全过程在 $R$ 内。对 (4) 的 $x$，由 (2) 及 $\ell(\zeta)\ge\zeta$ 得 $\ell(x)=x$。正规测度含每个闭无界集，亦可在其补集的尾部对先前闭无界点的上确界使用退缩性。$\square$

反过来，只要某个固定的高共尾度层在 $L_\kappa$ 中无界，就有 $\chi=R$。在上述分支，每个 $D\cap S^R_\tau$ 无界，因为可从给定下界开始按最小值递归取 $D$ 中 $\tau$ 项的严格递增列，再取上确界。这里 $\tau<R$ 正则。故用 $\tau=\delta$ 已可把二分改写为
$$
\beta>\kappa
\quad\Longleftrightarrow\quad
\exists D\subseteq R\ \text{闭无界}\quad D\cap S^R_\delta\subseteq L_\kappa .
\tag{5}
$$

**界限。** 在 (4) 的每个点处存在一份代表 $h$，有 $j(h)(\kappa)=x$ 且 $q(h)=x$。所有这些点合起来只确定了一列商类。命题 1 先给定一个 $\xi<\chi$，可以对它的一份 $h$ 同时处理 $\kappa$ 个坐标。若用 $\xi=\chi$，第一步就没有这样的 $h$。在 $\beta=\kappa$ 的另一支上，这个论证没有为整个临界商产生实际共尾表。
