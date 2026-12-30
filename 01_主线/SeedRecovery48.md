# 第 48 轮　用商初段的共尾度回读较小种子

2026-12-29　[方向 G、H](../work/48_directions.md) · [临界商的计算](QuotientCofinality48.md) · [第 45 轮首次下降](SingularSeedRank.md)

## 1　公理与结论范围

**已证的条件推论。** 在 [完整目标](../04_审计/ConsistencyCalibrationTheory.md) 的指定层上使用 ZF、含 $j$ 的分离和替代、带集合参数的纯初等性。派生输入为第 45 轮的首次下降判据和[命中表](SmallProjection.md)使用的 Goldberg 推论 2.22。没有 AC、DC、可数选择、商截面或一般超幂的 Łoś 定理。这里的回读只指在序数种子处对一张函数求值，不要求 $U_b$ 正规。结论适用于 $b\le\beta$，对 $b>\beta$ 另列可以保留的部分。

沿用 $\kappa,\kappa_1,\eta,\delta,\vec r,M,R,P$，其中 $\kappa_1=j(\kappa)$，$P=\prod_{i<\kappa}r_i$。令
$$
U_b=\{X\subseteq\kappa:b\in j(X)\},\quad
q_b(f)=\operatorname{rank}_{P/U_b}([f]_{U_b}),\quad
\ell_b(q_b(f))=j(f)(b),\quad
\chi_b=\operatorname{otp}(P/U_b).
$$
$\ell_b:\chi_b\to r_b$ 严格递增，记其值域为 $L_b$。第 45 轮给出
$$
\kappa\le\beta<\kappa_1,\qquad
\chi_b=r_b\ (b<\beta),\qquad
M<\chi_\beta<s<C=r_\beta .
\tag{1}
$$
特别地，$L_\gamma$ 在 $r_\gamma$ 中共尾，只要 $\gamma<\beta$。记
$$
K_b=\{j(a)(b):a:\kappa\to\kappa\}.
$$
$K_b$ 是序数集，成集只用一张限制图。它含 $b$ 和全部 $i<\kappa$，且对复合封闭，即 $c\in K_b$ 蕴含 $K_c\subseteq K_b$。

**主定理。** 对每个 $b\le\beta$，
$$
\boxed{\quad K_b\cap b=\{\gamma<b:r_\gamma<\chi_b\}.\quad}
\tag{2}
$$
若 $\gamma$ 属于此集，必有 $\ell_b(r_\gamma)=r_\gamma$。因此每个 $b<\beta$ 都能回读全部较小种子。在 $b=\beta$ 时，可回读的较小种子构成初段，分界由商序型精确确定。式 (2) 的证明只对单个商类使用一次非空性。

## 2　先从回读得到商初段

给定 $\gamma<\beta$ 和 $\gamma<b<\kappa_1$。若 $a:\kappa\to\kappa$ 且 $j(a)(b)=\gamma$，则 $I=\{i:a(i)<i\}\in U_b$。定义
$$
p(i)=
\begin{cases}
r_{a(i)},&i\in I,\\
0,&i\notin I .
\end{cases}
$$
有 $p\in P$ 及 $\ell_b(q_b(p))=r_\gamma$。对 $f\in P$，取 $T(f)(i)=f(a(i))$（$i\in I$），其余填零，则
$$
q_b(T(f))<q_b(p),\qquad
\ell_b(q_b(T(f)))=j(f)(\gamma).
$$
因而 $\zeta\mapsto\ell_b(\zeta)$ 在 $q_b(p)$ 以下的像包含 $L_\gamma$，在 $r_\gamma$ 中共尾。由 $r_\gamma$ 正则，$q_b(p)\ge r_\gamma$。又 $\ell_b$ 严格递增，$\ell_b(q_b(p))=r_\gamma$ 强制 $q_b(p)\le r_\gamma$。故
$$
q_b(p)=r_\gamma<\chi_b,\qquad \ell_b(r_\gamma)=r_\gamma .
\tag{3}
$$
这一方向只需 $\gamma<\beta$，允许 $b>\beta$。没有为 $\zeta<r_\gamma$ 同时选一列 $f$。

## 3　从高共尾度反解下标

**引理。** 设 $b\le\beta$，$\xi<\chi_b$ 为非零极限序数。则
$$
\operatorname{cf}(\xi)\ge\delta
\quad\Longleftrightarrow\quad
\operatorname{cf}(\ell_b(\xi))\ge\delta .
$$
在高的一侧有
$$
\operatorname{cf}(\xi)=\operatorname{cf}(\ell_b(\xi)),\qquad
\ell_b(\xi)=\sup_{\zeta<\xi}\ell_b(\zeta).
\tag{4}
$$
若共同共尾度严格大于 $\delta$，它是某个 $r_\gamma$，$\gamma\in K_b\cap b$。

**证明。** 只为当前 $\xi$ 取 $h\in P$ 使 $q_b(h)=\xi$。$h(i)$ 在 $U_b$ 大集上为非零极限，记 $d(i)=\operatorname{cf}(h(i))$。共尾度由纯定义转移，$\operatorname{cf}(\ell_b(\xi))=j(d)(b)$。

若 $d(i)<\delta$ 在大集上成立，照[临界商命题 1](QuotientCofinality48.md)的低共尾度证明，以 $U_b,b$ 替换 $U,\kappa$ 的测度和求值位置，函数域仍为 $\kappa$。全部用到的条件是 $U_b$ 可数完备、$j(\eta_n)=\eta_n$、$\eta^\kappa/U_b$ 序嵌入 $\eta$ 以及命中表。这些都成立。故两边共尾度都小于 $\delta$。

否则在大集上 $d(i)\ge\delta$。若等于 $\delta$ 的集合大，按临界商的常值证明取 $\tau=\delta$ 即得 (4)，因为 $j\,''\delta$ 共尾于 $\delta$，这一步也不用正规性。

余下情形有一个 $I\in U_b$，在其上
$$
\delta<d(i)<r_i,\qquad d(i)=r_{a(i)},\qquad a(i)<i .
$$
域外 $a(i)=0$。令 $\gamma=j(a)(b)<b$，于是 $j(d)(b)=r_\gamma$。此处没有对 $U_b$ 使用退缩常值。由 $b\le\beta$ 得 $\gamma<\beta$，从而 $L_\gamma$ 共尾于 $r_\gamma$。

取一次命中表，同时命中各行从 $d(i)$ 到 $h(i)$ 的严格递增共尾列，在 $I$ 外用占位符。对 $i\in I,\ t<d(i)$，令 $v_i(t)$ 为该行命中的全部列在 $t$ 处的值的上确界。值集序型小于 $\eta<d(i)$，所以 $v_i(t)<h(i)$。各 $v_i$ 单调不减且共尾。域外令 $v_i$ 为空图，记 $\vec v=\langle v_i:i<\kappa\rangle$。

对每个 $f\in P$，在 $I$ 上定义 $g_f(i)=v_i(f(a(i)))$，其余填零。则 $q_b(g_f)<\xi$，并且
$$
\ell_b(q_b(g_f))=j(\vec v)(b)\big(j(f)(\gamma)\big).
$$
$j(\vec v)(b)$ 是从 $r_\gamma$ 到 $\ell_b(\xi)$ 的单调共尾映射，故右端的全体值在 $\ell_b(\xi)$ 中共尾。这证明连续性。严格递增共尾映射保全两端共尾度，得 (4)。这没有给出按 $r_\gamma$ 编号的 $g_f$ 代表表。$\square$

现在取任意 $\gamma<b\le\beta$ 且 $r_\gamma<\chi_b$，令 $\xi=r_\gamma$。它的共尾度是自身，严格大于 $\delta$。引理给出某个 $a:\kappa\to\kappa$ 使 $r_{j(a)(b)}=r_\gamma$。由严格列举，$j(a)(b)=\gamma$。配合 (3) 即证 (2)。

**适用范围的边界。** $b>\beta$ 时可能有 $j(a)(b)=\beta$。此时 $L_\beta$ 仅共尾于 $s<r_\beta$，不能声称上段复合必共尾于 $\ell_b(\xi)$。这说明第一个严格下降的位置在本证明中起实质作用。

## 4　重复种子给出的上界

**公理与范围。** 此节加用 $\kappa_1$ 的低秩有界性，即 $a<\kappa_1$ 时 $\Theta(V_a)<\kappa_1$。它是临界点低秩有界性的纯初等像，论证见[校准主文 §5.4](CalibrationH1.md)。仍无任何选择原则或商截面。以下各界为完整目标的推论。

若 $\gamma<b$ 且 $U_\gamma=U_b$，则 $\gamma\notin K_b$。否则取 $j(a)(b)=\gamma$，有 $a_*U_b=U_\gamma=U_b$，且 $I=\{i:a(i)<i\}\in U_b$。在 $\kappa$ 上递归定义 $X$，规定 $i\in X$ 当且仅当 $a(i)<i$ 且 $a(i)\notin X$，只在前者成立时询问早先的值。在 $I$ 上，$X$ 与 $a^{-1}[X]$ 互补，和二者的测度判断一致相矛盾。还有一个更直接的序证明。若 $j(a)(b)=\gamma<b$，第 2 节的 $f\mapsto T(f)$ 无论 $\gamma$ 是否小于 $\beta$，都把 $P/U_\gamma$ 保序嵌入 $q_b(p)$，所以
$$
\gamma\in K_b\cap b\quad\Longrightarrow\quad\chi_\gamma<\chi_b .
\tag{6}
$$

记 $U=U_\kappa$。集合
$$
B=\{b<\kappa_1:U_b=U\}
$$
属于 $j(U)$。确实，对每个 $X\subseteq\kappa$，按 $X\in U$ 与否取 $j(X)$ 或其补集，都是 $j(U)$ 成员。为避免对不可良序的族取交，考虑 $b\mapsto U_b$ 的值域。按首次出现良序，该值域包含于 $V_{\kappa+3}$，序型小于 $\kappa_1$。由 $j(U)$ 的 $\kappa_1$ 完备性，有唯一的值在大集上恒定。与上述每个 $X$ 的判断单独相交，得这个常值恰为 $U$。故有
$$
b_{\rm rep}=\min(B\setminus(\kappa+1))<\kappa_1 .
$$

还可取更早的停止点。定义
$$
b_{\rm n}=\min\{b:\kappa<b<\kappa_1,\ U_b\text{ 正规}\},\qquad
b_{\rm miss}=\min\{b:\kappa<b<\kappa_1,\ K_b\cap b\ne b\}.
$$
$b_{\rm rep}$ 的存在保证两式有意义。这里 $K_b\cap b\ne b$ 是说存在 $\gamma<b$ 未被回读。对于 $b\ge\kappa$，
$$
U_b\text{ 正规}\quad\Longleftrightarrow\quad K_b\cap b=\kappa .
\tag{7}
$$
若 $j(a)(b)<b$，则 $a$ 在大集上退缩，正规性使其像值为一个 $j(i)=i<\kappa$。反过来，每个在大集上退缩的函数在 $b$ 处读到小于 $b$ 的值，若它小于 $\kappa$，相应的大常值纤维就已给出。只有 $b\ge\kappa$ 时直接得到这个写法。

由 (1)、(2)、(7) 立即得到
$$
\kappa\le\beta\le b_{\rm miss}\le b_{\rm n}\le b_{\rm rep}<\kappa_1 .
\tag{8}
$$
若 $\beta>\kappa$ 且 $U_\beta$ 正规，必有 $\beta=b_{\rm n}$，并且 $\chi_\beta\le R$。若 $\beta>\kappa$ 且 $\chi_\beta>R$，则 $\kappa\in K_\beta$，故 $U_\beta$ 不正规。反过来，在 $\beta>\kappa$ 下，若 $U_\beta$ 不正规，则 $K_\beta\cap\beta$ 这个初段严格长于 $\kappa$，所以 $\chi_\beta>R$。这给出
$$
\boxed{\quad\beta>\kappa\quad\Longrightarrow\quad
\big(U_\beta\text{ 正规}\ \Longleftrightarrow\ \chi_\beta\le R\big).\quad}
\tag{9}
$$
例如，若 $\beta=\kappa+1$，前驱函数保证 $\kappa\in K_\beta$，从而 $\chi_\beta>R$。这不等于 $\operatorname{cf}(\chi_\beta)>R$。

**同一商序型不决定求值。** 取
$$
p(i)=\sup_{\nu<i}r_\nu\quad(i<\kappa),\qquad
M_d=\sup_{\nu<d}r_\nu\quad(d<\kappa_1).
$$
若 $U_b=U$ 且 $b>\kappa$，则 $q_b(p)=q_\kappa(p)=M$，而 $\ell_b(M)=M_b\ge R$。为算这个秩，先有 $j(p)(\kappa)=M$。再对每个 $x<M$ 取 $f_x(i)=x$ 若 $x<r_i$，否则取零。由 $j(x)<M$，这些 $q_\kappa(f_x)$ 在 $q_\kappa(p)$ 以下严格递增，序型 $M$。由严格保序得秩恰为 $M$。这组公式展示同一商秩在不同种子下可有不同求值。改进 (8) 还需要下面的正规性检验。

## 5　排除 $\beta>\kappa$ 且 $U_\beta$ 正规

**输入与状态。** 完整目标，沿用 §4 的低秩界和 §3 的商比较。不加任何选择、截面或额外的基数算术。此处排除的是一个子分支。

记 $\mathfrak h(X)$ 为没有从该序数到 $X$ 的单射的最小序数。令
$$
H_*=\mathfrak h(\mathcal P(\mathcal P(\kappa))).
$$
这里 $H_*$ 与首个缺口证明中的支撑并 $H$ 不同。若 $c<d<b_{\rm miss}$，则 $c\in K_d$。由 (6)，$U_c\ne U_d$。所以 $b\mapsto U_b$ 在 $b_{\rm miss}$ 上单射，给出
$$
\beta\le b_{\rm miss}<H_* .
\tag{10}
$$
这里也可以直接对 $b<\beta$ 用 $\chi_b=r_b$ 的严格递增性，完全绕开命题 (2) 来证 $\beta<H_*$。

**正规种子的闭合性。** 假设 $\kappa<b<\kappa_1$ 且 $U_b$ 正规。对于任一 $f:\kappa\to\kappa$，
$$
j(f)\,''b\subseteq b .
\tag{11}
$$
若有 $t<b$ 使 $j(f)(t)\ge b$，在源端定义 $g(i)$ 为满足 $f(v)\ge i$ 的最小 $v<\kappa$，不存在则填零。由这个特定的 $t$，$j(g)(b)\le t<b$，且 $j(f)(j(g)(b))\ge b$。正规性 (7) 给 $j(g)(b)=v<\kappa$，从而 $j(f)(v)=j(f(v))=f(v)<\kappa$，矛盾。此处不要求 $t$ 自己是点像。

对 $i<\kappa$ 定义
$$
f(i)=\mathfrak h(\mathcal P(\mathcal P(i))).
$$
这是到 $\kappa$ 的函数。若有从 $\kappa$ 到 $\mathcal P(\mathcal P(i))$ 的单射，逆向的部分满射已违反 $\Theta(V_{i+3})<\kappa$。更精确地，$f(i)\le\Theta(V_{i+3})<\kappa$，因为任何到该幂集的单射都有定义在其值域上的逆，且 $i+3<\kappa$。纯初等性给 $j(f)(\kappa)=H_*$。因 $\kappa<b$，(11) 给 $H_*<b$。特别地
$$
\boxed{\quad \beta\le b_{\rm miss}<H_*<b_{\rm n}\le b_{\rm rep}<\kappa_1 .\quad}
\tag{12}
$$

故在 $\beta>\kappa$ 时，$U_\beta$ 不正规。由 (9)、(2) 和 (3)，得到
$$
\boxed{\quad R<\chi_\beta<s,\qquad
\exists a:\kappa\to\kappa\quad j(a)(\beta)=\kappa,\qquad
\ell_\beta(R)=R.\quad}
\tag{13}
$$
对这一个 $a$，$a_*U_\beta=U$，逐个 $X\subseteq\kappa$ 检验 $j(a)(\beta)\in j(X)$ 即可。合用第 45 轮的 $p_*W=U_\beta$（该文将这里的 $p$ 记作 $a$），有 $(a\circ p)_*W=U$。这只是推前关系，未认定 $a$ 或 $p$ 在大集上单射。$R<\chi_\beta$ 也没有给出 $R\le\operatorname{cf}(\chi_\beta)$。

**独立的严格下界核对。** 对任何 $b\in(\kappa,H_*)$，只用上面的 $f$，在 $j(f)$ 中找最小 $t$ 使 $j(f)(t)\ge b$。由于 $j(f)(\kappa)=H_*>b$，而所有 $t<\kappa$ 的函数值小于 $\kappa$，这个最小值恰为 $\kappa$。源端的 $g$ 正是求此最小下标的函数。故
$$
\forall b\in[\kappa,H_*]\qquad j(g)(b)=\kappa .
\tag{14}
$$
同一张 $g$ 已经给出整段投影，甚至不必先证明 (2)。$\beta>\kappa$ 时对 $b=\beta,\gamma=\kappa$ 直接用第 2 节即得 (13)，只需 $\chi_\kappa=R$。这一短证排除了对 $U_\beta$ 误用正规性的可能。

**未决。** (12) 的上下界并不夹空 $(\kappa,H_*)$。在 $\beta>\kappa$ 时，(13) 把首次下降压到 $R<\chi_\beta<r_\beta$。即使 $\beta=\kappa+1$，也不能把 $\chi_\beta$ 当作初始序数或正则基数。
