# 第58轮　普通求值加单个低输入时，公共点的位置可完全计算

2026-12-29　[理论](../04_审计/ConsistencyCalibrationTheory.md) · [行商公式](RowQuotient49.md) · [普通求值界](OrdinaryGap56.md) · [纤维下降](FibreCofinality57.md)

## 1　同一份分解的两个求值集

在指定层假设端点。对 $z\le y<C$ 取一份原分解，外域 $\mu<\eta$，$\pi:M\to\mu$，$v=j(\pi)(y)$。在有效下标集上有 $B_i$、$G_i$，$G_i$ 是 $B_i$ 上的 $B_i$ 完备超滤子，$\pi^{-1}\{i\}$ 与宽度层 $|x|^+=B_i$ 在相应延长测度中。$j(\vec B)(v)=C$、$j(\vec G)(v)=E_y$。无效行使用一只主测度及相应底集补齐。下面也可用任何保有这些性质的重编。

给 $0<\gamma<\eta$ 和 $h<j(\gamma)$，定义
$$
 \begin{aligned}
  L^0_{y,h}&=\{j(f)(y,h):f:M\times\gamma\to M\}\cap C,\\
  K_{v,h}&=\{j(b)(v,h):b:\mu\times\gamma\to\kappa\}\subseteq\kappa_1.
 \end{aligned}
$$
与 $L_y^0$ 相比，允许多用一个固定序数输入。取 $\gamma=1,h=0$ 即还原原定义。一般 $\gamma$ 下按双变量记号理解。记 $\lambda_i=\Lambda_{B_i}(G_i)$，定义
$$
 V_{v,h}=\{j(r)(v,h):r:\mu\times\gamma\to\mathrm{Ord},
                                     \ \forall i,l\ r(i,l)<\lambda_i\}.
$$
可用 $\sup_i\lambda_i$ 限定值域。这些值小于 $j(C)$ 且全部为原允许秩。

**行商等式。**
$$
                     L^0_{y,h}=L_y\,''V_{v,h}.\tag{1}
$$
给 $f$，把 $f(\cdot,l)$ 限到每个有效 $B_i$，越界值改零，得到行秩 $r(i,l)$。取像后在 $(v,h)$ 的秩就是 $j(f)(\cdot,h)$ 在 $C$ 上改零后的 $E_y$ 秩。该函数允许，若实际值小于 $C$ 则未改变读数，得到正向包含。

反过来已给 $r$ 时，用[短行合并](RowQuotient49.md)对每个有效 $(i,l)$ 的指定秩取同一张代表表。因两域都是小于无限初始序数 $\eta$ 的序数，配对后仍可用小于 $\eta$ 的序数枚举。令 $f(x,l)$ 在 $\pi(x)=i$ 且 $x<B_i$ 时取这张表在 $(i,l,x)$ 的值，余处为零。有效行的纤维集中给出正确的秩。在 $(v,h)$ 检验，得相应求值。若为保证实际值不越界，直接在源端将 $f(x,l)\ge |x|^+$ 的位置改零，因宽度层集中未改动有效行的秩。故 (1) 成立。未对所有 $r$ 选代表。

## 2　低共尾时的精确位置

再假设 $a(F)=j(M)$。由[第57轮](FibreCofinality57.md)，$t(y)=j(M)$。令 $e_y:\kappa_1\to\mathcal B_{E_y}\cap t(y)$ 是严格递增枚举，有序型 $\kappa_1$。设
$$
                         c_y(i)=L_y(e_y(i))\qquad(i<\kappa_1).
$$
它严格递增共尾于 $z$，枚举 $J_y\cap D_0\cap z$。则
$$
 \boxed{\quad L^0_{y,h}\cap D_0\cap z=c_y\,''K_{v,h}.\quad}\tag{2}
$$
证明用行上的纯定义。把“首保长秩之前的投影闭点有序型 $\kappa$”及相应的递增枚举写在各有效行上。因 $j(\vec G)(v)=E_y$，在一个外测度大集上，行商长为 $C$ 且上述序型为 $\kappa$，其枚举取像在 $v$ 处就是 $e_y$。对给定的 $b$，将 $b(i,l)$ 代入第 $i$ 行的枚举，余处补零，便知 $e_y(j(b)(v,h))\in V_{v,h}$。反过来若 $j(r)(v,h)=e_y(a)$，就在各合格行按该行枚举反解 $r(i,l)$，无解或无效时填零。取像在 $(v,h)$ 得 $a=j(b)(v,h)$。合并 (1) 和[投影闭点的实际求值同构](LadderRanks49.md)即证。

进一步
$$
 \boxed{\quad
      L^0_{y,h}\cap z\text{ 在 }z\text{ 共尾}
       \ \Longleftrightarrow\ K_{v,h}\text{ 在 }\kappa_1\text{ 共尾}.
       \quad}\tag{3}
$$
若左边共尾，则对每个足够大的 $x\in L^0_{y,h}\cap z$，其左边最后公共点可由 $x$ 单独普通求值读到，复合后仍在 $L^0_{y,h}$。所以 (2) 的左端在 $z$ 共尾。反向用 $c_y$ 的共尾性。若为高共尾端点，本来就有 $L^0_{y,h}\subseteq J_y$，所有这些交都在 $z$ 内有界，不使用 (3)。

## 3　需要多少个额外输入

对 $y=z$，以及第53、56轮的共同大集上的每个 $y$，均有一份 $\mu<\kappa_1$ 的上述分解。重编时把旧 $\pi$ 后接重编函数，故新的 $v$ 仍由相同的 $y$ 普通读出。若 $\gamma<\kappa_1$，则
$$
                     |K_{v,h}|<\kappa_1 .
$$
因为全部 $b$ 的集合包含于某个 $V_\xi$、$\xi<\kappa_1$，$\Theta(V_\xi)<\kappa_1$，按序数值域枚举给出结论。这一步不要求 $h<\kappa_1$，只需它的**源域** $\gamma<\kappa_1$。

固定这种 $y$，在低共尾端点，只要取少于 $\kappa_1$ 个已经给定的 $(\gamma,h)$，其中各 $\gamma<\kappa_1$，相应的 $L^0_{y,h}$ 的并在 $z$ 以下仍有界。各自的上确界由公式唯一确定，可用 $\kappa_1$ 正则性。有限个输入同时用也不改变此结论，因为其源域可配对。另一方面取 $\gamma=\kappa$，让 $h$ 遍历全部 $\kappa_1=j(\kappa)$，投影到第二坐标即给 $h\in K_{v,h}$。所以在这一范围内，要求共尾时所需的最少输入个数恰为 $\kappa_1$。

## 4　同一张序列值表可以完成共尾读数

更强地，低共尾端点等价于存在某个 $y\ge z$ 和**一张** $f:M\times\kappa\to M$ 使
$$
                h\longmapsto j(f)(y,h)\quad(h<\kappa_1)
$$
严格递增共尾于 $z$，且值全在 $D_0\cap z$。此时每个 $y\ge z$ 都有这样的表。在 (2) 的正向构造中取 $b(i,l)=l$，各行按 $l$ 使用整张投影闭点枚举，再按 (1) 同时合并 $\mu\times\kappa$ 行，即得到 $j(f)(y,h)=c_y(h)$ 对全部 $h$ 成立。反向只需观察每个 $h$ 是允许参数，故整条列的值属于 $J_y\cap z$，用第57轮即可。

这里 **一张** $f$ 的取像可用全部 $\kappa_1$ 个位置，而 $L_y^0$ 本身限于单变量普通求值。不能因表是普通像就把其中每一项写成 $j(f_h)(y)$，第56轮正好排除了这种改写的共尾版本。

全篇用完整 $T_{\rm set}^j$，初等性只对纯公式及集合参数使用。无 AC、DC、可数选择、长商截面或一般超幂初等性。
