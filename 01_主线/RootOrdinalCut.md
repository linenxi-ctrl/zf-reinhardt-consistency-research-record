# 第一次无界给出的真初等初段

第三十三轮　2026-12-28　[共同商良序](FirstUnboundedClass.md) · [摘要](Round33Summary.md)

沿用 $P,c,B,\mu,Q,U,W,w,B',\sigma$。用 $I=\{v\in W:v<_W w\}$。这里在**序数结构**中讨论初等性，不能将结论延伸到整个 $V_\delta$ 的集合结构。

## 1　两个闭包

任取一条固定的纯集合公式，在 $V_\delta$ 上定义序数值运算 $H(p,\vec\alpha)$，其中 $p\in V_\eta$，$\vec\alpha$ 是固定有限长度的、低于 $\delta$ 的序数组。允许把 $\eta$ 列为参数。没有唯一序数输出时规定输出零。这里逐条公式使用初等性，不需要 $V_\delta$ 拥有自己的真谓词。

对每个 $b<\delta$ 都有

$$
M_H(b)=\sup\{H(p,\vec\alpha)+1:p\in V_\eta,\ \vec\alpha\in b^n\}<\delta. \tag{1}
$$

先对 $p$ 取上确界，用 $\Theta(V_\eta)=\delta$ 和正则性。有限序数组集合 $b^n$ 可良序且大小小于 $\delta$，再取上确界即可。对 $K\in P$ 有

$$
K(H(p,\vec\alpha))=H(K(p),K(\vec\alpha)).
$$

等式按定义公式成立，不把整张 $H$ 当作 $V_\delta$ 的元素。

**闭包一。** 若 $\vec\alpha\in c^n$，则 $H(p,\vec\alpha)<c$。否则对所有 $K\in P$ 都有 $K(c)\leq K(H(p,\vec\alpha))<M_H(B)$，矛盾。

**闭包二。** 若 $[h_1],\ldots,[h_n]\in I$，则

$$
[i\mapsto H(p,h_1(i),\ldots,h_n(i))]\in I. \tag{2}
$$

由闭包一，右方所用函数 $k$ 取值于 $c$。在 $V_\delta$ 内用同一条公式表达 $k$ 逐点怎样由输入产生。应用任意 $K\in Q$，在共同位置 $x$ 求值，得

$$
e_K([k])=H(K(p),e_K([h_1]),\ldots,e_K([h_n]))< M_H(B').
$$

故这个类不能达到 $w$，否则由保序性会无界。$\square$

更一般地，(2) 允许低参数逐项变化为任意 $p_i\in V_\eta$。对固定 $\vec\alpha$ 用 $H^*(\vec\alpha)=\sup_{p\in V_\eta}(H(p,\vec\alpha)+1)$ 即可。该上确界小于 $\delta$，其定义仍能在 $V_\delta$ 中逐点表述，因而可对 $H^*$ 应用两个闭包。这一步不必选出任何达到上确界的参数。

## 2　真初等初段

令 $\mathcal A$ 为以 $\delta$ 为论域、含通常严格序的关系结构。每个附加的有限元关系都由 $V_\delta$ 上的一条公式、$\eta$、有限个 $V_\eta$ 参数和有限个小于 $c$ 的序数参数定义。语言为集合大小。令 $\mathcal C=\mathcal A\restriction c$，$\mathcal W=\mathcal C^\mu/U$，其底集正是前篇的 $W$。

**定理。** 有

$$
\mathcal C\prec\mathcal A,\qquad
\mathcal W\restriction I\prec\mathcal W.
$$

而且 $I$ 是真初段，严格高于全部常值类向下闭包所达的范围。

**证明。** 第一条用 Tarski–Vaught 判据。给定一个存在公式，把其中有限个关系展开，量词限制为 $V_\delta$ 中的序数。取最小序数见证，不存在则取零。这个运算在闭包一的范围内，原先的低序数参数另列为有限个输入。因此实参在 $c$ 内时，若有见证，便有见证在 $c$ 内。

第二条只需对序数论域的结构使用 Łoś 归纳。存在步在每个坐标取最小序数见证，没有则补零，因而无需选择公理。给定 $I$ 中有限个类，取其代表。若存在断言在 $\mathcal W$ 中成立，则它在 $U$ 意义下几乎处处于 $\mathcal C$ 成立。由第一条，按上一段在 $\mathcal A$ 中取得的最小见证也在 $\mathcal C$ 中有效。用闭包二，见证函数的类属于 $I$。附加的常序数参数以常值函数输入，它们的类全在 $I$ 中。再用 Tarski–Vaught 判据即得。

$w\notin I$。前篇第 4 节给出的 $[h]$ 在 $I$ 中且高于所有常值类，它们的位置上确界为 $c$，而 $\operatorname{otp}(I)=\sigma\geq c+\omega$。$\square$

这里适用的 Łoś 归纳利用了序数论域的给定良序。它不提供对任意集合论超积的同样结论。特别地，不能把任意一张 $c$ 的共尾表当成语言中的关系符号。

## 3　可直接证伪的表示方案

固定 $w$ 的任一代表 $g:\mu\to c$。若 $[h_1],\ldots,[h_n]<_W w$，则对每个上文允许的 $H$ 有

$$
\{i<\mu:\forall p\in V_\eta\quad
 H(p,h_1(i),\ldots,h_n(i))<g(i)\}\in U. \tag{3}
$$

证明是将 $H^*$ 代入 (2)，再展开商序。注意这里同一个大集合同时处理所有低参数，未对 $V_\eta$ 多个大集合取交。

这排除了只借助有限个较早读数和任意低参数恢复 $g$ 的方案。若允许公式额外引用 $g$ 本身、$w$、整张 $J$ 或未经低参数定义的任意共尾表，就超出了 (3) 的适用范围。

## 4　把所有读数同时搬到一个目标函数

在前篇的 $Q^*$ 中取一个成员，只保留与它在 $V_{\nu+\omega}$ 上相同的成员，记所得为 $Q_0$。因为 $\nu=K(\mu)<\eta$，前篇第 5 节保证 $e_K(w)$ 在 $Q_0$ 中仍然无界，从而 $K(c)$ 也无界。现在

$$
z=K(x),\qquad U'=K(U)=\{A\subseteq\nu:z\in J(A)\}
$$

都与 $K\in Q_0$ 的选取无关。对 $\alpha\leq\delta$ 记 $T(\alpha)=\operatorname{otp}({}^{\nu}\alpha/U')$。每个 $u:\nu\to\delta$ 都有界，因而 $u\in V_\delta$，所以 $[u]\mapsto J(u)(z)$ 严格保序地嵌入 $\delta$。常值函数给出反向的序型下界，故 $T(\delta)=\delta$。按商序的位置编号，这张求值表就是一个严格递增的 $F:\delta\to\delta$，且

$$
F(T(\alpha))=J(\alpha)\qquad(\alpha<\delta).
$$

把 $e_K$ 也按商序位置改写成 $E_K:\tau_c\to K(c)$。则对每个 $K\in Q_0$，

$$
K(\tau_\beta)=T(K(\beta))\quad(\beta\leq c),\qquad
K(E_K)=F\restriction T(K(c)). \tag{4}
$$

第一式由商的定义。第二式中 $E_K$ 用 $K\restriction V_\rho$、$x$、$U$、$\mu$ 和 $c$ 计算，取 $c+\omega<\rho<\delta$ 即可容纳所有输入函数。将定义随 $K$ 搬运时，$K(K\restriction V_\rho)=J\restriction V_{K(\rho)}$，输入函数也恰好扩充到所有 $\nu\to K(c)$ 的函数。得出的求值与 $F$ 在相应初段逐项一致。此处没有对整张 $F$ 应用 $K$。

由前篇的统一跳跃及 (4)，

$$
K(c)<K(\sigma)<T(K(c)),\qquad
\sup_{\xi<K(\sigma)}F(\xi)\leq K(B')<F(K(\sigma)). \tag{5}
$$

若 $K(c)<L(c)$，将 $\forall\beta<c\ (\tau_\beta<c)$ 随 $L$ 搬运，得 $T(K(c))<L(c)$。因此不同的 $K(c)$ 给出两两分开的区间，每个区间内同一个 $F$ 都有跳跃。这个推论使用整个初段的有界断言的初等性，逐个搬运旧坐标不足以覆盖新初段。

**边界。** 严格递增函数可以有无界多个跳跃。(5) 还没有排除这个可能。可进一步检验 $T$ 的闭包点与 $F$ 的跳跃是否存在更强的约束。必须同时使用 $F(T(\alpha))=J(\alpha)$ 和根方程，不能直接把 $F$ 当作连续函数或当作 (3) 允许的低参数运算。

[第三十四轮的推导](JumpTransport.md)已用根方程把保留子族中这些区间的跳跃追溯到同一个低处的跳跃，未排除该跳跃。
