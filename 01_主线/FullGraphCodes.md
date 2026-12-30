# 完整嵌入需要多高的编码

第三十三轮　2026-12-28　[逐坐标覆盖](WellorderedBounds.md) · [根族的局部结构](RootFibres.md)

[逐坐标覆盖定理](WellorderedBounds.md)允许一格放许多嵌入。本篇改为一格至多一张完整的图。使用 Goldberg 的超积定理，单独标出这一外部依赖。下文不需要 $\delta$ 正则或等于后继基数。

## 1　结论

在 $\mathsf{ZF}(j)$ 中，令 $\delta>\lambda$ 为 $j$ 固定的极限序数，$J=j\restriction V_\delta$，$\mathcal E_\delta$ 为 $V_\delta$ 的非平凡初等自嵌入集合。写 $A\preceq^*B$ 表示存在从 $B$ 的子集到 $A$ 的满射。取

$$
\theta=\Theta(V_\delta)=\min\{\alpha:\alpha\npreceq^*V_\delta\}.
$$

由纯定义 $j(\theta)=\theta$，且 $\theta>\delta$，因为 $\delta\subseteq V_\delta$。这里直接用 $V_\delta$ 作部分满射的源，勿与文献中遍历 $S\in V_\delta$ 作源的 $\theta_\delta$ 混用。

**定理。** 若 $J\in j(X)$ 且 $X\subseteq\mathcal E_\delta$，则对任意集合 $Y$ 和序数 $\gamma$，

$$
X\preceq^*Y\times\gamma\quad\Longrightarrow\quad
\theta\preceq^*Y. \tag{1}
$$

特别地，任意序数长度的表即使每行允许 $V_\delta$ 中的任意对象作索引，也无法列出 $X$ 的全部成员。允许 $V_{\delta+1}$ 即可，因为每个 $K$ 的图都是 $V_\delta$ 的子集。因此使 $X\preceq^*V_\rho\times\gamma$ 对某个序数 $\gamma$ 成立的最小 $\rho$ 为 $\delta+1$。单射 $X\hookrightarrow V_\rho\times\gamma$ 反转后给出部分满射，所以单射版本有相同的精确最小值。

## 2　由一张图读出一个序数像集

先说明如何由 $J$ 和 $\delta$ 恢复 $j\,''\theta$。每个 $\alpha<\theta$ 都有一个编码 $(D,R)$，其中 $D\subseteq V_\delta$，$R\subseteq D\times D$ 是商序型为 $\alpha$ 的预良序。给定部分满射，按其值的大小比较即可。$D,R$ 都是 $V_\delta$ 的子集，因为 $\delta$ 是极限。

对任一 $K\in\mathcal E_\delta$ 以及 $A\subseteq V_\delta$，在外部定义

$$
K^+(A)=\bigcup_{\xi<\delta}K(A\cap V_\xi).
$$

当 $K=J$ 时，$J^+(A)=j(A)$，因为右边逐项是 $j(A)\cap V_{j(\xi)}$ 且 $\sup j\,''\delta=\delta$。定义 $d(K)\subseteq\theta$ 为所有如下序数 $\beta<\theta$ 的集合。某个上述编码 $(D,R)$ 经 $K^+$ 逐分量作用后仍为预良序，且商序型为 $\beta$。该定义只需集合参数，对一般的 $K$ 不假设不同编码产生相同结果。

当 $K=J$ 时，每个编码的像由初等性具有商序型 $j(\alpha)$。每个 $\alpha<\theta$ 至少有一个编码，故

$$
d(J)=j\,''\theta. \tag{2}
$$

无需同时选定代表。函数 $d$ 由 $\delta$ 纯定义，故 $j(d)=d$。

## 3　核对超积定理的全部条件

使用 [Goldberg, Theorem 3.27](https://arxiv.org/pdf/2006.01084#page=20)。该定理要求 $U$ 是 $Y\times\gamma$ 上的超滤子，超积映射 $j_U$ 有临界点，$\theta$ 不低于该临界点，$j_U(\theta)=\theta$，且 $j_U\,''\theta$ 在超积中。结论为 $\theta\preceq^*Y$。以下逐项核实，写法参考同文 [Theorem 3.30 的证明](https://arxiv.org/pdf/2006.01084#page=23)。

令 $I=Y\times\gamma$，取部分满射 $f:I\rightharpoonup X$。由 $J\in j(X)$，存在 $z\in j(\operatorname{dom}f)$ 使 $j(f)(z)=J$。定义

$$
U=\{B\subseteq I:z\in j(B)\}.
$$

这是集合，布尔运算的初等性给出超滤子性质。设 $S(i)=d(f(i))$，定义域外令 $S(i)=\varnothing$。由 (2) 得

$$
j(S)(z)=j\,''\theta. \tag{3}
$$

**序数段。** 对序数值函数，$[u]_U\mapsto j(u)(z)$ 保持并反射相等和严格大小，因为相应比较集合属于 $U$ 当且仅当其像含 $z$。于是对任意非零序数 $\nu$，超积中常值 $\nu$ 以下的序数段良基，序型介于 $\nu$ 与 $j(\nu)$ 之间。下界来自所有小于 $\nu$ 的常值，上界来自求值嵌入。几乎处处小于 $\nu$ 的函数可在例外处改为零。这也说明为什么此处只需考察集合大小的商序。零的情形直接成立。故 $j_U(\theta)=\theta$，且 $j_U$ 固定 $\kappa=\operatorname{crit}(j)$ 以下的每个序数。

**临界点。** 令 $u(i)$ 为 $f(i)$ 移动的最小序数，不适用时取零。则 $j(u)(z)=\kappa$。这个类严格在所有 $\alpha<\kappa$ 的常值类之上，在 $\kappa$ 的常值类之下。因此 $j_U(\kappa)>\kappa$，临界点恰为 $\kappa$。

**像集。** 每个 $\alpha<\theta$ 都满足 $\{i:\alpha\in S(i)\}\in U$。若 $h(i)\in S(i)$ 在 $U$ 意义下几乎处处成立，则 $j(h)(z)\in j(S)(z)$，由 (3) 有 $j(h)(z)=j(\alpha)$ 对某个 $\alpha<\theta$ 成立。故 $\{i:h(i)=\alpha\}\in U$。这正是 [Goldberg, Definition 3.22 和 Lemma 3.23](https://arxiv.org/pdf/2006.01084#page=17) 给出的像集判据，得到 $[S]_U=j_U\,''\theta$。

定理的条件齐备，得 (1)。全程没有假定无选择超积满足一般的 Łoś 定理，也没有把 $j_U$ 和给定的 $j$ 认作同一映射。$\square$

## 4　可以反复删除孤立的嵌入

对 $P\subseteq\mathcal E_\delta$，若存在 $\alpha<\delta$ 使 $K\in P$ 是其中唯一具有前缀 $K\restriction V_\alpha$ 的成员，称 $K$ 在 $P$ 中孤立。每个前缀都是 $V_\delta$ 的元素，因为值在 $V_{K(\alpha)}$ 中，有限次配对只增加有限秩。

给定任意序数长的集合序列 $(P_i:i<\gamma)$。所有在某个 $P_i$ 中孤立的成员组成的并集 $U_0$ 可由 $V_\delta\times\gamma$ 部分满射。用一个 $V_\delta$ 参数编码 $(\alpha,t)$，输出 $P_i$ 中唯一以 $t$ 为该前缀的成员，不唯一便不定义。定理给出

$$
J\notin j(U_0). \tag{4}
$$

即使阶段数不小于临界点，仍然可以一次性排除所有被孤立的元素。这一点可与[有界组删除](WellorderedBounds.md)并用，两类被删除集合的并只需用有限并的初等性。

**分辨率差异。** 在 $\delta=\eta^+$ 的指定层上，知道 $K\restriction V_\eta$ 已经知道 $K$ 在 $\delta$ 以下的全部序数值。但对于保留 (1) 所用像成员条件的集合，不能把整张图一致地还原成一份低秩参数和一个序数索引。下一篇在同一个子族中同时实现这两种现象。
