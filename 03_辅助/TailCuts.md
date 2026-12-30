# 沿整条真实序列检查区间上端点

[有限次正则基数预测](RegularGaps.md) · [第六轮右秩函数](../01_主线/RightMap.md) · [项目索引](../README.md)

## 1　把逐步区间放入同一个递增族

固定[第七轮运算表](RegularGaps.md)，加入[第五轮定理 J](../01_主线/FixedRanks.md)中 $J(\alpha,\beta)$ 的按序取项运算，序号小于 $\delta$。这仍是一个序数可定义的有限元运算。沿一条真实序列写
$$
M_n=M(n,u_n),\qquad \sigma=\sup_{n<\omega}w_n\le H.
$$

**等式。** $M_{n+1}=M(u_n,w_n)$。向右的包含由 $u_{n+1}\in J(u_n,w_n)$，向左由 $u_n,w_n\in C(u_{n+1})$。特别地 $M_n\subseteq M_{n+1}$，$w_n\in M_{n+1}$。对任一固定运算表，[右秩避开定理](Marginal.md)允许选取一条同时满足
$$
\forall n\quad w_n\notin M_n
$$
的真实序列。以下讨论任何满足这一条件的真实序列。因此 $M_n\subsetneq M_{n+1}$，并且 $M_n$ 不含任何 $w_m$（$m\ge n$）。

定义当前上端点及其 HOD 共尾度
$$
\gamma_n=\min(M_n\setminus(w_n+1)),\qquad
\kappa_n=\operatorname{cf}^{\mathrm{HOD}}\gamma_n .
$$
由引理 U，$\kappa_n\ge\lambda$。$\gamma_n$ 未必能由状态唯一确定，但它在 $M_n$ 内，可由状态和一个低序数索引给出。可以统一遍历所有候选端点，无需额外告知预测器哪一个是实际端点。

## 2　上端点的二分

**定理 X。** 恰有以下一种情况发生。

1. 无穷多个 $n$ 满足 $\gamma_n<w_{n+1}$。这些 $n$ 上的 $\gamma_n$ 严格递增，共尾于 $\sigma$，且各自的 HOD 共尾度至少为 $\lambda$。
2. 存在 $N$ 和一个固定的 $\gamma$，使对所有 $n\ge N$ 都有 $\gamma_n=\gamma$。此时 $\sigma\le\gamma$，对 $\kappa=\operatorname{cf}^{\mathrm{HOD}}\gamma$ 及 $f=f_\gamma$，每个 $n\ge N$ 都满足
$$
\begin{aligned}
b_n&=\sup(M_n\cap\kappa)<\kappa,\\
i_n&=\min\{i<\kappa:w_n\le f(i)\},\\
b_n&\le i_n<b_{n+1},\qquad
w_n\le f(i_n)<w_{n+1}.
\end{aligned} \tag{1}
$$
本篇 $b_n$ 仅指这里的下端点，不是生成超滤子的种子。

证明。不能有 $\gamma_n=w_{n+1}$，因为 $\gamma_n\in M_n\subset M_{n+1}$。若跨越发生无穷多次，由 $w_n<\gamma_n<w_{n+1}$ 和右秩严格递增立即得到第一项。否则从某步起 $w_{n+1}<\gamma_n$，故 $\gamma_{n+1}\le\gamma_n$。非增序数列最终恒定，得到第二项中的 $\gamma$。

在恒定之后，$\gamma,\kappa\in M_n$。若有 $j\in M_n\cap\kappa$ 且 $j\ge i_n$，则 $f(j)\in M_n\cap[w_n,\gamma)$，与端点定义矛盾。所以 $b_n\le i_n$。而 $w_n,\gamma\in M_{n+1}$，取反向下标和求值得 $i_n,f(i_n)\in M_{n+1}$。由后继封闭及 $\kappa$ 是极限得 $i_n<b_{n+1}$，由 $\gamma_{n+1}=\gamma$ 得 $f(i_n)<w_{n+1}$。这证明了 (1)。第二项显然排除第一项。

**上确界的精确形式。** 第二种情况下令 $\tau=\sup_{n\ge N}b_n=\sup_{n\ge N}i_n\le\kappa$。则
$$
\operatorname{cf}^V(\tau)=\omega,\qquad
\sigma=\sup_{i<\tau} f(i),\qquad
\sigma=\gamma\ \Longleftrightarrow\ \tau=\kappa .
$$
由 (1) 及 $f$ 的严格递增共尾性得到。若 $\tau<\kappa$，则右端上确界至多是 $f(\tau)<\gamma$。因此若另知 $\operatorname{cf}^V\kappa>\omega$，就必有 $\sigma<\gamma$。仅知 HOD 中正则不能作此推断。

## 3　什么时候能锁定一个正则基数

若 $\sigma$ 下方的 HOD 共尾度至少 $\lambda$ 的序数在 $\sigma$ 内有界，定理 X 第一项就不可能。此时第二项给出了同一个 $\kappa$。更具体地，若
$$
\sigma=\lambda\cdot\eta+\zeta,\qquad 0<\zeta<\lambda,
$$
则 $(\lambda\cdot\eta,\sigma)$ 内没有 HOD 共尾度至少 $\lambda$ 的序数。因而上端点必定最终固定，且 $\gamma>\sigma$，最后一条因为 $\operatorname{cf}^{\mathrm{HOD}}\sigma<\lambda$。

还可把 $\lambda$ 本身、按 $\lambda$ 作左除的商、余数、对应块的起点及块内加法加入运算表（在 $H$ 处截断，越界留空；此处用 $H>\lambda$，由[高起点下界](Marginal.md)）。若右秩尾段全部在同一块 $[\lambda\cdot\eta,\lambda\cdot(\eta+1))$，从尾段第二项起，$M_n$ 已经含有块起点和截断到 $H$ 的块终点，因为 $w_{n-1}\in M_n$。块内部的每个点 HOD 共尾度都小于 $\lambda$，故 $\gamma_n$ 只能等于块终点。若终点被严格截短，则它也有小共尾度，矛盾。因此一条全程避开的序列在这种情形下必有
$$
\gamma_n=\lambda\cdot(\eta+1)\le H,\qquad \kappa_n=\lambda
$$
从某步起成立。直接取余数 $\xi_n$，有
$$
\sup(M_n\cap\lambda)\le\xi_n<\sup(M_{n+1}\cap\lambda).
$$
这里使用 $M_n\cap\lambda$ 是初段，以及块内加法、取余数都在表中。若所有后续右秩都在同一块，预测余数就足以预测右秩。

## 4　严格下端点仍可能低估跳跃

固定上述运算表。再给定任意序数可定义的部分函数 $g(n,u_n)<\lambda$。可以选取一条全程避开该表的真实序列，使得**每当** $n>0$ 且 $w_n$ 与 $w_{n-1}$ 在同一块内，
$$
w_n=\lambda\cdot\eta+\xi_n\quad\Longrightarrow\quad \xi_n>g(n,u_n)
$$
在右侧有定义时成立。

证明。预测器遍历 $M_n$ 中的候选块起点。每个起点加入从那里起长度 $g(n,u_n)+1<\lambda$ 的区间，与 $I$ 取交。加上枚举整个 $M_n$ 的规则，仍可统一使用 $h$ 个输入。由[定理 T](../01_主线/OrbitCover.md)及第三轮避开结论，选一条每一步都漏掉的真实序列。相邻同块时块起点已经在 $M_n$，结论成立。特别地可以令 $g$ 是从状态统一算出的 $\sup(M_n\cap\lambda)$，或者它的任意预定的 $\lambda$ 内增大值。

这个结论没有保证选出的序列最终留在同一块。它也没有构造一条对所有 $g$ 同时适用的序列。要利用余数上界反证，必须兼顾会跨块的见证。

## 5　回到最终可恢复情形

若从 $m$ 起总可恢复，[第四轮](Marginal.md)给出所有 $i\ge m$ 的 $w_i<u_m$。因 $u_m\in M_i$，上端点都满足 $\gamma_i\le u_m$。更强地，$M_i$ 含有 $u_m$ 所在块的起点 $a$，并含有 $[a,u_m]$ 中的每个点。理由是 $u_m$ 的余数在 $M_i\cap\lambda$ 中，所有更小余数也在其中。因此
$$
\boxed{\quad i\ge m\quad\Longrightarrow\quad
w_i<\lambda\cdot\lfloor u_m/\lambda\rfloor,\quad}
$$
其中商由 $u_m=\lambda\cdot\eta+\xi$、$\xi<\lambda$ 定义。这是对全程避开本篇运算表的真实序列的加强，不能去掉避开条件。如果 $u_m$ 的块编号是有限序数，右秩尾段所在的块号非减且只有有限种可能，于是必落入第 3 节的单块情形。块号一般不必有限。

**结论范围。** 新的必要条件是端点二分、固定情形的交错不等式和恢复时的整块排除。要推出矛盾还缺对跨越情形的控制，以及对留在正则基数内的新坐标的统一上界。尚不能仅由 $\operatorname{cf}^{\mathrm{HOD}}\gamma\ge\lambda$ 推出所需结论。

