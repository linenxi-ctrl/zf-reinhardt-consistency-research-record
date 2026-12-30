# 从任意宽度降到共尾度上的极限问题

[最小候选数与定理 Z](LeastWidth.md) · [上一轮](../03_辅助/ClubCover.md) · [项目索引](../README.md)

本文的二分在[后续加强](TraceIdeal.md)中得到进一步限制。

沿用最小 HOD 基数 $\chi$、固定规则 $F$、正族 $\mathcal B=B_F$ 及真实命中下标 $p_n$。小族表示存在一个只用 $h$ 个输入的序数可定义统一规则，在每条成员上命中无穷多次。下文“删去小族”都指删去序数可定义的小族，并保留正性。

取
$$
\mu=\operatorname{cf}^{\mathrm{HOD}}\chi,\qquad
f:\mu\longrightarrow\chi
$$
为 HOD 中规范选取的严格递增共尾映射，$\mu=\chi$ 时用恒等。$\mu$ 是 HOD 正则基数。对有定义的 $p_n$ 令
$$
j_n=\min\{i<\mu:p_n\le f(i)\}.
$$
这里 $j_n$ 是序数下标，与背景类嵌入 $j$ 无关。每条成员有无穷多个这样的下标。

## 1　若 $\mu\le h$，命中下标必须在外部共尾

对 $i<\mu$ 使用[上一篇](LeastWidth.md)的小族 $B_{f(i)}$。因 $\mu\le h$，它们的并仍为小族。删去这个并以后，剩余每条序列都满足
$$
\forall t<\chi\quad\text{只有有限多个有定义的 }p_n\le t.
$$
因此
$$
\boxed{\quad\operatorname{cf}^V\chi=\operatorname{cf}^V\mu=\omega .\quad}
$$
证明中只须取一条剩余序列。它有无穷多次命中，依自然数顺序列出这些位置，$p_n$ 在 $\chi$ 中共尾，对应的 $j_n$ 在 $\mu$ 中共尾。两者均为无限极限序数。没有要求下标逐项递增。

## 2　若 $\mu>h$，统一确定极限

使用[第七轮](../03_辅助/RegularGaps.md)的有限运算表，加上从 $(n,u_n,w_n)$ 计算最小命中下标以及对应 $j_n$ 的运算。保留 $J$ 取项运算，使
$$
M_n=M(n,u_n)\subseteq M_{n+1},\qquad
w_n\in M_{n+1},\qquad j_n\in M_{n+1}\ \text{（当有定义）}.
$$
$F,\chi,\mu,f$ 都预先固定。表的输入输出仍不超过 $H$，因为 $\mu\le\chi\le H$。取
$$
a_n=\sup(M_n\cap\mu),\qquad A=\sup_n a_n.
$$
$M_n$ 在 HOD 中有 $h$ 上的枚举，故 $a_n<\mu$。后继封闭给出每个有定义的 $j_n<a_{n+1}$。这里没有把 $M_n\cap\mu$ 当作初段，$\mu$ 大于 $\lambda$ 时尤其要区分。

**定理 AA。** 可以固定一个正子族 $\mathcal B^*\subseteq\mathcal B$，使每个成员的 $a_n$ 非减且不最终恒定，并且
$$
\boxed{\quad
A=\sup_{p_n\downarrow}j_n,\qquad
\forall i<A\ \ \exists N\ \ \forall n\ge N\quad
(p_n\downarrow\Longrightarrow j_n>i).
\quad} \tag{2}
$$
特别地 $\operatorname{cf}^V A=\omega$。$A$ 也可能等于 $\mu$。

证明。把[定理 Z](LeastWidth.md)用于单值列表 $g(s_n)=f(a_n)$，取删去相应小族后的 $\mathcal B^*$。对每个 $m$，充分晚的所有有定义的 $p_n$ 都大于 $f(a_m)$，所以 $j_n>a_m$。又 $j_n<a_{n+1}$。因此每个 $a_m$ 都会被后续某个 $a_{n+1}$ 严格超过，且两个上确界相等。对任意 $i<A$ 先取 $a_m>i$，再用刚才的最终严格界，即得 (2)。证毕。

**与运算表无关的描述。** 在 $\mathcal B^*$ 上，$A$ 仅由实际命中下标决定。对同一 $F,f$ 的两张不同允许表，去掉两个小例外族以后，两个上确界一致。不主张可以同时删去所有序数可定义的例外族。

## 3　闭无界集的补集上有统一预测器

**定理 AB。** 若 $\mu>h$，给定 HOD 中任一闭无界集 $K\subseteq\mu$，则
$$
\{\vec v\in\mathcal B^*: A(\vec v)<\mu,\ A(\vec v)\notin K\}
$$
是小族。规则从真实状态读入 $n,u_n$，使用 $h$ 上的附加输入。

证明。令 $d(s_m)=\min(K\setminus(a_m+1))$。把定理 Z 用于 $g(s_m)=f(d(s_m))$。如果序列没有落入此次删去的小族，则对每个 $m$，所有充分晚的命中位置都满足 $j_n>d(s_m)$。故
$$
a_m<d(s_m)< A,\qquad d(s_m)\in K.
$$
由 $A=\sup_m a_m$，这些点在 $A$ 内共尾。若 $A<\mu$，闭性给出 $A\in K$。反过来，所示例外族中的每条序列必由定理 Z 的合并规则反复命中。证毕。

和[第七轮定理 Y](../03_辅助/ClubCover.md)相比，本篇的覆盖不再要求每个状态只有 $\lambda$ 个候选，并把命中次数提高到无穷。代价是先由最小性选出正子族 $\mathcal B$。没有证明全族的每条序列都在其中。

## 4　归结为两种情形

至少有以下一种情形。

1. $\operatorname{cf}^V\chi=\operatorname{cf}^V\mu=\omega$，且存在一个正子族，每条成员的实际命中下标均最终超过 $\chi$ 内的任意给定界。
2. $\mu>h$，存在正子族 $\mathcal D\subseteq\mathcal B^*$，每个成员均有 $A<\mu$。对任意序数可定义正子族 $\mathcal E\subseteq\mathcal D$，
$$
S_{\mathcal E}=\{A(\vec v):\vec v\in\mathcal E\}
$$
在 HOD 中是 $\mu$ 上的平稳集，且其每个点在 $V$ 中的共尾度都是 $\omega$。

证明。$\mu\le h$ 已由第 1 节处理。若 $\mu>h$，把 $\mathcal B^*$ 按 $A=\mu$ 和 $A<\mu$ 分成两部分，至少有一部分为正。第一部分为正时，由 (2) 得 $j_n$ 最终超过每个 $i<\mu$，从 $j_n>i$ 反推 $p_n>f(i)$。于是得到第一种情形。第二部分为正时，取其为 $\mathcal D$。$S_{\mathcal E}$ 是序数可定义的序数集，因而属于 HOD。若有 HOD 中的闭无界集与它不交，由定理 AB 便知 $\mathcal E$ 是小族，矛盾。

只要第一种情形出现在某个正子族上，就不能仅靠 HOD 内的正则性排除它。第二种情形不要求这些点在 HOD 内也有可数共尾列。

## 5　进一步检验，极限能否由较早状态点名

对 $\mu>h$ 的 $\mathcal D$，若任一统一 $h$ 上列表 $L(s)$ 中曾出现真实极限 $A$，则这些序列合起来是小族。事实上把列表值截在 $\mu$ 内，再施加 $f$。由于每个真实 $j_n<A$，所有有定义的 $p_n$ 都不超过 $f(A)$。因此定理 Z 直接给出反复命中规则。更一般地，只要列表中曾有某个 $i$ 满足 $A\le i<\mu$，证明仍同。

因而对每个预先指定的 $L$，删去一个小族后，所有曾经出现过的有效列表值都严格小于 $A$。这比单独断言 $A$ 落在某个闭无界集中保留了更多信息。它并不允许把 $A$ 自身作为规则的初始参数逐条加入。

**还缺的部分。** 原先“候选集过宽”的独立障碍在最小宽度的正子族上已转为共尾或平稳两种情形。要反证，必须排除这些正子族。以上第 1、2 节以后的推导主要使用以前的秩可从以后状态用短表读出这一性质，还需利用两图产生的超滤子本身来施加额外限制。

