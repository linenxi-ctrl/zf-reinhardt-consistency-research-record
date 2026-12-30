# 用闭无界集给出一族统一预测器

[正则基数坐标](RegularGaps.md) · [整列区间](TailCuts.md) · [项目索引](../README.md)

仍用 $s=(n,u_n)$，$\lambda=(h^+)^{\mathrm{HOD}}$，$H=H(h)>\lambda$。本篇用到的闭无界集均属于 HOD，在 $\lambda$ 中无界并含所有小于 $\lambda$ 的极限点。这个定义对 $V$ 和 HOD 绝对。序列本身不要求属于 HOD。

## 1　按状态编号，先于闭无界集固定运算表

固定一个序数可定义的联合序列子族 $\mathcal B$，可以是[第六轮整个联合族](../01_主线/OrbitCover.md)。定义
$$
Y_s=\{w_n:\text{某个 }\mathcal B\text{ 中的见证在第 }n\text{ 步状态为 }s\}.
$$
每个 $Y_s$ 是序数可定义的序数集。令
$$
D=\{s: |Y_s|^{\mathrm{HOD}}\le\lambda\}.
$$
对 $s\in D$，在 HOD 中统一选择首个单射 $q_s:Y_s\to\lambda$，并使用其部分逆。把 $(n,u_n,y)\mapsto q_s(y)$、逆运算、$\lambda$ 及[前两篇](TailCuts.md)的运算放入同一固定表中。此后不因选择不同闭无界集而改变表。

沿联合序列令
$$
a_n=\sup(M_n\cap\lambda)=M_n\cap\lambda<\lambda,\qquad
a_\infty=\sup_n a_n\le\lambda .
$$
等式中把序数视为其前驱集。由于 $M_n\subseteq M_{n+1}$，$a_n$ 非减。若 $s\in D$，则
$$
q_s(w_n)\in M_{n+1}\cap\lambda,\qquad q_s(w_n)<a_{n+1}.
$$
此处 $M_{n+1}$ 同时含有 $u_n,w_n$，对照[整列篇 §1](TailCuts.md)。在全程避开 $M_n$ 的序列上，逆运算还给出 $a_n\le q_s(w_n)$。以下预测器只需上界。

## 2　一个真正可执行的集合论规则

**定理 Y。** 给定任一 HOD 中的闭无界集 $K\subseteq\lambda$，存在一个序数可定义的统一预测器，命中 $\mathcal B$ 中满足下列全部条件的每一条序列至少一次。

1. 有无穷多个 $n$ 的状态 $s_n$ 属于 $D$。
2. $a_\infty<\lambda$。
3. $a_\infty\notin K$。

**构造。** 输入状态 $s$ 后，以固定运算表计算 $a(s)$。若 $s\in D$，取
$$
d(s)=\min\{\xi\in K:a(s)<\xi\}<\lambda,
\qquad
G(s)=\{y\in Y_s:q_s(y)\le d(s)\}.
$$
若 $s\notin D$，令 $G(s)=\varnothing$。因为 $d(s)+1<\lambda$，可在 HOD 中从 $h$ 满射到 $d(s)+1$，再接上 $q_s$ 的部分逆。这是一个使用 $h$ 个输入的规则。$K$ 是 HOD 中的序数集，故其定义所需的有限序数参数可事先写入规则。计算 $a(s)$ 的表不含临时加入的 $K$ 或 $d$。

**验证。** 若一条序列全程避开，每次 $s_n\in D$ 都有
$$
a_n<d(s_n)<q_{s_n}(w_n)<a_{n+1}.
$$
若这样的 $n$ 无穷，夹在中间的 $d(s_n)$ 就构成严格递增且在 $a_\infty$ 中共尾的序列，故 $\operatorname{cf}^V a_\infty=\omega$。如果 $a_\infty<\lambda$，由闭性 $a_\infty\in K$。这与条件 2、3 冲突。

本论证不从 HOD 内的正则性推出 $a_\infty<\lambda$。每个 $a_n$ 都在 HOD 内小于 $\lambda$，整条外部序列仍可能共尾于 $\lambda$。若额外知道 $\operatorname{cf}^V\lambda>\omega$，才可自动满足条件 2。

## 3　把剩余问题变成三个可检验的情形

取 $\mathcal B$ 为整个真实族。至少有下面一项成立，三项不要求互斥。

* 存在真实序列，从某步起始终有 $|Y_{s_n}|^{\mathrm{HOD}}>\lambda$，也就是至少为 $(\lambda^+)^{\mathrm{HOD}}$。
* 存在真实序列，无穷多个状态落入 $D$，且 $a_\infty=\lambda$。这蕴涵 $\operatorname{cf}^V\lambda=\omega$。
* 下列集合在 HOD 中是 $\lambda$ 的平稳子集：
$$
S=\{\alpha<\lambda:\exists\text{真实序列}\ 
[\,s_n\in D\text{ 无穷多次},\ a_\infty=\alpha,\
\operatorname{cf}^V\alpha=\omega\,]\}.
$$

证明。$S$ 由序数参数在 $V$ 中定义，且元素均为序数，故 $S\in\mathrm{HOD}$。这不表示 HOD 内部也能看见那些序列。若前两项都失败，对任一 HOD 中的闭无界集 $K$，由第三轮及[右秩加强](Marginal.md)有一条序列全程避开第 2 节预测器。由上节验证必有 $a_\infty\in S\cap K$。因此 $S$ 在 HOD 中平稳。

**可加强之处。** 可以先任意指定另一个统一预测器 $G_0$，把它与第 2 节规则合并。若前两种情形在避开 $G_0$ 的序列中均不发生，则只用这些序列定义的 $S$ 仍在 HOD 中平稳。每个 $K$ 可对应不同的真实序列。即使 $\operatorname{cf}^V\lambda>\omega$，也没有证明 $S$ 在 $V$ 中遇到所有非 HOD 的闭无界集。

## 4　可以直接使用的区间版本

在 $\lambda$ 分块后，不必要求整个 $Y_s$ 可注入 $\lambda$。若给定一个由 $s$ 统一枚举的至多 $h$ 个块的列表，只考虑落在这些块中的候选。它们在 HOD 中可注入 $h\times\lambda$，故可统一注入 $\lambda$。将第 1 节的 $Y_s$ 换成这个子集，表中加入相应的部分编码和逆。定理 Y 的第 1 个条件相应改成有无穷多步实际命中所列块之一，验证逐字相同。

例如 $n>0$ 时列出 $M_n$ 里所有可见的块起点，因 $w_{n-1}\in M_n$，其中包括前一右秩所在块。为避免循环，先用未加入新编码的表枚举块，再用加入新编码的表计算 $a_n$。于是任何有无穷多次相邻同块的序列，只要新表给出的 $a_\infty<\lambda$ 且避开事先指定的 $K$，都能由同一规则命中。全程避开该规则的序列若只有有限次落入可见块，则最终每一步的右秩都进入此前那张表未枚举的块。

**目前的缺口。** 这给出对明确子族的统一覆盖，未能覆盖全部真实序列。特别是“对每个 $K$ 有不同的漏网序列”与“固定一条序列同时通过所有 $K$”不可交换。要得到反证，需进一步限制过宽的候选族和外部共尾的情形，并找到一个 HOD 中的闭无界集避开剩余极限点，或另行覆盖该部分。

