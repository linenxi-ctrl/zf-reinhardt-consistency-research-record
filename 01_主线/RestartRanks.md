# 每个实际父秩都有一个保留后续固定关系的真实起点

[第二十四轮的单支树](SharpPrediction.md) · [乘积引理](RankCones.md) · [定理 Q](OrbitCover.md) · [填充种子](OrderedReadings.md)

在项目 $\mathsf{ZF}(j)$ 的同一对加强高度的图上工作。一直用 $M=\mathrm{HOD}$ 中的双射 $q:\mu\to P$，$\mu=|P|^M$。记 $a(s)$ 为标签 $s<\mu$ 的实际首秩，$u_n^s,w_n^s$ 为该行父秩与右秩。下文不要求 $\mu=\sigma$。等价符号 $\equiv$ 表示对所有基础图逐项固定的条件相同，并不表示超滤子或序数相等。

## 1　合并有限个真实起点

写 $K=\{v,\Phi(h)\}$ 为[固定填充的两个常量](OrderedReadings.md)。有
$$
\{a(s)\}\equiv K\cup\{\Phi(q(s))\}.
$$
对非空有限 $A\subseteq P$，令 $J(A)$ 为 $P$ 中满足 $\{J(A)\}\equiv A$ 的最小序数。存在性由[乘积引理](RankCones.md)反复有限次应用。这一取最小的操作只用 OD 的序数关系。不要求同时选定实现各秩的超滤子。

对非空有限标签集 $S$，令 $s_* =q^{-1}(J(q[S]))$。定理 P 保持等价，故
$$
\{a(s_*)\}\equiv\{a(s):s\in S\},\qquad
\forall n\quad\{u_n^{s_*}\}\equiv\{u_n^s:s\in S\}. \tag{1}
$$
第二式由定理 Q 及有限并相容性得到。任一固定 $n$，一个父秩就能在共同固定关系中代替这些行的全部末父秩。该断言没有给出从一行超滤子唯一取回其他行超滤子的算法。

## 2　把时刻 $b$ 搬到第零项

令 $s[0]=s$。对 $b\ge1$ 定义
$$
s[b]=q^{-1}\big(J(\{q(s),u^s_{b-1}\})\big).
$$
实际父秩都在 $P$。只须原标签和前一步的父秩，不用读取第 $b$ 步答案。现在
$$
\begin{aligned}
\{a(s[b])\}
 &\equiv K\cup\{\Phi(q(s)),\Phi(u^s_{b-1})\}\\
 &\equiv \{a(s),w^s_{b-1}\}
 \equiv \{u^s_b\}.
\end{aligned} \tag{2}
$$
末步用[定理 Q](OrbitCover.md)。对等价的首项逐次施加 $\Phi$ 再取有限并，利用 $T_n(T_b(A))=T_{n+b}(A)$，得到
$$
\boxed{\quad
\{u_n^{s[b]}\}\equiv\{u_{n+b}^s\},\qquad
\{w_n^{s[b]}\}\equiv\{w_{n+b}^s\}\quad(n,b<\omega).
\quad} \tag{3}
$$
这比仅有首次移动读数相同更强。反复搬动两次与直接搬动两步也在上述意义下等价。标签本身未必相同。

由 $r(u_b^s)=r(a(s))-b$，各个 $a(s[b])$ 的读数严格递减。特别地标签两两不同。若 $R(s)=r(q(s))\le P_0=\min_{y\in K}r(y)$，则
$$
R(s[b])=R(s)-b .
$$
因为 $r(a(s[b]))=\min(P_0,R(s[b])-1)=R(s)-1-b<P_0$。此处只用读数识别最低所需步数，(2) 和 (3) 本身不依赖读数商的选择。

## 3　一个与时间相容的标签操作

令 $D(s)=s[1]=q^{-1}(J(\{q(s),a(s)\}))$。迭代此操作，由 (3) 归纳得
$$
\{a(D^b(s))\}\equiv \{u_b^s\}\equiv\{a(s[b])\}.
$$
[上一轮](SharpPrediction.md)的操作 $F(s)=q^{-1}(a(s))$ 少了 $q(s)$ 这个分量。它保留了读数下降，但单个 $a(F^b(s))$ 尚未证明与 $u_b^s$ 等价。可证明的是
$$
\{a(F^j(s)):j\le b\}\equiv\{u_b^s\}. \tag{4}
$$
归纳时，$a(F^{j+1}(s))\equiv K\cup\{\Phi(a(F^j(s)))\}$。因此左侧第 $b+1$ 段等价于 $a(s)$ 与前一段的逐项 $\Phi$ 像的并，恰给出 $T_{b+1}(a(s))$。

## 4　把标签和秩的宽度对齐

沿用[实际宽度](ActualWidths.md)的 $W$，对任一序数集也按其最小 HOD 覆盖基数理解。若两列的对应有限前缀逐项共同固定等价，则一边的 HOD 覆盖对所有非空有限子集取 $C$ 的并即可覆盖另一边，代价至多取原基数和 $\delta$ 的最大值。原父秩列宽度 $\Lambda(s)>h$，故
$$
W(\{a(s[b]):b<\omega\})
=W(\{a(D^b(s)):b<\omega\})
=W(\{a(F^b(s)):b<\omega\})
=\Lambda(s).
$$
此外
$$
\boxed{\quad W(\{s[b]:b<\omega\})=\Lambda(s).\quad} \tag{5}
$$
右向覆盖用 $q(s)$ 和 $u^s_{b-1}$ 的 OD 运算。左向覆盖则从 $q(s[b])$ 取 $C$，必含 $u^s_{b-1}$。这一步不用从标签算出真实首秩。对 $F^b(s)$ 的标签列，去掉首项后通过 $q$ 正好得到上一行的 $a(F^b(s))$ 序列，故其宽度也等于 $\Lambda(s)$。对 $D^b(s)$，由 $q(D^{b+1}(s))$ 的固定性得到 $a(D^b(s))$ 的固定性，反向在 HOD 中从 $q(s)$ 和覆盖全部 $a(D^b(s))$ 的集合按 $J$ 取有限步闭包，故标签宽度相同。

**进一步的区分。** 对 $s[b]$，每个 HOD 大小严格小于 $\Lambda(s)$ 的 HOD 集合只命中有限多项。否则从命中的标签取 $q$ 再取 $C$，便命中任意晚的原父秩，违反[实际宽度 §2](ActualWidths.md)。这直接适用于原标签列。
