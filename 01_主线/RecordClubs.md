# 标签序号的闭包与 HOD 的闭无界集

[成功索引 §1](SuccessIndices.md) · [全序读数 §2](OrderedReadings.md)

写 $M=\mathrm{HOD}$。固定已经选出的同一列 $i_\xi<\sigma$，不随下面的函数或闭无界集重新选列。所有 HOD 基数和双射在 $M$ 中计算，读数和下标界在 $V$ 中计算。

## 1　不可能从严格更小的序号产生标签

对任一 OD 部分函数
$$
F:\sigma^{<\omega}\times h\rightharpoonup\sigma
$$
有
$$
\exists\xi_F<\nu\ \forall \xi\ge\xi_F\
\forall\vec j\in i_\xi^{<\omega}\ \forall t<h\quad
F(\vec j,t)\ne i_\xi. \tag{1}
$$
事实上把 $\vec j$ 逐项用 $q$ 编码，输出也用 $q$ 编码。由首次越界的定义，所有输入读数严格高于 $B_\xi=r(q(i_\xi))$。固定 OD 表的界在充分晚行也高于 $B_\xi$，故不能输出 $q(i_\xi)$。对空元组同样成立。若低输入为 $V_h$，先对固定的序号元组按低输入秩分层、将每层输出递增编号，用 $h$ 编码层和位置即可。

这里严格小于至关重要。若允许把 $i_\xi$ 本身交给 $F$，恒等映射就破坏 (1)。[成功索引 §2](SuccessIndices.md)中允许交出 $i_\xi$，其目标是比标签读数还低的真实首秩。

## 2　非初始序数时的闭包

令 $\rho_\xi=|i_\xi|^M$，$\theta_\xi=(\rho_\xi^+)^M\le\sigma$。只看 $i_\xi>\rho_\xi$ 的行。对无限 $M$ 基数 $\rho<\sigma$，给定一致 OD 的部分函数族
$$
f_\rho:((\rho^+)^M)^{<\omega}\times V_h\rightharpoonup(\rho^+)^M.
$$
则在所有足够晚的上述行，
$$
\boxed{\quad \vec j\in i_\xi^{<\omega},\ v\in V_h,\
 f_{\rho_\xi}(\vec j,v)\downarrow
 \quad\Longrightarrow\quad f_{\rho_\xi}(\vec j,v)<i_\xi.\quad} \tag{2}
$$
若某个值 $\beta\ge i_\xi$，因 $\beta<\theta_\xi$，在 $M$ 中有从 $\rho_\xi$ 到 $\beta+1$ 的满射。取规范的第一张，存在 $l<\rho_\xi$ 读出 $i_\xi$。于是有单个 OD 算法，从 $\rho_\xi,\vec j,l$ 及低输入先求 $\beta$，再查满射。这里所有序号都严格小于 $i_\xi$，故 (1) 排除充分晚的这种情形。若某行 $i_\xi=\rho_\xi$，这段解码使用了标签自身，证明不适用。

特别地，对任一一致 OD 选择的 $M$ 中的闭无界集 $C_\rho\subseteq(\rho^+)^M$，在满足 $i_\xi>\rho_\xi$ 的充分晚行有 $i_\xi\in C_{\rho_\xi}$。取函数把 $j$ 送到 $C_\rho$ 中严格大于 $j$ 的最小项。(2) 给出 $C_{\rho_\xi}\cap i_\xi$ 无界于 $i_\xi$，再用闭性。闭性与无界性都按序数次序判断，对给定的集在 $M,V$ 之间绝对。

## 3　固定后继基数处的推论

若 $\sigma=(\rho^+)^M$，则充分晚时 $\rho<i_\xi<\sigma$。因此同一列满足
$$
\boxed{\quad
\forall C\in M\ (C\subseteq\sigma\text{ 闭无界})\
\exists\xi_C<\nu\ \forall\xi\ge\xi_C\quad i_\xi\in C.\quad} \tag{3}
$$
对任意固定的 OD 结构 $\mathfrak A$，若其论域为 $\sigma$，语言为固定可数编号的一阶语言且解释按编号为 OD，则还有
$$
\forall^\infty_{\xi<\nu}\qquad
\mathfrak A\restriction i_\xi\prec\mathfrak A.
$$
这里表示有界行之外全部成立。把全部函数符号以及各存在公式按序数次序取最小见证的函数合并为一张 OD 表，编号放进低输入。用 (2) 给出子结构和全部存在见证的闭包，再用初等子结构判据。允许附加指定的有限个常元。不要求对所有结构有一个共同界。

## 4　初始序数行还有什么限制

把 $M$ 中的 $\alpha\mapsto\aleph_\alpha^M$ 限制在取值小于 $\sigma$ 的部分，应用 (1)。若充分晚的 $i_\xi$ 是 $M$ 的基数，写 $i_\xi=\aleph_\alpha^M$。因 $\alpha\le i_\xi$ 而 (1) 排除严格小于，得到
$$
i_\xi=\aleph_{i_\xi}^M.
$$
所以若有共尾多行是 HOD 初始序数，则 $\sigma$ 以下有共尾多 HOD 的阿列夫不动点。否则从某行起 §2 一直适用，但其中的 $\theta_\xi$ 仍可能变化。尚不能将 (3) 对固定 $\sigma$ 的断言无条件推广到 HOD 极限基数。

**对反证的意义。** 在后继分支，仅有 $\operatorname{cf}^V\sigma=\nu$ 不能代替 (3)。要排除该分支，足以独立证明每条这样的共尾列都有一个 HOD 闭无界集在共尾多行被漏掉。本文没有这一逆向结果。
