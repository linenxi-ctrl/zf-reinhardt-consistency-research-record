# 在可良序的测试代数上比较全部首次移动位置

[首次移动位置](FirstMovement.md) · [有限元组表与短列](ShortRows.md) · [投影与右秩](RightMap.md)

仍在项目的 $\mathsf{ZF}(j)$ 下。记 $M=\mathrm{HOD}$，$\kappa=\operatorname{crit}(j)$。在[短列 §1](ShortRows.md)定代码上界 $T$ 时，再要求它严格超过全部 $\pi(H+1,x)$（$x\in I$）。这只是在选图前增大一个集合界。固定此后的一对 $d,e$、实际首秩族 $S$、$\Phi$ 和测试列 $p_i$。全文不对 $\mathcal P(\omega)$ 使用超滤子引理。

## 1　只决定一批可良序的事件

对 $x\in I=[h,H)$ 写 $\ell_i(x)=L_{p_i}(\{x\})$，在约定的有限个初始空位填零。取 $\omega$ 的子集
$$
E(x,y,m,n)=\{i:\ell_i(x)+m\le\ell_i(y)+n\},
\qquad x,y\in I,\quad m,n\in\mathbb Z .
$$
令 $\mathcal B$ 为它们与全部有限集生成的布尔代数。其生成元由序数及整数的有限元组编号，每个元素又是有限布尔表达式的值。取最小表达式代码得到一个良序，未要求读数列或该良序为 OD。

按此良序递归。初始要求包含全部余有限集。轮到 $B$ 时，若加入 $B$ 后仍有有限交性质就加入，否则加入补集。后一分支合法，因为若两个方向都失败，各取一个见证失败的有限子族，合并就违反此前的有限交性质。极限步取并。最终在 $\mathcal B$ 内生成滤子 $\mathcal U$，每个元素或其补集恰有一个属于它，且不含有限集。$\mathcal U$ 是一个集合参数，秩低于 $\kappa$。这没有产生定义在所有实数上的选择算子，也没有要求 $\mathcal B=\mathcal P(\omega)$。

把所有 $\ell(x)+m$ 按 $\mathcal U$ 上相等取商，用 $\mathcal U$ 上的小于等于排序。记 $r(x)=[\ell(x)]$，平移写 $r(x)+m$。有限交性质及逐点整数序给出全序，平移保序，且每个 $r(x)$ 大于任意标准整数（可把常值列加入代数，新增比较都是有限或余有限事件）。以下“足够低”指在这个全序中小于某个固定读数。它不比较两个首秩作为序数的大小。

由首次移动定义，对每个固定 $x$，充分晚时 $p_i(x)=x$，从而
$$
r(\Phi(x))=r(x)-1. \tag{1}
$$
由定理 P，若有限非空 $A\subseteq I$ 且 $y\le_* A$，取一组见证低标记，充分晚时 $p_i$ 固定这组标记。逐次推前得到
$$
r(y)\ge\min_{a\in A}r(a).
$$
特别地，等价的有限集合具有同一个最小读数。由[定理 Q](OrbitCover.md)，首秩 $a$ 对应的实际历史满足
$$
r(u_n)=r(a)-n,\qquad r(w_n)=r(a)-n-1. \tag{2}
$$

## 2　OD 运算有一个固定的读数下界

由[短列 §1 式 (2)](ShortRows.md)，对任意固定 OD 表 $g:I^{<\omega}\times h\rightharpoonup I$，有 $b_g\in S$ 使
$$
g(\vec x,t)=y\quad\Longrightarrow\quad
r(y)\ge\min\big(\{r(b_g)+1\}\cup\{r(x):x\in\operatorname{ran}\vec x\}\big). \tag{3}
$$
这里每格都单独由余有限事件推出，格子可以有任意多个。未取无穷多事件的交。对由超滤子前缀与低输入给出的答案，先按[短列 §3](ShortRows.md)化成以各末父秩为分量的表。

若 $f$ 是 $I$ 的两个子集之间的 OD 双射，对它和逆映射各用一次 (3)。存在共同界 $D$，只要 $r(x)<D$ 或 $r(f(x))<D$，便有
$$
r(f(x))=r(x).
$$
因此在读数足够低时，任一预先固定的 OD 重编号都不能产生 (1) 那样的一步下降。

## 3　取共初族与 HOD 大小的分界

称 $X\subseteq I$ 共初，若对每个 $z\in I$ 都有 $x\in X$ 使 $r(x)<r(z)$。由 (1)，$I$ 共初且无最小读数。由[短列 §1 式 (3)](ShortRows.md)应用于单点，每个 $x\in I$ 有 $b\in S$ 满足 $r(b)\le r(x)-1$。故 $S$ 及 $P$ 均共初。

记 $\nu$ 为共初列的最小长度。在 $I$、$P$、$S$ 中计算均相同，因为可逐项取读数更低的最小序数首秩。从任意最短共初列出发，每步选一个比当前项和所有先前选中项都低的实际首秩，取最小可行序数即可。每一步需求的长度小于 $\nu$，故有这样的下界。于是有严格下降共初列，$\nu$ 在 $V$ 中为无限正则基数。所有读数列组成的实数集可按最小实现序数良序，由[短列 §2](ShortRows.md)的临界点论证，其序型小于 $\kappa$。所以
$$
\omega\le\nu<\kappa.
$$
若 $\lambda$ 是上一轮在 $S$ 上用最终严格不等式得到的最小无上界长度，则 $\lambda\le\nu$。因为最终严格不等式在 $\mathcal U$ 上成立，一列在新序中共初就不能在旧关系中有上界。未证明相等。

定义
$$
\sigma=\min\{|Y|^M:Y\in M,\ Y\subseteq I,\ Y\text{ 共初}\}.
$$
小于等于 $h$ 的 HOD 表被 (3) 的空元组情形统一挡住。令 $\mu=|P|^M$，得到
$$
\boxed{\quad h<\sigma\le\mu,\qquad
Y\in M,\ Y\subseteq I\ \Longrightarrow\
(Y\text{ 共初}\ \Longleftrightarrow\ |Y|^M\ge\sigma).\quad} \tag{4}
$$
为证反向，固定实现最小值的 $Y_0$。从较大非空 $Y$ 在 $M$ 内取到 $Y_0$ 的满射。若 $Y$ 的所有读数有共同下界 $r(z)$，由 (3) 其像也有共同下界，矛盾。

还得到
$$
\boxed{\qquad\operatorname{cf}^V\sigma=\nu.\qquad} \tag{5}
$$
在 $M$ 中取双射 $q:\sigma\to Y_0$。在 $Y_0$ 中取长 $\nu$ 的严格下降共初列，其逆编号最终越过每个 $\beta<\sigma$，因为 $q[\beta+1]$ 不共初。故外部共尾度至多 $\nu$。若有更短的共尾列，取每一项被最终越过的最早行号，由正则性合并这些界，矛盾。特别地，任何 $I$ 中的严格下降共初列都最终避开所有在 HOD 中大小小于 $\sigma$ 的 HOD 集合，即使该列本身未实现最小宽度。

## 4　精确计算把一个标签变成真实首秩的代价

令 $x\in I$，取
$$
c(x)=\pi(H+1,x),\qquad
A(x)=\rho_h(U^e_{\pi(k,d(c(x)))}),\qquad
v=\rho_h(U^e_{d(H+1)}).
$$
由预留界，$A(x)\in S$，$v\in I$。种子上的固定配对及两次投影给出
$$
\{A(x)\}\equiv \{\Phi(h),v,\Phi(x)\}.
$$
确实在 $e$ 的目标中，种子是 $\pi(k,\pi(d(H+1),d(x)))$。由一个联合超滤子的秩固定可固定它和三个投影。反向由三个边缘固定，按[引理 G](../03_辅助/Marginal.md)固定实际联合超滤子。这里只使用配对和投影在各高度的绝对性，未把 $A$ 当作 OD 函数。于是
$$
r(A(x))=\min\{r(\Phi(h)),r(v),r(x)-1\}. \tag{6}
$$

取 $M$ 内大小恰为 $\sigma$ 的 $Y\subseteq P$。由 (4)，可在 $Y$ 中取长 $\nu$ 的严格下降共初列 $x_\xi$，从第一项就要求 $r(x_\xi)<\min\{r(\Phi(h)),r(v)\}$。令 $a_\xi=A(x_\xi)$，得到同一对图的实际历史列，且
$$
\boxed{\quad r(a_\xi)=r(x_\xi)-1,\quad
r(u^\xi_n)=r(x_\xi)-n-1,\quad
r(w^\xi_n)=r(x_\xi)-n-2.\quad} \tag{7}
$$
因此，对这种固定填充 $c(x)$，能生成读数共初的实际首秩族所需的标签 HOD 覆盖宽度恰为 $\sigma$。小于 $\sigma$ 时由 (4)、(6) 有共同下界，等于 $\sigma$ 时由上述构造可达。这里只计算**输入标签**。是否同样宽的表能猜中输出，见[成功代码与索引](SuccessIndices.md)。

本篇只依赖可良序代数上的一次选择性比较。$\nu,\sigma$ 可以依赖测试列、$\Phi$ 及 $\mathcal U$，没有把它们当成由 $h$ 单独决定的 HOD 参数函数。
