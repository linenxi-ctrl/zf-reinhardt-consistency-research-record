# 分离集合的有界截段需要多高的参数

[检验代数](FixedTests.md) · [右秩匹配](UniversalTrace.md) · [项目索引](../README.md)

本篇前四节只需前文的 $\mathsf{ZF}(j)$ 背景和 $h$ 上一个包含全部尾段的 $D\in\mathcal W_h$。例如取[第三轮](../01_主线/AdaptiveCover.md)任何实际父超滤子。这样的 $D$ 可数完备。事实上若可数多个成员的交不属于 $D$，在该交的补集上取首次失败的自然数，得到模 $D$ 超过每个常数自然数的函数。逐次截断减一给出 $h^h/D$ 中的无穷严格下降列。

## 1　变化的标记怎样同时处理

**引理 BL。** 设 $x:h\to V_h$，对 $D$ 几乎所有 $\xi$ 都有 $\operatorname{FixPar}(x(\xi))$。则存在一个充分高的极限高度、一组有限序数标记及临界点下界 $\gamma<\delta$，使符合[定义 BH 前的条件](FixedTests.md)的每张 $p$ 都满足
$$
p(D)=D,\qquad
\{\xi<h:p(x)(\xi)=x(\xi)\}\in D.
$$
无须假定 $x$ 自身可定义或固定。

**证明。** 可先把例外处改为空集。最后取回原函数时用 $p(D)=D$ 把模 $D$ 相等搬运即可。对 $a<h$ 和标记组 $b=(R,\vec a,\gamma_b)$，令
$$
Y_{a,b}=\{v\in V_a:\text{每张符合 } b \text{ 的图均固定 }v\}.
$$
按 [BI](FixedTests.md) 的标记顺序给每个不同的 $Y_{a,b}$ 取首个标记。对固定 $a$，这些不同集合的序型严格小于 $h$，因为它们都在 $\mathcal P(V_a)$ 中，若序型至少为 $h$，由首 $h$ 项的逆编码违反 $h$ 的封闭性。故得一致序数可定义的表 $b(a,i)$，每行列号 $i<h$，只在实际有值处使用。取一个反射高度确保整张表在该高度正确计算，并在最终标记中固定该高度。等价地，可由 BH 直接保护这张序数可定义的表。

对每个 $\xi$ 取 $a(\xi)=\operatorname{rank}(x(\xi))+1<h$，取首个 $i(\xi)$ 使
$$
x(\xi)\in Y_{a(\xi),b(a(\xi),i(\xi))}.
$$
这样的列存在，因为原来保护 $x(\xi)$ 的某组标记给出的集合在该行出现。记选中标记的下界为 $\gamma_\xi$。因 $\operatorname{cf}^V\delta=\omega$ 而 $D$ 可数完备，某个 $\gamma<\delta$ 满足 $\{\xi:\gamma_\xi\le\gamma\}\in D$。

对 $g=a,i$，投影 $g_*D\in\mathcal W_h$，因为拉回函数给出函数商的保序嵌入。取最终高度高于表内所有旧高度及所需的反射高度，用有限标记保护上表、$D,a_*D,i_*D$，并取下界至少为 $\gamma$。这里保护的是两个投影，没有要求固定两个函数。

对任意合格的 $p$，令 $F_p=\{\zeta<h:p(\zeta)=\zeta\}$。由[固定超滤子的对角论证](../01_主线/TestChain.md)，
$$
F_p\in D\cap a_*D\cap i_*D.
$$
所以对 $D$ 几乎所有 $\xi$，$\xi,a(\xi),i(\xi)$ 三个序数都固定，且 $\gamma_\xi<\operatorname{crit}(p)$。查表得到旧标记的高度和各项均固定。把 $p$ 限制到该高度，就有 $p(x(\xi))=x(\xi)$。再用 $p(\xi)=\xi$ 得 $p(x)(\xi)=x(\xi)$。证毕。

这一论证还给出 $[x]_D$ 满足 $\operatorname{FixPar}$，这里等价类取在所有 $h\to V_h$ 函数中。把高度取得足够大即可正确计算该商。尤其是当 $x$ 的值全为序数时，不必从商序号中选择一张可定义的代表。

## 2　固定一个低参数时的拼合

写 $\mathcal B(t)=\{R[t]:R\subseteq V_h,\ \operatorname{FixPar}(R)\}$。其中 $t\in V_h$，截面记号同 [BH](FixedTests.md)。

**引理 BM。** 若对每个 $\xi<h$ 有 $A\cap\xi\in\mathcal B(t)$，则 $A\in\mathcal B(t)$。条件只在共尾多处成立也足够，因为可用序数截短。

**证明。** 固定 $\eta<h$ 使 $t\in V_\eta$。对每个 $\xi$，取首个标记组 $b_\xi$，使某个 $R\in C_{b_\xi}$ 满足 $R[t]\cap\xi=A\cap\xi$。定义
$$
x(\xi)=\bigcup\{R\cap(V_\eta\times\xi):
 R\in C_{b_\xi},\ R[t]\cap\xi=A\cap\xi\}.
$$
这里每个集合均按有序对作关系处理。并集来自非空族，故 $x(\xi)[t]=A\cap\xi$，并且 $x(\xi)\in V_h$。满足要求的那些 $R$ 组成 $C_{b_\xi}$ 的一个子集。由 [BH 后的闭包性质](FixedTests.md)，**任意**这样的子集均满足 $\operatorname{FixPar}$，因此截短后取并的结果也满足该条件。这一步无需固定 $t$ 或 $A$。

定义
$$
R^*=\{(v,\zeta)\in V_\eta\times h:
       \{\xi:(v,\zeta)\in x(\xi)\}\in D\}.
$$
它由 $[x]_D,D,\eta,h$ 唯一定义，因为换一个代表不改变任何成员判断。由 BL 及 BH，$\operatorname{FixPar}(R^*)$。对 $v=t$，每个 $\zeta$ 的答案在 $\xi>\zeta$ 上恒为 $\zeta\in A$ 的真值。全部尾段属于 $D$，故 $R^*[t]=A$。证毕。

## 3　代数的简化

记 $\mathrm{OD}(t)$ 为允许有限个序数参数和参数 $t$ 的可定义类，$\mathrm{OD}(V_h)$ 在本文表示允许任意有限个 $V_h$ 元素作参数。以下等式省去了对高处参数的量化。

**定理 BN。**
$$
\boxed{\mathcal B_*=\mathcal P(h)\cap\mathrm{OD}(V_h).}
$$
更精确地，若 $t\in V_\eta$，$A\in\mathcal B(t)$，则 $A$ 可由序数及一个秩小于 $\max(\eta,\delta)+\omega$ 的参数定义。

**证明。** 取 $A=R[t]$，$R\in C_b$。考虑序数可定义的集合
$$
Y=\{S\cap(V_\eta\times h):S\in C_b\}.
$$
它具有共同的逐点固定图，只需把 $\eta$ 也标记。故 $\Theta(Y\times Y)<\delta$。对每对不同的 $S_0,S_1\in Y$，取首个 $\zeta<h$ 使某个 $v\in V_\eta$ 上 $(v,\zeta)$ 的成员关系不同。令 $L$ 为所有这些首个差异位置的集合。$L$ 由序数参数定义，且 $\lambda=\operatorname{otp}L<\delta$，因为该序型是 $Y\times Y$ 的部分满射像。以 $e:\lambda\to L$ 表示递增枚举。

每个 $S\in Y$ 的代码
$$
c(S)=\{(v,i)\in V_\eta\times\lambda:(v,e(i))\in S\}
$$
唯一确定 $S$，因为任意两项的首个差异仍在编码中。取 $S=R\cap(V_\eta\times h)$，则由序数参数 $b,\eta,h,\delta$ 和低参数 $(c(S),t)$ 可定义 $A$。这里 $b$ 只含有限个序数。即使 $L$ 为空，$Y$ 也至多有一个元素。反向包含直接来自 BH。证毕。

**对上一节计数的影响。** [定理 BK](UniversalTrace.md) 现在还有一个短证法。将[定理 BE](ParentTrace.md) 中父项换成固定虚位，列出所有 OD 的 $V_h\times h$ 关系，其序数指标数在 HOD 中至多为 $\tau$。按 BD 及 BC 合并所有截面，BN 说明已经覆盖 $\mathcal B_*$。这也表明在 $h$ 的子集上，对任一 $D\in\mathcal W_h$，第十一轮的 $\mathcal B_D$ 实际上已经等于 $\mathcal B_*$。本轮加强了允许使用的参数，**没有证明得到严格更大的代数**。BJ 对要保留非良序参数坐标的其他记录仍有用。

## 4　逐段可定义性的充要条件

对 $A\subseteq h$ 定义
$$
m_A(\xi)=\min\{\operatorname{rank}(t):t\in V_h,\ A\cap\xi\in\mathrm{OD}(t)\},
\qquad \xi<h .
$$
使用秩段满足关系定义相对 OD。用 $A\cap\xi$ 本身作参数可知 $m_A(\xi)\le\xi$。序数截短给出单调不减性。

**定理 BO。**
$$
\boxed{\quad A\in\mathcal B_*
 \quad\Longleftrightarrow\quad \sup_{\xi<h}m_A(\xi)<h .\quad}
$$
右边也等价于存在统一的 $\eta<h$，使共尾多处的 $A\cap\xi$ 各自属于某个 $\mathcal B(t_\xi)$，其中 $t_\xi\in V_\eta$。这只是逐点存在，未要求一列选择函数。

正向由 BN 后截短，最后的等价由 BN 的明确秩界和单调性。现在设对于每个 $\xi$ 都有 $t\in V_\eta$ 使 $A\cap\xi\in\mathrm{OD}(t)$，$\eta<h$ 固定。

* 若 $\operatorname{cf}^V h=h$，对 $t\in V_\eta$ 令 $S_t=\{\xi:A\cap\xi\in\mathrm{OD}(t)\}$。若每个 $S_t$ 都有界，则 $t\mapsto\sup S_t$ 的值域在 $h$ 无界，因正则性其序型为 $h$，违反封闭性。故有单个 $t$ 在共尾多处适用，使用 BM。
* 若 $\nu=\operatorname{cf}^V h<h$，取严格递增共尾列 $f:\nu\to h$。对每个 $j<\nu$，取首个序数定义代码 $c_j$，使某个 $v\in V_\eta$ 按这个代码定义出 $A\cap f(j)$。代码包括秩段高度、公式和有限序数参数，先按高度再按长度及字典序排列。令 $H_j$ 为按该代码得到正确答案的**所有** $v\in V_\eta$。于是 $H_j\ne\varnothing$，并且
  $$
  t=(H_j:j<\nu)\in V_h
  $$
  因为 $\max(\eta,\nu)+\omega<h$。由 $t,j,c_j$ 可唯一恢复 $A\cap f(j)$，取 $H_j$ 上全部答案的并即可。$c_j$ 在每次定义中是有限序数元组，不必把整列代码或 $f$ 打包到 $t$ 中。于是同一个 $t$ 在共尾多处适用，再用 BM。证毕。

**独立核对 BM 的简短途径。** 固定 $t\in V_\eta$，考虑所有 OD 的 $V_\eta\times\xi$ 子关系，按首个定义代码排序。其序型小于 $h$，因为它们属于共同的有界秩集合。把各 $\xi<h$ 的列表接成一张由序数参数定义的表，以 $h\times h$ 编号。若所有截段都在 $\mathrm{OD}(t)$，把 $t$ 当变量，即可在第 $\xi$ 行取首个使 $t$ 截面等于 $A\cap\xi$ 的列。以 $g(\xi)$ 编码行列号，$Z=g_*D\in\mathcal W_h$。对每个 $\zeta<h$，有
$$
\zeta\in A\quad\Longleftrightarrow\quad
\{i<h:\text{编号 }i\text{ 的关系在 }t\text{ 的截面含 }\zeta\}\in Z.
$$
缺失的格子填空。此式使用 $Z,t$，由 BH 得 $A\in\mathcal B(t)$。这条途径只需输入截段在 $\mathrm{OD}(t)$ 中，足以独立替代 BO 里用到的两次 BM。

## 5　分离必须在弱正规超滤子上达到最大参数秩

称包含全部尾段的 $N\in\mathcal W_h$ 弱正规，若每个模 $N$ 退缩的 $g:h\to h$ 都模 $N$ 有界。这里的 $\mathcal W_h$ 采用 No-Berkeley §3 的定义，特别要求 $h^h/D$ 对父超滤子 $D$ 良序。对包含全部尾段的 $D\in\mathcal W_h$，在良序 $h^h/D$ 中取最小的模 $D$ 无界函数类，取其中任一 $f$，则 $N=f_*D$。若 $g$ 退缩且无界，则 $g\circ f$ 与最小性矛盾。此处无界指对每个 $\gamma<h$，超出 $\gamma$ 的点集属于相应超滤子。若 $\mathcal W_h$ 被解释为所有超滤子，则本段的存在性必须另加 $h^h/D$ 良序假设。

**推论 BP。** 任意 $A\subseteq h$ 和任一这样的 $N$ 满足
$$
\boxed{\quad A\notin\mathcal B_*
 \quad\Longleftrightarrow\quad
 \{\xi<h:m_A(\xi)=\xi\}\in N .\quad}
$$
事实上若等号集不在 $N$，则 $m_A$ 模 $N$ 退缩，故模 $N$ 有界。由单调性和尾段性它在整个 $h$ 上有界，使用 BO。反向由同一定理及尾段性。

现在取 [BK](UniversalTrace.md) 给出的两个不同右秩对应的右投影，或相应的完整后继，记作 $P,Q$。对任一 $A\in P\setminus Q$，BP 的右式对**每个**这样的 $N$ 成立。注意 $N$ 可以与 $P,Q$ 均不同。此结论只刻画每个分离集合各自的复杂度，不得对所有 $A$ 擅取测度一交。

## 6　应用到比较秩的求和表示

若 $P\lhd_h Q$，取[上游定义](../../large-cardinal-research/berkeley/No-Berkeley.md)中的表示 $w$，作唯一递归
$$
i\in A_w\quad\Longleftrightarrow\quad A_w\cap i\notin w_i.
$$
求和公式给出 $A_w\in P\iff h\setminus A_w\in Q$，所以两超滤子在 $A_w$ 上给出相反答案。BP 表明每个弱正规 $N$ 都满足
$$
\{\xi<h:m_{A_w}(\xi)=\xi\}\in N.
$$
在 $\xi$ 以下的递归只用 $w\restriction\xi$ 和序数。因此在该集合上，没有任何秩小于 $\xi$ 的参数加有限序数能定义 $w\restriction\xi$。这也排除了用 BH 允许的有限参数及低参数定义整列 $w$ 的可能，因为那会直接定义 $A_w$。反向比较同理。

**剩余问题。** 不同的比较秩不保证存在这两者之间的求和表示（`L1` 既未证也未否，且 BK/BF 约束在 $\lhd_h$ 上中立，应登记为独立实质缺口；此为侧翼任务 G 得出的结论，详见 `work/ds_G_sum_order_antichain.md`）。此外，原句“若能对 BK 中某一对候选给出任意分离集合，使其 $m_A$ 在一个弱正规超滤子的大集上严格退缩，就能排除该原子情形”不再作为独立的中间充分条件：在 BP 前提下，$\{\xi<h:m_A(\xi)<\xi\}\in N$ 恰好等价于 $A\in\mathcal B_*$，对 BK 匹配对的任意分离集合均不成立，因此要闭合矛盾必须直接构造属于 $\mathcal B_*$ 的分离集合（此为侧翼任务 B/J 得出的结论，详见 `work/ds_B_rank_descent.md` 与 `work/ds_J_dependency_v2.md`）。
