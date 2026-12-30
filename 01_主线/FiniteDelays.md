# 不指定基数等式时，哪些规则已有统一时限

[轨道步数差](OrbitLag.md) · [命中提升](HitGaps.md) · [星号历史的整数差](IntegerDelay.md)

这里仍要求[有限元组表的源高度](ShortRows.md)，不要求 $\mu=(h^+)^{\mathrm{HOD}}$，也不用比较事件上的超滤子。固定 $\Phi$ 及 $z_n=\Phi^n(h)$。把 $h$ 当作 $I$ 的成员，不假设 $h\in P$。

## 1　用共同下界轨道作参照

对 $x\in I$ 令
$$
p(x)=\min\{d\in\omega:\exists F\in[I]^{<\omega}\ \exists N\
\forall n\ge N\quad T_n(x)\le_*\{z_{n+d}\}\cup F\}.
$$
没有见证时记 $p(x)=\infty$。与[实际恢复阶段](IntegerDelay.md)不同，这里允许一个永远不变的有限额外集合，且参照行是 $z$，所以不把两个数值等同。

由 $z_m\in C(z_n)$（$m\le n$），右侧单个 $z_{n+d}$ 可以换成 $T_{n+d}(h)$。这相当于[步数差](OrbitLag.md)中的 $-d\in D(x,h)$。因为 $0\in D(h,x)$，正的 $D(x,h)$ 步数将与无正循环矛盾。故允许 $d$ 遍历整数也不会得到负值。由步数差的平移和代入，
$$
p(h)=0,\qquad p(\Phi(x))=p(x)+1,\qquad
y\le_*A\quad\Longrightarrow\quad p(y)\le\max_{x\in A}p(x). \tag{1}
$$
末式限于有限非空 $A$，无穷按扩展自然数计算。具体地，对 $y\le_* A$ 反复施加定理 P 得 $T_n(y)\le_*T_n(A)$，各有限额外集合取并即可。平移式也可直接用 $T_{n+1}(x)=\{x\}\cup T_n(\Phi(x))$ 双向验证，逆向允许把 $x$ 并入额外集合。

## 2　一个附加秩的有限性就足够

给定 OD 规则 $G$，按[命中提升](HitGaps.md)用末父秩和低输入化简，令 $b_g\in P$ 为这张表的附加秩。对任意实际首秩 $a$，若第 $n$ 步命中任意未来右秩，则 $n+2\in D(a,b_g)$。若 $p(b_g)<\infty$，与 $-p(b_g)\in D(b_g,h)$ 相加得
$$
\boxed{\qquad p(a)+n+2\le p(b_g).\qquad} \tag{2}
$$
因此 $p(a)=\infty$ 时这条规则一次也猜不中。对其余行，$n+2\le p(b_g)$ 给出同一规则对全部起点的统一时限。猜中下一或更晚父秩可先向前展开成当前右秩，取相应表即可。

## 3　一个表如何把自己的附加秩一起控制

设 $g:I^{<\omega}\times h\rightharpoonup I$ 为任一固定 OD 表，$b_g$ 由[有限元组提升](ShortRows.md)给出。假定
$$
b_g=g(\vec x,i),\quad i<h,\quad
p(x)<\infty\ \text{对 }\vec x\text{ 的每一项成立}. \tag{3}
$$
令 $m=\max(\{0\}\cup\{p(x):x\in\operatorname{ran}\vec x\})$。则
$$
p(b_g)\le m .
$$
这里不能直接从 $p(b_g)+1\le\max(p(b_g),m+1)$ 消去可能的无穷。改用实际固定关系。提升给出
$$
\Phi(b_g)\le_*\{b_g\}\cup\Phi[\operatorname{ran}\vec x].
$$
逐次施加 $\Phi$ 并代入，得到 $T_n(b_g)\le_*\{b_g\}\cup T_n(\operatorname{ran}\vec x)$。把 $b_g$ 自身当作固定的额外参数，就得到所需结论。空元组时该关系实际上会违反定理 O，不产生例外。

对任意其他格 $g(\vec y,l)=u$，若各输入的 $p$ 有限，用 (1) 及提升得到
$$
p(u)+1\le\max\big(\{p(b_g)\}\cup\{p(y)+1:y\in\operatorname{ran}\vec y\}\big). \tag{4}
$$
因此只要同一张表有一格如 (3)，其所有有限值输入格都只能给出有限值输出。

**有限组可以一起处理。** 对固定表 $g_j$（$j<d$），令 $B$ 为相应附加秩的集合。如果每个 $b\in B$ 均是其中某表在 $p$ 有限的输入元组上的输出，即使并非它自己的表，亦有
$$
\Phi[B]\le_* B\cup\Phi[A],
$$
其中 $A$ 是这有限批输入的并。因而 $T_n(B)\le_*B\cup T_n(A)$，每个附加秩的 $p$ 都有限。此处关键在于只把有限个秩保留为额外参数。

## 4　只用 $z$ 的一个充分条件

若存在一张固定 OD 表 $g$ 使
$$
P\subseteq\{g(\vec x,i):\vec x\in\{z_n:n<\omega\}^{<\omega},\ i<h,\ g\downarrow\}, \tag{5}
$$
则 (3) 自动对 $b_g$ 成立，因为 $b_g\in P$ 且 $p(z_n)=n$。由 (4) 推出整个 $P$ 上 $p$ 有限。每个 $x\in I$ 都有 $\Phi(x)\in P$，所以 $p$ 在整个 $I$ 有限。由 (2) 得全部规则各自的统一时限。

当 $\mu=(h^+)^M$ 时，取[星号历史 §1](SeedDecoder.md)的枚举表即可，因为正步数 $z_n$ 的逆编号无界。这个论证只用表的覆盖性质，不用真的把它嵌入星号种子。一般情形中 (5) 没有证明。由[低参数计数](SeedClosure.md)或直接数有限序列可见，(5) 至少要求在 $V$ 中 $P$ 能单射到 $h$，不能仅凭 $\vec z$ 不被 HOD 小集覆盖就断言它成立。

**剩余的必要条件。** 若某条规则对全体起点没有统一时限，则其附加秩 $b$ 有 $p(b)=\infty$。不仅 (5) 失败，而且对任意包含这张化简表的有限组，至少一个附加秩不能从这组表在 $p$ 有限的输入上得到。尚未证明这种失败不可能。
