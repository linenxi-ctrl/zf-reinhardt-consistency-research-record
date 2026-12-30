# 规范第一边族的部分满射判据

第四十轮　2026-12-28　[第二边宽度](SelectorWidth.md) · [局部矩形](LocalRectangles.md) · [矩形判据](ClubRectangles.md)

## 1　把所有局部见证组成一个定义族

沿用
\[
R(a,z)\Longleftrightarrow z\in C_a,
\qquad
D_z=\{a<\gamma:z\in C_a\},
\]
其中 $\delta$ 正则不可数，各行闭，$U$ 为源端超滤子，$N$ 为含全部尾段的真滤子。对非零极限序数 $\alpha$ 和 $H\subseteq\alpha$，置
\[
A_\alpha(H)=\{a<\gamma:H\subseteq C_a\cap\alpha\}.
\]
记 $H$ 在 $\alpha$ 中闭无界且 $A_\alpha(H)\in U$ 为
\(\operatorname{Good}_\alpha(H)\)。给定 $S\subseteq\delta$，定义
\[
\mathscr A_S=\{A_\alpha(H):\alpha\in S,\ \operatorname{Good}_\alpha(H)\}.
\tag{1}
\]

这是一个由原表、$U$ 和 $S$ 唯一确定的集合。定义它不需要为每个端点选择一个 $H$，也不需要选择对应的第一边。每个 $A\in\mathscr A_S$ 都已经是一个 $U$ 成员。

## 2　无选择的族宽度定理

**定理。** 设 $S\in N$ 且 $S$ 由非零极限序数组成，并且每个 $\alpha\in S$ 都存在 $H$ 使
\(\operatorname{Good}_\alpha(H)\)。若不存在 $T\subseteq\mathscr A_S$ 和满射
\[
e:T\longrightarrow\delta,
\tag{2}
\]
则存在 $A\in U$ 和闭无界 $E\subseteq\delta$，满足
\[
A\times E\subseteq R.
\]
在原表情形，因而对应的像成员属于 $\mathcal F_j$。

**证明。** 令
\[
Z=\{z<\delta:\exists A\in\mathscr A_S\ (A\subseteq D_z)\}.
\]
集合 $Z$ 无界。真滤子 $N$ 含有所有尾段，所以给定 $l<\delta$ 可取 $\alpha\in S$ 且 $\alpha>l$。由假设取一个合格的 $H$，再取 $z\in H$ 且 $z>l$。则 $A_\alpha(H)\in\mathscr A_S$ 且 $A_\alpha(H)\subseteq D_z$，所以 $z\in Z$。

现在将 $\mathscr A_S$ 作为 [矩形判据第 4 节](ClubRectangles.md) 的族 $\mathcal A$。其成员都是 $U$ 成员，$Z$ 无界，而假设正是没有从该族的子集满射到 $\delta$。矩形判据给出全局矩形。最后把无界第二边取闭包即可。$\square$

这里的证明只使用了对每个下界分别寻找一个端点和一个局部见证。没有把这些见证排列成一列，因此没有引入选择函数。

## 3　失败时的部分满射下界

若全局矩形不存在，而 $G(\alpha)$ 在某个 $N$ 成员 $S$ 上成立，则先把每个无界第二边取闭包，再应用上面的定理，必存在 $T\subseteq\mathscr A_S$ 和满射 $e:T\to\delta$。按 [WellorderedBounds.md](WellorderedBounds.md) 的 $\Theta$ 记号，这意味着
\[
\Theta(\mathscr A_S)>\delta.
\tag{3}
\]

式 (3) 不要求 $\mathscr A_S$ 可良序。它只说族的某个子集足以被标号到整个 $\delta$。因而失败的局部见证族不能仅仅是没有一个统一选择函数，它还必须具有足以承载 $\delta$ 个序数标签的部分满射宽度。

## 4　规则数量不能控制全部第一边

**撤回原第 4 节的蕴含。** 一条规则随端点改变输出，而且全部规范第一边还允许规则没有使用的见证。因此规则下标不能代替第一边编号。

取 $\gamma=\delta$，$U$ 为集中于 $0$ 的主超滤子，$C_a=[a,\delta)$，$S$ 是全部非零极限端点。令
$$
\rho_\alpha=
\begin{cases}
\omega\cdot\xi,&\alpha=\omega\cdot(\xi+1),\\
0,&\text{其他情形},
\end{cases}
\qquad H_\alpha=[\rho_\alpha,\alpha).
$$
这是一条处处成功的规则，$A_\alpha(H_\alpha)=\rho_\alpha+1$。对每个 $\xi<\delta$，$\alpha=\omega\cdot(\xi+1)<\delta$，且这些 $\omega\cdot\xi+1$ 互异。将相应第一边送至 $\xi$ 就得到部分满射。$S$ 属于任意含闭无界滤子的测度，而主超滤子与之交换。即便在有全局矩形时，式 (3) 也能成立。这里没有要求这些特殊端点本身测度为一。

仍可单独使用的充分条件如下。若有一个满射
\[
q:Q\longrightarrow\mathscr A_S
\]
且不存在 $Q'\subseteq Q$ 到 $\delta$ 的满射，则族宽度条件自动成立。若反之有 $e:T\to\delta$，取 $Q'=q^{-1}[T]$，复合 $e\circ q$ 就给出 $Q'$ 到 $\delta$ 的满射。这条形式把后续目标明确为一个统一编码，而不是逐端点选取局部见证。

## 5　相对 HOD 参数的审计

不能把外部见证关系直接作为相对 HOD 的谓词，然后断言其每个成员都进入内模型。按 [交换定理第 4 节](CommutingMeasures.md) 的约定，谓词参数只保证模型中得到相应的限制，例如 $U_0=U\cap M$，并不保证 $U$ 的每个成员都在 $M$。同样，把
\[
P=\{(\alpha,A,H):\alpha\in S,\ \operatorname{Good}_\alpha(H),\ A=A_\alpha(H)\}
\]
作为谓词，不能自动得到某个外部三元组 $(\alpha,A,H)\in M$。

即使 $P$ 对 $M$ 可及，即 $P\cap x\in M$ 对每个 $x\in M$ 成立，所得到的限制也可能有空截面。需要真正的内部非空性与集合级收集，或已给的一份统一枚举。

在[第三十九轮](SelectorWidth.md)的正规性、尾段和交换性假设下，若对每个 $\alpha\in S$，见证截面 $P_\alpha$ 都是 $M$ 中的非空集合，并且这些截面由一个 $M$ 中的集合统一收集，则 $M$ 的选择公理可以选出一列三元组。把其中的 $A,H$ 送入 [局部矩形第 1 节](LocalRectangles.md)，即可得到全局矩形。当前缺口正是无法从外部局部存在性推出这一内部可及性。

## 6　边界

本判据只需要 $S$ 无界，可以把 $\mathscr A_S$ 换成任何在无界多个位置从下方命中 $D_z$ 的子族。原表的[全局定理](GlobalProjection.md)现已给出这样的单元素族（取全局第一边，不要求属于原定义族），并不限制全部第一边。[FamilyWidth.lean](../05_Lean形式化/FamilyWidth.lean)只覆盖有限族的抽象回归。
