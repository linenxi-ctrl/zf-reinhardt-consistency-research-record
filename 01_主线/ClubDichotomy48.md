# 第 48 轮　公共闭无界点检验的审计

2026-12-29　[方向 AJ1、AK1、AL1](../work/48_directions.md) · [像分量](CanonicalLift48.md) · [早先的二分](LocalImages48.md)

## 1　公理、范围和状态

**已证明的输入。** 使用完整 $T_{\rm set}^j$ 的 ZF、含 $j$ 分离替代、带集合参数的纯初等性和临界点，以及[唯一提升](CanonicalLift48.md)中已核实的点态分量和 $C$ 完备性。全篇不用 AC、DC、可数选择、商截面，也不调用闭无界滤子的全局原子性。

记
$$
I=\{y\in[s,C):E_y=N\},\qquad
D_0=\bigcap\{D\subseteq C:D\text{ 是允许的闭无界集}\}.
$$
允许集合的定义沿用[唯一提升 §3](CanonicalLift48.md)。它们构成集合，因此 $D_0$ 是集合。对每个 $y<C$，记
$$
J_y=\{g(y):g:C\to C\text{ 是允许函数}\}.
$$

**本篇状态。** 下面只证明条件性蕴含。原来试图证明
“$y\in D_0$ 时 $E_y$ 包含所有闭无界集”的关键步骤缺少前提。因为被 $E_y$ 遗漏的闭无界集 $D\subseteq C$ 可能不是允许参数定义的集合，不能把 $D\notin E_y$ 转换成某个源行对一个可编码的闭集的遗漏。因而不能从 $D_0$ 无界直接推出 $I\in N$，也不能据此排除 $\beta>\kappa$。

## 2　无条件成立的闭合点事实

有 $s\in D_0$，因为每个允许的闭无界集包含所有小于 $s$ 的允许点之后的尾段。$D_0$ 是闭集。若 $y\in D_0$，则对每个允许函数 $g:C\to C$，$g(y)<z$ 对某个 $z\in D_0$ 且 $z>y$，只要 $D_0$ 在 $C$ 中无界。这里没有使用任何非允许集合。

若 $D_0$ 无界，则 $D_0\in N$，因为 $N$ 包含闭无界集。再与
$$
S_\theta=\{y<C:\operatorname{cf}(y)=\theta\}\in N,
\qquad \theta=\operatorname{cf}(s),
$$
相交，得到一个 $N$ 大的集合，其中每个 $E_y$ 都是 $C$ 完备、均匀并集中于共尾度 $\theta$ 的层。编号表给出这些分量的一个短序数编号，但这一步只说明可能值可以按小序数覆盖，并未给出逐点的共同函数表。

## 3　若额外假设闭集集中性，则可推出重复分支

加入以下明确的附加假设
$$
(\mathrm{Club})\qquad
\forall y\in D_0\ \forall D\subseteq C\
[D\text{ 闭无界}\Longrightarrow D\in E_y].
$$
在 $(\mathrm{Club})$ 下，若 $D_0$ 无界，则 $E_y$ 在 \(N\)-大集合上取常值。理由是 §2 的编号表把 \(E_y\) 的可能值压到一个长度小于 \(C\) 的序数集合，$N$ 的 $C$ 完备性给出常值纤维。该常值可用允许测试唯一识别为 $N$，所以
$$
I\in N .
$$
结合[局部求值二分](LocalImages48.md)，得到重复种子分支。这里的 $(\mathrm{Club})$ 不能从当前点判据直接导出。

## 4　允许值的另一个条件性界

若对每个 $y<C$ 都有
$$
\sup J_y<C, \tag{Bound}
$$
则可定义
$$
h(y)=\sup\{t+1:t\in J_y\}<C.
$$
$h$ 的非零极限闭合点集是允许的闭无界集。对任意允许闭无界集 $D$，函数
$$
g_D(y)=\min(D\setminus(y+1))
$$
允许，故 $h$ 的闭合点集中有一个闭无界子集。因而 $D_0$ 无界。此推论只使用 $(\mathrm{Bound})$，不涉及非允许闭集。

反向需要额外信息。$D_0$ 无界并不能推出所有 $J_y$ 有界，因为这要求把全部允许函数同时收集为一张低参数表。对任意单个允许函数只能得到一个闭合点集。

## 5　对 $\beta>\kappa$ 的实际判断

当前严格结论仍是
$$
\beta>\kappa,\qquad
R<\chi_\beta<s<C=r_\beta,\qquad
\theta=\operatorname{cf}(\chi_\beta)=r_\gamma
\ \ (\kappa\le\gamma<\beta),
$$
以及[唯一提升](CanonicalLift48.md)给出的每个 \(E_y\) 的点态完备性和[局部求值二分](LocalImages48.md)的两侧结构。若不能证明 $(\mathrm{Club})$、$(\mathrm{Bound})$ 或另一个独立的统一化引理，当前路线不能再推出矛盾。这个停点是一个明确缺失前提，而不是全理论一致性的证明。

