# 为什么不能直接在来源内模型上补一个全域嵌入

2026-12-29　｜　[理论](../04_审计/ConsistencyCalibrationTheory.md) · [文献审计](../04_审计/ConsistencyCalibrationReport.md) · [秩段证明 §5](CalibrationRankFragments.md)

**结论。** 设 $N$ 是 Schlutzenberg 定理 4.2 与推论 4.3(1) 给出的特定内模型 $\mathcal L[h]=L(V_{\lambda+1},h)$。保持 $N$ 的集合和成员关系不变，不能用任何全域函数把它扩充为 $T_{\rm set}^j$ 的模型。事实上 $G_\infty+\operatorname{Rep}_{\rm iter}$ 已经不行。这里不要求候选函数从 $h$ 可定义，也不限于延拓 $h$。

证明有两部分。由一个固定集合及序数编码生成的宇宙，可测后继基数有统一上界。全域片段在能收集有限迭代后，借助 Goldberg 的定理却给出无界多个可测后继基数。二者都在同一个集合宇宙中计算。这限制了**保留集合部分的扩充**，不排除转换至其他模型，更不证明 Reinhardt 不一致。

## 1　ZF 中的编码上界

采用 small violations of choice（SVC）的如下表述。存在一个固定集合 $X$，使每个集合 $Y$ 都是某个 $\zeta\times X$ 的部分满射像，其中 $\zeta$ 为序数。非空目标时可在未定义处补一个固定值。这是待检验的模型性质，不加到项目公理中。

记 $h_{\rm art}(Z)$ 为 Hartogs 数，即无单射进入 $Z$ 的最小序数。若 $X$ 具有上述性质，则
$$
\boxed{\ \rho=\tau^+\text{ 可测，}\ \tau\text{ 无限}\quad\Longrightarrow\quad
\rho<h_{\rm art}(\mathcal P(X)).\ } \tag{1}
$$
可测指有非主 $\rho$ 完备超滤子，不含正规性假设。

**证明。** 反设 $\rho\ge h_{\rm art}(\mathcal P(X))$，记 $F$ 为这样的超滤子。令 $Y$ 是 $\tau$ 的各子集上的全部良序码，使用自反良序关系以便由关系读出底集。每个 $\beta<\rho$ 都是某码的序型。固定一张覆盖整个 $Y$ 的部分满射
$$
p:\zeta\times X\rightharpoonup Y.
$$
对每个 $\beta<\rho$，令 $\xi_\beta$ 为最小的 $\xi<\zeta$，使得某个 $p(\xi,x)$ 为序型 $\beta$ 的码，记
$$
B_\beta=\{x\in X:p(\xi_\beta,x)\text{ 有定义且序型为 }\beta\}.
$$
每个 $B_\beta$ 非空。还没有从这些集合取点。值域 $\{B_\beta:\beta<\rho\}$ 可按首次出现位置良序，其序型严格小于 $h_{\rm art}(\mathcal P(X))$，因而严格小于 $\rho$。若每个值的纤维都小，把所有补集按这个良序相交便得到空的大集。故有非空 $B_*$ 和 $I\in F$，使每个 $\beta\in I$ 都有 $B_\beta=B_*$。

现在只固定一个 $x_*\in B_*$。则 $\beta\mapsto p(\xi_\beta,x_*)$ 在 $I$ 上给出两两不同的 $\tau\times\tau$ 的子集。在 $I$ 外补空集，由[截面引理二](CalibrationSections.md)，此映射在一个大集上常值。因为 $|\tau\times\tau|=\tau<\rho$，逐位取交合法。和 $I$ 相交至多一个点，与非主性矛盾。$\square$

这个证明也给出更局部的检验。只要一个 $X$ 能覆盖某个指定 $\tau$ 的良序码集，上面相应的单个后继界就成立。无须对全体集合预先给出一列覆盖表。

## 2　固定集合参数生成的内模型为何有这样的 $X$

在 $L(A)$ 中，取 $A$ 为传递基底，含所需的有限多个命名参数及其传递闭包。固定
$$
X=(A\cup\{A\})^{<\omega}.
$$
每个对象由有限个基底元素和序数编码产生。具体地，从基底层开始归纳。在后继层，把定义公式的自然数码、所用层号和已有有限个参数的构造码合并，极限层对象已在更低处出现。有限次拼合只用 ZF 的有限存在推理。若层定义还使用指定集合谓词，把它们统一保留在构造中。由此得到带有限树形状和有限序数表的码，以及一项 $X$ 参数。按码中最大序数、有限长度和字典序，可把第一部分良序为序数码，每个初段成集。解码用各构造层的集合满足关系，不用全宇宙真谓词。

给定 $Y$，对每个 $y\in Y$ 取**有某个** $x\in X$ 可解码为 $y$ 的最小序数码。替代收集序数码，取一个共同严格上界 $\zeta$，在 $\zeta\times X$ 上部分解码并只留 $Y$ 中输出即可。没有给每个 $y$ 挑选一个基底元组。因而 $L(A)$ 满足 SVC。完全相同的编码适用于 $L(V_{\lambda+1},h)$，把两个集合参数一并放进基底。

**额外的纯一阶校准。** 实际上
$$
\operatorname{Con}(S_2)\quad\Longleftrightarrow\quad
\operatorname{Con}(S_2+\mathsf{SVC}). \tag{2}
$$
向右，在 $S_2$ 模型内部固定见证 $d=V_{\alpha+2},h$，取包含 $d,h$ 为元素的传递集合 $A=\operatorname{tc}(\{d,h\})$，在其上构造 $L(A)$。该内模型含 $d$ 的所有元素，故至 $\alpha+2$ 层计算与来源相同。对已给集合结构的满足关系绝对，因而 $h$ 仍见证 $S_2$。上一段给 SVC。此处使用 ZF 的相对可构造内模型定理，按一阶标准公式逐条解释便足以得到语法一致性，无需传递集合模型。向左遗忘附加公理即可。这里的 $L(A)$ 可与文献专门构造的 $N$ 不同，(2) 不要求它保留 $I_0$。

## 3　从一个替代实例到无界的可测后继

在 $G_\infty+\operatorname{Rep}_{\rm iter}$ 中工作。为避免把类理论中的结论不加核对地移过来，先在此语言中证明 rank Berkeley 输入。记 $\kappa=\operatorname{crit}(j)$，$\kappa_n=j^n(\kappa)$，$\lambda_*=\sup_n\kappa_n$。由[有限轨道替代](CalibrationRankFragments.md)可以把任意一个集合参数的有限轨道收成列，且有任意高的固定序数。$\kappa$ 正则初始，证明同秩段篇的有界性论证。故每个 $\kappa_n$ 是初始序数，其上确界 $\lambda_*$ 也是初始序数。

**取值迭代。** 给定 $\xi<\lambda_*\le\beta$，固定极限序数 $\Omega>\beta+\omega$ 满足 $j(\Omega)=\Omega$。由分离有集合图 $Q_0=j\restriction V_\Omega$，再对参数 $Q_0$ 用上述唯一的替代实例得整列
$$
Q_{n+1}=j(Q_n),\qquad \vec Q=\langle Q_n:n<\omega\rangle .
$$
$Q_0$ 是 $V_\Omega$ 的纯初等嵌入。若需在集合论中统一量化公式码，对集合满足关系的单个纯公式用初等性。$V_\Omega$ 固定，所有自然数由归纳固定，有限赋值逐项取像。于是集合谓词 $\operatorname{Elem}(V_\Omega,Q_0)$ 成立。转移这个谓词，知所有 $Q_n$ 仍为初等自嵌入，临界点为 $\kappa_n$。

$\beta$ 被所有充分晚的 $Q_n$ 固定。否则取 $\Omega$ 以下最小的未最终固定序数 $\delta$。它由 $\Omega,\vec Q$ 纯定义，而 $j(\vec Q)$ 是从 $Q_1$ 开始的尾列，故定义出的最小反例不变，$j(\delta)=\delta$。于是 $Q_0(\delta)=\delta$，由 $Q_{n+1}=j(Q_n)$ 归纳，所有 $Q_n$ 都固定它，矛盾。这个论证沿用[项目的取值迭代核查](../work/01_Qi_audit.md)，没有把 $Q_n$ 当成 $j^{n+1}$ 的限制。

取充分大的 $n$ 使 $Q_n(\beta)=\beta$ 且 $\xi<\kappa_n<\lambda_*$。相对化得 $Q_n\restriction V_\beta$ 为所求初等自嵌入。此处 $\Omega>\beta+\omega$ 保证小结构及其有限赋值的计算。于是 $\lambda_*$ 是 rank Berkeley 基数。

**唯一需要的深层外部结果。** 采用 Goldberg，[Measurable cardinals and choiceless axioms，arXiv:2106.05916v3](https://arxiv.org/abs/2106.05916v3)，§2.2 定义和正文定理 3.13。正文给出 rank Berkeley 蕴含闭无界类多个基数 $\tau$ 满足“$\tau$ 或 $\tau^+$ 可测”。在任意起点以上，依次取该类中严格更大的最小成员，取 $\omega$ 项上确界。闭性使其仍在类中。这里用定理证明中可定义的闭无界类，递归是唯一最小化。所得 $\tau$ 是共尾度 $\omega$ 的不可数奇异基数，自己不能带非主 $\tau$ 完备超滤子，因为可数个尾段的交已空。故 $\tau^+$ 可测。这也正是文中 §1.2 所述推论在共尾度 $\omega$ 的情形。

综上
$$
G_\infty+\operatorname{Rep}_{\rm iter}
\ \vdash\ 
\text{有任意大的可测后继基数}
\ \Longrightarrow\ \neg\mathsf{SVC}. \tag{3}
$$
没有使用任意超滤子的正规性、后继正则性、选择或 DC。定理 3.13 的深层滤子构造按文献引用，本篇不宣称重新形式化或独立证明了该定理。

## 4　可以排除的转换与仍然开放的转换

1. $N=L(V_{\lambda+1},h)$ 以及 $\mathcal L=L(V_{\lambda+1})$ 分别在内部满足 SVC。由 (3)，二者都不能在保留集合部分时成为完整目标的模型。即使外部提供一个不可定义的类，也必须满足目标所要求的集合形成实例。限制的来源是集合宇宙本身。
2. 这与 $i:\mathcal L\to\mathcal L$ 并存。外部初等映射不保证全部集合限制图属于 $\mathcal L$，详见[文献审计 §1](../04_审计/ConsistencyCalibrationReport.md)。同样，$h$ 在 $N$ 中是集合函数，作用域只是其内部秩段。
3. 这也不否定 $(V_\sigma,\in,e)$ 的片段结果。该结构恰好缺少 $\operatorname{Rep}_{\rm iter}$。不能把 (3) 中的整套 $G_\infty$ 换成有限 $G_7$，本证明没有排除 $H_1$。
4. 若要从 $I_0$ 或 $S_2$ 建立完整目标的相对一致性，必须到某个不满足 SVC 的集合宇宙，或给出确实覆盖完整穷尽列的另一种模型解释。只改变上述 $N$ 的类域，或者直接对同一 $N$ 延长 $h$，均不能成功。没有推出任意 $S_2$ 模型都满足 SVC，也没有推出两个来源理论之间不存在其他相对一致性证明。

另有一项纯集合语言的分离结果。由正文定理 3.13 与 (1)，$\mathsf{ZF}+\mathsf{SVC}$ 中不存在 rank Berkeley 基数。结合 (2)，若 $S_2$ 一致，则 $S_2+\mathsf{SVC}+$“没有 rank Berkeley 基数”也一致。因而在该相对一致性前提下，局部嵌入公理本身不能推出全域片段所给的 rank Berkeley 结论。
