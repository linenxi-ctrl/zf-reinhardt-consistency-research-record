# 低标记上锥何时可以合并

> 第十八轮已用[逐项重算标记](NoMarkedBound.md)证明 $\mathfrak b=\omega$，§3 中的 $M$ 为空。[高源短表逃逸](HighTableEscape.md)在额外高度条件下还排除了 §6 的短覆盖。下文保留第十七轮的条件分析。

[共尾预测理想](CofinalPrediction.md) · [普通上锥的空交](ConeEscape.md) · [右秩轨道](RightMap.md)

仍用 $P$、$\le_*$、$C^+$、$D$、$\mathcal J$、$\mu$ 和 $\lambda$。这里“有界”专指在 $P$ 内有共同的 $\le_*$ 上界。$P$ 是 OD 序数集，$\mu=|P|^{\rm HOD}$，$\lambda=(h^+)^{\rm HOD}$。

## 1　最短无界列长度

令 $\mathfrak b$ 为有无界 $P$ 序列的最小序数长度。它存在。否则把 $P$ 递增枚举，就得到支配 $P$ 的单个 $t\in P$。但 $P\subseteq C^+(t)$ 与该集合在 HOD 内至多有 $h$ 个元素矛盾，因为 $\mu\ge\lambda$。由有限上界及序数重编号，
$$
\omega\le\mathfrak b\le |P|^V .
$$
$\mathfrak b$ 是 $V$ 中的正则基数。若给定长度 $\mathfrak b$ 的无界列和更短的共尾列，则沿共尾列对前缀逐一取最小的 $P$ 中上界，再对这条更短的上界列取上界，矛盾。全部取最小序数完成。

$\mathfrak b$ 从 $\delta$ 一阶定义，因为 $h$ 是从 $\delta$ 定义的第一处无界外移高度。故 $j(\mathfrak b)=\mathfrak b$。由临界序列及 $\operatorname{cf}^V\delta=\omega$，
$$
\mathfrak b=\omega,\quad\text{或}\quad
\omega<\mathfrak b<\kappa,\quad\text{或}\quad
\mathfrak b>\delta .
$$
第一种情形恰好是存在可数多个低标记上锥空交。不论哪种情况，给定最短无界列，可用先前各项及当前输入的最小共同上界递归改成 $\le_*$ 递增的无界列。这里“最小”指序数次序。若还要求严格的预序增长，在每个后继步把上一项的 $\Phi$ 像也纳入有限附加要求。定理 O 排除 $\Phi(t)\le_*t$，且 $\Phi[P]\subseteq P$。在 $V$ 中固定任一可用函数即可。

**与 HOD 内部的区别。** 令 $\mathfrak b_{\rm H}$ 为同一序关系在 HOD 中计算的最短无界列长度。关系在 HOD 中当作给定集合使用，不从 HOD 的超滤子重新计算。总有 $\mathfrak b\le\mathfrak b_{\rm H}$。若 $\operatorname{cf}^V(\mathfrak b_{\rm H})=\omega$，在 HOD 中先按前段方法取一条非严格递增的无界列，再取外部共尾子列，得到 $\mathfrak b=\omega$。原列的无界性只遍历同一个 $P$，在两边绝对。

## 2　无须选择公理的覆盖检验

令 $\nu=\operatorname{cf}^V h$。若 $\alpha<\min(\mathfrak b,\nu)$，每个 $f:\alpha\to P$ 的值域都被某个 OD 的 $P$ 子集覆盖，该集序型严格小于 $h$。事实上先取一个共同上界 $s$，再取每项在 $\operatorname{dec}(s,\cdot)$ 下的最小代码。它们有共同的严格界 $\gamma<h$，故
$$
\operatorname{ran}(f)\subseteq
Y_{s,\gamma}=P\cap\{\operatorname{dec}(s,i):i<\gamma,\ \operatorname{dec}(s,i)\downarrow\}.
$$
每个 $Y_{s,\gamma}$ 自身有共同上界 $s$。所以对 $\alpha<\nu$，被**这种**集合覆盖也是有界的充分条件。任意一个短 OD 集合未必已证明有界。

下面任意一条都足以推出 $\mathfrak b=\omega$。

* 在 $V$ 中存在可数列，取值在 $P$，不能由序型小于 $h$ 的 OD 序数集覆盖。
* 存在 HOD 中正则的基数 $\theta$，$h<\theta\le\mu$，且 $\operatorname{cf}^V\theta=\omega$。取 HOD 中的单射 $\theta\to P$，将外部共尾列逐项映过去。若有上述短覆盖，在 HOD 中取覆盖的逆像，其基数小于 $h$，故在 $\theta$ 中有界，矛盾。
* HOD 内有 $\mu^{\aleph_0}>\mu$。若所有可数列有界，则对每个 HOD 中的 $f:\omega\to P$，最小上界序数与最小代码列也在 HOD。于是 HOD 中有单射 $P^\omega\hookrightarrow P\times h^\omega$。而 $|h^\omega|^{\rm HOD}=h$。证明是 $\nu>\omega$ 使每条可数列有界，每个 $\gamma<h$ 上的 HOD 可数列集在 HOD 内基数严格小于 $h$，否则由有界秩集合可部分满射到 $h$。在 HOD 内对 $h$ 个这样的集取并即可。乘法给出矛盾。

第三条还可改成无限 $\alpha<\nu$ 且 HOD 中 $\mu^{|\alpha|}>\mu$，结论改为 $\mathfrak b\le\alpha$，证明逐字同上。这些都是充分检验，没有断言相应的基数算术或共尾度已经成立。

## 3　把共同上界固定在一个正子族上

取共尾预测理想篇的记录全族 $\mathcal X$。让 $B\subseteq\mathcal X$ 是任意 OD 正族。每条记录有父秩历史 $\vec u$ 和右秩历史 $\vec w$。令
$$
M=\{b\in B:\exists s\in P\quad\forall n<\omega\quad u_n(b)\le_*s\}.
$$
因 $w_n\preceq u_{n+1}$，同一个上界也支配右秩历史。$M$ 是 OD 族。下面有一个在正族层面成立的二分。

**若 $M$ 小，** $B\setminus M$ 是正族，其中每条实际父秩历史都给出一个可数上锥空交例子。

**若 $M$ 正，** 可固定一组 $s\in D,\gamma<h$，使
$$
B^*=\{b\in M:\forall n<\omega\quad
u_n(b),w_n(b)\in Y_{s,\gamma}\}
$$
仍正。证明是 §2 的编码只需 $\omega<\nu$ 及已有的上界，故这些集合覆盖 $M$。每个原上界均可先换成与锥底的共同上界。$P\times h$ 在 HOD 中大小为 $\mu$，由[共尾理想的合并定理](CofinalPrediction.md)不可能全小。

对每个这样的非空格，必须有
$$
\boxed{\qquad \delta\le\operatorname{otp}Y_{s,\gamma}<h.\qquad}
$$
否则由[右秩函数 §4](RightMap.md)的短集逃逸，任一真实右秩列只在有限多项落入该集。因 $Y_{s,\gamma}$ 为 OD，这正与整列包含矛盾。

在 $B^*$ 内再用[可数保留定理](CofinalPrediction.md)，可找到一条完整秩历史，使具有此历史的格仍正。相对于该历史，充分高的每一处还保留至少 $\lambda$ 序型的正答案分支。另一方面，单一 OD 表 $Y_{s,\gamma}$ 已经逐项覆盖 $B^*$ 中全部原递归的目标。因此若第二支成立，就出现了两个预测问题严格分开的实例。原路径上全命中，不足以保证在 $D$ 上共尾命中。

## 4　有界分支下的一个额外必要条件

在第二支中，不存在任何 $B^*$ 中的记录和一张基础图 $p:V_{R(h)}\to V_{R(h)}$ 同时固定该记录的全部父秩。否则逐项用秩保护再用对角论证，低限制通过全部测试。特别地，对每个有限组低标记 $F\subset h$，必有某个 $n$ 使 $u_n\notin \widehat C_F(\{s\})$，而且从该处起均不在其中，因为固定后项必固定前项。

即使把“有限组标记”换成一列来自同一个 OD 短集的有限标记，仍有统一限制。若 $Z\subset h$ 属于 $\mathrm{OD}(V_\delta)$ 且序型小于 $\delta$，则
$$
\{n:\exists F\in[Z]^{<\omega}\quad u_n\in\widehat C_F(\{s\})\}
\quad\text{有限}.
$$
由反射和尾固定性取一张足够晚的 $Q_i$，固定 $s,h,R(h),\delta$，定义 $Z$ 的有限标记及低参数，临界点超过 $\operatorname{otp}Z$。于是逐点固定 $Z$。如果上式无穷，同一张限制图固定无穷多项父秩，因而全部固定，矛盾。

由此还可把最小标记本身作为下一步的检验。对 $u_n$ 取编码最小的可用 $F_n$。它们的编码不可能全部属于任何 $\mathrm{OD}(V_\delta)$、序型小于 $\delta$ 的序数集。直接让同一张 $Q_i$ 固定全部这些编码即可。即使存在 $s$，也不能据此将可数多个标记无条件压成一个固定参数。

## 5　可数合并与反证目标

若 $\mathfrak b>\omega$，则 §3 的第二支对每个 OD 正族都成立。若 $\mathfrak b=\omega$，只得到某条 $P$ 序列无界，仍须判定能否由同一对图的真实轨道见证。两个问题分开。无论得到哪一支，离反证都还需要排除相应的真实见证，不能由某一类上锥不能求交直接推出不一致。

## 6　把任意短覆盖改写成低参数可定义性

对任意 $f:\omega\to P$，有独立于上界的等价式
$$
\boxed{\quad f\in\mathrm{OD}(V_h)
\quad\Longleftrightarrow\quad
\exists Y\in\mathrm{HOD}\ 
(Y\subseteq P,\ \operatorname{otp}Y<h,\ \operatorname{ran}f\subseteq Y).\quad} \tag{5}
$$
由左至右，将有限低参数打包为 $v_0\in V_\eta$，用一次反射把定义限制到一个秩段。在相同公式、相同序数参数下让 $v$ 遍历 $V_\eta$，只保留唯一给出 $\omega\to P$ 函数的输入，收集所有输出函数在所有自然数位置的取值。所得序数集 OD，由 $V_\eta\times\omega$ 部分满射，故序型小于 $h$。反向用 $Y$ 的递增枚举，$f$ 对应的位置序列属于 $V_h$。因 $Y$ 是 OD 序数集，解码只需低参数和序数。有限列并行编码也一样。

从而有界必推出 $\mathrm{OD}(V_h)$。逆向目前只能在右边有 $Y_{s,\gamma}$ 这种特殊覆盖时推出。对真实父秩列、右秩列及从 $h$ 起的右秩轨道，已有的短集逃逸还排除了 $\mathrm{OD}(V_\delta)$，因为同一论证对 $\eta<\delta$ 的有界输入给出序型小于 $\delta$ 的覆盖。这里用到 $\delta$ 以下共尾的临界点对低秩集合的部分满射界。具体取 $\eta+\omega<\kappa_i<\delta$。若 $V_\eta\times\omega$ 子集满射到 $\kappa_i$，用高处 $Q_i$ 取像，定义域逐点不动，输出值也逐点不动，不可能满射到 $\kappa_{i+1}$。

**一个比 $\mu^{<h}=\mu$ 弱的附加条件。** 假设 HOD 中有大小至多 $\mu$ 的族 $\mathcal Y\subseteq [P]^{<h}$，对包含关系共尾。它只需覆盖 HOD 中的小集。此时对任意 $f$，(5) 右边可要求 $Y\in\mathcal Y$。特别地，若 $\mu=(h^+)^{\rm HOD}$ 且 HOD 中 $h$ 正则，这个附加条件成立。在 HOD 中把 $P$ 编号到 $\mu$，每个小集有界于某个 $\alpha<\mu$。为每个 $\alpha$ 取到 $h$ 的单射，取其各个真初段的逆像，正则性保证覆盖所有大小小于 $h$ 的子集。

在这个附加条件下，§3 的二分可将 $M$ 改为秩历史属于 $\mathrm{OD}(V_h)$ 的记录族，将 $Y_{s,\gamma}$ 换成 $\mathcal Y$ 的成员。证明仍是 $\mu$ 个一致 OD 小族可合并。对单个固定 $Y\in\mathcal Y$ 内的秩历史，[共尾理想篇 §5](CofinalPrediction.md)的可数保留证明也仍有效，直接用 $Y$ 中的位置列作为低输入即可，无须共同上界。于是有两种可能。

* 存在 OD 正子族，其每条真实秩历史都不属于 $\mathrm{OD}(V_h)$，因而给出低标记空交。
* 有单个 OD 短集覆盖某个 OD 正子族的所有真实秩历史，且其中一条完整历史的格仍正。

第二种可能并没有把任意短覆盖变成共同上界。附加条件尚未在本项目假设下建立。

