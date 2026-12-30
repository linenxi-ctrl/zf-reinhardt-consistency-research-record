# 路线 G　用序型无界和子集截面刻画目标

2026-12-30 02:17。**3 档双向模型解释**。建议将本页作为测度路线的首读文件。记 $T$ 为[含一个类函数的一阶目标](TargetTheory.md)。令 $S_{\rm trace}$ 为下述同样一阶的测度理论。[TraceEquivalence](../02_Lean库补充/prototype/TraceEquivalence.lean) 通过了
$$
 \operatorname{Con}(S_{\rm trace})\ \longleftrightarrow\ \operatorname{Con}(T).
$$
这里的相容性是 YesMetaZFC 的 Hilbert 假式不可推导。另有逐模型解释及两向往返函数唯一性。[02:14 原始检查日志](../04_验证与日志/runs/20261230-021457-713-TraceEquivalence-4.36.0.log) 载明退出码 0、类型和公理清单。没有证明任一侧本身相容。

## 可直接检查的来源

语言是 $\{\in,U\}$，有等号，$U$ 为一元类函数符号。采用 ZF 七条核心以及扩展语言全部分离和替代。以下条件合为一条闭句。

* 每个 $U(D)$ 是 $\mathcal P(D)$ 上的正规细真超滤子。细性指对每个 $d\in D$，$d\in H$ 的样本事件为大。正规性指对由集合关系给出的 $D$ 下标大集族，按样本内下标取对角交仍大。
* $D\subseteq E$ 时，沿 $K\mapsto K\cap D$ 的推前为 $U(D)$。至少一个支撑上的样本几乎处处不等于全支撑。
* **序型无界。** 对每个序数 $\xi$，存在序数 $\beta$ 使 $U(\beta)$ 几乎处处 $\operatorname{otp}(H)>\xi$。序型针对 $\beta$ 的子集及其继承的序关系。代码把“序型为 $\eta$”写成该子集传递坍缩到序数 $\eta$ 的同构条件。
* **子集截面。** 对每个 $D,X$，若 $X\cup\mathcal P(X)\subseteq D$，则 $U(D)$ 几乎处处满足
$$
   \{ B\cap H : B\in H,\ B\subseteq X\}=\mathcal P(X\cap H).
$$
这里的幂集和全部量词均是模型内部的。不存在让外部任意子集都进入模型的假设。

这四项不含 $V_\lambda$、秩段自嵌入、全域自嵌入、初等性、选择函数、目标模型或其相容性。正规滤子投影塔的背景可核对 [Burke](https://arxiv.org/pdf/math/9503209#page=3)，局部坍缩型滤子可对照 [Goldberg–Schlutzenberg](https://arxiv.org/pdf/2006.01103#page=21)。$S_{\rm trace}$ 是本项目在这些数学构件上给出的全域组合条件，未声称它是文献中既有名称或已独立证明相容的理论。附加条件在语言和内容上没有写入目标结论。与已命名的独立大基数来源的单向比较见 [该路线](InaccessibleSource.md)。

## 从测度到嵌入

### 第一步　由无界恢复共尾多个原序型

对给定 $\xi$，从高于 $\xi$ 且包含 $\omega$ 的序数 $a_0$ 开始。令 $a_{n+1}$ 为能使样本序型几乎处处大于 $a_n$ 的最小序数。任意序数子集的序型不超过原序数，故递增严格。扩展语言递归与替代给出内部序列，令 $\lambda=\bigcup_n a_n$。

支撑含内部 $\omega$ 时，细性给出零在样本中。对每个自然数的后继取细性事件并作正规对角交，使几乎所有样本对后继封闭。由模型内部归纳，$\omega\subseteq H$ 几乎处处。对可定义的 $\omega$ 下标大集族再取一次对角交，就得到内部可数交。这里没有增加 DC。将 $a_{n+1}$ 处的长序型事件拉回 $\lambda$，在上述可数交上，$H$ 含有序型超过每个 $a_n$ 的初段。因此 $\operatorname{otp}(H)=\lambda$。

对应实现为 [OrderCollapse](../02_Lean库补充/prototype/OrderCollapse.lean)、[CountableDiagonal](../02_Lean库补充/prototype/CountableDiagonal.lean)、[OrderGrowth](../02_Lean库补充/prototype/OrderGrowth.lean)、[OrderLimit](../02_Lean库补充/prototype/OrderLimit.lean)。其中 order_full 使用内部坍缩，不把内部序数当作外部良序。

### 第二步　由序数提升到秩层

在 $D=V_\lambda$ 上，由正规性和细性得到样本外延性、对秩及相应 $V_\beta$ 的封闭性。每个 $X\in D$ 满足 $X\cup\mathcal P(X)\subseteq D$，故用截面条件再作正规对角交。投影使 $H\cap\lambda$ 的序型为 $\lambda$。对 $H$ 做内部坍缩，沿序数截面逐层证明其像恰为对应累积层级。逆向包含要求截出任意低层内部子集，正由截面条件完成。[TraceSource](../02_Lean库补充/prototype/TraceSource.lean) 直接给出该步骤。见 [完整秩归纳](OrdinalTower.md) 的 LayerTransfer 与 OrdinalLift。这里不依赖选择假设。

### 第三步　由合格层构造模型

在上述共尾多个 $D$ 上，样本 $H$ 的逆坍缩 $i_H:D\to H$ 几乎处处存在。对每个 $x\in D$ 取 $i_H(x)$ 唯一的测度常值。截面相容使这一值与 $D$ 无关，给出同一个 $j$。内部收集、有限元组正规对角交与截面满射一起证明全域纯初等性。非主层推出非平凡性，再得最小移动序数及基数性。含 $j$ 的任意公式以其二元定义展开，继承全部模式。证明索引见 [相容塔](MeasureTower.md)。其目标模型的论域和成员关系与来源相同，没有把一个秩段内嵌入称为外部真类嵌入。

## 从嵌入到测度

在任意 $T$ 模型里定义 $s_D=j\mathbin{“}D$ 和 $U(D)=\{B\subseteq\mathcal P(D):s_D\in j(B)\}$。细性、正规性、投影、非主性已在 [相容塔反向构造](MeasureTower.md) 检查。任给 $\xi$，取严格更大的固定序数，种子与固定序数同序，给出无界性。对截面条件，在像侧给定 $a\subseteq s_D\cap j(X)$，令
$$
   B=\{x\in X:j(x)\in a\}.
$$
$B\in D$，故 $j(B)\in s_D$。由成员和等号保持有 $j(B)\cap s_D=a$。这正是像事件命中种子的验证。见 Seed.trace 与 Derivation.traces。用定义展开继承含 $U$ 的全部分离替代。

## 额外核验

* 另一等价表述 $S_{\rm height}$ 保留序型无界，以 [沿投影的一致化](OrdinalTower.md) 取代截面条件。trace_iff_height 是相同结构上的满足等价。两个方向都给出 Hilbert 相容性等价。
* trace_round_trip 和 trace_round_trip_target 表明往返后分别恢复原 $U$、原 $j$。这两条对应本项目新取的种子和投影，不使用已撤回的第 69 轮读回。
* 当前分档已经达到双向刻画的上限。此结果没有从一个独立的已命名大基数的相容性单独确定任一侧相容。下一步研究纯集合语言来源能否提供一座满足这些条件并支持全部扩展模式的塔，还要明确何种削弱会丧失序型增长或截面满性。
