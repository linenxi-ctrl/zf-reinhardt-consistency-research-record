# 从两个 rank Berkeley 基数到目标一阶理论

2026-12-30，中国标准时间 00:51 编译。**编码版 2 档，单向条件结果。** 已经给出纯集合编码来源到目标的模型解释。没有证明左端相容，没有证明外部真类自嵌入存在，未作首创性主张。标准 rank Berkeley 句子到 `SelfGraph` 的非标准模型保真仍待完成。单个 rank Berkeley 不带附加高度时，本证明不适用。

令 $T$ 为 [目标规格](TargetTheory.md) 的一阶理论，含所有扩展语言的分离、替代，初等性仅限纯成员公式。令 $S_{\rm 2RB}$ 为 ZF 加存在两个不同的 rank Berkeley 基数。另记 $S_{\rm RB+cl}$ 为 ZF 加存在一个 rank Berkeley 基数及其上方一个下述封闭高度。Lean 证明了
$$
\operatorname{Con}(S_{\rm 2RB})\ \Longrightarrow\
\operatorname{Con}(S_{\rm RB+cl})\ \Longrightarrow\ \operatorname{Con}(T).
$$

三个 Con 都是 [YBridge](../02_Lean库补充/prototype/YBridge.lean) 的一阶 Hilbert 无假式推导。主声明为 [Berkeley.two_relative、closed_relative、two_to_model](../02_Lean库补充/prototype/BerkeleyConsistency.lean)。[构建输出](../04_验证与日志/runs/20261230-005113-815-BerkeleyConsistency-4.36.0.log) 记录退出码 0，顶层依赖 propext、Classical.choice、Quot.sound。它们是元理论依赖。没有给来源和目标加 AC、DC 或全局选择。

## 左端的自然性

采用 [Goldberg，Measurable cardinals and choiceless axioms，§2.2](https://arxiv.org/pdf/2106.05916#page=5) 的高度约定。对非退化的不可数基数 $b$，
$$
\mathrm{RB}(b)\quad\Longleftrightarrow\quad
\forall a<b\ \forall\delta\ge b\ \exists f:V_\delta\prec V_\delta\
         (a<\operatorname{crit}(f)<b).
$$
$\delta$ 是序数。这里的符号 $\prec$ 表示集合初等嵌入。特别允许 $\delta=b$。没有要求 $f(b)=b$，也没有要求固定任意外给参数。仅对秩段量化，不能用普通 Berkeley 代替。两个不同实例是同一文献定义的基数计数断言，公理中没有目标 $T$、真类函数、饱和模型、目标替代、一致性断言或指定的低高图配对。这里“独立来源”指表述和数学来源独立，并未证明形式系统间的逻辑独立性。

[RankBerkeley.lean](../02_Lean库补充/prototype/RankBerkeley.lean) 在纯成员语言中写出上述条件。用有更小归纳序数的初始序数排除零等退化情形。对每个有 $V_\delta$ 性质的集合单独要求图。任意序数处该集合的存在和唯一性已从 ZF 证明，见 [HierarchyExists](../02_Lean库补充/prototype/HierarchyExists.lean) 和 [HierarchyUnique](../02_Lean库补充/prototype/HierarchyUnique.lean)。替代收集唯一的层，再用分离取表。模型可以外部不良基。内部集合初等性由 [四个辅助集合的有限公式](InternalElementarity.md) 编码，经典集合满足定义给出这些集合的证明为纸面 ZF 论证。Lean 从单句解出每个外部标准公式的带参数保持，未假定非标准模型正确判定全部外部语法。

## 两次取图

取 $b<d$ 均为 rank Berkeley。$d$ 是极限序数。给定 $u,v<d$，取较大者为下界、$d$ 为高度，得到严格更大的临界点仍小于 $d$。以 $b$ 为下界再取
$$
h:V_d\prec V_d,\qquad b<k=\operatorname{crit}(h)<d .
$$
记 $B=V_k$。高图固定 $B$ 的每个元素。具体证明在高域内取累积层级表的 $k$ 初段，在 $k$ 上分离出层本身或其成员被移动的坏层。最小坏层以下的表与其像一致，层按递归唯一确定。该层中每个集合又是某个更低固定层的子集，由成员保持和逐点固定知该集合固定，矛盾。见 [RankTower](../02_Lean库补充/prototype/RankTower.lean) 与 [RankRestriction](../02_Lean库补充/prototype/RankRestriction.lean)。

**封闭高度。** $k$ 是极限序数，且对每个 $a\in B$，每个来源模型的集合函数 $q:a\to k$ 均有严格上界 $\eta<k$。极限性由 $k<h(k)$ 在像域给出任意两点的共同上界，再反射。对函数图先用分离保留 $a\times k$ 上的有效条目，其图在 $V_d$ 中，因为 $d$ 极限且 $a,k\in V_d$。在像域中，$h(a)=a$ 且所有实参和原输出均固定，$h(q)$ 的单值性使其在 $a$ 上的值仍是原值。因此 $k<h(k)$ 是像图的严格上界。反射“存在严格上界”得所需 $\eta$。见 [Stage.critical_bound](../02_Lean库补充/prototype/CriticalBound.lean)。这里无需 $h(q)=q$。从高图到封闭高度的组合见 [RankBerkeley.closed_above](../02_Lean库补充/prototype/BerkeleyHeight.lean)。

再以 $b$ 为 rank Berkeley 基数、$k$ 为高度，取另一张集合图 $G$ 编码 $g:V_k\prec V_k$，其临界点 $p<b$。可取 $b$ 内的一个归纳序数为临界点下界。无需选出两个嵌入的族，也不用交换或延拓。高图在 $B$ 上只给恒等，目标函数完全由 $G$ 解出。

## 目标模型与一致性

目标域是来源模型中 $B$ 的全部内部成员所组成的外部子类型。成员关系为原关系限制，唯一函数 $j$ 为 $g$。$k$ 极限给出传递性、子集、配对、并和幂集闭包。外延和基础向下成立。$b$ 内的归纳序数属于 $B$，给无穷。逐项证明见 [RankClosure](../02_Lean库补充/prototype/RankClosure.lean)。

* 对含 $j$ 的任意公式，把每次函数求值展开成 $G$ 的图条目，量词限制到 $B$。任意参数下的真值等价见 [GraphInterpretation](../02_Lean库补充/prototype/GraphInterpretation.lean)。在来源上分离所得子集仍在 $B$。
* 若公式在 $a\in B$ 上有唯一输出，用来源分离形成有界于 $a\times B$ 的图及值域。每个输出有最小所属层，且该层序数唯一。将最小层复合到原图，得到 $a\to k$ 的集合图。由封闭性取统一严格界，故整个值域落在 $V_k$。见 [BoundedRank](../02_Lean库补充/prototype/BoundedRank.lean)、[RankImage](../02_Lean库补充/prototype/RankImage.lean) 和 [RankModel](../02_Lean库补充/prototype/RankModel.lean)。不存在把秩界偷放进目标替代的限制。
* $G$ 给出所有纯公式的初等性和 $p\in g(p)$ 及下方固定。由基础得非平凡，临界点最小。若内部有较小序数到 $p$ 的满射，取像后在原定义域上的原值全固定，不可能覆盖 $p\in g(p)$。这给目标模型内的基数性。[JCritical](../02_Lean库补充/prototype/JCritical.lean)。
* Henkin 完备性取来源模型，再进行上述解释，Hilbert 可靠性排除目标假式推导。无须把内部模型的判断当成外部的证明论一致性。构造所得 $V_k$ 是来源内部秩段，满足外部一阶理论的所有标准公理。绝无将某个有限片段称作完整目标的步骤。

## 分档及下一步

该 2 档定理把自然来源的两个量词实例落实为不同图，且给出无选择的替代证明。没有从 $T$ 反推 $S_{\rm 2RB}$ 或 $S_{\rm RB+cl}$ 的解释，所以未达 3 档。反向只知临界轨道上确界给出一个 rank Berkeley，见 [原有校准](../../01_主线/CalibrationExpansionBarrier.md)。该上确界共尾度为 $\omega$，不能充当这里要求的更高封闭点。最小后续组件是把封闭性与文献中无选择的不可达性条件逐项对齐，并寻找能省去更高封闭点的来源。

**编码边界。** Lean 中的 SelfGraph 还显式包含 Sat.InternalElem 见证。它是普通集合初等性的有限关系族编码，而不是把目标理论写进来源。InternalElementarity.md 给出从通常集合初等性在 ZF 中构造这些集合见证的纸面证明。该方向尚未在任意非标准来源模型中完成完整的“标准 rank Berkeley 句子 ↔ 编码句”保真定理，因此把这一点列为来源对齐的剩余审计项。当前 2 档判定针对这个自然的编码扩展，未将其误写成已完成的 3 档或无条件相容性。

**外部定义核对。** Goldberg 的公开预印本在 §2.2 将 rank Berkeley 写作“对每个 α<λ≤β，存在 V_β 到自身的初等嵌入，其临界点在 α 与 λ 之间”。本项目使用的 RankBerkeley 正是这个秩段量词版本，且把“集合图为函数、临界点下方固定、上移、纯公式编码”逐项展开。近期文献有时另加 j(λ)=λ 的约定，本结果不依赖该附加约定，也不把两个约定混称。
