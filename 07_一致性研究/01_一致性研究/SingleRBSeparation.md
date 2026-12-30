# 路线 K　单个 rank Berkeley 对应的扩展分离片段

2026-12-30 03:21。相对原目标 $T$ 为 **1 档，精确结构归约**。对下面的中间理论有真正的两向相容性证明。两边都没有以裸目标 $T$ 为终点，不能将其算入对 $T$ 的 3 档。记 $B$ 为任意包含纯 ZF 的一阶纯成员理论。

$$
 \operatorname{Con}(B+\exists b\ \mathrm{RankBerkeley}(b))
 \quad\longleftrightarrow\quad
 \operatorname{Con}(\mathrm{Fragment}(B)).
$$

$\mathrm{Fragment}(B)$ 含 $B$、所有含 $j$ 公式的分离、所有纯公式全参数初等性和下面一条闭句
$$
 \exists k\,\exists b\ 
 [\mathrm{Ord}(k)\land(\forall x\in k\ j(x)=x)\land k\in j(k)
  \land\mathrm{Ord}(b)\land k\in b\land j(b)=b].
$$
在 $B=\mathrm{ZF}$ 时记为 $T_{\rm fixed}$。纯 ZF 保留自己的全部替代。没有含 $j$ 的新替代公理。它与 [Wholeness Axiom 中区分两种模式的做法](https://jdh.hamkins.org/wholenessaxiom/) 有关，此处没有预设 AC，且明确要求一个高固定序数，不沿用通常 WA 的名称。

[FixedSeparation](../02_Lean库补充/prototype/FixedSeparation.lean) 的 exact_gap 给出逐结构恒等
$$
 \mathrm{ModelOfZFJ}(A)\quad\longleftrightarrow\quad
 A\models T_{\rm fixed}\ \land\ \mathrm{Replacement}_{\in,j}(A).
$$
右侧关系给出了剩余工作的位置。未证明替代独立或不可恢复。

## 从一个 rank Berkeley 到片段

1. 设来源满足 $B$ 和一个 rank Berkeley，取其中最小者 $b$。给定任意有限片段，用 [PureLevy](../02_Lean库补充/prototype/PureLevy.lean) 反射所需的纯句以及带一个自由变量的“是最小 rank Berkeley”判定，参数量化遍及所得极限秩层 $V_d$。可令 $V_d$ 含 $b$ 和事先指定的任意集合。反射调用中用于消除辅助操作的恒等解释对纯句无影响。
2. 此时 $d>b$，才在来源取 $G$ 及 $g:V_d\to V_d$，临界点 $k<b$。低层“最小 rank Berkeley”对每个参数均真值正确。由 $g$ 的纯初等性，$g(b)$ 在低层也使此判定成立，回到高层由唯一性得 $g(b)=b$。这一步不需要低层已经满足全部 ZF。
3. 图 $G$ 是高层的一个集合，带它的公式可在高层用图条目和量词限制展开，低层对所有子集封闭，故有全部扩展分离。纯理论需要的该批实例由反射给出。见 [ReflectLeast](../02_Lean库补充/prototype/ReflectLeast.lean)。
4. [SepCompact](../02_Lean库补充/prototype/SepCompact.lean) 从假如存在的 Hilbert 矛盾证明中取有限支撑，以同一个秩域和同一张图的可靠性排除之。因此可在另一个模型实现整个片段。没有承诺扩充每个给定模型的原集合部分。

## 从片段回到一个 rank Berkeley

1. 直接保留模型集合部分。由给定的不动上界和含 $j$ 分离，取 $k$ 以上最小不动序数 $b_0$。对任何固定的 $x<b_0$ 必有 $x<k$。由纯 $\omega$ 的零和后继分解可得 $k>\omega$，由最小满射域的纯定义可得 $b_0$ 是基数。见 [SepCritical](../02_Lean库补充/prototype/SepCritical.lean)。
2. 若 rank Berkeley 失败，最小失败下界和最小失败高度均由固定参数纯定义，因此高度固定，下界低于临界点。在相应秩层上取 $j$ 的图。控制投影的高固定层由纯 ZF 的最小极限高度取得。对图和全部固定子集族只用含 $j$ 分离，故取得完整内部初等性见证。与失败矛盾。
3. [SepBerkeley](../02_Lean库补充/prototype/SepBerkeley.lean) 的 reduct、relative_iff、single_iff_fixed 已通过[编译](../04_验证与日志/runs/20261230-031954-573-SepBerkeley-4.36.0.log)。外部可非标准，反向没有使用扩展语言替代。纯语言仍按 [InternalElementarity](InternalElementarity.md) 里的同一集合关系族定义。

## 下一数学组件

研究高反射秩域能否额外对指定大小的参数域给出任意含 $j$ 的替代，并查明为何不能对任意集合域一起使用同一构造。对目标有意义的是将缺口压缩成严格更小的、可直接检验的有界性条件。

## 03:29 低域替代细化

[LongSteps](../02_Lean库补充/prototype/LongSteps.lean) 和 [ReflectScale](../02_Lean库补充/prototype/ReflectScale.lean) 在模型内构造严格递增的秩反射尺度。对固定低定义域 $a$，若其所有输出秩低于尺度起点，则 [ScaleBound](../02_Lean库补充/prototype/ScaleBound.lean) 给出统一上界。特别有 \`Scale.cannot_cover_index\`，说明尺度自身的定义域不满足同一有界性。它是一个明确障碍，而非替代失败定理。

[GuardRankModel](../02_Lean库补充/prototype/GuardRankModel.lean) 已实现有限批版本。对每个有限的无参数纯公式列表 $P$，同一个秩段和同一张低图满足所有 \`Allowed(p,a)\` 定义域上的含函数替代。纯句、含函数分离、纯初等性、临界点及指定有限测试全部保留。

[LocalCompact](../02_Lean库补充/prototype/LocalCompact.lean) 把有限批结果接入 Hilbert 紧致性，得到 \`Con(S_RB) ↔ Con(T_local)\`，其中 \`T_local\` 只对由最小 rank Berkeley 和最小满足秩层守卫的定义域要求含函数替代。它仍不是完整 $T$。

