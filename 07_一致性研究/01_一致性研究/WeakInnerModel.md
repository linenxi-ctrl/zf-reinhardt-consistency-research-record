# 路线 I　从弱 Reinhardt 和对偶 Kinna–Wagner 恢复全域

2026-12-30 02:52 中国标准时间。按 [分档](Grades.md) 对裸目标为 **2 档**。全程是具名一阶理论的条件证明。记 $T$ 为 [目标理论](TargetTheory.md)，$K=\mathrm{KW}_1^*$。已经在 Lean 证明
$$
 \operatorname{Con}(S_{\rm weak}+K)
 \ \Longleftrightarrow\ \operatorname{Con}(T+K)
 \ \Longrightarrow\ \operatorname{Con}(T)
 \ \Longrightarrow\ \operatorname{Con}(S_{\rm weak}).
$$
其中从最左到裸目标也有直接定理。没有从裸 $T$ 得到 $K$ 的模型构造。没有从裸弱 Reinhardt 得到 $T$ 的构造，不能将上式两端拼成等价。

## 来源及非循环性

[Goldberg，Reinhardt cardinals in inner models，第一页](https://arxiv.org/pdf/2107.13119#page=1) 将弱 Reinhardt 描述为向传递内模型的初等嵌入，要求每个序数幂集上的函数限制属于该内模型，亦给出双幂集表述。本文先使用后一种表述。[作者更新稿第 3 页](https://math.berkeley.edu/~goldberg/Papers/WeaklyReinhardtCardinals.pdf#page=3) 将每个非空集合是某序数幂集的满射像称为对偶 Kinna–Wagner 原则。它是独立于嵌入措辞的集合论公理。它未要求一致地选择原像，未把一般集合良序化。该版本推论 2.6 和 arXiv v1 同编号的命题不同。文献的真类多个见证结论不充当本证明的一步。

$S_{\rm weak}$ 使用一个函数符号。其具名版本有 ZF 的七项核心及含函数公式的全部分离、替代，要求存在最小移动序数并向上移动。纯成员初等性的右侧量词**仅**在传递类 $H$ 上取值。要求 $j$ 的值在 $H$，对每个序数 $i$ 要求
$$
 \forall A\ [(\forall s\in A\;s\subseteq i)\ \longrightarrow\ A\in H].
$$
没有写入 $H=V$ 或全域自初等性。对象是任意 YesMetaZFC 一阶模型，文中 $V$ 指该模型的全部元素。没有宣称给出了二阶 NBG 的完备性或外部真类模型。函数符号是来源的见证，正向做的是把它的陪域从 $H$ 恢复为全域。

**传递类的消去。** [HullAlignment](../02_Lean库补充/prototype/HullAlignment.lean) 的 ClassMap.hull_eq 证明 $H=\{x:\exists y\ x\in j(y)\}$。先由初等性得 $H$ 的纯 ZF，内部序数归纳得 $i\leq j(i)$。对 $x\in H$ 取内层高度 $i$ 覆盖 $x$，外层取同一序数的 $V_i$，其像即内层 $V_{j(i)}$，故 $x\in j(V_i)$。反向是传递性。weak_iff_class 给出具名公式同另给陪域谓词的等价。因 $H$ 已由 $j$ 定义，额外含 $H$ 的一阶分离和替代可由代入处理。

## 构造及可靠性

1. [InnerTruth](../02_Lean库补充/prototype/InnerTruth.lean) 在任意赋值下相对化纯公式。特别地，外层 $K$ 转移到内层。若 $Y\in H$ 非空，在 $H$ 内选取一张 $f:\mathcal P^H(i)\twoheadrightarrow Y$。对任意外层 $X\subseteq Y$，在外层分离出原像 $B$。它是序数的子集所成的集合，故 $B\in H$。内层分离给出 $f[B]$。因为 $H$ 传递，有序对、图的取值绝对，且 $f$ 单值满射，故 $f[B]=X$。空集情形另证。见 [DualWagner](../02_Lean库补充/prototype/DualWagner.lean)。
2. 由此 $H$ 对其中任意集合的全部外部子集封闭。序数全部属于 $H$。在两边分别取秩层表，传递性及子集封闭使内表向上绝对，秩层唯一性及外层每个集合有秩推出 $H=V$。见 [ClassAbsolute](../02_Lean库补充/prototype/ClassAbsolute.lean)、[ClassRank](../02_Lean库补充/prototype/ClassRank.lean)。内部归纳有相应公式，不假设来源外部良基。
3. 保留原集合域、成员关系和函数解释，逐公式确认全域纯初等性。ZF 核心、全部含函数分离替代原样保留。最小移动见证给非平凡性，纯初等性与最小性给模型内的基数性。反向从 $T$ 用固定秩层覆盖得到每个元素在相应像的并中。见 [WeakInner](../02_Lean库补充/prototype/WeakInner.lean)。
4. [WeakSource](../02_Lean库补充/prototype/WeakSource.lean) 将上述条件编码成闭句与模式，证明 models_weak、models_withKW、wk_to_target、wk_iff_kw_target。对 Y 的 Hilbert 假式不可推导先用完备性取模型，再使用解释和可靠性，得到 wk_relative、target_to_weak、wk_iff_with_kw。见 [来源编译](../04_验证与日志/runs/20261230-024753-894-WeakSource-4.36.0.log) 和 [陪域对齐](../04_验证与日志/runs/20261230-024827-638-HullAlignment-4.36.0.log)。

## 尚缺的组件

要从裸弱 Reinhardt 出发，必须在没有 $K$ 时处理任意 $Y$ 的外部子集，或换用可构造的集合域并证明其对同一个 $j$ 满足全部模式。仅有双幂集条件时原像可能只编码了很少的集合。要给裸 $T$ 的反向解释，需要构造同时保留见证并满足 $K$ 的模型。先独立检验超滤子 Reinhardt 的扩展子能否逐个恢复 $j\restriction\mathcal P(i)$，这会提供另一个文献来源，但不会自动消去 $K$。

## 03:04 核验补充

[双幂集、扩展子及幂集上的限制图](UltraExtender.md) 的语义等价已经用 ClassMap.double_iff_restrictions 等定理证明。因而弱 Reinhardt 的定义对齐不再依赖文献中两种表述的等价性断言。仍只为具名一阶理论。
