# 相对一致性结果分档台账

2026-12-30 00:39 首次按追加条款复核。目标 $T$ 为 [TargetTheory.md](TargetTheory.md) 中的一阶理论。分档按前提来源及解释证明判定，和 Lean 的完成度分别记录。禁止将 $T$ 的模型存在、相容性、全公理的改名副本当作来源。文献中的自然性不等于已知相容，也不表示已经证明逻辑独立性。

| 结果 | 分档及证据 | 未解决的问题和最小下一步 |
|---|---|---|
| 扩展语言全初等性与临界点冲突 | 1 档障碍。对“固定所有下方元素”作转移即矛盾 | 据此保留纯初等性。此结论不能产生模型 |
| $S_2$ 的指定临界秩段 | 对完整目标为 1 档障碍。轨道共尾使指定替代失败 | 如换域，必须另证轨道及全部输出有界 |
| SCut | 1 档。外层分离加固定子集闭包推出低层全部替代 | 缺少自然来源。见 Nested 对闭包的消解 |
| Nested | 1 档。两层独立集合图通过高临界点给低层替代 | 需从自然理论生成高图临界秩上的另一张图 |
| Rank | 1 档。把任意含函数公式输出的秩归结为小域无共尾集合图 | 需从独立理论获得同一高度的闭包与自嵌入 |
| Stage.critical_bound | 1 档。修剪外图后由高临界点反射严格界 | 仍需在这个高度取得另一张非平凡图 |
| I0、I1、单个 rank Berkeley | 候选。没有仅凭名称入档 | 不把局部模型、首个临界轨道界或正规测度升级为目标 |
| 两个 rank Berkeley（S_twoRB） | 编码版 2 档单向，已由 Berkeley.two_relative 编译 | 未证明来源相容性、标准 RB 与 SelfGraph 的完整非标准保真，亦无反向解释。标准来源对齐完成前，不把编码扩展等同于文献句子 |
| 超滤子 Reinhardt 加对偶 KW（S_UK） | 2 档单向，已由 UltraSource.uk_relative 编译 | 仍缺去掉 KW 的全域子集恢复，亦无从裸目标反向得到 KW 的解释 |
| 反向解释 | 未建立 | 从 $T$ 推出单个 rank Berkeley 不给出两个，也不自动给出更高的不可达高度 |

新增报告须注明档位、为何未达更高档、最小后续组件。所有涵盖全部标准实例的目标结论都保留来源内部秩域的限制。

## 00:54 更新

[双 rank Berkeley](TwoRankBerkeley.md) 达到 2 档的单向标准。$(b,d)$ 为任意两个不同的 rank Berkeley 基数，在 $d$ 取高图导出 $b<k<d$ 封闭，在 $k$ 用 $b$ 取低图。Lean 的 S_twoRB 是纯 ZF 加一条存在句。与文献中的普通集合初等性定义的对应见 [编码核对](InternalElementarity.md)。没有从目标回到双基数的证明。第二个来源 S_RBClosed 也已有 Lean 单向桥，先按显式封闭条件陈述，待核对通常的无选择不可达描述。

## 01:06 单个来源障碍

[SingleRankBerkeleyObstacle.md](SingleRankBerkeleyObstacle.md) 把单个 rank Berkeley 的量词缺口写成明确障碍，属于 1 档中间结果。它没有否定单个 rank Berkeley 的一致性，只说明当前嵌套构造至少需要第二个更高临界来源。
## 长期候选补充

proper class weak Reinhardt 与 proper class Reinhardt 的二阶等一致性结果属于候选 2/3 档来源。当前没有类模型和内模型形式化，暂不把它计入阶段成果。它可能提供比双 rank Berkeley 更直接的目标模型，但需要二阶 soundness 桥。
[RankBerkeleySchemaAlignment.md](RankBerkeleySchemaAlignment.md) 说明标准模式与单句内化的方向，仍是待补的保真审计，不改变当前 2 档单向结果的边界。

## 01:40 分档复核

[单个 rank Berkeley 加上方不可达](InaccessibleSource.md) 已经得到 2 档单向模型解释和句法一致性桥。上方高度只要求正则不可数与逐秩无满射，完全不需要第二个高图。反向缺口是从目标恢复这个上方高度。无选择的共尾图到满射转换及无额外高图的结构解释均已在 Lean 中检查。

[相容超滤子塔](MeasureTower.md) 已有双向纸面推导和部分 Lean 核验。完成投影、全域初等性及两个解释前按 1 档中间结果登记。此前关于“反向解释未建立”仍适用于双基数及一个基数加不可达来源。

## 02:00 双向解释核定

[相容超滤子塔](MeasureTower.md) 已达到 **3 档**，限本项目明确定义的类函数测度理论。RJ.UF.tower_equiconsistent 在 YesMetaZFC 的 Hilbert 一致性上给出两向蕴含。更强的 round_trip_target、round_trip_tower 在原域上恢复原函数。独立输出目录 01:55 已全部通过。来源是正规滤子投影与局部传递坍缩两类既有条件的组合，额外句不含全域自嵌入、目标模型或目标公理的复述。两次解释是实质证明。它没有证明任一侧相容，也没有证明文献的任一单个局部条件足够，不能给双 rank Berkeley 路线记反向箭头。

单一已命名大基数的强度比较仍有独立价值，2 档主线未停止。下一最小数学组件是用纯序数序型与沿投影的选择条件替代秩段坍缩假设。

## 02:24 逐项核定测度语言

| 理论和证明 | 分档 | 两方向的实质及边界 |
|---|---|---|
| [序数层与投影一致化](OrdinalTower.md) $S_{\rm ord}$ | 3 档 | 正向先从投影选择导出截面齐全，再由序型和内部坍缩覆盖秩层。反向用 $j$ 的种子和高层坍缩取偏函数。 |
| [无界序型与截面](TraceTower.md) $S_{\rm trace}$ | 3 档 | 正向由模型内可数递推及正规对角交得到共尾多原序型，再恢复 $j$。反向由 $j$ 下的原像分离和种子检验截面。往返恢复原函数。 |
| $S_{\rm height}$ | 3 档 | 用无界序型代替原序型，用沿投影一致化代替截面。模型等价和相容性等价均已检查。 |

3 档是双向刻画的上限。以上为本项目写出的组合理论，均未宣称已证来源相容，也不表示单一文献大基数取得反向证明。最小新组件是从两个嵌套结构间的公式保持证明低层收集，无须在纯语言来源里写入扩展语言的替代公理。对独立自然来源继续单独核对标准集合初等性的内部编码。

## 02:33 纯集合反射

[路线 H](PureReflection.md) 获得 3 档双向刻画。纯成员语言在 ZF 或 Zermelo 之上加两层测度图的有限反射，均与 $T$ 等相容。正向不是把替代放入图条件，关键为低层的收集反射。反向用目标的测度解释、扩展语言有限反射、一次高层取图。分档已到上限，未给已命名单个 rank Berkeley 的反向一致性强度定位。下一组件为检验单个 rank Berkeley 的有限实例能否在合适集合域中给出所需的反射，或找到其他已命名自然来源。

## 02:53 新的上下界

* [单个 rank Berkeley 下界](TargetToBerkeley.md) 为 1 档必要条件。由最小固定序数及高层固定谓词族在目标模型中取得单个 rank Berkeley，不能反推全域替代。最小缺口为控制某个集合图的全部含函数输出。
* [弱 Reinhardt 与对偶 KW](WeakInnerModel.md) 为 2 档自然来源。初等性只要求到传递类，由双幂集及满射覆盖证明它是全域。对带同一额外公理的加强目标另有两向构造。未证从裸目标恢复该附加公理。最小组件为检验超滤子来源能否提供双幂集闭包，继而寻找比覆盖所有集合更弱的条件。

## 03:00 超滤子扩展子

[路线 J](UltraExtender.md) 由超滤子 Reinhardt 加 $\mathrm{KW}_1^*$ 推出目标，2 档单向。未建立裸 $T$ 到加入这一选择原则的来源的反向解释。序数长的超滤子序列封闭足以恢复所有序数幂集上的集合限制图，是可单独使用的 1 档结构结果。下一最小组件为反向编码此类序列并核对弱 Reinhardt 的两种定义。

## 03:06 核验补充

[弱来源的四种等价表述](UltraExtender.md) 归于 1 档结构归约，两个等价端点均弱于当前已知的充分前提。未从这些条件得到全域，最小缺口是处理幂集满射未覆盖的集合，或在更小的内模型取得全部模式。

## 03:22 最小化和单基数

[目标模型最小化](MinimalTarget.md) 为 1 档归约。给出只有一个 rank Berkeley 且不可达全在其下的目标模型。含目标的加强理论不另计独立来源。[单个 rank Berkeley](SingleRBSeparation.md) 与保留纯 ZF、含函数分离及临界点上方不动序数的片段真正两向等相容，允许保留任意扩充纯 ZF 的附加理论。对裸目标仅计 1 档，仍缺任意集合域的含函数替代。最小新组件为提高反射秩层的共尾度以同时处理小域的所有替代。

## 03:30 有界替代

[单基数低域守卫](SingleRBSeparation.md) 为 1 档。有限批中可以统一给出低域含函数替代，但尺度本身不能满足相同有界性，故不能把结果提升为全域含函数替代。该障碍是可验证的 \`Scale.cannot_cover_index\`，下一组件是证明所有目标公式的定义域都严格低于某个外部独立界，或寻找不依赖有界性的替代构造。


## 04:52 分档更新

`finite_standard_elementary` 是 1 档技术归约。它把 `ReflectPair.realize_pair` 的有限来源句、共同图和 `Checks` 接入标准公式级有限初等性。该接口没有产生完整模型，也没有自然来源的非标准保真，因此 rank Berkeley 仍不是严格 2 档裁决。`S_UK` 仍保持严格 2 档单向桥。下一最小组件是低段 `NoCofinal` 或 `ImageClosed`，以及自然来源的逐模型句法翻译。

## 05:14 更新

| 结果 | 分档及证据 | 未解决的问题和最小下一步 |
|---|---|---|
| `finite_standard_elementary` | 1 档技术归约。来源有限合取和共同图给出标准有限真值保持 | 自然来源逐模型句法保真、低段闭包和全量模式仍缺 |
| `low_zfj_base_of_pair` | 1 档条件归约。显式 `NoCofinal` 给出低段核心、分离和替代 | 证明 `NoCofinal` 的自然来源，或保留为条件字段 |
| `FiniteTargetData` / `finite_target_consistent` | 1 档形式化基础设施。有限目标字段可交给 `Y.con_of_finite` | 自然来源必须逐有限支撑提供数据 |
| `Scale.noCofinal_obstacle` | 1 档障碍。尺度索引在域内时排除 `NoCofinal` | 改变高度或域后重新检查，不能直接包装替代 |
| `Scale.noCofinal_separates_index` | 1 档域约束。若候选域满足 `NoCofinal`，则必须排除尺度索引 | 仍需给出实际域分离或改换高度，不能由此构造完整模型 |
| `Scale.noCofinal_separates_rank` | 1 档障碍。在显式 `RankInaccessible` 高度上，尺度索引不能落入任何 `RankAt` 秩段 | `RankInaccessible` 仍需单独由来源证明。仍需改变域或高度，不能由此产生自然来源的完整目标模型 |
| `UltraClosureHierarchy.md` | 1 档路线分层。明确 `S_ultra → Double → S_weak` 与 `Subsets` 的最小充分位置 | 没有从自然超滤子闭包得到 `Subsets`，不能删除 `KW₁*` |
| `ultra_closures_do_not_imply_dualKW` | 1 档接口障碍。四种现有闭包同时成立仍不能推出 `DualKW` | 反例没有完整 ZF 来源结构，只能排除接口级直接蕴含 |

## 2026-12-30 11:23 新增分档

| 结果 | 分档及证据 | 未解决的问题和最小下一步 |
|---|---|---|
| `tiny_double`、`tiny_seqClosed`、`tiny_allFilters`、`tiny_bundles`、`tiny_not_dualKW` | 1 档障碍。有限关系反例中四种现有超滤子闭包接口同时成立，但 `DualKW` 失败 | 该反例不是 ZF 来源模型。仍需检查完整 `S_ultra` 的 ZF、Hull 和同一 `j` 条件能否额外推出 `Subsets` |
| `double_exhaust_of_subsets` | 1 档结构归约。`Subsets` 加 `Double`、`Down` 和两侧 `ZFBase` 足以推出 `H=M` | 需要从自然超滤子闭包得到 `Subsets`，或给出另一种独立全域覆盖原理 |

| `RankBerkeley.lowGraph_standard` | 1 档技术归约。已编码 `RankBerkeley` 见证给出同一 `SelfGraph`、`Sat.InternalElem`、同一 `g` 和全部完整赋值的标准公式保持 | 仍缺文献标准 rank Berkeley 句子在非标准来源模型中的逐模型翻译，不能升级为自然来源 2 档 |

## 05:20 更新

| 结果 | 分档及证据 | 未解决的问题和最小下一步 |
|---|---|---|
| `target_consistent_of_finite_data` | 1 档通用桥。逐有限支撑数据经 soundness 与紧致性推出 `Con(ZF(j))` | 自然来源必须实际提供 `FiniteTargetData`，尤其是 `NoCofinal`、移动性和临界点 |

## 2026-12-30 12:15 更新

| 结果 | 分档及证据 | 未解决的问题和最小下一步 |
|---|---|---|
| `rank_berkeley_finite_data` | 1 档技术归约，或编码来源 2 档桥接细化。已有 `RankBerkeley.interpret` 的同一 `RankSegmentZFJ` 模型为任意有限 `L` 提供 `FiniteTargetData` | 仍缺文献标准 rank Berkeley 句子到 `Q.rbClosed` 的非标准逐模型翻译。该结果不新增来源相容性，也没有反向解释 |
| `rbClosed_finite_provider` / `rbClosed_relative_via_finite_data` | 编码 `S_RBClosed` 的有限提供者和条件相对一致性消费。它通过 `target_consistent_of_finite_data`，与已有 `Berkeley.closed_relative` 相容 | 不得把 `S_RBClosed` 的编码句子写成已完成的自然标准 rank Berkeley 桥。下一步仍是标准来源对齐或 S_UK 去 KW 的 `Subsets` 引理 |

## 2026-12-30 12:23 更新

| 结果 | 分档及证据 | 未解决的问题和最小下一步 |
|---|---|---|
| `Weak.exhaust_of_subsets` / `Weak.model_of_subsets` | 1 档结构归约。把 `Subsets r (Hull A)` 接到同一个 `A.j` 的全域恢复和 `ModelOfZFJ` | 尚未从 `S_ultra` 的自然闭包证明 `Subsets`，不能删除 `KW₁*` |
| `S_ultra_to_target_of_subsets` | 1 档条件桥。`S_ultra → Bundles → S_weak` 后，若另有 `Subsets` 即得到目标模型 | `Subsets` 仍是外部条件，不能写成自然 2 档来源。下一步是独立的全域覆盖引理或精确失败定理 |
