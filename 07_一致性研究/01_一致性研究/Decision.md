# 决策

## 主库选择

长期语义主库选择 **YesMetaZFC**，固定候选为提交 `cce4b9748698ad67a1250d1e823a7f2bcf89574d`。

选择依据是它已经把 ZF、ZFC、模型满足关系和内部公式放在同一语义框架中，并能在源码中区分 ZF 下的 `regular_l` 与 ZFC 下的 `strong_limit_l`。这更接近本项目必须明确记录选择原则和模型内部量词的要求。

**Xiang** 固定提交 `40dd04bfb167739d3a1ee3e49848596340edcdcb`，作为原型、对照和可选模块库。它的 `Erdos623.Prikry.NormalMeasure` 已有独立消费者，适合快速复用正规测度和内部不可达性分量。它不作为完整 `ZF(j)` 语义主干。

`D:\LeanLargeCardinals` 继续保留外部大基数定理、A 线 Cardinal 接口和 ObjectTheory 的 LK 证明树。它暂不承担模型满足和 `j` 的初等嵌入层。

## 可以直接复用的模块

- YesMetaZFC 的模型结构、满足关系、ZF/ZFC 公理文件可作为语法语义主干的候选。
- YesMetaZFC 的 `SourceProjection` 和 `WoodinTypeStep` 可在明确记录内部基数和选择假设后复用为模型内大基数辅助引理。
- Xiang 的 `IsMeasurableM`、`IsStronglyInaccessibleM`、`exists_normal_ultrafilter` 和正规测度模块可作为隔离消费者或对照证明。
- 本地库的原生可测、正规测度和对象理论证明树继续独立维护，不能未经翻译直接接入模型对象。

## 必须移植或重写的模块

- 带成员关系和 `j` 函数符号的统一 `L_ZFJ` 语言。
- 分离、替代和初等性公理模式的同一套句法编码。
- `ModelOfZFJ`、模型满足关系以及传递性、外部良基性和秩段域接口。
- `Embedding`、`Elementary`、`CriticalPoint` 和迭代接口。
- 一阶证明系统、soundness 和 `Con` 的定义。
- 从更强理论模型到 `ZF(j)` 模型的解释或构造。

## 当前没有数学构造支持的目标

- 完整真类 `j : V → V` 的模型对象。
- 从 YesMetaZFC 或 Xiang 的模型内可测性直接构造 Reinhardt 自嵌入。
- 传递模型、外部良基性或标准 ω 的自动提升。
- `Con(S) → Con(ZF(j))` 的任何具体 `S` 和模型构造。
- 将 ReinhardtStudy 的局部秩段校准扩展为完整 `ZF(j)` 满足证明。

## 是否进入正式一致性形式化阶段

当前 **不进入** 完整一致性形式化阶段。停止原因是目标的模型对象、初等性模式和 soundness 尚未固定到可组合层，而且两个外部库的模型编码没有证明语义对齐。继续大规模补库会违反先有最小原型再扩展的要求。

可以进入一个受限的语义基础阶段，名称必须保留范围信息，例如 `RankSegmentZFJ(λ)`。这一步只在完成句法模式和模型满足接口后进行。

## 下一阶段最多三个任务

1. 在 YesMetaZFC 固定提交上实现 `L_ZFJ` 的正式语言映射，并把 ZF 公理、分离、替代和初等性模式写成可打印的句子集合。
2. 给出传递模型或明确的 `RankSegmentZFJ(λ)` 结构，逐项证明模型满足关系，且保留 `#print axioms` 与选择原则报告。
3. 为 ObjectTheory 选定一套证明系统并证明 soundness，随后把“模型存在推出一致性”从原型接口提升为真正的 `Con` 定理。没有模型构造前不尝试写 `Con(S) → Con(ZF(j))`。

## 最终分类

- **已形式化**：最小演示语法、结构、嵌入、公式级初等性接口、成员关系版临界点、语义一致性和显式 soundness 接口。原型的 `Sentence` 尚未禁止自由变量。原型在 Lean 4.36.0 下退出 0。
- **可条件形式化**：在固定模型满足关系和 soundness 后，从模型对象推出相容性。YesMetaZFC 和 Xiang 的模型内可测性结果属于此类辅助分量。
- **仅有数学设想**：用超幂、扩展子或内模型构造带 `j` 的完整模型，或把局部校准连接到完整理论。
- **尚无路线**：完整 `V → V` Reinhardt 模型的构造、相对一致性桥和任何无条件一致性结论。



## 2026-12-29 过夜阶段路线更新

新增 `RouteComparison.md` 比较两条明确路线。

- 路线 A 从 `S₂` 得到 `RankSegmentZFJ_Bdd(σ)`，这是有范围标注的秩段片段。它不能升级为完整 `ZF(j)`，因为临界轨道在 `σ` 中共尾，`H₁` 替代实例在当前解释中失败。
- 路线 B 定义强理论 `S_Ω`，额外假设极限 `Ω`、集合自嵌入 `t:V_Ω→V_Ω` 和“任意 `V_ξ` 子集到 `Ω` 无共尾函数”的闭包条件。该条件是从 `CalibrationRankFragments.md §5` 提取的明确充分条件，目标为条件性命题 `Con(S_Ω) → Con(ZF(j))`。

当前主线切换为路线 B 的 `BoundedReplacement` 引理。路线 A 保留为可编译秩段基线。现阶段仍必须报告“尚无完整一致性路线”。

## 2026-12-30 00:39 裁决更新

前文原型状态属于启动历史。正式消费者已接通 Hilbert 和 Henkin，Nested、Rank 和 SCut 归入 [1 档结构归约](Grades.md)。下一步按 Goldberg 的 rank Berkeley 量词研究两个不同基数产生两个不同高度的图，另检验一个基数和更高的无选择不可达性。单个 rank Berkeley 推出完整目标没有现成证明。
## 2026-12-30 01:00 交接更新

已将路线 C 设为当前首选。路线 C 的 Berkeley.two_relative 是 2 档单向条件桥。路线 B 的自定义 S_Omega 仍只作 1 档结构充分条件，不能代替自然来源。下一阶段优先比较路线 C 与单个 rank Berkeley 加标准无选择不可达高度，之后做总构建和公理审计。

## 2026-12-30 01:13 覆盖旧状态

“当前没有数学构造支持的目标”一节属于启动时历史判断。现在已新增路线 C：S_twoRB 到 ZF(j) 的 2 档单向条件桥。仍然没有来源相容性证明，故旧节中“无条件结论”和“完整 V→V”限制依旧有效。

## 2026-12-30 03:49 分档裁决更新

新增分档条款要求不能把编码扩展直接称为自然来源。`StandardRankAudit.lean` 已证明 SelfGraph 对所有有限纯成员公式和完整赋值的保持，并证明同一张图的总性和唯一性。它没有完成任意非标准来源模型内部公式码与四集合见证的翻译。

因此当前分层如下。

* `S_UK`，超滤子 Reinhardt 加对偶 Kinna–Wagner，继续作为当前最稳妥的 2 档单向桥。它的来源理论、同一个 `j`、目标模型、ZF、分离、替代、初等性、临界点和 soundness 已在同一一阶框架中给出。
* `S_twoRB` 和 `S_RBI` 记为编码版 2 档桥。标准 rank Berkeley 句子到编码来源的逐模型蕴含完成前，不把它们写成完全自然的 2 档来源。
* `T_fixed`、`T_local`、目标最小化、扩展子四种等价表述和 `Scale.cannot_cover_index` 记为 1 档结构结果。
* `S_tower`、`S_trace`、`S_height` 和纯有限反射理论仍是 3 档自定义双向刻画。它们不提供已命名自然大基数的 3 档等价。

下一最小数学组件是构造标准 rank Berkeley 内部满足关系码并证明它产生 `Sat.InternalElem`。在此之前，项目报告仍必须写“尚无无条件完整一致性路线”。

## 02:24 当前裁决，取代启动时的能力清单

[单个 rank Berkeley 加上方不可达](InaccessibleSource.md) 与 [两个 rank Berkeley](TwoRankBerkeley.md) 是 2 档单向结果。优先采用前者，因它只需要一张低图和一处上方不可达。标准集合初等性的编码说明及尚未完全机械化的部分见 [核对文件](InternalElementarity.md)。

[测度塔](MeasureTower.md)、[序数投影](OrdinalTower.md) 和 [无界序型及子集截面](TraceTower.md) 都有真实双向模型变换，达到 3 档。优先采用最后一种陈述。它不要求初等图或秩段同构作为附加公理。不存在从一个裸 rank Berkeley 得到这座全域塔的已验证解释。

下一步研究纯成员语言能否通过有限反射给出上述理论的等相容性刻画。关键是先独立证明初等扩张蕴涵低层收集，再构造扩展语言中足够的反射秩段。仅有有限片段各自的见证时必须用证明树有限支撑，禁止混用不同见证。

## 02:53 最新解释

[纯集合有限反射](PureReflection.md) 已有 3 档等相容证明。单个 rank Berkeley 的必要性已在同一内部编码下[核验](TargetToBerkeley.md)，仍未证充分性。新增 [2 档弱 Reinhardt 路线](WeakInnerModel.md)，通过独立的对偶 KW 恢复全域。下一步从另一种自然条件“所有序数上的超滤子属于传递类，且类对序数长序列封闭”构造扩展子。先证明内外序数幂集一致，再检查限制图的每个值及图的集合存在性。

## 03:22 单基数路线重新启用

[最小化](MinimalTarget.md) 指出原集合域不一定能恢复第二个基数或更高不可达，强化了单个 rank Berkeley 的价值。[片段等相容](SingleRBSeparation.md) 已消除纯模式、含函数分离、初等性和临界点上方不动序数的缺口。下一阶段先改用较长的内部反射序列，争取小域上所有公式的替代。该结果若成立也只能按具体定义域陈述。

## 2026-12-30 04:52 阶段决策

共享图路线继续保留为局部审计路线。`StandardRankSourceFinite.finite_standard_elementary` 已经证明有限来源句在同一图下的标准公式保持，但 `PairData` 没有低段 `NoCofinal` 或 `ImageClosed`，所以暂不把它包装成有限目标模型或新的相对一致性桥。

主线仍优先维护 `S_UK` 的 2 档单向解释。rank Berkeley 只记为编码版 2 档候选，直到标准句法在非标准来源模型中的逐模型保真完成。任何去掉对偶 KW 的设想继续标记为未证明。

## 2026-12-30 11:45 当前阶段决策

`S_UK` 仍是严格 2 档单向主线。`UltraNoKWObstacle` 证明 `Double`、`SeqClosed`、`AllFilters` 和 `Bundles` 的接口形状不能直接推出 `DualKW`，但有限关系不是 ZF 来源模型，因此只记 1 档障碍，不把它写成完整不相容性。

`StandardRankBridge.RankBerkeley.lowGraph_standard` 已把编码 rank Berkeley 低图接到同一 `SelfGraph`、`Sat.InternalElem`、同一 `g` 和完整赋值的标准公式保持。它没有完成文献标准句子在非标准来源模型中的反向翻译，rank Berkeley 仍是编码版 2 档候选。

`Scale.noCofinal_separates_index` 与 `Scale.noCofinal_separates_rank` 说明 `NoCofinal` 候选域必须排除尺度索引，在 `RankInaccessible` 高度上该排除适用于所有 `RankAt` 秩段。这些是 1 档障碍，不构造完整模型。

最新总构建为 `04_验证与日志/audit-20261230-115208-298`，149 个模块，699 条 `#print axioms`，退出码 0。当前仍须报告“尚无无条件完整一致性路线”。

