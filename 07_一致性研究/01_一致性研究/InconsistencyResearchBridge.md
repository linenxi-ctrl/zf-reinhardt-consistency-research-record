# 不一致研究与一致性路线的衔接

本文件由过夜研究持续维护。每条记录至少包含源文件、结论状态、可复用内容、不能推出的结论和对当前一致性路线的影响。

## 记录 1：相对一致性校准总览

- 源文件：`01_主线/ConsistencyCalibrationSummary.md`
- 结论状态：已证明（在文件声明的范围内）与尚未证明并存
- 可复用内容：`S₂`、`S_ev`、`T_n^{loc}`、`T_n`、`H₀` 的理论命名，`V_σ`、`e` 的秩段候选，以及 `S_ev ⇒ S₂ ⇒ T_∞^{loc},T_∞` 的语法一致性校准范围。
- 不能推出的结论：不能推出完整 `ZF(j)` 模型，不能推出外部传递模型，不能推出 `Con(S) → Con(ZF(j))`，也不能把局部片段反向解释成完整 Reinhardt 一致性。
- 对当前一致性路线的影响：支持路线 A 的有范围片段，并提示路线 B 必须增加独立的 `Ω` 闭包假设。

## 记录 2：临界序列秩段构造

- 源文件：`01_主线/CalibrationRankFragments.md`
- 结论状态：局部结果
- 可复用内容：在 `S₂` 模型内构造 `κ_n`、`σ`、`B=V_σ`、`e=h|B`，并证明纯 ZF、纯初等性、含 `e` 分离、集合限制图和指定有限替代片段。
- 不能推出的结论：不能把 `D=V_(σ+2)` 当作 ZF 模型，不能把 `H₀` 自动扩成 `H₁` 或完整替代，不能把 `e` 写成外部 `V→V` 嵌入。
- 对当前一致性路线的影响：形成路线 A 的实际 `j` 构造和最小秩段目标，同时给出临界轨道共尾导致的最早阻塞。

## 记录 3：来源内模型扩充障碍

- 源文件：`01_主线/CalibrationExpansionBarrier.md`
- 结论状态：已证明（限制在指定内模型和保持集合部分）
- 可复用内容：固定集合参数生成的内模型满足 SVC，保留其集合和成员关系时，`G_∞ + Rep_iter` 与文献给出的 rank Berkeley 结论冲突。该结果把“只改类域”路线的失败原因定位为集合宇宙本身。
- 不能推出的结论：不能推出所有模型都满足 SVC，不能推出 Reinhardt 不一致，也不能排除改变集合宇宙后的其他模型构造。
- 对当前一致性路线的影响：路线 B 不再尝试在该指定内模型上直接补全 `j`，而改为显式要求 `S_Ω` 的无界性闭包假设。

## 记录 4：局部测度和截面障碍

- 源文件：`01_主线/CalibrationLocalStructures.md`、`01_主线/CalibrationSections.md`
- 结论状态：局部结果
- 可复用内容：同一秩段中可同时出现非主高完备纤维、正规推前、恢复失败和相对 HOD 判据；在 `ZF+AD` 内模型中，正规测度和整体共尾列不可选择可以共存。
- 不能推出的结论：不能把模型内测度提升成完整宇宙的 Reinhardt 自嵌入，不能借截面失败推出 `ZF(j)` 不一致，也不能把两个库的内部基数定义直接互换。
- 对当前一致性路线的影响：提醒路线 B 的替代证明不能使用未经说明的统一共尾选择，必须依靠显式秩界条件。

## 记录 5：第 65–68 轮结构增量

- 源文件：`01_主线/Round65NestedClosures.md`、`Round66ProjectionTower.md`、`Round67CofinalityLayers.md`、`Round68HighCriticalMeasureFixing.md` 及对应 `04_审计` 文件
- 结论状态：已证明（局部结构性引理）
- 可复用内容：`k`-不动极限链、投影塔精确公式、纯定义共尾度层族协变性、高临界测度固定性。
- 不能推出的结论：不能排除命题 P、内部情形或端点情形，不能从测度集合固定推出含 `j` 的分量位置表固定。
- 对当前一致性路线的影响：这些结果只能作为不一致方向的障碍记录，不提供模型构造。路线 B 不把它们反向解释为一致性证据。

## 记录 6：第 69 轮撤回

- 源文件：`01_主线/Round69IteratedRootReadback.md`、`04_审计/Round69Audit.md`、`04_审计/Round69Correction.md`
- 结论状态：已撤回
- 可复用内容：只有纠正文件中的错误定位和类型检查。`cf(w)=cf(s)` 是点的共尾度，未证明测度 `E_w` 的集中层相同。
- 不能推出的结论：不能推出 `k₂(E_w)=E_w`，不能推出 `R_U(j^{2m+1}(N))=N`，不能推出高阶重复读回矛盾。
- 对当前一致性路线的影响：当前证明骨架完全排除第 69 轮重复读回结论，避免把撤回结果混入路线比较。

## 后续背景记录

用户补充说明，HOD 猜想、Ultimate L 猜想以及 ZF 加 Berkeley 基数不一致这三项结论已经经过项目多轮检查，本研究默认它们为正确背景，不再重复审计。它们只作为集合论背景变化记录，不构成新的任务。


## 记录 7　新的来源如何绕开旧秩段障碍

- 源文件为 [CalibrationRankFragments.md §5](../../01_主线/CalibrationRankFragments.md)、[CalibrationExpansionBarrier.md §§2–3](../../01_主线/CalibrationExpansionBarrier.md)、[Round59Correction.md](../../04_审计/Round59Correction.md)。
- 状态为已证明的指定解释失败、条件性反向校准与一次已纠正的界错误。$S_2$ 下指定 $\sigma$ 的轨道替代失败，保留 SVC 的固定集合宇宙有障碍。最小 rank Berkeley 的界不得偷换为更大的轨道上确界。
- 可复用的是明确的无共尾充分条件、从目标到单个 rank Berkeley 的取值迭代及其量词范围。由两个 rank Berkeley 取高图时下界 $b<d$ 是假设中的真实严格不等式，未要求最小者等于某一轨道极限。
- 不能从这些文件推出两基数来源、其相容性或相对一致性等价。亦不能用 SVC 冲突否决改变了集合域的所有解释。
- 当前影响见 [双基数证明](TwoRankBerkeley.md)。新路线使用 $k=\operatorname{crit}(h)$ 而非低图轨道极限。任意集合图的小定义域输出有界保证扩展替代。第 69 轮读回不在依赖中。
## 记录 8　正规投影塔与种子恢复

- 源文件为 [CalibrationLocalStructures](../../01_主线/CalibrationLocalStructures.md)、[CalibrationSections](../../01_主线/CalibrationSections.md)、[Round66ProjectionTower](../../01_主线/Round66ProjectionTower.md)、[Round68HighCriticalMeasureFixing](../../01_主线/Round68HighCriticalMeasureFixing.md)、[Round69Correction](../../04_审计/Round69Correction.md)。
- 状态分别为局部构造、局部障碍、特定塔的精确投影、带前提的高临界固定性及已撤回的迭代读回。项目新塔的两向解释已独立证明，见 [测度塔](MeasureTower.md)。
- 复用的是证明检查方法。必须指出具体投影、在哪个层取大集、使用何种选择、处理哪张图和哪个种子。新证明用的是 $H\mapsto H\cap X$ 和 $j\mathbin{“}X$，每次从事件得到函数或反推都给出了单独的保真定理。
- 不能从局部正规测度、共尾度层族协变、固定一个测度或某次读回推出这里的全域投影、共尾秩层或任何两次迭代读回。没有把同一个点的共尾度认作其测度的集中层。
- 本轮影响是 [SeedSection](../02_Lean库补充/prototype/SeedSection.lean) 额外证明了每个集合的种子经高样本坍缩确实等于该样本与集合的交。[TowerRecovery](../02_Lean库补充/prototype/TowerRecovery.lean) 才据此推出导出测度等于原测度。新定理没有依赖第 69 轮旧稿。

## 记录 9　含函数收集为什么要另证

- 源文件为 [CalibrationRankFragments](../../01_主线/CalibrationRankFragments.md)、[CalibrationExpansionBarrier](../../01_主线/CalibrationExpansionBarrier.md)、[CalibrationSections](../../01_主线/CalibrationSections.md) 与 [Round69Correction](../../04_审计/Round69Correction.md)。
- 结论状态依次为指定秩域的局部替代和失败实例、给定集合部分上的扩充障碍、局部截面限制、旧读回撤回。
- 可复用的条件是含函数公式的值域必须由一个集合覆盖。旧构造的共尾临界轨道给出检验反例。当前两层反射用高层含低层作见证界，精确击中此条件。测度塔中的子集截面指 $B\cap H$ 枚举 $\mathcal P(X\cap H)$，和选定共尾列是不同的谓词。
- 不能从纯语言反射推断带同一张操作图的反射，不能从有限测试直接推到原结构里已有统一图，亦不能由读回撤回推得正向相容性。
- 当前影响见 [路线 H](PureReflection.md)。任意来源模型可能非标准，通过外部 Hilbert 有限支撑及完备性取得统一参数。此后才在同一个低层运用含函数收集。反向所需的上方层在给定模型内按每个标准列表单独构造。

## 记录 10　固定秩段、目标传递类和分离

- 源文件为 [CalibrationRankFragments](../../01_主线/CalibrationRankFragments.md)、[CalibrationExpansionBarrier](../../01_主线/CalibrationExpansionBarrier.md)、[Round59Correction](../../04_审计/Round59Correction.md) 与 [Round69Correction](../../04_审计/Round69Correction.md)。
- 状态依次为秩域局部结果、固定集合部分的反扩充障碍、界修正及重复读回撤回。
- 可复用的是临界轨道和固定秩段取限制图的严格范围，以及必须验证含函数替代的要求。用最小失败下界从目标得到 rank Berkeley 时只使用首个高于临界点的固定序数，无须其等于全域最小 rank Berkeley。
- 不能将指定内模型的 SVC 障碍转化为所有传递类的限制，也不能把对偶 KW 的满射误作全局良序或 SVC 的固定单一参数。没有采用旧读回。
- 当前影响见 [单个基数下界](TargetToBerkeley.md) 与 [弱来源](WeakInnerModel.md)。前者在高固定层实际分离出谓词族。后者先核验满射的图和原像以及成员绝对性，再推出陪域全域，含函数模式由原来源提供。

## 记录 11　单种子与整列扩展子

- 源文件为 [CalibrationLocalStructures](../../01_主线/CalibrationLocalStructures.md)、[CalibrationSections](../../01_主线/CalibrationSections.md)、[Round66ProjectionTower](../../01_主线/Round66ProjectionTower.md)、[Round69Correction](../../04_审计/Round69Correction.md)。
- 状态为局部测度结构、截面选择障碍、特定投影恒等及旧读回撤回。
- 复用逐点计算和区分“所有值存在”与“整列是目标类元素”的检验方法。在外层分离并以唯一性替代收集所有分量后，再用序列闭包将图送入陪域。
- 不能从一个分量在陪域、局部测度完备性或某个种子固定得出整列存在，亦不能用一个点的共尾度代替测度集中的层。
- 当前影响见 [超滤子扩展子](UltraExtender.md)。通过精确函数图证明每个限制得到正确集合，而后取原像。这里不使用第 69 轮的迭代读回式。

## 记录 12　首个不动点和最小 rank Berkeley 的区别

- 源文件为 [Round59Correction](../../04_审计/Round59Correction.md)、[CalibrationRankFragments](../../01_主线/CalibrationRankFragments.md) 与 [CalibrationExpansionBarrier](../../01_主线/CalibrationExpansionBarrier.md)。
- 状态为已修正的严格界错误、特定秩域的局部证明与失败实例、固定集合域的扩充障碍。
- 可复用的是验证轨道是否共尾、最小定义是否由纯参数固定、改变模型后重新验证全部公理的做法。
- 不能直接把任一目标模型的最小 rank Berkeley 当作临界轨道上确界。不能从一个图在指定域上有分离推得完整替代。
- 当前影响见 [目标模型归约](MinimalTarget.md)。在排除更小的容许图高度之后才证明唯一性。[单基数与分离片段](SingleRBSeparation.md) 采用有限纯反射，保留的是附加纯理论，未要求在原模型的原集合域完成扩充。

## 记录 13　2026-12 公共 Berkeley 反例声称

- 源文件：外部报道 [Vibe Math Lab，2026-12-29](https://vibemathlab.com/news/berkeley-cardinals-inconsistent-zf-lean-claim-2026-12)，以及该页所列匿名 GitHub 仓库和 MathOverflow 讨论。
- 结论状态：未审计的外部声称。报道明确说 Lean 仓库尚无独立构建和书面同行评审，且其 rank Berkeley 后续纸面论证仍待复核。项目用户背景已将 ZF 加 Berkeley 不一致作为既有背景，但本条新增的匿名来源不改变本地审计。
- 可复用内容：提醒区分 Berkeley、rank Berkeley 与 Reinhardt。报道声称 Lean 只形式化了某种 proto-Berkeley 排除，不能据此推导 rank Berkeley 或 Reinhardt 的不一致。
- 不能推出的结论：不能把该匿名仓库的结果当作本项目 Lean 证明，不能把 Berkeley 不一致反向解释为 Reinhardt 不一致，也不能把未评审的 rank Berkeley 纸面论证写入 2 档来源裁决。
- 对当前一致性路线的影响：保持现有边界。普通 Berkeley 路线已按用户背景排除，rank Berkeley 仍作为自然来源候选并只使用本地已编译的相对桥。若后续审计该外部仓库，需先检查定义是否与本项目 RankBerkeley 相同。

## 记录 14　相对一致性结果价值分档补充

- 源文件：`07_一致性研究/TASK.md`、`OVERNIGHT_TASK.md` 以及本轮用户追加指令。
- 结论状态：当前有效的任务约束，不是数学定理。0 档循环包装禁止，2 档自然独立来源优先，3 档要求真实双向解释，1 档精确结构归约或障碍定理合格。
- 可复用内容：每个候选理论都必须同时记录自然性、模型对象、同一个 `j`、目标公理、初等性、非平凡性、临界点、证明系统和 soundness。阶段报告还要说明为何没有升到更高档以及下一个最小数学组件。
- 不能推出的结论：不能凭 I0、I1、Berkeley、rank Berkeley 或 weak Reinhardt 的名称自动得到 2 档。Lean 编译成功、有限秩段模型、局部测度和自定义等价理论也不能自动升级为自然来源的完整一致性证明。
- 对当前一致性路线的影响：`S_UK` 保持为当前最稳妥的 2 档单向路线。`S_twoRB` 和 `S_RBI` 明确记为编码版 2 档桥，待标准 rank Berkeley 公式码在非标准来源模型中的保真审计。`T_fixed`、`T_local`、`Scale.cannot_cover_index` 等保留为 1 档结构结果。项目仍没有无条件完整 Reinhardt 一致性路线。


## 记录 15　标准局部初等图接口

- 源文件：`02_Lean库补充/prototype/StandardRankModel.lean`、`01_一致性研究/RankBerkeleySchemePlan.md`。
- 结论状态：已编译的 1 档技术归约。它把标准公式级局部 `Elementary` 与同一图的 `GraphCritical` 接入秩段 `ModelOfZFJ`，不提供自然来源相对一致性结论。
- 可复用内容：`StandardSelfGraph.critical_witness` 从图临界条件得到 `CriticalWitness`，`Tower.standard_model` 保持同一个 `g` 并调用已有秩段模型构造。该接口隔离了 `Sat.InternalElem` 码与模型消费层。
- 不能推出的结论：不能从不一致方向历史自动推出标准 rank Berkeley 来源成立，不能把秩段模型写成 `V→V` 嵌入，也不能把共享图句法或有限支撑紧致性视作已经证明。
- 对当前一致性路线的影响：标准 rank Berkeley 路线的最早缺口现在精确落在共享图的一阶表达、非标准来源模型中的逐公式完整赋值保持、以及有限支撑满足与 `StandardSelfGraph` 的对齐。`S_UK` 仍是当前稳健的 2 档单向桥，0 档仍禁止。

## 记录 16　编码见证到标准模型接口的投影

- 源文件：`02_Lean库补充/prototype/StandardRankModel.lean`。
- 结论状态：已编译的 1 档技术归约增量。`SelfGraph.to_standardSelfGraph` 和 `Tower.standard_model_of_selfGraph` 证明现有编码见证可投影到标准公式级局部接口，再得到同一个 `g` 的秩段 `ModelOfZFJ`。
- 可复用内容：`Sat.InternalElem` 只承担来源句法编码的保真职责，模型消费层可使用 `Represents`、标准 `Elementary` 和 `GraphCritical`。
- 不能推出的结论：不能由该投影证明文献标准 rank Berkeley 句子在任意非标准模型中给出 `SelfGraph`，不能把编码版来源升级为自然标准来源，也不能得到完整 `V→V` 嵌入。
- 对当前一致性路线的影响：标准来源审计的最小缺口进一步集中为句法翻译和共享图有限支撑。`S_UK` 仍为稳健 2 档单向桥，本增量按 1 档记录。

## 记录 17　标准函数图到 `StandardSelfGraph` 的结构归约

- 源文件：`02_Lean库补充/prototype/StandardRankSchema.lean`、`01_一致性研究/StandardRankSchemaStatus.md`。
- 结论状态：已编译的 1 档结构归约。它不是不一致结论，也不是自然来源的相对一致性桥。
- 可复用内容：`JGraph` 明确同一集合图，`JLocal` 明确临界点和局部闭包，`restrictFunction` 绑定实际的同一个函数，`JGraph.represents`、`JLocal.graphCritical` 和 `JLocal.standardSelfGraph` 完成逐字段翻译。
- 不能推出的结论：不能从标准 rank Berkeley 名称自动得到 `JGraph`、`JLocal`、`Tower` 或外部标准 `Elementary`，不能把秩段模型提升成 `V→V` 嵌入。
- 对当前一致性路线的影响：自然来源审计的最小缺口被写成明确的语义字段和共享图句法问题。`S_UK` 仍是当前严格的 2 档单向桥，rank Berkeley 结果仍是编码版 2 档候选，0 档没有作为成果。

## 记录 18　标准函数局部条件直接生成秩段模型

- 源文件：`02_Lean库补充/prototype/StandardRankSchema.lean`、`01_一致性研究/StandardRankSchemaStatus.md`。
- 结论状态：已编译的 1 档结构归约。`JLocal.criticalWitness` 与 `Tower.standard_model_of_jlocal` 完成从局部函数条件到秩段 `ModelOfZFJ` 的直接组合。
- 可复用内容：输出函数严格是 `restrictFunction r j D ...`，图表示由 `JGraph.represents` 提供，临界见证不依赖额外公理，模型构造沿用 `Tower.rank_model`。
- 不能推出的结论：不能从标准 rank Berkeley 名称自动提供 `JGraph`、`JLocal`、局部 `Elementary` 或 `Tower` 的全部闭包，不能把该秩段模型提升为完整 `V→V` 模型。
- 对当前一致性路线的影响：剩余数学缺口已压缩为自然来源句子的字段提取和非标准模型的共享图保真。`S_UK` 仍是严格 2 档单向桥，rank Berkeley 仍是编码版 2 档候选，0 档没有作为成果。

## 记录 19　标准函数公式到语义字段的句法对齐

- 源文件：`02_Lean库补充/prototype/StandardRankSchema.lean`、`01_一致性研究/StandardRankSchemaStatus.md`。
- 结论状态：已编译的 1 档形式化基础设施。`Q.jLocal`、`Q.jGraph` 和对应的 `holds` 定理完成公式与 `JLocal`、`JGraph` 的直接对齐。
- 可复用内容：共享图常元的局部句法现在可以逐项消费为语义字段，之后接入 `Tower.standard_model_of_jlocal`。全赋值仍由 `Formula.holds` 的标准定义处理。
- 不能推出的结论：不能由句法对齐本身证明自然 rank Berkeley 来源模型满足这些公式，不能解决来源模型非标准公式码保真或所有集合的替代闭包。
- 对当前一致性路线的影响：下一步只需在来源翻译层证明 `Q.jLocal`、`Q.jGraph` 和全部标准 `elem` 实例的共同图满足性。该增量仍是 1 档，`S_UK` 保持严格 2 档首要路线。

## 记录 20　共享图有限列表保持引理

- 源文件：`02_Lean库补充/prototype/StandardRankFinite.lean`、`01_一致性研究/StandardRankFiniteStatus.md`。
- 结论状态：已编译的 1 档技术归约。`finite_elementary_of_pair` 只对有限列表和同一共享图工作。
- 可复用内容：`finiteElemSentence` 把有限 `Q.elem` 句子合取，`liftPure` 对齐带函数语言与纯语言，`Checks` 加同一 `G` 的低高一致性给出低段完整赋值的纯公式保持。
- 不能推出的结论：不能从有限列表直接推出全部公式的统一初等性，不能从自然 rank Berkeley 名称自动产生任意有限列表的 `PairData` 和 `Checks`，不能得到完整 `ZF(j)` 一致性。
- 对当前一致性路线的影响：共享图方案的有限逻辑组件已经形式化。剩余最小数学组件是自然来源嵌入对每个有限列表的共同图满足性，以及把任意 Hilbert 矛盾的有限支撑与该列表接口连接。`S_UK` 仍是严格 2 档单向桥。

## 记录 21　来源模型到标准有限初等性的桥

- 源文件：`02_Lean库补充/prototype/StandardRankSourceFinite.lean`，依赖 `ReflectPair.realize_pair` 与 `StandardRankFinite.finite_elementary_of_pair`。
- 结论状态：已编译的 1 档技术归约。`finite_standard_elementary` 把一个有限 `finiteElemSentence L` 的来源满足证明与同一图的 `PairData`、`Checks` 组合为低层标准公式级有限初等性保持。
- 可复用内容：低图和高图由同一 `G` 表示，低高函数由 `GraphFn.function` 实际提取，所有 `p ∈ L` 和所有完整低层赋值都得到真值保持。该接口不依赖 `Sat.InternalElem` 作为模型消费字段。
- 不能推出的结论：不能从自然 rank Berkeley 名称得到任意有限 `finiteElemSentence L` 的满足，也不能由有限列表得到完整 `Elementary`、全量含函数替代或 `V→V` 嵌入。`PairData` 没有提供 `NoCofinal` 或 `ImageClosed`，故不能单独交给 `Y.con_of_finite` 构造目标有限模型。
- 对当前一致性路线的影响：共享图方案的有限保持步骤已经从编码来源字段压缩为一个标准接口。rank Berkeley 仍是编码版 2 档候选，`S_UK` 仍是当前严格 2 档单向桥。下一最小数学组件是自然来源的逐模型句法保真，以及低段纯 ZF 和含函数替代所需的图像闭包。

## 记录 22　PairData 低段公理字段

- 源文件：`02_Lean库补充/prototype/StandardRankFiniteModel.lean`。
- 结论状态：已编译的 1 档条件技术归约。`low_zfj_base_of_pair` 在明确 `NoCofinal` 条件下，从 `PairData` 的低秩塔和同一图表示得到低段 `Core`、含函数 `Separation` 与含函数 `Replacement`。
- 可复用内容：`Tower.wide` 提供传递性与子集闭包，`Tower.image_closed` 将无共尾条件转成图像闭包，随后 `Wide.core`、`CodeOn.separation` 和 `Represents.replacement` 完成三项公理字段。
- 不能推出的结论：不能从 `PairData` 自动得到 `NoCofinal`，不能得到 `Elementary`、移动性、临界点或完整 `ModelOfZFJ`。该接口不是 `V→V` 模型。
- 对当前一致性路线的影响：有限紧致性路线现在有明确的低段公理补充点。自然来源审计必须单独提供 `NoCofinal` 或等价的 `ImageClosed`，并继续证明标准句法保真。rank Berkeley 仍为编码版 2 档候选，`S_UK` 仍是严格 2 档首要桥。

## 2026-12-30 04:58　S_UK 2 档审计复核

- 源文件：`02_Lean库补充/prototype/UltraSource.lean`、`WeakSource.lean`、`DualWagner.lean`、`WeakInner.lean` 和 `SourceUKAudit.md`。
- 结论状态：维持严格 2 档单向桥 `Y.Con S_UK → Y.Con ZFJ`。`uk_to_target` 在同一结构中使用 `models_withKW`、`bundle_weak` 和 `wk_to_target`，最后由 `Y.model_implies_consistent` 给出 soundness。
- 可复用内容：来源句法只含 `S_ultra` 的超滤子与序列闭包、同一 `j` 生成的 Hull，以及独立的 `dualKW` 幂集满射原则。`Double.exhaust` 是模型解释的核心，不是来源中直接写入的 `H = V`。
- 不能推出的结论：没有证明 `S_UK` 本身相容，没有从裸 `ZF(j)` 恢复 `dualKW`，也没有由超滤子闭包单独覆盖所有集合。`Classical.choice` 只出现在元理论依赖，不表示对象理论有 AC。
- 对当前一致性路线的影响：在 rank Berkeley 标准来源保真未完成期间，`S_UK` 仍是最稳妥的自然 2 档路线。去掉 `KW₁*` 必须另证任意集合的外部子集恢复或新的全域覆盖原理。

## 记录 23　有限目标片段模型装配

- 源文件：`02_Lean库补充/prototype/StandardRankFiniteModel.lean`。
- 结论状态：已编译的 1 档形式化基础设施。`FiniteTargetData` 把有限列表中的 ZF 核心、含函数分离、含函数替代、有限初等性、移动性和临界点字段分开，`finite_target_model` 将其装配为该列表的模型。
- 可复用内容：对有限列表只要求出现的 `Q.elem`、`Q.moved` 和 `Q.crit` 字段，不把有限条件误写成完整 `ModelOfZFJ`。该定理可直接作为 `Y.con_of_finite` 前的模型消费接口。
- 不能推出的结论：不能从 `PairData` 自动得到 `FiniteTargetData`，不能从有限模型列表直接得到自然来源相容性，不能把 `finite_target_model` 写成完整 `ZF(j)` 模型。
- 对当前一致性路线的影响：有限紧致性方案现在有明确的最终消费接口。剩余阻塞集中为自然来源提供 `NoCofinal`、移动性、临界点和标准句法保真。

## 记录 24　Scale 与 NoCofinal 冲突

- 源文件：`02_Lean库补充/prototype/ScaleNoCofinalObstacle.lean`，基础定理为 `Scale.cannot_cover_index`。
- 结论状态：已编译的 1 档障碍定理。若 `Scale r k t δ` 且 `r k D`，则不能有 `NoCofinal r D δ`。
- 可复用内容：把 `NoCofinal` 在域中索引 `k` 上的实例直接化为 `Small r k δ`，从而与尺度自身不可覆盖下标的定理冲突。
- 不能推出的结论：不能由该障碍推出 rank Berkeley 不一致，也不能否定其它不含该索引的域或不同高度构造。
- 对当前一致性路线的影响：低段替代所需的 `NoCofinal` 不是反射尺度的自动产物。任何把尺度域直接作为 `NoCofinal` 域的证明都必须补充域分离或改用不同高度。

## 记录 25　有限数据到完整一致性的桥

- 源文件：`02_Lean库补充/prototype/StandardRankFiniteModel.lean`。
- 结论状态：已编译的 1 档通用 soundness/紧致性桥。`target_consistent_of_finite_data` 将一个逐有限支撑的 `FiniteTargetData` 提供者送入 `Y.con_of_finite`，得到 `Y.Con ZFJ`。
- 可复用内容：清楚分离了模型构造责任和 Hilbert 紧致性责任。证明不要求单一模型覆盖所有有限列表，也不把有限数据提供者当作来源理论。
- 不能推出的结论：不能从 `PairData`、rank Berkeley 或任何当前自然来源自动得到该提供者。自然来源逐有限支撑的 `NoCofinal`、移动性、临界点和标准句法保真仍缺失。
- 对当前一致性路线的影响：有限路线的逻辑末端已封装，后续研究可以只攻击数据提供者的数学构造，不再重复 soundness 和有限支撑证明。

## 记录 25　超滤子闭包不能直接消去 `KW₁*`

- 源文件：`02_Lean库补充/prototype/UltraNoKWObstacle.lean`，状态文档为 `UltraNoKWObstacleStatus.md`。
- 结论状态：已编译的 1 档接口障碍。`tinyRel` 上 `Double`、`SeqClosed`、`AllFilters`、`Bundles` 在 `H := True` 下同时成立，但 `DualKW` 失败。
- 可复用内容：`double_exhaust_of_subsets` 把删除 `KW₁*` 的目标压缩为从闭包条件证明 `Subsets r H`。
- 不能推出的结论：该有限关系不是 ZF 模型，不能推出完整 `S_ultra` 有反模型，也不能否定某个更强的自然超滤子理论蕴含 KW。
- 对当前一致性路线的影响：排除把序数双幂集闭包或序数长函数闭包直接改写为 `KW₁*` 的 0 档包装。`S_UK` 继续是严格 2 档单向桥。后续必须攻击 `Subsets r H` 或给出独立的全域覆盖原理。

## 记录 26　编码 rank Berkeley 的有限数据提供者

- 源文件：`02_Lean库补充/prototype/RankBerkeleyFiniteData.lean`，状态文档为 `RankBerkeleyFiniteDataStatus.md`。
- 结论状态：已编译的 1 档技术归约，或编码来源 2 档桥接细化。`rank_berkeley_finite_data` 从同一个 `RankSegmentZFJ` 模型提取任意有限目标列表的 `FiniteTargetData`，`rbClosed_relative_via_finite_data` 经紧致性得到编码来源的条件一致性桥。
- 可复用内容：明确展示 `NoCofinal`、移动性、临界点和全量目标字段在已有秩段模型中如何被有限支撑接口消费。所有字段绑定同一个 `g`，没有更换结构。
- 不能推出的结论：不能从该编码提取反推文献标准 rank Berkeley 句子在非标准模型中的逐模型保真，不能把 `S_RBClosed` 写成自然标准来源的新 2 档裁决，也不能证明来源相容性或 3 档反向解释。
- 对当前一致性路线的影响：编码路线到有限数据接口的逻辑末端已闭合，但自然来源缺口未缩短。`S_UK` 仍是当前严格 2 档主线，0 档仍禁止。

## 记录 27　去掉 `KW₁*` 的 `Subsets` 条件桥

- 源文件：`02_Lean库补充/prototype/UltraNoKWBridge.lean`，状态文档为 `UltraNoKWBridgeStatus.md`。
- 结论状态：已编译的 1 档结构归约。`Weak.exhaust_of_subsets`、`Weak.model_of_subsets` 和 `S_ultra_to_target_of_subsets` 证明 `S_ultra` 模型若另有 `Subsets r (Hull A)`，则在同一个 `A.j` 上得到 `ModelOfZFJ A`。
- 可复用内容：把 `Weak.exhaust` 中的 `DualKW` 参数替换为更小的精确全域覆盖组件，保留 `Bundles → Weak`、纯成员初等性、ZF 公理、移动性和临界点的现有证明。
- 不能推出的结论：没有证明 `AllFilters`、`SeqClosed`、`Bundles` 或 `Double` 给出 `Subsets`，没有构造自然超滤子来源的无 KW 模型，也没有从裸目标恢复该闭包。
- 对当前一致性路线的影响：去 KW 的最早数学阻塞点被收紧为 `Subsets r (Hull A)`。该条件不能直接加入来源并包装成自然 2 档结果。`S_UK` 的严格 2 档单向裁决保持不变。
