# 依赖矩阵

状态含义如下。`已覆盖` 表示有固定声明和阶段构建证据。`条件复用` 表示能复用分量但载体、量词或假设不同。`原型` 表示本目录独立原型已表达接口。`缺口` 表示当前没有可审计实现。

| 组件 | 目标需要 | YesMetaZFC | Xiang | `LeanLargeCardinals` | 当前判断 |
|---|---|---|---|---|---|
| 一阶语言 `{∈, j}` | 关系符号和函数符号的固定签名 | 有一般语言和模型结构 | 有 Mathlib 语言和 ZFC 语法 | 未接入带 `j` 的语言 | 原型已覆盖最小语法 |
| ZF 非模式公理 | 外延、空集、配对、并、幂、无穷、基础 | `SetTheory/Axioms/ZF.lean` | ZFC 列表含对应公理 | ObjectTheory 只证明外延下空集唯一 | 需建立统一句法翻译 |
| 分离模式 | 对每个公式和有限参数闭包 | ZF DSL 有模式 | `Syntax.lean` 遍历公式 | 未覆盖模型语义模式 | YesMetaZFC 可作为主干 |
| 替代或收集模式 | 函数性检查和像集收集 | `ZF.lean` 采用全收集模式 | `axRep` 检查单值后收集关系像 | 未覆盖 | 两库模式语义不自动等价 |
| 选择原则分层 | 区分 ZF、ZF+DC、ZFC | 有明确 ZF/ZFC 文件和 DC 相关链 | 目标消费者使用 ZFC | 本地定理多用 Lean 元理论选择 | 必须在接口中显式记录 |
| 模型和满足关系 | `ModelOfZFJ M` | 有 `Structure`、`Models` | 有 `M ⊨ ZFC` | 没有完整模型层 | 原型已给 `SetStructure.models` |
| 传递性和外部良基 | 完整模型解释需要 | 审计未发现默认保证 | 审计未发现默认保证 | 没有 | 数学缺口 |
| 内部序数和基数 | 临界点和秩段需要 | 有内部 OrderSemantics | 有 `IsRegularCardM` 等 | 外部 Cardinal 接口 | 不能跨库直接替换 |
| 初等嵌入 `M → M` | 公式真值保持 | 未定位目标声明 | 未定位目标声明 | 阶段文档只给路线 | 原型已定义 `Embedding` 和 `Elementary` |
| 临界点 | 非平凡且临界点以下固定 | 无目标链 | 无目标链 | 无目标链 | 原型只有成员关系版本，未证明序数性 |
| 秩段 `V_λ` | 可退而求其次的明确目标 | 未构造 `V_λ` 模型 | 未构造 `V_λ` 模型 | 无秩段模型接口 | 尚无路线 |
| 超幂或扩展子 | 可能用于构造 `j` | 有正规超幂分量 | `Prikry.NormalMeasure` 有正规测度和力迫相关组件 | A 线有正规测度 | 只能条件复用 |
| `j` 的初等性模式 | 全部公式的模式 | 未实现 | 未实现 | 未实现 | 关键数学和工程缺口 |
| Reinhardt 非平凡性 | `∃x, j x ≠ x` | 未实现 | 未实现 | 未实现 | 原型已放入 `ModelOfZFJ` |
| 一致性证明系统 | `Con(T)` 和反证无导出 | 未定位通用对象理论 soundness | 未定位目标理论 proof calculus | `EmptyUnique` 有 LK 证明树，但非模型完备性 | 原型只给显式 soundness 接口 |
| 模型存在推出一致性 | soundness 后的元定理 | 未与目标理论连接 | 未与目标理论连接 | 未实现 | 原型已给条件定理 |
| 相对一致性桥 | `Con(S) → Con(ZF(j))` | 无模型构造 | 无模型构造 | 既有校准未封装模型接口 | 尚无路线 |
| `#print axioms` | 审计选择和占位 | 阶段目标链未见 `sorryAx`，含 `Classical.choice` | 阶段目标链未见 `sorryAx`，含 `Classical.choice` | 原型显示 `Classical.choice` | 已知但尚未全库重放 |
| 外部计算和自定义公理 | 禁止未审计信任 | DSL 有 `run_cmd`、`native_decide` 分支需审阅 | 目标链未见新增公理 | 本地文件需逐条打印 | 只能引用已审计链 |

## 现有 ReinhardtStudy 校准的接入范围

| 校准产物 | 可复用内容 | 不能直接提供 |
|---|---|---|
| `STATUS.md` 和第 48–69 轮审计 | 记录了无选择反证路线的开放缺口，尤其是完整不一致性尚未证明 | `ModelOfZFJ` 对象、满足关系和 `j` 的一阶解释 |
| `ConsistencyCalibrationSummary.md` | 局部秩段和来源内模型的校准背景 | `Con(S) → Con(ZF(j))` 的模型构造或解释 |
| `CalibrationRankFragments.md` | 秩段层面的数学候选和失败边界 | 可编译的 `RankSegmentZFJ(λ)` 模型 |
| `CalibrationLocalStructures.md`、`CalibrationSections.md` | 局部结构和截面实例 | 传递性、外部良基性和公理模式的统一接口 |
| `CalibrationExpansionBarrier.md` | 说明扩充到完整理论的障碍 | 任何 `ZF(j)` 满足证明 |

## 最小依赖闭包

正式阶段至少需要按以下顺序补齐。

1. 固定 `L_ZFJ` 的语法编码，并给出 ZF 公理和分离、替代模式的实际句子集合。
2. 证明句法模式和模型满足之间的保真定理。
3. 定义 `ModelOfZFJ`，包括非空域、成员关系、`j` 解释和全部公理满足。
4. 定义带参数的初等性，并证明其与句法初等性模式等价。
5. 选择完整模型或命名明确的 `RankSegmentZFJ(λ)`。两者不能混写。
6. 建立形式证明系统和 soundness，才可以从模型对象推出证明论一致性。
7. 只有存在更强理论的模型构造后，才讨论相对一致性桥。
## 2026-12-30 路线 C 覆盖更新

- 来源模型到目标模型：已由 BerkeleyConsistency.two_to_model 给出条件构造。
- 自然来源：S_twoRB 采用 Goldberg rank Berkeley 的纯集合量词版本。SelfGraph 是有限关系族编码，普通初等性到该编码的对齐仍为纸面证明。
- 全部目标公理：RankModel、NestedStructure、CutReplacement 已覆盖。
- 形式证明系统和 soundness：YBridge 已覆盖，Berkeley.two_relative 的 #print axioms 已审计。
- 仍缺：S_twoRB 的独立相容性证明、标准 RB 与编码句的完整非标准模型保真、目标到来源的反向解释。

## 2026-12-30 05:14 路线接口更新

- `StandardRankSourceFinite.finite_standard_elementary` 已覆盖有限共享图下的标准纯公式保持，仍不覆盖自然来源逐模型保真。
- `StandardRankFiniteModel.low_zfj_base_of_pair` 已把低段 `NoCofinal` 转为 `Core`、含函数分离和含函数替代，`NoCofinal` 仍是外部条件。
- `FiniteTargetData`、`finite_target_model` 和 `finite_target_consistent` 已覆盖有限目标列表到 Hilbert 一致性的消费接口。
- `Scale.noCofinal_obstacle` 已形式化尺度与 `NoCofinal` 的冲突，说明尺度索引不能直接落在同一候选域中。
- `UltraNoKWObstacle` 已形式化 `Double` 不推出 `DualKW` 的有限关系反例，并证明 `Subsets` 是结合 `Double` 得到全域的最小充分结构条件。
- `StandardRankBridge.RankBerkeley.lowGraph_standard` 已把编码 `RankBerkeley` 的低图见证显式接到同一 `SelfGraph`、`Sat.InternalElem`、同一 `g` 和完整赋值的标准公式保持。
- `ScaleRankSeparation.Scale.noCofinal_separates_rank` 已把尺度障碍提升为不可达高度下对所有 `RankAt` 秩段的域分离结论。
- `UltraClosureHierarchy.md` 汇总了 `S_ultra → Bundles → Double → S_weak` 的已编译层级，以及 `Subsets` 作为去掉 `KW₁*` 的最小充分条件。
- 当前仍缺自然来源为每个有限 Hilbert 支撑提供 `FiniteTargetData`，以及标准 rank Berkeley 句子到 SelfGraph 字段的逐模型翻译。
