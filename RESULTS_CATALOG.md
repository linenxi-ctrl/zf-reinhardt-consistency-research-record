# 成果目录

本目录把成果按证明层级分为 A 至 E 五类。分类对象是项目材料中的命题和接口，不等同于对自然大基数理论的最终判断。

## A 类

当前没有 A 类成果。项目没有得到直接接入完整 `ZF(j)` 并产生严格新机制或目标矛盾的结果。

## B 类

### B-01 `S_UK` 的严格单向条件桥

- 问题　从超滤子 Reinhardt 来源和对偶 Kinna–Wagner 原则构造 `ZF(j)` 模型
- 结论　`Con(S_UK) → Con(ZF(j))`
- 证明层级　同一一阶语义框架内的 2 档单向桥
- 文件　`07_一致性研究/01_一致性研究/SourceUKAudit.md`、`InconsistencyResearchBridge.md`
- Lean 状态　`UltraSource.lean`、`WeakSource.lean`、`DoubleBundles.lean` 及相关模块在最新总构建中通过
- 公理依赖　最新总构建仅见 `propext`、`Classical.choice`、`Quot.sound`
- 不能推出什么　没有证明 `Con(S_UK)`，没有从裸 `ZF(j)` 恢复 KW，也没有说明自然来源相容
- 推荐引用方式　“超滤子 Reinhardt 加对偶 KW 的一阶化条件桥”，不要写成裸目标一致性

### B-02 编码版 rank Berkeley 到有限目标数据

- 问题　把编码 `RankBerkeley` 的秩段模型接入有限 `ZF(j)` 支撑
- 结论　`rank_berkeley_finite_data` 和 `target_consistent_of_finite_data` 闭合编码来源到有限数据的逻辑链
- 证明层级　编码版 2 档候选和 1 档有限数据桥
- 文件　`07_一致性研究/01_一致性研究/RankBerkeleyFiniteDataStatus.md`、`StandardRankBridgeStatus.md`
- Lean 状态　`RankBerkeleyFiniteData.lean`、`StandardRankBridge.lean`、`StandardRankFiniteModel.lean` 通过
- 公理依赖　同上
- 不能推出什么　没有完成 Goldberg 标准句子在非标准来源模型中的反向逐模型翻译，不能称为自然标准来源的完整 2 档桥
- 推荐引用方式　“编码版 rank Berkeley 条件桥接”，并明确来源对齐待审计

### B-03 有界种子读回和局部作用接口

- 问题　研究有界种子、记录表和有限标签作用下的读回
- 结论　`SeedFixation`、`SeedReadback`、`TaggedApplication` 给出局部固定、表构造和有限族传递
- 证明层级　抽象 Lean 局部机制，属于 B 类候选
- 文件　`08_ZF本身研究/03_Lean形式化/SeedFixation.lean`、`SeedReadback.lean`、`TaggedApplication.lean`
- Lean 状态　全链日志退出码 0，公理输出只有允许集合
- 公理依赖　`propext`、`Classical.choice`、`Quot.sound`
- 不能推出什么　不能推出任意超滤子集合像的反向固定，也不能处理无界种子
- 推荐引用方式　“有界种子局部读回机制”，不要称为完整 Reinhardt 读回

## C 类

### C-01 失败路线审计

- 范围　`CONTRADICTION_LEDGER.md` 中 C-01 至 C-07、C-11、C-12
- 结论　严格记录集合级打包、选择截面、跨域应用、无界种子、像滤子、平稳性和两次撤回
- 证明层级　严格障碍、反例和精确失败诊断
- 文件　`04_审计/Round44Audit.md` 至 `Round69Correction.md`、`ROUND_INDEX.md`
- Lean 状态　只对部分抽象接口通过，不能把纸面失败诊断当成目标理论不一致性
- 公理依赖　按各模块日志，必须以具体日志为准
- 不能推出什么　不能推出 `ZF(j)` 不一致
- 推荐引用方式　“失败路线审计”和“C 类障碍”

### C-02 无界种子障碍

- 文件　`08_ZF本身研究/02_工具候选/发明备忘录_无界种子函数商的序数检验障碍.md`、`UnboundedSeedObstacle.lean`
- 结论　端点种子不能仅凭当前有界测试接口进入统一读回域
- 层级　抽象接口障碍
- 不能推出什么　不是完整模型反例，也不是矛盾
- 推荐引用方式　“有界读回接口的边界”

### C-03 尺度和 `NoCofinal` 障碍

- 文件　`ScaleNoCofinalObstacleStatus.md`、`ScaleRankSeparationStatus.md`
- 结论　候选域若满足 `NoCofinal`，不能同时含尺度索引
- 层级　Lean 已证明的条件障碍
- 不能推出什么　没有给出来源模型不存在
- 推荐引用方式　“尺度域分离障碍”

## D 类

### D-01 早期局部抽象命题

- 文件　`05_Lean形式化/` 中与第 1 至第 47 轮对应的模块
- 内容　有限测试、投影、秩、迹、读数和反射的局部定理
- 层级　Lean 抽象命题或已知工具复核
- 不能推出什么　没有验证 `V`、`j`、HOD 或完整超滤子对象
- 推荐引用方式　注明抽象层和对应轮次

### D-02 相对一致性校准片段

- 文件　`01_主线/CalibrationRankFragments.md`、`CalibrationLocalStructures.md`、`CalibrationSections.md`、`CalibrationExpansionBarrier.md`
- 内容　有界秩段、非主纤维和截面实例的条件模型结果
- 层级　条件性纸面模型和独立对照
- 不能推出什么　不能升级为完整 `V→V` 模型或自然大基数相容性
- 推荐引用方式　“相对一致性校准片段”

## E 类

### E-01 Lean 构建和公理审计基础设施

- 文件　`07_一致性研究/02_Lean库补充/prototype/BuildAll.ps1`、`Check.ps1`
- 结论　最新复跑通过 153 个模块、714 条 `#print axioms`、退出码 0
- 构建目录　`07_一致性研究/04_验证与日志/audit-20261230-173323-011`
- 公理输出　逐模块记录在 `axioms.txt`，允许集合为 `propext`、`Classical.choice`、`Quot.sound`
- 扫描范围　脚本扫描 `sorry`、`admit`、未审计 `axiom`、`unsafe`、`native_decide`、`extern` 和信任标记
- 不能推出什么　构建通过不等于数学主命题成立，也不等于来源理论相容

### E-02 研究档案和冲突记录

- 文件　`ROUND_INDEX.md`、`CONTRADICTION_LEDGER.md`、`PROJECT_AUDIT.md`、`REPRODUCIBILITY.md`
- 内容　轮次索引、共同根因归并、公开边界和复现记录
- 层级　文档和审计基础设施
- 推荐引用方式　把它们作为研究档案入口，不作为定理证明

## 关键模块核对表

| 模块或主题 | 当前等级 | 真实边界 |
|---|---|---|
| `SeedFixation.lean` | B 局部机制 | 有界种子和抽象 `Acts` |
| `SeedReadback.lean` | B 局部机制 | 有界表和有限读回 |
| `TaggedApplication.lean` | B 局部机制 | 有限标签族传递 |
| `UnboundedSeedObstacle.lean` | C 障碍 | 明确排除当前接口的无界读回 |
| `UltraSource` 的 `S_UK` 桥 | B 2 档单向 | 需要对偶 KW，未证明来源相容 |
| 编码 `S_twoRB` 与 rank Berkeley 有限数据 | B 编码桥 | 标准来源逐模型对齐未完成 |
| `S_trace`、`S_height`、测度塔、纯反射 | D 或 3 档自定义理论 | 不是已命名自然来源等价 |
| `ScaleNoCofinalObstacle` | C Lean 障碍 | 证明域冲突，不是模型不相容 |
| `#print axioms` 全局审计 | E | 只报告 Lean 依赖集合 |

## 公开措辞约束

项目公开材料必须保留以下句子。

> 本项目没有证明 Reinhardt 理论或 `ZF(j)` 的一致性，也没有证明其不一致性。项目的主要公开价值是严格的局部机制、条件桥、形式化验证和对失败路线的精确审计。
