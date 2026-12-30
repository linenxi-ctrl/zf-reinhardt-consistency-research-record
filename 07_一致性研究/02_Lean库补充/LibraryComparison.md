# 库比较

## 1. 版本和证据范围

| 库 | 固定版本 | 工具链 | 已有构建证据 |
|---|---|---|---|
| YesMetaZFC | `cce4b9748698ad67a1250d1e823a7f2bcf89574d` | Lean 4.36.0，Lake 5.0.0 | `D:\lc030\times`、`D:\LeanLargeCardinals\docs\AUDIT-030.md`，相关模块和消费者退出 0 |
| Xiang / zfc-forcing-lean | `40dd04bfb167739d3a1ee3e49848596340edcdcb`，标签 `v1.0.0` | Lean 4.36.0，Lake 5.0.0 | 同上，`Erdos623.Prikry.NormalMeasure` 与消费者退出 0 |
| `D:\LeanLargeCardinals` | 当前 HEAD `6412d8d`，仓库 `lean-toolchain` 为 `leanprover/lean4:v4.37.1` | 4.37.1 | 当前工作区干净。该会话未能重新下载 4.37.1，故不把本次原型编译冒充本库精确工具链构建 |

阶段 030 的独立审计使用了隔离目录和固定提交，没有把第三方缓存或发布产物当作源码证明。审计文件明确说明没有验证两套模型编码的数学等价。

## 2. 逐项对照

| 维度 | YesMetaZFC | Xiang | `LeanLargeCardinals` | 对 `ZF(j)` 的结论 |
|---|---|---|---|---|
| ZF 与 ZFC | `SetTheory/Axioms/ZF.lean` 和 `ZFC.lean` 分开，ZFC 另加选择集公理 | `Erdos623/Syntax.lean` 的 ZFC 列出选择函数并有分离、替代遍历 | A 线是原生基数接口，B 线有 LK 理论证明树。尚无带 `j` 的 ZF 模型语言 | YesMetaZFC 最适合长期区分理论 |
| 模型与满足 | `Structure` 有非空域和 `mem`，`Models` 对所有赋值验证句子 | 使用 Mathlib 一阶语言和 `M ⊨ ZFC` | `ObjectTheory` 主要是形式证明树，模型语义尚未接入主库 | 两个外部库都能作语义原型，本地库不能直接提供完整接口 |
| 公理模式 | 分离、收集等以内部公式和项目 DSL 表达 | 分离、替代通过公式和 `n` 遍历表达 | `EmptyUnique` 只演示外延公理的显式证明树 | 需要先固定模式编码和翻译，不能直接混用 |
| 传递模型和外部良基性 | 审计未发现默认要求外部传递、外部良基或标准 ω | 同样没有外部良基、可数性、标准 ω 或模型存在假设 | 没有传递模型满足层 | 任何完整 Reinhardt 解释都还缺语义条件 |
| 内部序数和基数 | `Ord/Basic` 与 `OrderSemantics` 是模型内定义 | `IsRegularCardM`、`IsStronglyInaccessibleM` 是模型内谓词 | Cardinal 结果是 Lean 外部基数 | 不能把内部 κ 当作外部 `Cardinal` |
| 初等嵌入 | 未定位与目标相符的完整 `M → M` 初等嵌入接口 | Mathlib 提供一般语言结构，但审计目标没有完整 `Elementary` 自嵌入链 | `docs/phases/04-embeddings.md` 只给路线和边界，没有实现 | 需在主库或独立语义层新增 |
| 超幂、正规测度、力迫 | 有模型内测度和超幂相关模块，目标链使用 `WoodinTypeStep`、`NormalUltrapowerInaccessible` | `Erdos623.Prikry.NormalMeasure` 可调用正规化和反射分量 | A 线有正规测度，不能替换模型内超幂 | 只能作辅助，不能生成 `ZF(j)` 模型 |
| 自定义 DSL | 公式和谓词 DSL 较强，`set_predicate`、`theoremₛ`、`run_cmd` 增加审计成本 | 以 Mathlib 语法和内部运算为主，接口直观，但模型对象编码固定 | 现有对象理论自有证明树 DSL | 先做最小消费者，禁止直接合并 |
| `#print axioms` | 阶段审计的目标链未见 `sorryAx`，主要为 `propext`、`Classical.choice`、`Quot.sound` | 同上，目标链未见新增自定义公理 | 本原型显示 `Classical.choice`，本地主库定理仍需逐项打印 | 元层公理不能推出对象层 AC 已被使用 |
| 复现工具链 | 4.36.0，YesMetaZFC 无第三方包，含 Apache NOTICE | 4.36.0，Mathlib 锁定，根许可 Apache | 4.37.1，A 线和 ObjectTheory 还有版本分线 | 版本和命名空间不一致，暂缓混合 |
| 许可 | Apache-2.0，含 NOTICE | 根目录 Apache-2.0。部分未采用的 Erdos1127 文件头许可需另审 | 本地原创材料按 ISC | 移植时保留原许可和归属，不能统一改标 ISC |

## 3. 关键源码定位

### YesMetaZFC

- `YesMetaZFC/Model/SetTheory/Structure.lean` 和 `Theory.lean` 提供模型域、成员关系和满足接口。
- `YesMetaZFC/SetTheory/Axioms/ZF.lean` 与 `ZFC.lean` 区分 ZF、ZFC 和公理模式。
- `YesMetaZFC/SetTheory/LargeCardinal/Cardinals/SourceProjection.lean` 定义 `Measurable_d`、`Ed_complete_d`、`Ed_nonprincipal_d`。
- `YesMetaZFC/SetTheory/LargeCardinal/Cardinals/WoodinTypeStep.lean` 的 `Measurable_d.regular_l` 仅需 ZF，`strong_limit_l` 使用 ZFC。
- `YesMetaZFC/SetTheory/LargeCardinal/Cardinals/NormalUltrapowerInaccessible.lean` 与 `SimultaneousHomogeneity.lean` 提供正规超幂、不可达反射和齐性分量。

### Xiang

- `Erdos623/Syntax.lean` 定义 ZFC 句法、公理列表以及分离、替代遍历。
- `Erdos623/Model/Basic.lean` 提供 `IsMeasurableM`、`models_MC_iff` 等模型内谓词。
- `Erdos623/Forcing/Cardinals.lean` 提供 `IsRegularCardM`、`IsStronglyInaccessibleM`。
- `Erdos623/Prikry/NormalMeasure.lean` 提供 `measurable_isStronglyInaccessible`、`exists_normal_ultrafilter`、`rowbottom_fin_hom` 和 `rowbottom_all_fin_hom`。

### 本地库和附属快照

- `D:\LeanLargeCardinals\docs\AUDIT-030.md`、`REUSE-030.md` 和 `docs/phases/04-embeddings.md` 是本地审计依据。
- `D:\LC002-verify-20261219` 仅有工具链和缓存归档，`D:\LC006-verify-20261219` 有 4.37.0 的复现产物。
- `D:\LC015-verify-20261219` 当前不存在，不能据路径名推断能力。
- `D:\LC029-review-e5cc6a2b` 是 029 阶段的生态快照，不是带 `j` 的模型实现。
- `D:\lc030` 保存了阶段 030 的独立消费者、混合导入探针和耗时日志。

## 4. 最小消费者结果

阶段 030 已在隔离消费者中完成两套同目标测试。

- Xiang 的 `UseX.lean` 在上下文 `[L_ZFC.Structure M] [M ⊨ ZFC]` 下，从 `IsMeasurableM κ` 得到 `IsStronglyInaccessibleM κ`，并组合正规测度和内部有限齐性。
- YesMetaZFC 的 `UseY.lean` 从 `Measurable_d` 得到内部 ω、不可数性、正则和强极限，再组合为 `Sc_inaccessible_check_d`。
- 两者都没有 `M` 的外部传递性、标准性或模型存在结论，也没有带 `j` 的初等自嵌入。
- `Mix.lean` 和 `Collision.lean` 只验证导入和名称冲突，不能证明两框架语义相同。

因此长期主库选 YesMetaZFC 的理由是其 ZF、ZFDC、ZFC 分层和模型满足接口更接近目标。Xiang 保留为快速原型和正规测度、超幂、力迫对照库。本地 `LeanLargeCardinals` 继续承载外部基数定理和对象理论证明树。

## 本地副本和源码地址核对

本项目已经找到两套完整源码副本，持续任务应直接使用本地目录。

| 项目 | 本地源码 | 源码地址 | 本地 `lean-toolchain` |
|---|---|---|---|
| YesMetaZFC | `D:\lc030\Y` | https://github.com/lanxinge/YesMetaZFC | `leanprover/lean4:v4.36.0` |
| Xiang / zfc-forcing-lean | `D:\lc030\X` | https://github.com/xccElephant/zfc-forcing-lean | `leanprover/lean4:v4.36.0` |

对应的本地消费者是 `D:\lc030\UseY`、`D:\lc030\UseX`，混合导入探针是 `D:\lc030\Mix`。可直接执行的 Lean 4.36.0 位于 `D:\lc030\lean-4.36.0-windows\bin\lean.exe`。

另有本地工具链归档 `D:\LC002-verify-20261219\lean-4.37.1-windows` 和 `D:\LC006-verify-20261219\lean-4.37.0-windows`。本地主库 `D:\LeanLargeCardinals` 的 `lean-toolchain` 声明 Lean 4.37.1。`D:\LC015-verify-20261219` 当前不存在。

如果持续模式再次报告下载失败，应先检查它是否错误地把项目的远程 `lean-toolchain` 当成本地工具链。当前已有可用本地副本和工具链，重复下载不是必要步骤。YesMetaZFC 的公开仓库页面在不同提交的 README 中可能出现不同版本描述，本文件以已核实本地副本的 `lean-toolchain` 和阶段构建日志为准。
## 路线 C 与 YesMetaZFC 编码接口

YesMetaZFC 已有 Logic/FirstOrder/FormalSystem/TarskiTruth.lean 和 SemanticInterpretation.lean，说明对象理论内部可编码公式和满足关系。当前原型没有直接混入这些类型，避免模型类型错配。它们可能用于完成 RankBerkeleySchemaAlignment 的正式保真，但还需要把 Rel、Kuratowski 图和 YesMetaZFC 的集合模型签名逐项翻译。
