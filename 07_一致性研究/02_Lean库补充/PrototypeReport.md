# 最小原型报告

## 1. 文件和范围

原型位于

```text
D:\SHU\ReinhardtStudy\07_一致性研究\02_Lean库补充\prototype\ReinhardtPrototype.lean
```

它只依赖 Lean 核心，避免在目标规格未固定前合并 YesMetaZFC 和 Xiang。当前原型包含以下接口。

- `Term` 和 `Formula`，包含成员关系、`j` 函数、蕴含和全称量词。
- `freeVars`、`Closed` 和带闭合证明的 `Sentence`。`Theory` 的输入只能是 `Sentence`，自由变量不能通过类型别名混入句子。
- `SetStructure M`，携带 `mem : M → M → Prop` 和 `j : M → M`。
- `SetStructure.models` 对每个句子、每个理论证明和每个外部赋值 `ρ : Nat → M` 检查满足关系，不再读取默认赋值。
- `Embedding A`，包含单射、`j` 保持和成员关系双向保持。
- `Elementary A e`，对每个公式和外部赋值检查真值保持。
- `FixesBelow`、`IsOrdinal`、`IsCardinal` 和 `CriticalPoint`。临界点现在分别记录移动性、下方固定、序数性、基数性和最小性。`IsOrdinal` 使用成员关系的传递性与线性接口，`IsCardinal` 明确排除与更小序数下段的双射。原型没有声称模型良基或传递。
- `AxiomPresentation`，分别保存基础句子、分离模式、替代模式和初等性句子集合。模式调用者必须显式提供 `ClosedScheme` 证明，当前 `closeScheme` 只接受已经闭合的模式实例，这是有意标注的受限语法接口，尚未实现带参数公式的完整闭包算法。
- `ModelOfZFJ P M`，把唯一的 `embedding` 字段同时用于模型内初等性和非平凡性，避免不同 `j` 解释被混用。
- `ProofSystem T M`，显式携带 `sound`，避免把模型存在直接伪装成证明论一致性。

原型没有偷偷填入 ZF 公理。调用者必须给出 `base`、两个模式和 `elementary`，因此空理论仍不能被误标为 ZF。

## 2. 构建命令和结果

Lean 4.36.0：

```powershell
& 'D:\lc030\lean-4.36.0-windows\bin\lean.exe' `
  'D:\SHU\ReinhardtStudy\07_一致性研究\02_Lean库补充\prototype\ReinhardtPrototype.lean'
```

退出码为 `0`，输出保存在 `prototype\PrototypeBuild.log` 和
`04_验证与日志\PrototypeBuild-4.36.0.log`。

Lean 4.37.1 本地归档复核：

```powershell
& 'D:\LC002-verify-20261219\lean-4.37.1-windows\bin\lean.exe' `
  'D:\SHU\ReinhardtStudy\07_一致性研究\02_Lean库补充\prototype\ReinhardtPrototype.lean'
```

该命令同样退出码为 `0`，输出保存在 `04_验证与日志\PrototypeBuild-4.37.1.log`。两次构建均使用已有本地工具链，没有重新下载源码或工具链。

## 3. 实际公理输出

两次构建的 `#print axioms` 输出均为

```text
'model_implies_semantically_consistent' does not depend on any axioms
'model_implies_consistent_via_soundness' does not depend on any axioms
```

这只审计原型中的两个桥接定理。它们没有使用 `Classical.choice`。这不等于目标对象理论已经证明了无选择模型，也不等于有完整证明系统。

## 4. 原型能证明什么

`model_implies_semantically_consistent` 证明存在满足结构这一语义命题。`model_implies_consistent_via_soundness` 只在调用者提供 `ProofSystem.sound` 时排除形式系统中的矛盾导出。这两条定理都没有构造 Reinhardt 模型、传递模型或秩段模型，也没有给出任何 `Con(S) → Con(ZF(j))`。

## 5. 原型仍明确暴露的缺口

1. `closeScheme` 的输入必须已经带 `ClosedScheme` 证明，尚未实现把任意带参数公式系统地闭包成句子的算法。因此分离和替代仍是句法接口，不是完整公理模式满足证明。
2. `IsOrdinal` 和 `IsCardinal` 是解释成员关系的外部谓词。没有外部良基性、传递性、标准自然数或内部序数绝对性。
3. `ModelOfZFJ` 使用任意非空域，没有 `V_λ` 构造，也没有从更强理论得到模型的解释。
4. `ProofSystem` 的 `derivesFalse` 被抽象成命题，尚无 LK 或一阶 Hilbert 系统与 soundness 证明。
5. 没有超幂、扩展子或内模型构造出同一结构上的非平凡初等自嵌入。

因此本次通过的是四个接口缺陷的类型层修复和可审计原型构建，不是 `ZF(j)` 一致性结果。
## 6. 2026-12-30 路线 C 增量

旧的最小原型描述保留为历史审计。当前可编译消费者新增以下模块：

- HierarchyUnique、HierarchyExists：从 ZF 核心、分离和替代构造并唯一化内部层级表。
- StackSemantics、RelationSemantics：用集合编码的有限栈、关系族和同步图证明纯成员公式的标准初等性。
- StackFormulas、RelationFormulas：上述条件的纯集合语言句法翻译。
- RankBerkeley、BerkeleyHeight、BerkeleyConsistency：两个 rank Berkeley 基数到 RankSegmentZFJ 的模型构造及 Berkeley.two_relative。
- InternalRecursion、RecursionGraph：来源内递归图和统一秩界的可编译辅助引理。

2026-12-30 01:00 的 4.36.0 总构建依赖闭包退出码均为 0。BerkeleyConsistency 的最终公理输出仅为 propext、Classical.choice、Quot.sound。这些是 Lean 元理论依赖，未被写成对象理论公理。当前结果已超出最小原型，属于路线 C 的 2 档单向条件性桥，但仍没有来源相容性证明和目标到来源的反向解释。
