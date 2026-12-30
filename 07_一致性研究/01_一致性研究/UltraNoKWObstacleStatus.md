# 超滤子闭包去掉 `KW₁*` 的障碍

更新时间：2026-12-30 11:23 中国标准时间。

## 当前结论

当前 `S_ultra` 的序数超滤子、序数长函数图和双幂集闭包只产生 `Double` 型结论。它们没有直接产生任意对象的序数幂集满射覆盖，因此不能在现有证明中删除 `KW₁*`。

这一点已经分成四组 Lean 结果。

* `tiny_double`、`tiny_seqClosed`、`tiny_allFilters` 和 `tiny_bundles` 证明两点有限关系上四种现有闭包接口都可以同时成立，取值谓词为 `H := True`。
* `tiny_not_dualKW` 证明同一关系不满足 `DualKW`。证明固定对象 `Y = 1`，由 `RangeOn` 得到图条目，再由 `KPair` 的 `Pair` 条件推出 `tinyRel s 0`，与该关系的定义矛盾。
* `double_does_not_imply_dualKW` 因而证明一般形式的 `Double → DualKW` 不成立。该有限关系不是 ZF 模型，也没有被包装成来源模型。它只隔离了闭包形状本身的逻辑缺口。
* `ultra_closures_do_not_imply_dualKW` 将 `Double`、`SeqClosed`、`AllFilters`、`Bundles` 同时作为前提，得到同样的接口级非蕴含。

## 最小充分组件

`double_exhaust_of_subsets` 证明：若已有

```text
Double r H
Down r H
ZFBase r
ZFBase (relation r H)
Subsets r H
```

则 `∀ x, H x`。证明使用 `Double.all_ord` 和 `Down.exhaust`。因此删除 `KW₁*` 的最小目标不是再次假设 `DualKW`，而是从超滤子闭包独立证明 `Subsets r H`，即每个已有内模型对象的任意外部子集仍属于 `H`。

## 与 `S_UK` 的分档

`Con(S_UK) → Con(ZF(j))` 继续是严格 2 档单向结果。新结果是 1 档障碍和结构归约，不提高为 3 档，也不证明 `Con(S_ultra)`。两点反例不能反向说明完整 `S_ultra` 有模型不满足 KW，它只说明不能从 `Double` 的接口本身省略额外的覆盖或子集闭包引理。

## 下一数学步骤

1. 检查 `AllFilters` 和 `SeqClosed` 是否能对任意 `H` 中对象编码其外部子集。当前已有证明只覆盖序数底集。
2. 若不能，尝试从 `H` 内的某个秩界和 `Subsets` 的局部版本推出有限目标片段的 `FiniteTargetData`，并保持秩段命名。
3. 只有在得到外部 `Subsets` 或另一种非循环全域覆盖定理后，才重新审计删除 `KW₁*` 的 `uk_to_target`。

## 构建证据

文件：`02_Lean库补充/prototype/UltraNoKWObstacle.lean`。

命令：

```powershell
pwsh -NoProfile -ExecutionPolicy Bypass -File .\Check.ps1 UltraNoKWObstacle
```

退出码：0。

`#print axioms` 结果：`tiny_double`、`tiny_seqClosed`、`tiny_allFilters`、`tiny_bundles`、`tiny_not_dualKW`、`double_does_not_imply_dualKW` 和 `ultra_closures_do_not_imply_dualKW` 仅依赖 `propext`；`double_exhaust_of_subsets` 依赖 `propext`、`Classical.choice`、`Quot.sound`。没有 `sorryAx`、`admit` 或未审计 axiom。

最新总构建目录：`04_验证与日志/audit-20261230-115549-939`，通过 149 个模块，700 条 `#print axioms` 输出，退出码 0。




