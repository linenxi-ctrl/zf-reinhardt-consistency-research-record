# 有限目标片段模型接口

更新时间为 2026-12-30 05:06 中国标准时间。

## 新增结构与定理

`StandardRankFiniteModel.lean` 定义 `FiniteTargetData L r D f`。它把有限句列表的局部目标数据分成五个字段

* 低段非空性
* `LowZFJBase`，即核心、含函数分离和含函数替代
* 只对列表中 `Q.elem` 句子要求的有限纯公式保持
* 只在列表中出现 `Q.moved` 时要求非平凡性
* 只在列表中出现 `Q.crit` 时要求临界见证

定理 `finite_target_model` 证明，只要列表中每个句子确实是 `ZFJ` 的一个构造子，并且给出 `FiniteTargetData`，则 `func r D f` 满足该有限列表。证明逐项使用 `Q.holds_core`、`Q.holds_sep`、`Q.holds_rep`、`Q.holds_elem`、`Q.holds_moved` 和 `Q.holds_crit`。

## 数学地位

这是 1 档形式化基础设施。它没有把有限目标列表放进来源理论，也没有把 `FiniteTargetData` 当作自然大基数性质。它不是 2 档，因为自然来源还没有给出这些字段。它不是 3 档，因为没有反向解释。它不是 0 档，因为该结构只在构造有限模型时消费字段，没有把目标一致性写进来源公理。

## 紧致性位置

当前有限路线的接口链为

```text
finite_standard_elementary
+ low_zfj_base_of_pair
+ FiniteTargetData 的 moved / critical
→ finite_target_model
→ Y.soundness
→ Y.con_of_finite
```

最后一步仍需对每个有限 Hilbert 支撑构造同一套 `FiniteTargetData`。特别是 `PairData` 没有自动提供 `NoCofinal`、移动性或临界点，因此这些字段仍是独立数学缺口。

## 审计

总构建目录为 `04_验证与日志/audit-20261230-050319-881`，通过 145 个 Lean 模块，输出 686 条 `#print axioms`，退出码 0。新模块日志为 `04_验证与日志/runs/20261230-050510-552-StandardRankFiniteModel-4.36.0.log`。依赖只有 `propext`、`Classical.choice` 和 `Quot.sound`。
