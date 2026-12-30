# Scale 与 NoCofinal 的冲突障碍

更新时间为 2026-12-30 05:13 中国标准时间。

## 已证明定理

`ScaleNoCofinalObstacle.lean` 中的 `Scale.noCofinal_obstacle` 证明

```text
Scale r k t δ → ZFBase r → r k D → ¬ NoCofinal r D δ
```

证明只调用 `Scale.cannot_cover_index`。如果 `NoCofinal r D δ` 且 `k ∈ D`，把 `a := k` 代入即可得到 `Small r k δ`，与尺度不能覆盖自身下标矛盾。

## 数学地位

这是 1 档明确障碍定理。它不产生模型，也不提供相对一致性桥。它排除了一个具体的错误组合：不能把反射尺度的索引 `k` 直接放进同一高度 `δ` 的 `NoCofinal` 目标域，并据此声称含函数替代已完成。

它不是 2 档，因为没有自然来源模型构造。它不是 3 档，因为没有反向解释。它不是 0 档，因为没有把目标结论写进尺度假设。

新增 `Scale.noCofinal_separates_index`，把障碍写成正向分离结论：若同一尺度和高度确实满足 `NoCofinal r D δ`，则必有 `¬ r k D`。这不是新的模型构造，只是对域设计的可检查约束。

## 对当前路线的影响

`PairData` 低段替代接口仍要求显式 `NoCofinal`。如果后续用 `ReflectScale.Scale` 构造低段，必须证明候选模型域不包含尺度索引，或者更换高度和域。仅有尺度的严格递增与共尾条件不能直接填充 `NoCofinal`。

## 审计

最新总构建目录为 `04_验证与日志/audit-20261230-114342-343`，通过 149 个模块，输出 699 条 `#print axioms`，退出码 0。`Scale.noCofinal_obstacle` 和 `Scale.noCofinal_separates_index` 依赖只有 `propext`。

