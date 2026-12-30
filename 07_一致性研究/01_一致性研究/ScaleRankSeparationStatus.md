# 不可达高度下的尺度秩段分离

更新时间：2026-12-30 11:45 中国标准时间。

## 定理

`ScaleRankSeparation.lean` 中的

```text
Scale r k t δ
ZFBase r
RankInaccessible r δ
RankAt r δ D
→ ¬ r k D
```

定理名为 `Scale.noCofinal_separates_rank`。证明先由 `RankInaccessible.closed` 得到该高度所有秩段的 `NoCofinal`，再调用 `Scale.noCofinal_separates_index`。

## 数学地位

这是 1 档障碍定理。它说明在不可达闭包高度上，反射尺度的索引不能属于任何用于低段含函数替代的秩段。它没有构造模型，也没有把尺度提升成完整 `ZF(j)`。若要继续尺度路线，必须把尺度索引放在候选域外，或更换高度与尺度定义。

`RankInaccessible` 是显式前提。rank Berkeley 或 `S_UK` 不会仅凭名称自动提供该前提，仍需单独证明正则性与各秩段不存在满射。

## 与当前路线的关系

该定理进一步收紧了 `PairData` 的 `NoCofinal` 缺口。它没有减少 `S_UK` 的 `KW₁*` 缺口，也没有把 rank Berkeley 编码来源升级为标准自然来源。

## 构建审计

单模块退出码为 0。总构建目录为 `04_验证与日志/audit-20261230-114342-343`，通过 149 个模块，699 条 `#print axioms` 输出，退出码 0。新增定理依赖只有全局允许的 `propext`、`Classical.choice`、`Quot.sound`。
