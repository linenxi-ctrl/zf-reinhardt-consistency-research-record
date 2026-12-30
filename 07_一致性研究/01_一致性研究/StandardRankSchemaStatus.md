# 标准函数语言到秩段图的归约状态

更新时间为 2026-12-30 04:22 中国标准时间。

## 结论

`StandardRankSchema.lean` 给出一个精确的 1 档结构归约。设纯成员关系为 `r`，标准函数语言中的函数解释为 `j : M → M`，`D` 是局部论域，`G` 是同一张集合图。

* `JGraph r j D G` 逐点说明 `G` 恰好表示 `j` 在 `D` 上的限制图。
* `JLocal r j D κ` 逐点说明 `κ∈D`、`κ` 序数、`j` 在 `κ` 以下固定、`κ∈j(κ)`，以及 `j` 把 `D` 映到 `D`。
* `restrictFunction` 把外部函数 `j` 实际构造成 `Inside r D` 上的同一个函数。
* `JGraph.represents` 给出 `Represents r D G`。
* `JLocal.graphCritical` 在显式 `Trans r D` 下给出 `GraphCritical r D G κ`。
* `JLocal.standardSelfGraph` 把上述数据和局部 `Elementary` 合并成 `StandardSelfGraph`。
* `Tower.standard_model_of_jlocal` 直接把这些字段与 `Tower` 闭包合并，输出同一个 `restrictFunction` 的 `ModelOfZFJ`。
* `Q.jLocal`、`Q.jGraph` 及 `Q.holds_jLocal`、`Q.holds_jGraph` 完成 `Unit` 函数语言公式到这两个语义字段的直接对齐。

因此，若另有 `Tower`、极限高度、纯分离、归纳集和 `NoCofinal` 闭包，便可调用 `Tower.standard_model` 得到同一个 `g` 的 `ModelOfZFJ`。这一层没有使用 `Sat.InternalElem`，也没有把 `D` 说成全宇宙。

## 为什么仍不是 2 档

`JGraph`、`JLocal` 和局部 `Elementary` 目前是语义接口。项目还没有证明 Goldberg 的标准 rank Berkeley 来源句子在任意一阶来源模型中产生这些字段。尤其需要处理以下三项。

1. 标准函数或集合图的句法表达必须保证所有有限公式共享同一 `G`。
2. 来源模型可能外部非标准，内部公式码真值不能直接替代全部外部标准公式的 `Elementary`。
3. `Tower` 的高层闭包和 `NoCofinal` 条件必须由自然来源的两个 rank Berkeley 高度逐项提供。

因此该模块属于 1 档结构归约，不能把 `S_twoRB` 或 `S_RBI` 从编码版 2 档升级成标准自然来源 2 档。`S_UK` 仍是当前严格裁决的自然 2 档单向路线。

## 审计

单模块命令为

```powershell
cd D:\SHU\ReinhardtStudy\07_一致性研究\02_Lean库补充\prototype
.\Check.ps1 StandardRankSchema -Out D:\SHU\ReinhardtStudy\07_一致性研究\04_验证与日志\audit-20261230-041123-640\oleans
```

退出码为 0。日志为 `04_验证与日志/runs/20261230-042542-392-StandardRankSchema-4.36.0.log`。

最后总构建目录是 `04_验证与日志/audit-20261230-042554-808`，通过 142 个模块，输出 680 条 `#print axioms`，退出码 0。全局依赖仍只有 `propext`、`Classical.choice`、`Quot.sound`，本模块中的 `JLocal.graphCritical` 不依赖额外公理。






