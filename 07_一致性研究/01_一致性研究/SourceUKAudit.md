# `S_UK` 自然来源 2 档审计

更新时间为 2026-12-30 03:51 中国标准时间。

## 来源理论

令 `S_UK` 为 `S_ultra` 与对偶 Kinna–Wagner 原则 `KW₁*` 的合取。来源名称和闭包条件参照 [Goldberg 的 weakly Reinhardt 与 ultrafilter Reinhardt 论文](https://math.berkeley.edu/~goldberg/Papers/WeaklyReinhardtCardinals.pdf)。

`S_ultra` 使用一阶集合论语言加一个函数符号 `j`。它包含 ZF 核心、完整含 `j` 的分离和替代模式、由 `j` 的像生成的传递类 `H`、纯成员公式初等性、临界点见证，以及以下独立的超滤子闭包。

* 每个序数上的基本超滤子属于 `H`。
* 以 `H` 中元素为值的序数长函数图属于 `H`。
* `H` 由同一个 `j` 的像生成，并对成员和序数保持传递性条件。

`KW₁*` 要求每个非空集合是某个序数幂集的满射像。它不是目标 `ZF(j)` 的改名，也没有写入目标模型、目标替代或目标一致性断言。

## 模型构造

从 `Y.Con S_UK` 用 Henkin 完备性取得同一个一阶结构 `A`。其集合关系是 `A.mem`，函数解释是 `A.j := A.op ()`，传递类是 `Hull A`。`UltraSource.uk_to_target` 在该同一结构中完成以下步骤。

1. `S_ultra` 的序数长超滤子闭包先恢复每个 `j` 在序数幂集上的限制图。
2. 限制图的双幂集闭包给出 `Weak` 结构的 `Double` 字段。
3. `KW₁*` 通过 `DualWagner` 把任意外部子集编码成传递类中的序数幂集原像。
4. `ClassAbsolute` 和 `ClassRank` 据此证明 `Hull A = A` 的整个集合域，不更换 `j`。

## 非循环性检查

`S_UK` 的源句没有写入 `H = V`、全域 `j:V→V`、`ModelOfZFJ`、目标理论名称或目标一致性句。`S_ultra` 只要求 `j` 落在由像生成的传递类中，并要求该类拥有序数上的超滤子和序列闭包。`KW₁*` 只谈幂集满射覆盖，不谈嵌入的全域初等性。

目标全域性来自模型内的 `Double.exhaust`，它把超滤子闭包产生的双幂集封闭和独立的 `KW₁*` 组合起来。这是一个需要证明的模型解释步骤，不是来源公理中的重述。因此该合取不按 0 档循环假设处理。它仍然是加强来源，不能据此声称来源本身相容。

## 目标公理与嵌入字段

* `ZFExpansion A` 提供 ZF 核心、分离和替代。
* `Weak.model` 保留同一个 `A.j`，并把传递类上的纯初等性提升为全域纯初等性。
* 临界点由 `CriticalWitness` 和 `critical_iff` 给出。最小移动序数、序数性、固定点和基数性分别在 `CriticalPoint` 接口中区分。
* `ModelOfZFJ` 的扩展分离和替代字段直接来自来源结构，不把 `Classical.choice` 解释成对象理论的选择公理。
* `uk_relative` 先由 `uk_to_target` 得到 `ModelOfZFJ A`，再用 `Y.model_implies_consistent` 通过一阶 Hilbert soundness 得到
  `Con(S_UK) → Con(ZF(j))`。

## 分档裁决

该路线属于 **2 档单向结果**。来源由具名的超滤子 Reinhardt 条件和具名的对偶 Kinna–Wagner 原则组成，二者都独立于目标 `ZF(j)` 的句法表述。模型对象、同一个 `j`、目标公理、初等性、非平凡性、临界点、证明系统和 soundness 均有明确接口。

它不是 3 档，因为项目没有从裸 `ZF(j)` 模型构造 `KW₁*`，也没有证明裸目标与 `S_UK` 的反向相对解释。它不是无条件一致性结论，因为没有证明 `S_UK` 本身相容。

## 最小后续组件

要去掉附加 `KW₁*`，必须在同一来源模型中恢复任意集合的外部子集，或给出另一种自然的全域覆盖原理。超滤子闭包本身目前只恢复序数幂集限制图，不能自动推出任意集合的满射覆盖。

## 2026-12-30 11:23 障碍收紧

`UltraNoKWObstacle.lean` 给出严格的接口级审计。

* `Double`、`SeqClosed`、`AllFilters` 和 `Bundles` 的接口也不能单独推出 `DualKW`。`tinyRel` 是 `Fin 2` 上只含 `0 ∈ 1` 的关系，取 `H := True` 时四种闭包结论同时成立，但固定 `Y = 1` 后，任何 `Onto` 图的 `RangeOn` 和 `Entry` 都迫使图代码为 `1`，`KPair` 的 `Pair` 条件又迫使 `tinyRel s 0`，矛盾。因此 `tiny_not_dualKW` 和 `double_does_not_imply_dualKW` 是 1 档最小反例。
* `double_exhaust_of_subsets` 证明真正足够的最小结构条件。给定 `Double`、`Down`、来源和内模型的 `ZFBase`，只要证明 `Subsets r H`，就能用 `Double.all_ord` 与 `Down.exhaust` 得到 `∀ x, H x`。

该反例只分离闭包接口，不是 ZF 模型，也不声称 `S_ultra` 存在一个具体反例模型。它排除了把序数双幂集闭包直接改写成 `KW₁*` 的做法，并把去掉 `KW₁*` 的最小数学目标改为从超滤子闭包证明 `Subsets r H`。当前 `S_UK` 仍是 2 档单向桥，删除 `KW₁*` 仍未证明。

## 2026-12-30 04:58 审计复核

再次核对 `UltraSource.lean`、`WeakSource.lean`、`DualWagner.lean` 和 `WeakInner.lean`。`S_UK` 的来源理论没有直接包含 `ModelOfZFJ`、`H = V` 或目标一致性句。`uk_to_target` 通过超滤子闭包、双幂集恢复、独立的 `dualKW` 和 `Double.exhaust` 在同一个结构中构造目标模型，故继续记为 2 档单向结果。未建立反向解释，因此不记 3 档。

## 05:18 最终构建中的 S_UK 复核

最终总构建重新编译 `UltraSource.lean`。`uk_to_target` 与 `uk_relative` 均退出码 0，公理依赖只含 `propext`、`Classical.choice`、`Quot.sound`。这确认当前 2 档桥的 soundness 端没有新增未审计公理。

## 2026-12-30 11:45 最新总构建复核

`UltraSource.lean` 在总构建 `04_验证与日志/audit-20261230-114342-343` 中重新编译。`uk_to_target`、`uk_relative` 和 `uk_iff_with_kw` 仍退出码 0，公理依赖只含 `propext`、`Classical.choice`、`Quot.sound`。本次构建通过 149 个模块，699 条 `#print axioms` 输出。该复核没有改变 `S_UK` 的严格 2 档单向裁决。

## 2026-12-30 11:58 四闭包接口反例复核

`UltraNoKWObstacle.ultra_closures_do_not_imply_dualKW` 直接证明

```text
Double + SeqClosed + AllFilters + Bundles 不能推出 DualKW
```

该定理仍是接口级有限反例，未加入 ZF、Hull 或同一 `j` 条件。它强化了“去掉 `KW₁*` 必须证明 `Subsets r H` 或其它全域覆盖”的边界，但不改变 `S_UK` 的 2 档单向裁决。

代码层面的最早阻塞点是 `Weak.exhaust` 的 `kw : DualKW A.mem` 参数。`ClassMap.ultra_weak` 已经从超滤子闭包得到 `Weak A`，但没有可用的无 KW 版本 `Weak.exhaust`。这使缺口定位在模型解释而非 Hilbert soundness。

## 2026-12-30 12:23 条件桥复核

`UltraNoKWBridge.lean` 新增 `Weak.exhaust_of_subsets`、`Weak.model_of_subsets` 和
`S_ultra_to_target_of_subsets`。它们确认：若自然来源能够独立提供
`Subsets A.mem (Hull A)`，则现有 `S_ultra → Bundles → S_weak` 链可以在同一个
`A.j` 上完成 `ModelOfZFJ A`，不需要把 `KW₁*` 重新写入目标模型。

当前没有从 `AllFilters`、`SeqClosed`、`Bundles` 或 `Double` 得到该 `Subsets` 引理。
因此 `S_UK` 仍是严格 2 档单向桥，去掉 `KW₁*` 仍未证明。最新总构建
`04_验证与日志/audit-20261230-122107-585` 中，`uk_to_target`、`uk_relative` 和
`uk_iff_with_kw` 仍以退出码 0 通过，依赖只有 `propext`、`Classical.choice`、
`Quot.sound`。
