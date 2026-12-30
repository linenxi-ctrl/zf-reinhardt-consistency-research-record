# 超滤子来源的闭包层级与全域缺口

更新时间：2026-12-30 11:50 中国标准时间。

## 已编译的正向层级

当前 Lean 结果给出

```text
S_ultra
  → Bundles
  → Double
  → S_weak
  → S_weak + DualKW
  → ModelOfZFJ
```

对应接口为 `ultra_bundle`、`bundle_weak`、`ClassMap.ultra_weak`、`Weak.exhaust` 和 `wk_to_target`。`Double` 只量化序数底集及其子集的层级，`DualKW` 才把任意非空对象接到某个序数幂集上。

## 已形式化的最小缺口

`double_exhaust_of_subsets` 证明：

```text
Double + Down + ZFBase(source) + ZFBase(inner) + Subsets
→ H = M
```

因此删除 `KW₁*` 可改成攻击 `Subsets r H`。这个条件比 `DualKW` 直接，更接近证明中真正使用的闭包，但它目前没有从 `AllFilters`、`SeqClosed` 或 `Bundles` 得到。

## 接口级反例

`tinyRel` 是 `Fin 2` 上只含 `0 ∈ 1` 的关系。取 `H := True` 后，`Double`、`SeqClosed`、`AllFilters` 和 `Bundles` 同时成立，而 `DualKW` 失败。`tiny_not_dualKW` 的矛盾固定 `Y=1`，利用 `Onto` 的 `RangeOn` 和 `Entry` 得到图代码 `1`，再由 `KPair` 的 `Pair` 字段得到 `0 ∈ 0`。

该反例没有 `ZFBase`、Hull 或同一 `j`，所以只能排除接口层面的直接蕴含，不能声称 `S_ultra` 有完整反模型。

`ultra_closures_do_not_imply_dualKW` 将四种闭包同时放入前提，形式化了同一结论。它仍然没有加入来源理论的 ZF、Hull 或临界点字段。

在完整来源接口中，最早的实际阻塞点是 `Weak.exhaust` 的 `kw : DualKW A.mem` 参数。`ClassMap.ultra_weak` 只产生 `Weak A`，而 `uk_to_target` 必须先通过 `models_withKW` 提供该参数，再调用 `wk_to_target`。

## 2026-12-30 12:23 条件桥收紧

`UltraNoKWBridge.lean` 新增 `Weak.exhaust_of_subsets`、`Weak.model_of_subsets` 和
`S_ultra_to_target_of_subsets`。它们把之前泛化的
`double_exhaust_of_subsets` 直接接到同一个 `A.j` 的 `ModelOfZFJ` 构造，明确表明
去掉 `KW₁*` 后只需证明 `Subsets r (Hull A)` 即可完成模型解释。

这仍然是 1 档条件结构结果。现有超滤子闭包没有给出该 `Subsets` 引理，不能把
该条件写入自然来源，也不能据此声称裸 `S_ultra` 已经相对一致。

## 分档

这是 1 档结构障碍。`S_UK` 仍是具名超滤子 Reinhardt 加 `KW₁*` 的 2 档单向桥。没有证明来源相容性，也没有从裸目标恢复 `KW₁*`。把 `Subsets` 直接加入来源理论只能作为条件结构假设，不能包装成自然 2 档结果。
