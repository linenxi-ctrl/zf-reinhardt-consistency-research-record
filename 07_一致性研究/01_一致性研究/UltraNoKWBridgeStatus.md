# 去掉 `KW₁*` 后的 `Subsets` 模型桥

更新时间：2026-12-30 12:23 中国标准时间。

## 新增定理

`UltraNoKWBridge.lean` 中的三个定理把当前超滤子路线的最小缺口显式化。

* `Weak.exhaust_of_subsets` 接受 `Weak A` 和
  `Subsets A.mem (Hull A)`，由 `Double`、`Down` 以及两侧 `ZFBase` 得到
  `∀ x, Hull A x`。
* `Weak.model_of_subsets` 在同一个 `A.j` 下用 `elementary_iff`、原有 ZF 字段、
  移动性和临界点得到 `ModelOfZFJ A`。
* `S_ultra_to_target_of_subsets` 先复用已有的
  `S_ultra → Bundles → S_weak`，再调用上面的模型桥。

因此形式化的条件链是

```text
S_ultra 模型 + Subsets r (Hull A)
→ 同一 A.j 的 ModelOfZFJ A
```

## 严格边界与分档

这是 **1 档结构归约**。它没有证明 `AllFilters`、`SeqClosed`、`Bundles` 或
`Double` 能推出 `Subsets`，也没有把 `Subsets` 加入 `S_ultra` 作为自然来源公理。
若直接把该条件写入来源，只能得到条件结构结果，不能包装成去掉 `KW₁*` 后的
自然 2 档桥。`S_UK` 仍是当前严格 2 档单向主线。

它不改变先前的接口级反例。`tinyRel` 仍说明四种现有闭包接口本身不足以推出
`DualKW`，而 `double_exhaust_of_subsets` 现在已直接接到 `Weak` 模型构造。

## 最小下一步

需要从自然超滤子闭包在完整 `ZFBase`、`Hull` 和同一 `j` 条件下证明
`Subsets r (Hull A)`，或者找到不等价但足以让 `Double.exhaust` 覆盖全域的自然
覆盖原理。若该证明失败，应保留失败定理，而不能把 `Subsets` 假设当成已验证
来源。

## 构建审计

单模块命令：

```powershell
pwsh -NoProfile -ExecutionPolicy Bypass -File .\Check.ps1 UltraNoKWBridge -Out <审计 oleans 目录>
```

单模块退出码为 0，三个定理只依赖
`propext`、`Classical.choice`、`Quot.sound`。最新总构建为
`04_验证与日志/audit-20261230-122107-585`，通过 152 个模块，708 条
`#print axioms` 输出，退出码 0，没有 `sorryAx`、`admit` 或未审计 axiom。

