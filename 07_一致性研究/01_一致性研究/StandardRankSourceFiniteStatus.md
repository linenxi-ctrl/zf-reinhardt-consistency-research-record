# 来源反射到标准有限初等性的接口

更新时间为 2026-12-30 04:50 中国标准时间。

## 新增定理

文件 `StandardRankSourceFinite.lean` 中的 `finite_standard_elementary` 接收一个 `ZFExpansion A`、有限纯公式列表 `L`、来源结构对

```text
finiteElemSentence L
```

的满足证明以及参数 `a`。它调用 `ReflectPair.realize_pair`，取得同一张集合图 `G` 的低层和高层表示，随后把 `PairData` 和 `Checks` 交给 `finite_elementary_of_pair`。输出明确包含

* 低层和高层的实际函数 `f` 与 `h`
* 同一图对 `f` 与 `h` 的 `Represents` 证明
* 每个 `p` 属于 `L` 以及每个低层完整赋值 `η` 的真值保持

```text
p 在低层对 f 的像赋值上成立
↔ p 在低层原赋值上成立
```

证明使用同一 `G` 的交换式，没有为列表中的不同公式更换图，也没有把内部公式码当作标准公式级 `Elementary`。

## 数学分档

该结果是 1 档技术归约。它揭示了自然来源路线接入标准模型层时所需的有限接口，但来源假设只是一个给定的 `ZFExpansion` 和某个有限合取句的满足。它不是 2 档，因为尚未从自然、独立的 rank Berkeley 理论证明任意有限列表的共同图、`PairData` 和 `Checks`。它不是 3 档，因为没有反向解释。它没有把目标公理编入来源理论，因此不属于禁止的 0 档。

## 对紧致性的影响

`Y.con_of_finite` 可以从有限目标片段的模型推出完整理论一致性，但本定理还不能直接提供这样的模型。当前还缺少以下独立步骤

1. 对给定自然来源模型和每个有限 `L`，证明来源模型确实满足 `finiteElemSentence L`，而不是只满足一张编码图的内部谓词。
2. 从 `PairData` 的两个秩段得到低层完整的纯 ZF、分离和替代模型。尤其需要低段的 `NoCofinal` 或等价的 `ImageClosed` 条件，当前 `PairData` 本身没有这个字段。
3. 把有限初等性保持、移动性和临界点条件装配成有限目标理论的同一结构解释，再交给 `Y.con_of_finite`。

因此该文件缩小了有限公式保持缺口，但没有形成 `Con(S) → Con(ZF(j))`。

## 构建审计

总构建命令为

```powershell
cd D:\SHU\ReinhardtStudy\07_一致性研究\02_Lean库补充\prototype
.\BuildAll.ps1
```

最新审计目录为 `04_验证与日志/audit-20261230-044745-355`。共通过 144 个 Lean 模块，输出 684 条 `#print axioms`，退出码为 0。新模块日志是 `04_验证与日志/runs/20261230-044933-484-StandardRankSourceFinite-4.36.0.log`。新定理的依赖仍只有 `propext`、`Classical.choice` 和 `Quot.sound`。
