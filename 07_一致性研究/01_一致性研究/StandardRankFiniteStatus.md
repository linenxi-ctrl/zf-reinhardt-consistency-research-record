# 共享图有限支撑保持状态

更新时间为 2026-12-30 04:35 中国标准时间。

## 已证明的有限引理

`StandardRankFinite.lean` 定义纯公式列表的 `finiteElemSentence`。它把有限个 `p : Formula Empty n` 组成同一条 `Unit` 语言闭句

```text
∧ { Q.elem((), p) : p 属于列表 }
```

并定义 `liftPure`，把纯公式放回带函数符号的语言。主定理 `finite_elementary_of_pair` 的输入是

* `PairData r (finiteElemSentence L) ρ`
* 同一 `G` 的低图、高图 `cf`、`ce`
* 低段包含到高段的 `Sub`
* `Checks` 对列表中每个提升后的公式成立

它的输出是对列表中每个纯公式 `p` 和每个完整赋值 `η`，低图 `f` 保持真值

```text
p 在 (Inside r (ρ 1), f) 的像赋值下成立
↔ p 在原赋值下成立。
```

证明使用同一 `G` 导出的交换式

```text
inclusion (f η) = h (inclusion η)
```

再把高段的有限 `Q.elem` 保持、`Checks` 的低高一致性和 `liftPure` 的满足关系组合起来。它没有更换图，也没有使用内部非标准公式码。

## 数学地位

这是 1 档技术归约，具体缩小了共享图方案的一个缺口。它还不是 2 档，因为尚未证明自然 rank Berkeley 来源理论能对每个有限 `L` 提供同一 `G`、`PairData` 和 `Checks`。它也不是 3 档，因为没有反向解释。

该引理不声称全部公式一次性成立。只有在外部 Hilbert 有限支撑把任意矛盾归约到某个有限 `L`，并证明自然来源模型逐个满足这些有限条件后，才可能把它接入一致性桥。

## 审计

单模块命令为

```powershell
cd D:\SHU\ReinhardtStudy\07_一致性研究\02_Lean库补充\prototype
.\Check.ps1 StandardRankFinite -Out D:\SHU\ReinhardtStudy\07_一致性研究\04_验证与日志\audit-20261230-042554-808\oleans
```

退出码为 0。日志为 `04_验证与日志/runs/20261230-043355-071-StandardRankFinite-4.36.0.log`。`#print axioms` 只出现 `propext` 与 `Quot.sound`。

最后总构建目录是 `04_验证与日志/audit-20261230-043404-835`，通过 143 个模块，输出 683 条 `#print axioms`，退出码 0。全局依赖仍为 `propext`、`Classical.choice`、`Quot.sound`。
