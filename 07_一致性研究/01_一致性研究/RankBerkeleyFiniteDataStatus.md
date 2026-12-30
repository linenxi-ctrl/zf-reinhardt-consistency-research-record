# 编码 rank Berkeley 到有限目标数据

更新时间：2026-12-30 12:15 中国标准时间。

## 新增接口

`RankBerkeleyFiniteData.lean` 中的 `rank_berkeley_finite_data` 取

```text
RankBerkeley r b
ZFBase r
r b κ
ClosedHeight r κ
```

并调用已有的 `RankBerkeley.interpret`。它从同一个
`RankSegmentZFJ r κ D t G g` 中提取 `ModelOfZFJ (func r D g)`，随后为任意有限
目标句列表 `L` 产生 `FiniteTargetData L r D g`。分离、替代、纯成员初等性、移动性
和临界点均来自这个同一 `g` 的模型字段，未更换结构或使用默认赋值。

`rbClosed_finite_provider` 进一步证明

```text
Y.Con S_RBClosed
→ 每个有限 ZF(j) 支撑都有 FiniteTargetData
```

`rbClosed_relative_via_finite_data` 用已有的 `target_consistent_of_finite_data`
得到 `Y.Con ZFJ`。这是对有限支撑路线的来源侧消费审计，和已有的
`Berkeley.closed_relative` 逻辑上相容。

## 严格分档

该结果属于 **1 档技术归约，或编码来源的 2 档桥接细化**。它使用项目定义的
`Q.rbClosed`、`RankBerkeley` 和 `ClosedHeight`。尚未证明 Goldberg 文献标准
rank Berkeley 句子在每个非标准来源模型中逐模型等价于这些编码见证，因此不能
把本文件写成标准自然来源的新 2 档结果。它也没有证明 `Con(S_RBClosed)`，没有
产生 3 档反向解释，更没有构造外部 `V → V` 嵌入。

## 对有限目标缺口的影响

在编码 rank Berkeley 已经给出同一秩段模型的前提下，`NoCofinal`、移动性和临界点
不再是有限数据提供者的额外字段，它们已由 `RankSegmentZFJ` 内部的完整模型提供。
真正仍缺的是把文献标准来源逐模型翻译到该编码，以及在不预先拥有完整秩段模型时，
从自然来源直接构造这些字段。因而该接口没有消除尺度障碍，也没有去掉 `S_UK` 的
`KW₁*`。

## 构建审计

单模块命令：

```powershell
pwsh -NoProfile -ExecutionPolicy Bypass -File .\Check.ps1 RankBerkeleyFiniteData -Out <审计 oleans 目录>
```

单模块退出码为 0，三个新增定理的依赖均为
`propext`、`Classical.choice`、`Quot.sound`。没有 `sorryAx`、`admit` 或未审计公理。

最新总构建为 `04_验证与日志/audit-20261230-121320-331`，通过 151 个模块，
705 条 `#print axioms` 输出，退出码 0。

