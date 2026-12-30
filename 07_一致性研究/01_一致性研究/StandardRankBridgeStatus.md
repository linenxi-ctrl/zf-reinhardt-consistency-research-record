# 编码 rank Berkeley 到标准公式保持的显式桥

更新时间：2026-12-30 11:38 中国标准时间。

## 新增定理

`StandardRankBridge.lean` 中的 `RankBerkeley.lowGraph_standard` 接受已编码语义中的 `RankBerkeley r b`、高度 `κ`、秩段 `B` 和 `Core r`，输出同一低图见证中的

* `SelfGraph r B G p`
* `Sat.InternalElem r B G`
* `Represents r B G g`
* `StandardFormulaTransfer B G g`

这里的 `G` 和 `g` 是同一张集合图与同一个函数。`StandardFormulaTransfer` 对全部变量长度、全部纯成员公式和全部完整赋值给出真值保持。证明只是组合 `RankBerkeley.lowGraph`、`SelfGraph.standard_formula_transfer` 和 `SelfGraph` 的第二字段，不更换图，也不使用默认赋值。

## 严格边界

该定理只接入项目已经定义的 `RankBerkeley` 编码语义。它没有证明 Goldberg 文献中的标准二阶或类量词句子在任意非标准来源模型中等价于该编码句子，也没有从标准句子反向构造 `Sat.InternalElem` 的四个集合见证。因此 rank Berkeley 仍应记为编码版 2 档候选，不能写成标准自然来源的完整 2 档裁决。

## 对目标桥的影响

该增量把编码来源到外部标准纯公式保持的正向接口收紧了一步。它没有补齐 `NoCofinal`、低段含函数替代、自然来源逐模型翻译或来源相容性，所以没有形成新的 `Con(S) → Con(ZF(j))` 自然桥。

## 构建审计

单模块命令：

```powershell
pwsh -NoProfile -ExecutionPolicy Bypass -File .\Check.ps1 StandardRankBridge -Out <最新审计 oleans 目录>
```

退出码为 0。总构建目录为 `04_验证与日志/audit-20261230-115549-939`，通过 149 个模块，700 条 `#print axioms` 输出，退出码 0。新增定理依赖只有 `propext`、`Classical.choice`、`Quot.sound`。



