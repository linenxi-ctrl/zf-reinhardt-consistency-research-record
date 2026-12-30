# 自然来源状态审计

更新时间：2026-12-30 03:36 中国标准时间。

## rank Berkeley

Goldberg 的定义是：对所有 α<λ≤β，存在 V_β 到自身的初等嵌入，其临界点位于 α 与 λ 之间。论文明确说这是弱于 Reinhardt 但一阶可定义的无选择大基数性质。项目的 RankBerkeley 使用秩段上的 SelfGraph 编码。S_twoRB 和 S_RBI 只写纯成员语言的存在句及 ZF，未写目标的 j、全域模型或相容性结论。它们给出自然 rank Berkeley 的 2 档候选桥，但 `RankBerkeleySchemaAlignment.md` 所列的非标准公式码保真尚未完成，因此严格裁决暂记为“编码版 2 档桥，来源对齐待审计”。

S_RBI 的上方高度采用正则不可数且所有低秩段没有满射到该高度的定义。项目已证明在 ZF 中它与 ClosedHeight 等价，且一个 rank Berkeley 在另一个更高 rank Berkeley 之上可以产生这样的高度。来源是自然的秩段大基数理论，模型解释和 soundness 已编译。仍没有来源相容性证明。

## weak Reinhardt 与 ultrafilter Reinhardt

Goldberg 2021 年论文把 weakly Reinhardt 定义为存在 j:V→M 且每个序数 α 的 j↾P(α) 属于 M，把 ultrafilter Reinhardt 定义为 M 对序数长序列和序数上的超滤子封闭，并证明后者推出前者。项目一阶化了传递类 Hull、双幂集、扩展子和限制图，并用 DoubleBundles 证明它们在当前结构内等价。该路线加 dual KW 后给出目标一致性桥。

注意文献背景是 NBG 无 AC 的二阶类理论。项目的 S_weak 和 S_ultra 是 YesMetaZFC 的一阶具名见证版本。它们不能直接宣称已经形式化文献的二阶真类模型，也不能由文献名称自动获得相容性。

## Berkeley 外部声称

2026-12-29 的匿名公开仓库声称 ZF 排除 Berkeley。其报道标注没有独立构建或书面评审，且 rank Berkeley 的后续纸面部分仍待复核。该材料不进入本项目已证明或 2 档桥。普通 Berkeley 已按用户背景作为不一致方向处理，rank Berkeley 和 Reinhardt 仍严格区分。

## 分档裁决

* rank Berkeley 加上方不可达：编码版 2 档单向，标准来源对齐待审计。
* 两个 rank Berkeley：编码版 2 档单向，标准来源对齐待审计。
* weak Reinhardt 或 ultrafilter Reinhardt 加 dual KW：2 档单向。这里的来源理论、KW 原则、模型解释和 soundness 已在同一一阶框架中逐项写出。
* 测度塔和纯反射：3 档，但属于项目自定义组合理论。
* 单个 rank Berkeley 裸来源、单个 weak Reinhardt 裸来源：当前没有 2 档到完整 T 的已验证桥。

若要求 2 档必须使用文献标准句子而不能使用编码扩展，当前最稳妥的 2 档成果是 `S_UK`，也就是具名超滤子 Reinhardt 来源与对偶 Kinna–Wagner 原则的合取。去掉 KW 或补完 rank Berkeley 的内部公式码翻译，都是后续独立任务。

`S_UK` 的来源、模型、同一个 `j`、目标公理和 soundness 清单见 [SourceUKAudit.md](SourceUKAudit.md)。

`StandardRankBridge.RankBerkeley.lowGraph_standard` 已完成编码 rank Berkeley 到同一 `SelfGraph`、`Sat.InternalElem` 和外部标准纯公式保持的正向组合。它不提供文献标准 rank Berkeley 句子到该编码的反向逐模型保真，因此自然来源裁决保持不变。

## 2026-12-30 12:15 有限数据审计

`RankBerkeleyFiniteData.rank_berkeley_finite_data` 已把编码
`RankBerkeley.interpret` 产生的同一秩段模型接到 `FiniteTargetData`。在
`Y.Con S_RBClosed` 下，`rbClosed_finite_provider` 为每个有限目标支撑给出数据，
`rbClosed_relative_via_finite_data` 再经紧致性得到 `Y.Con ZFJ`。

这一步只说明编码来源已经能够消费有限支撑接口。它没有补上标准 Goldberg rank
Berkeley 句子在非标准模型中的反向翻译，不能把该结果升级为自然来源的完整 2 档
新桥。`S_UK` 仍是当前最稳妥的自然性严格 2 档主线，去掉 `KW₁*` 的缺口仍是
`Subsets r H` 或另一种独立全域覆盖原理。

