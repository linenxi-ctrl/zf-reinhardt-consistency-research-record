# 标准 rank Berkeley 来源的有限支撑方案

更新时间为 2026-12-30 04:03 中国标准时间。

## 目的

当前 `S_twoRB` 使用 `SelfGraph` 的四个集合见证。它已经推出同一张图对全部外部标准纯成员公式保持，但还没有证明文献中的标准 rank Berkeley 句子在任意非标准来源模型中会产生这四个见证。

一个可审计的补强方向是直接使用标准公式模式，而不是把内部非标准公式码藏在来源句中。

## 候选来源理论

在带一个图常元 `G` 的纯成员语言中，对每个秩高 `δ` 和临界下界 `a` 写出以下模式。

* `G` 是 `V_δ` 上的总单值图。
* 图的临界点位于 `a` 与候选基数之间，并且下方逐点固定。
* 对每个外部标准纯成员公式 `p` 和每个有限参数列，`p` 在图的像赋值下与原赋值等价。

所有模式共享同一个 `G`。因此该来源不会把每个公式的见证偷偷换成不同的图。两个 rank Berkeley 基数的量词仍然取自 Goldberg 的自然秩段定义。

## 一致性桥的最小证明

1. 证明文献中的集合初等嵌入给出该模式的每个有限子理论。这里的图常元固定不变。
2. 用一阶紧致性把所有有限模式合并成带同一个 `G` 的模型。此步骤只处理外部标准公式，不要求来源模型正确判断非标准公式码。
3. 从合并后的 `G` 构造 `SelfGraph` 所需的集合图、栈关系族、原子谓词、蕴涵和全称闭包。
4. 使用 `SelfGraph.standard_formula_transfer` 对全部标准公式取值，并接入既有的秩段替代和 soundness 桥。

## 当前阻塞

原型的 `Term` 只含变量和一元函数应用，尚无共享图常元的语法。直接把每个有限模式写成独立存在句会允许不同公式使用不同的图，不能满足同一个 `j` 的要求。内部 `Sat.InternalElem` 方案绕过了常元语法，却需要非标准来源模型中的内部公式码保真。

因此当前最小工程组件是一个带常元或参数上下文的源语言，以及一个明确的有限支撑紧致性引理。该组件完成前，标准 rank Berkeley 仍只记为编码版 2 档桥。

## 已完成的模型消费接口

`StandardRankModel.lean` 已通过单模块检查和总构建。`StandardSelfGraph` 直接要求外部标准公式级的 `Elementary (insideRel r D) g`，并由 `StandardSelfGraph.critical_witness` 从同一张图的 `GraphCritical` 条件提取 `CriticalWitness`。`Tower.standard_model` 随后调用已有 `Tower.rank_model`，得到同一个 `g` 的 `ModelOfZFJ (func r D g)`。

新增的 `SelfGraph.to_standardSelfGraph` 和 `Tower.standard_model_of_selfGraph` 还证明了现有编码 `SelfGraph` 可以先投影到该标准接口，再得到同一个 `g` 的模型。它们验证了 `Sat.InternalElem` 的作用确实位于来源编码层，而不是目标模型消费层。

`StandardRankSchema.lean` 进一步定义 `JGraph`、`JLocal` 和 `restrictFunction`。在显式 `Trans r D` 下，`JGraph.represents`、`JLocal.graphCritical` 与 `JLocal.standardSelfGraph` 把标准函数语言的同一图、局部闭包和临界点条件逐项翻译成 `StandardSelfGraph`。这为将来处理共享图常元提供了语义接口，但没有替来源理论证明这些字段。

这一步明确缩小了缺口。模型构造层不再需要先把标准公式保持重新编码成 `Sat.InternalElem`，而只需从来源理论得到同一个图常元 `G` 的逐公式、完整赋值保持。它没有改变来源理论的地位，也没有声称文献标准句子在任意非标准模型中自动给出该保持条件。

## 当前剩余翻译问题

要把自然 rank Berkeley 来源升级为严格的 2 档桥，仍需在一阶来源理论中选定一种可审计的共同图表达。

1. 若使用四集合 `Sat.InternalElem` 编码，需要证明文献句子的来源模型满足该编码，或给出标准模型内的四集合构造并处理非标准模型保真。
2. 若改用共享图常元的模式，需要为每个外部标准纯成员公式加入同一 `G` 下的保持公理，并证明有限子理论可由文献嵌入满足，再用一阶紧致性合并。
3. 合并后的模型必须把这些模式逐项解释成 `Elementary`，而不是把每个公式的图见证分别选择。

当前可直接使用的句法接口是 `Q.jLocal` 和 `Q.jGraph`。它们的 `holds` 定理分别给出 `JLocal` 与 `JGraph`，而 `Q.elem () p` 已由 `JSchemes` 提供单个纯公式的初等性实例。因而共享图方案可以明确写成同一个 `G` 下的局部图句子、临界句子和所有外部标准 `p` 的 `elem` 模式。有限支撑引理的任务是证明任意有限个这样的模式由同一标准集合图满足，再用紧致性合并。当前尚未证明该有限支撑引理。

`StandardRankFinite.lean` 已完成其中的语义组合部分。给定同一 `G` 的低高图、有限 `Q.elem` 合取和 `Checks`，`finite_elementary_of_pair` 证明低段对该有限列表的完整赋值保持。剩余问题现在明确为自然来源如何产生 `PairData` 和 `Checks`，以及如何把任意 Hilbert 矛盾提取的有限列表送入这个定理。

因此 `StandardRankModel` 是 1 档技术归约，服务于未来自然来源 2 档证明。它本身没有新增 `Con(S) → Con(T)`，也没有把编码版 `S_twoRB` 改写成标准 rank Berkeley 来源。

## 分档

这是通往严格自然来源 2 档的证明计划，当前本身没有新增相对一致性结论。它不把 0 档循环假设引入来源，也不把有限秩段结果命名为完整 Reinhardt 模型。
