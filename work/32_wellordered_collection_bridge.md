# 第三十一轮：wellordered collection 与像成员桥接

整理日期：2026-12-28

本轮只检查一个外部工具能否填补 small-family 试金石。Goldberg 的 wellordered collection lemma 说明，给定一个按序数编号的非空集合族，可以找到一个小的集合逐项相交。这里要核对的是，这个小集合能否同时满足

\[
  J=j\restriction V_\delta\in j(X)
\]

并且成为逐坐标有界的嵌入族。

全文仍在 `ZF(j)` 中工作，不使用 AC、DC 或额外良序。wellordered collection lemma 作为外部定理接口，见 [Goldberg, Theorem 2.24](https://arxiv.org/pdf/2106.05916#page=12)。

## 一、small 族只需要两个条件

设 `δ>λ` 是正则且 `j(δ)=δ`，令 `J=j|V_δ`。若 `X⊂\mathcal E_δ` 满足

\[
  J\in j(X),
  \qquad
  \sup\{K(\xi):K\in X\}<\delta
  \quad(\xi<\delta),
\]

则逐坐标上界函数会给出 `g:δ→δ`，而 `j(g)` 最终支配 `j|δ`，这与 eventually-dominating 障碍矛盾。这里没有使用 `X` 的基数或良序，只使用正则性和替代公理。

因此，任何能同时产生像成员条件和逐坐标上界的集合选择定理都会直接完成当前反证。

## 二、一个精确的序列表示障碍

设 `θ<δ` 且 `θ<j(θ)`。假设存在一个函数

\[
  s:\theta\to X
  \quad\text{满足}\quad
  j(s)(\theta)=J.
  \tag{1}
\]

令 `Y=\operatorname{ran}(s)`。对于每个 `ξ<δ`，函数

\[
  \alpha\longmapsto s(\alpha)(\xi)
\]

的定义域是 `θ<δ`，其像在正则 `δ` 中有界。替代公理把这些上界组成 `g:δ→δ`，所以 `Y` 在每个坐标上有界。

另一方面，(1) 给出

\[
  J\in\operatorname{ran}(j(s))=j(\operatorname{ran}(s))=j(Y).
\]

于是 `Y` 是 small 族，产生矛盾。

**结论。** 对任何 `X⊂\mathcal E_δ`，只要 `J∈j(X)`，就不存在长度小于 `δ` 的移动种子序列 `s` 满足 (1)。特别地，若 `X` 已经有一个小的序列枚举，`J` 不能在该枚举的 `j`-像中作为新种子出现。

## 三、wellordered collection lemma 能给什么

Goldberg 的 Theorem 2.24 以存在 rank Berkeley 基数为前提，在 Reinhardt 假设下可用。它断言对每个序数 `κ`，存在一个 Scott 基数 `a`，使任意 `κ`-长的非空集合序列都有一个基数至多 `a` 的命中集。这个结论对当前试金石有两个独立限制。

### 1. 命中集没有像成员保证

取根族或平方、取根闭包 `A`，对每个坐标可以定义非空的候选子集。wellordered collection lemma 可以给一个集合 `σ⊂A`，使它逐项命中这些候选子集。但它只保证

\[
  \sigma\cap A_\xi\ne\varnothing,
\]

没有保证 `J\in j(\sigma)`。第二节只证明了短序数枚举足以逐坐标取界。Scott 秩小于 `δ` 表示能单射进某个 `V_α`（`α<δ`），它本身不给出这样的枚举。还需核对索引集不能部分满射到 `δ`，或另行给出逐点界。[第三十三轮的序数作用族](../01_主线/WellorderedBounds.md)给出了低秩仍无界的检验例。

### 2. `κ=δ` 时没有得到低于 `δ` 的大小界

Theorem 2.24 对长度 `κ=δ` 的序列只给出某个依赖于 `δ` 的 Scott 基数 `a`。它没有断言 `a<δ`，也没有断言命中集的 Scott 秩低于 `δ`。即使补上 `J\in j(\sigma)`，还需要额外的大小控制才可以把每个坐标的值压在 `δ` 内。

[Goldberg, Proposition 2.23](https://arxiv.org/pdf/2106.05916#page=12) 在序列长度严格小于 almost extendible 基数 `η` 时给出 Scott 秩小于 `η` 的命中集。可以取高于 `δ` 的此类基数，但所得界也随之升高，不能推出所需的逐坐标控制。

## 四、与迭代根族的组合仍然缺一桥

第三十轮的有界迭代轨道给出了一个自然的小候选集 `S=\{J_n:n<\omega\}`。它在每个坐标上最终稳定，却有

\[
  j(J_0)=J_0,
  \qquad
  j(J_n)=J_{n+1}\quad(n\ge1),
\]

所以 `J_1` 不在 `j(S)` 中。wellordered collection lemma 若只对这类轨道或根族做命中压缩，不会改变这个首项缺失。要得到反证，必须另外证明一个像成员桥接：存在逐坐标有界的 `σ`，而且 `J` 确实属于 `j(σ)`。

这个桥接一旦成立，第二节已经说明它不能只是一个短序列的普通极限。它必须使用新的集合级信息，使 `J` 在 `j(σ)` 中出现，同时避免被临界点移动产生的额外种子破坏。

## 五、本轮结论

1. wellordered collection lemma 可以替代部分选择步骤，但目前只给命中集，不给 `J∈j(X)`。
2. 任何低于 `δ` 的小枚举一旦产生 `J∈j(X)`，就直接触发 no-small 矛盾。因而“命中集到像成员”的桥接本身已经是全局核心问题。
3. 对 `δ` 长序列，外部定理没有给出 Scott 秩或基数小于 `δ` 的控制。短段结果不能自动合并。
4. 第三十一轮没有得到 `ZF(j)` 的矛盾。第三十三轮进一步用 [Goldberg 定理排除整图的低秩编码](../01_主线/FullGraphCodes.md)，其理由独立于短枚举论证。

