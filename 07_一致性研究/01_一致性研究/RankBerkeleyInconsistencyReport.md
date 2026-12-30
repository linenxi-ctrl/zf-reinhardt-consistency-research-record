# 单个 rank Berkeley 不一致性靶子审计

更新时间：2026-12-30。

## 结论摘要

当前没有得到

```text
ZF ⊢ ¬ ∃ b, RankBerkeley b
```

在本地项目的编码下，最接近的严格结果仍是

```text
Con(ZF(j)) → Con(ZF + ∃ rankBerkeley)
```

以及带额外上方闭包的条件桥

```text
Con(ZF + ∃ b,k, b<k ∧ RankBerkeley(b) ∧ ClosedHeight(k)) → Con(ZF(j)).
```

后一个条件桥已经由 `Berkeley.closed_relative` 和 `RankBerkeley.interpret` 形式化。它不能删除 `ClosedHeight`，也不能推出来源理论本身相容。

## 1. 当前 `RankBerkeley` 的精确定义

文件 `prototype/RankBerkeley.lean` 中的定义是

```text
UncountableCard r b ∧
  ∀ a δ, a∈b → Ord(δ) → (b=δ ∨ b∈δ) →
    ∀ D, RankAt(δ,D) →
      ∃ κ,G, a∈κ ∧ κ∈b ∧ SelfGraph(D,G,κ).
```

其中

* `UncountableCard` 是 `IsCardinal` 加上某个 `w∈b` 为 `InductiveSet`
* `GraphCritical(D,G,κ)` 要求 `κ∈D`、`κ` 为序数、图在 `κ` 下方逐点固定，并存在 `y∈D` 使 `G(κ)=y` 且 `κ∈y`
* `SelfGraph` 是 `GraphFn`、`GraphCritical` 和 `Sat.InternalElem` 的合取
* `Sat.InternalElem` 存在 `U,P,F,L`，以及栈族、头部、移位、原子谓词、假、蕴涵、全称和保持关系的集合见证

`RankAt δ D` 是项目内部层级表的“`D=V_δ`”编码。在 `ZFBase` 下，同一高度的两个 `RankAt` 见证由 `RankAt.unique` 唯一化。

## 2. 与标准文献定义的关系

Goldberg 的标准定义要求对所有 `α<λ≤β`，存在

```text
j : V_β → V_β
```

使 `α < crit(j) < λ`。见 [Goldberg, *Measurable cardinals and choiceless axioms*, §2.2](https://arxiv.org/html/2106.05916v3)。项目当前编码把 `V_β` 换成 `RankAt β D`，把图和临界点写成纯集合关系，并用 `Sat.InternalElem` 内化全部公式保持。

因此当前编码不是把普通 Berkeley、proto-Berkeley 或 club Berkeley 改名。它对应的是 rank Berkeley 的秩段版本。已有 Lean 定理 `SelfGraph.standard_formula_transfer` 和 `RankBerkeley.lowGraph_standard` 证明了

```text
SelfGraph → 同一张 G、同一函数 g 对全部外部标准纯成员公式保持。
```

反方向尚未完成。特别是在非标准来源模型中，文献公式级句子是否给出 `Sat.InternalElem` 的四个集合见证仍是语义缺口。因而当前编码与标准句子的关系应记为“正向技术桥已完成，逐模型反向保真待审计”。

## 3. 已完成的严格结果

### A 类

以下结果在当前 Lean 定义下已完成。

1. `ModelOfZFJ.rank_berkeley`

   任何 `ModelOfZFJ` 给出临界点、首个高不动序数和一个当前编码的 `RankBerkeley`。

2. `Berkeley.target_to_single`

   `Con(ZF(j)) → Con(S_RB)`，其中 `S_RB = ZF + ∃ rankBerkeley`。

3. `RankBerkeley.local_standard_witness`

   新增文件 `prototype/RankBerkeleyAudit.lean`。它把一个 rank Berkeley 见证明确解码为同一 `G`、同一 `g`、`Elementary (insideRel r D) g` 和 `CriticalWitness`，没有把它提升成全域 `V→V` 嵌入。

4. `RankBerkeley.lower_inaccessibles`

   对每个 `a<b`，存在 `a<κ<b` 且 `κ` 是 `RankInaccessible`。这是对已有 `RJ.Long.below_inaccessible` 的显式接口化。

5. `RankBerkeley.direct_reuse_impossible`

   若已有局部见证的临界点为 `p<b`，则不可能在高度 `p` 再产生同一个 `b` 的下一次 `RBInstance`。该定理不依赖任何 Lean 公理。

6. `RankBerkeley.model_of_upper_closed`

   若另外给出 `b<κ` 且 `ClosedHeight κ`，则得到 `RankSegmentZFJ` 和目标模型所需的临界点。这里的上方闭包是显式输入。

7. `RankBerkeley.inaccessible_limit`

   单个 rank Berkeley 给出 `InaccessibleLimit r b`，即不可达高度在 `b` 下方共尾。

8. `RankBerkeley.model_of_upper_inaccessible`

   若额外给出 `b<κ` 且 `RankInaccessible κ`，则得到该高度上的 `AdmitsGraph` 和 `RankSegmentZFJ`。它把条件消费层的假设降到上方不可达，但没有从单个 rank Berkeley 产生这个上方高度。
## 4. 不能直接复用的 Berkeley 不一致证明

`large-cardinal-research/berkeley/No-Berkeley.md` 证明的是 proto-Berkeley、BerkeleyCardinal 或 ClubBerkeley 的不一致。其两嵌入论证要求把有限参数、失败高度和共同限制固定下来。当前 rank Berkeley 只保证秩段 `V_β` 上的自嵌入，并不保证给定的 `b`、失败高度或一整个限制族被该嵌入固定。

因此不能做以下替换。

```text
rank Berkeley  ⇒  proto-Berkeley
```

也不能把 `No-Berkeley` 的定理直接套到 `S_RB`。这不是名称差异，而是量词对象从“任意传递集”变成“秩段 `V_β`”后的实质变化。

## 5. 当前路线的第一个失败命题

### 直接复用同一 rank Berkeley 的路线

从一次局部图得到的唯一严格信息是

```text
a < p < b ∧ SelfGraph(D,G,p).
```

若想把 `p` 当作下一次调用的高度，必须同时有 `b≤p`。这与 `p<b` 冲突。新定理 `RankBerkeley.direct_reuse_impossible` 把这个失败形式化了。它准确说明了为什么“取到一个局部临界点后再调用同一个 rank Berkeley”不是证明步骤。

### 目标模型构造路线

现有 `RankBerkeley.interpret` 的第一个未能由单个 `RankBerkeley` 推出的数学命题是

```text
RankBerkeley(b) → ∃ κ, b<κ ∧ ClosedHeight(κ).
```

等价地，需要在某个高秩段 `V_κ` 上得到所有 `RankAt κ D` 的 `NoCofinal` 或 `ImageClosed` 闭包。单个 rank Berkeley 的量词本身只在 `κ≥b` 给出局部图，没有给出这个高层的全量值域界。

已有替代结果如下。

* 两个 rank Berkeley 可以用高者的图在中间得到 `ClosedHeight`
* 一个 rank Berkeley 加显式 `RankInaccessible` 或 `ClosedHeight` 可以得到目标模型
* 单个 rank Berkeley 本身只能得到其下方共尾的不可达高度，不能把其中一个提升到 `b` 上方

## 6. 分档

### A. 当前定义下完成的严格证明

见第 3 节。特别是局部标准公式保持、下方不可达共尾和直接重复调用不可能均已编译。

### B. 已形式化但依赖额外假设

`Berkeley.closed_relative`、`Berkeley.inaccessible_relative`、`RankBerkeley.interpret`、`RankBerkeley.model_of_upper_inaccessible` 和 `RankBerkeley.model_of_upper_closed`。额外假设是上方 `ClosedHeight`，或等价的正则不可数和逐秩无满射条件。

### C. 数学上有路线但 Lean 尚未完成

1. 从标准 rank Berkeley 句子在任意非标准来源模型中提取 `Sat.InternalElem`
2. 在仅一个 rank Berkeley 下构造 `b` 以上的 `ClosedHeight`
3. 不使用参数固定的 proto-Berkeley 桥，直接把 `No-Berkeley` 的两嵌入论证改写为纯秩段量词

### D. 需要更强假设或当前路线不成立

1. 以同一个局部临界点作为下一次 rank Berkeley 高度的路线被 `direct_reuse_impossible` 排除
2. 用现有 Berkeley、proto-Berkeley 或 club-Berkeley 不一致定理直接排除当前 `RankBerkeley`，缺少未经证明的量词桥
3. `Scale.cannot_cover_index` 只排除特定反射尺度满足同一有界性，不是单个 rank Berkeley 的不一致定理

### E. 当前最小瓶颈

对当前模型消费层，最小瓶颈是给出

```text
RankBerkeley(b) → ∃ κ>b, ClosedHeight(κ)
```

或另一个同样强的 `ImageClosed` 收集引理。对直接不一致路线，最小瓶颈是一个只使用秩段自嵌入的两嵌入矛盾，或者严格证明 `RankBerkeley → ProtoBerkeley`。项目中没有这两个桥接定理。

## 7. 构建审计

新增文件

```text
D:\SHU\ReinhardtStudy\07_一致性研究\02_Lean库补充\prototype\RankBerkeleyAudit.lean
```

运行

```text
pwsh -NoProfile -ExecutionPolicy Bypass -File .\BuildAll.ps1
```

结果

```text
通过 153 个模块，714 条 #print axioms 输出，退出码 0。
```

本轮全量构建的独立输出目录是

```text
D:\SHU\ReinhardtStudy\07_一致性研究\04_验证与日志\audit-20261230-130139-145
```

随后单独重编译新增模块也通过，`direct_reuse_impossible` 不依赖任何 Lean 公理。其他新接口只有项目允许的 `propext`、`Classical.choice`、`Quot.sound` 元理论依赖。

## 8. 下一轮只攻击一个问题

下一轮最值得单独攻击的是

```text
ZF + ∃ b RankBerkeley(b) ⊢ ∃ κ (b<κ ∧ ClosedHeight(κ)) ？
```

应先尝试从 `RankBerkeley.lower_inaccessibles` 的共尾不可达族中，以最小化和纯替代构造一个严格高于 `b` 的 `NoCofinal` 高度。若第一步需要把一列局部图统一收集成一个集合，应立即把失败写成独立的“图像收集/统一闭包”命题，而不要把两个 rank Berkeley 的 `closed_above` 定理误用于单个来源。

## 9. 本轮增补审计（2026-12-30 13:04 +08:00）

本轮在 `prototype/RankBerkeleyAudit.lean` 中新增并验证了两个接口。

### `RankBerkeley.inaccessible_limit`

```text
RankBerkeley r b → InaccessibleLimit r b
```

这里的 `InaccessibleLimit` 是项目已有定义。它表示对每个 `a<b`，都存在
`a<κ<b` 且 `RankInaccessible κ`。这个结果只是把已有的下方不可达引理接口化，但它准确说明当前单个目标的无条件高度信息。它没有给出任何 `κ>b` 的高度。

### `RankBerkeley.model_of_upper_inaccessible`

在额外假设

```text
∃ κ, b<κ ∧ RankInaccessible κ
```

下，可以得到该 `κ` 上的 `AdmitsGraph` 和 `RankSegmentZFJ` 模型。由于
`RankInaccessible.closed`，这比显式要求 `ClosedHeight κ` 更原始，但仍然是额外输入。它没有从单个 `RankBerkeley b` 推出上方不可达高度。

### 方向性失败的精确记录

本轮曾尝试把 `RankBerkeley.lower_inaccessibles` 的见证直接送入
`RankBerkeley.admits`，但类型检查给出确定的方向冲突：

```text
lower_inaccessibles : a<κ<b
admits                : b<κ
```

因此不能从下方不可达族直接构造图模型，也不能由此调用 `least_graph_model`。这不是 Lean 表面问题，而是当前 `RankBerkeley` 量词的真实语义边界。该失败进一步把最小瓶颈收紧为

```text
RankBerkeley(b) → ∃ κ (b<κ ∧ RankInaccessible κ)
```

或更强的

```text
RankBerkeley(b) → ∃ κ (b<κ ∧ ClosedHeight κ).
```

### 最新构建

本轮运行

```text
pwsh -NoProfile -ExecutionPolicy Bypass -File .\BuildAll.ps1
```

结果为

```text
通过 153 个模块，714 条 #print axioms 输出，退出码 0。
```

独立审计目录为

```text
D:\SHU\ReinhardtStudy\07_一致性研究\04_验证与日志\audit-20261230-130139-145
```

新增 `RankBerkeley.inaccessible_limit`、`RankBerkeley.model_of_upper_inaccessible` 的公理输出均只含 `propext`、`Classical.choice`、`Quot.sound`。此前无公理的 `RankBerkeley.direct_reuse_impossible` 仍保持无公理依赖。

## 10. 更新后的最小数学问题

下一轮应只攻击下面的单个命题：

```text
ZF + ∃ b RankBerkeley(b)
⊢ ∃ κ (b<κ ∧ RankInaccessible κ) ？
```

若这一步无法从当前编码推出，应立即把“单个 rank Berkeley 只产生 `b` 下方不可达极限，无法产生上方不可达高度”作为独立障碍定理记录。若这一步能够完成，再用 `RankBerkeley.model_of_upper_inaccessible` 消费该高度，避免重复从 `ClosedHeight` 开始构造。





## 11. 文献交叉核对与方向判定

本轮核对了 Goldberg 的 rank Berkeley 定义和 2026 年的相关 ZF 形式化工作。

Goldberg 的公开版本将 rank Berkeley 定义为：对所有 `α<λ≤β`，存在

```text
j : V_β → V_β
```

满足 `α < crit(j) < λ`。这与本项目 `RankBerkeley` 的秩段量词方向一致。见
[Goldberg, *Measurable cardinals and choiceless axioms*, §2.2](https://arxiv.org/html/2106.05916v3)。该工作把 rank Berkeley 作为 ZF 中研究的第一阶大基数假设，并从中推出大量后果，而没有给出 `ZF` 下的不一致结论。

Goldberg 的后续问题列表仍把 rank Berkeley 以上的结构作为开放研究对象。最新的 ZF 形式化工作
[Atomicity of the ω-club filter on countable subsets from a rank Berkeley cardinal](https://hexagonmath.org/pdf/2612.08428v1)
明确说明其结果不主张 rank Berkeley 与 ZF 相容，也不解决该一致性问题。

因此，本项目当前的第二个结论应表述为：

```text
当前 rank Berkeley 不一致方向不可行。
```

这里的“不可行”有严格范围。它不是证明 `ZF + ∃RankBerkeley` 相容，也不是证明不一致性在数学上永远无法得到。它表示当前编码没有通向 `ZF ⊢ ¬∃RankBerkeley` 的已知桥，现有 Berkeley 两嵌入反证需要更强的任意传递集量词，单个秩段见证只得到 `InaccessibleLimit b`，而目标模型路线需要尚未得到的 `b` 以上不可达或 `ClosedHeight`。

## 12. 最终二分结论

### 结论一：不一致证明

本轮没有完成。当前没有任何 Lean 定理证明

```text
ZF ⊢ ¬ ∃ b, RankBerkeley b.
```

### 结论二：当前方向不可行

本轮完成了严格的方向判定。依据包括：

1. `RankBerkeley.direct_reuse_impossible` 排除了用局部临界点递归调用同一 rank Berkeley 的直接路线。
2. `RankBerkeley.inaccessible_limit` 只给出 `b` 下方不可达高度共尾。
3. `RankBerkeley.model_of_upper_inaccessible` 显示模型消费至少需要显式的上方不可达高度，当前假设没有提供它。
4. `RankBerkeley → ProtoBerkeley`、秩段两嵌入矛盾以及统一图像闭包均没有桥接定理。
5. 文献中的 rank Berkeley 仍作为开放一致性强度假设研究，现有 ZF 结果没有给出其不一致证明。

因此，继续沿着“仅凭当前单个 `RankBerkeley` 复用 No-Berkeley 证明并推出 ZF 矛盾”的路线，不应再视为可行的短期形式化目标。下一步若继续研究，应改成独立的上层数学问题，例如建立 `RankBerkeley → ProtoBerkeley` 的真正桥，或研究 rank Berkeley 的一致性模型，而不是继续拼接现有 Berkeley 反证。

## 13. 本地研究库的独立交叉检查

`D:\SHU\large-cardinal-research\README.md` 明确把 rank Berkeley 标记为开放问题。其 `research-notes\Rank-Berkeley-Mahlo.md` 在 ZF 中证明任意高的弱 Mahlo 基数存在，同时保留“rank Berkeley 假设的存在性仍未解决”。该结论与本项目的 `InaccessibleLimit b` 方向一致，也说明当前可得到丰富的正向反射后果，但没有通向 `ZF` 矛盾的现成桥。

本地研究库还明确记录：普通 Berkeley 的不一致证明需要任意传递集上的自嵌入，rank Berkeley 只检查 `V_β`，两者之间不能直接替换。这个语义边界与 `RankBerkeleyAudit.lean` 的 `local_standard_witness` 和 `direct_reuse_impossible` 相互独立地给出同一结论。
