# 纯集合语言的嵌套秩段解释

2026-12-30　首次构建见 [00:28 日志](../04_验证与日志/runs/20261230-002806-072-NestedConsistency-4.36.0.log)。这是已检查的条件式，不含关于前提相容性的断言。

## 定理

设 $T$ 是 [目标规格](TargetTheory.md) 的扩展语言集合论，初等性限纯语言，分离和替代允许任意有限参数及任意深度的 $j$。设 $Z$ 为外延、空集、配对、并、幂、无穷、基础及全部纯分离。来源 $S_{\rm nest}(Z)$ 的语言只有逻辑等号和 $\in$。Lean 已检查
$$
\operatorname{Con}_{\rm Hilbert}(S_{\rm nest}(Z))\ \Longrightarrow\
\operatorname{Con}_{\rm Hilbert}(T).
$$
将 $Z$ 加强为 ZF 也有此蕴含。声明是 [Nested.relative、Nested.relative_ZF](../02_Lean库补充/prototype/NestedConsistency.lean)。这比先验要求外层替代少一个来源模式。没有从 Z、ZF、$S_2$ 或 $I_0$ 推出左侧。

## 来源的每一条句子

在基础理论外，对下列测试的每个有限列表 $L$，加入 $\exists\delta,D,t,\kappa,B,H,G\,\bigwedge L$。七个变量的语义顺序按下表，代码用 de Bruijn 栈和存在闭包，量词名称互异。不同列表可有不同见证。同一个列表内的所有测试必须共享这七个对象。

1. $\delta$ 是序数，任意两个较小序数在 $\delta$ 内有严格共同上界。$t$ 是其以下层级的单值表。每个 $\alpha<\delta$ 都有唯一层 $V_\alpha$，且
   $x\in V_\alpha\leftrightarrow\exists\beta<\alpha\,(x\subseteq V_\beta)$。顶层 $D$ 以 $\delta$ 作指标满足同一递归。这一式在零、后继、极限分别给空集、幂集、并。给出表的存在是来源的一部分，在无替代的外层没有自动构造超长递归表。
2. $\kappa\in\delta\cap D$，表在 $\kappa$ 的值为 $B$，且 $B$ 含一个归纳集。
3. $H$、$G$ 分别在 $D$、$B$ 上用 Kuratowski 有序对给出总、单值、值仍在域内的关系。测试只读域内关系，域外项可用分离去掉。解出的函数称 $h,g$。
4. $h$ 在 $D$ 内固定 $\kappa$ 的所有成员，$\kappa\in h(\kappa)$，并有序数性。$g$ 在 $B$ 内有同型的临界点见证。它们都是集合结构里的论断。
5. 对每个标准纯公式 $p$ 各有高、低两种测试，表达在本域上的 $\forall\bar x\,[p(f\bar x)\leftrightarrow p(\bar x)]$。所有函数求值通过 [GraphInterpretation](../02_Lean库补充/prototype/GraphInterpretation.lean) 展开为纯集合公式。该测试无任何含函数符号的分离或替代前提。

更通常的强假设可取 ZF 加“存在极限 $\delta$、集合初等 $h:V_\delta\to V_\delta$，临界点 $\kappa<\delta$，且 $V_\kappa$ 上另有一个带临界点的纯初等集合自嵌入 $g$，$V_\kappa$ 含归纳集”。内部集合满足谓词量化全部内部公式码时，对每个外部标准公式逐条展开即给上述有限测试。这个从单个内码句到外部模式的说明是纸面解释，Lean 本体直接使用明列的纯语言有限测试，未把非标准模型中标准实例和所有内码等同。

## 模型构造

1. [YBridge](../02_Lean库补充/prototype/YBridge.lean) 的完备性先给来源的某个一阶模型。[JCompact](../02_Lean库补充/prototype/JCompact.lean) 的 finite_support 对 Hilbert 树六种构造归纳。用同一个输入上七个一元函数的值命名七元组，任何有限命名要求可由相应存在句满足。紧致性再给一个模型与同一七元组实现全部标准测试。新模型无需等于原模型。此处没有拼接不同有限测试的嵌入图。
2. [RankClosure](../02_Lean库补充/prototype/RankClosure.lean) 给 $D$ 的传递性、对成员子集的闭包、配对、并及幂集闭包、七条核心公理。有序对与图条目在该传递域上绝对。[RankRestriction](../02_Lean库补充/prototype/RankRestriction.lean) 在 $\mathcal P(\mathcal P(\kappa\cup B))$ 上分离出 $t\restriction\kappa$ 的有效图，使得这一段确实在 $D$ 内。没有假设整张 $t$ 在 $D$ 中。
3. 将 $G$ 只在 $D\setminus B$ 上补为恒等，供 $D$ 内分离时求值。高、低两种单函数分离各自由外层纯分离和有界图公式消去得到。不声称这一补值函数初等。其在 $B$ 的限制等于从 $G$ 解出的函数。
4. [RankTower](../02_Lean库补充/prototype/RankTower.lean) 只需在 $\kappa$ 上分离不固定层。若存在最小坏层，较低层及其元素均固定，$h$ 所移的表和原表在这个初段一致。该层的定义和每个元素的子集界迫使其也固定。故 $B$ 的元素逐点固定。像表在 $\kappa$ 的值为 $B$，于是 $B\in h(B)$。每个 $X\subseteq B$ 都属于 $h(B)$，若又有 $h(X)=X$，纯成员反射给 $X\in B$。这从临界秩导出了 [Cut 的关键条件](CutConstruction.md)。
5. 对任意低层 $j$ 公式在 $a\in B$ 上的唯一输出，在 $D$ 上经相对化和分离得到图 $c\subseteq\mathcal P(\mathcal P(B))$ 与值域 $Y\subseteq B$。[fixed_range](../02_Lean库补充/prototype/FixedImage.lean) 将单值性、条目及值域的纯公式转移给 $h(c)$。逐点比较得 $h(Y)=Y$，于是 $Y\in B$。[CutReplacement](../02_Lean库补充/prototype/CutReplacement.lean) 处理任意参数的全模式。这一步没有以 $h$ 作用于带 $g$ 的公式，也未要求 $h$ 与 $g$ 交换。
6. 目标论域恰为来源模型中 $B$ 的成员，关系为其成员关系的限制，$j$ 为低图 $G$ 解出的函数。[NestedStructure](../02_Lean库补充/prototype/NestedStructure.lean) 显式消去双重子类型。[Stage.model](../02_Lean库补充/prototype/NestedEmbedding.lean) 传下七条核心公理、全分离、全替代，采用低图的纯初等性与临界点，进一步证明模型内基数性和非平凡性。最后用 Hilbert 可靠性排除假式推导。

## 强度边界

本路线的增量是把替代所需的闭包由另一张图的临界性导出，并将前提完全化为集合语言。没有低图就没有目标函数。没有高图就失去本证明中的值域固定。$S_2$ 的单一自嵌入只能给出已有的临界轨道上确界片段，它并未提供自身临界秩上的第二张图。两张图的临界点、两种域、两次紧致性涉及的模型和真实宇宙不能合并。即使取实际传递来源，得到的也是指定秩段及其函数满足全部一阶句子，绝无外部真类 $V\to V$ 的结论。
