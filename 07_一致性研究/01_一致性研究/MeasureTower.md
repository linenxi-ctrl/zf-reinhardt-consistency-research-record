# 路线 E　相容正规超滤子塔

2026-12-30 01:59 更新。**3 档双向等一致性，限本页定义的相容超滤子塔理论。** 目标 $T=T_{\rm set}^j$ 见 [目标规格](TargetTheory.md)。[TowerEquivalence](../02_Lean库补充/prototype/TowerEquivalence.lean) 已证明
$
  \mathrm{Con}(S_{\rm tower})\ \longleftrightarrow\ \mathrm{Con}(T).
$
[两次往返](../02_Lean库补充/prototype/TowerRecovery.lean) 分别恢复原来的 $U$ 和原来的 $j$。没有给出任何一侧的无条件相容性，也不能把这里的塔和任一单个 rank Berkeley、两个 rank Berkeley、普通可测基数或文献的单层滤子等同。[独立构建](../04_验证与日志/audit-20261230-015416-708/summary.log) 已通过。

## 纯测度侧的理论

用有等号的语言 $\{\in,U\}$，$U$ 是一元函数，$U(X)$ 是集合。$S_{\rm tower}$ 取七条核心、含 $U$ 的全部带参分离和替代，以及以下条件。以下的所有“几乎处处”均指模型内部的集合事件。$\mathcal P(X)$ 的元素记为 $H$。

1. 对每个集合 $X$，$U(X)$ 是 $\mathcal P(X)$ 上的真超滤子。对 $x\in X$，事件 $x\in H$ 属于 $U(X)$。若每个 $x\in X$ 对应一个大集 $A_x$，则 $\{H\subseteq X:\forall x\in H\ (H\in A_x)\}$ 也是大集。这是正规性。允许 $X=\varnothing$ 上的主滤子。
2. 若 $X\subseteq Y$，把 $H\subseteq Y$ 送到 $H\cap X$ 所得推前是 $U(X)$。至少有一个 $X$ 满足 $\{H:H\ne X\}\in U(X)$。细性使这等价于至少一层非主。
3. 任给 $a$，有 $\lambda$ 和 $D=V_\lambda$ 使 $a\in D$，且 $U(D)$ 集中在这些 $H\subseteq D$ 上，即存在从 $(D,\in)$ 到 $(H,\in)$ 的成员关系同构。称这样的 $D$ 为合格层。同构是集合图，不要求它初等，也不指定它保持任何目标公理。

来源的两个构件可分别核对 [Burke 的正规滤子塔与投影](https://arxiv.org/pdf/math/9503209#page=3) 及 [Goldberg–Schlutzenberg §4.3 定义 4.10](https://arxiv.org/pdf/2006.01103#page=21)。后者在偶高度使用 rank-Jónsson、细性、正规性，并显式要求初等子结构。这里把投影扩至所有集合，要求共尾多个秩段的传递坍缩回到同一秩段，只要求成员结构同构。本项目将这两种条件组合成一个一阶类函数理论，未将该组合冒称为文献中已命名的公理。它无 $j$ 符号，无目标满足谓词或一致性断言。局部同构不预设彼此相容或非平凡。组合本身的相容性未知。

## 从测度到同一个类函数

在任意来源模型内，对合格层 $D$，令 $i_H:D\cong H$ 为逆坍缩。这样的函数在大集上存在，其值唯一。若两张集合图在同一 $H$ 上给出传递坍缩，按基础取 $H$ 中像不一致的成员极小点。它在 $H$ 中的所有前驱的像相同，两边的值由这些像组成，外延导致矛盾。这是模型内部的基础和分离论证，未假定模型在外部良基。

对每个 $x\in D$，$i_H(x)\in H$。若对每个 $y\in D$，$i_H(x)=y$ 的事件都不大，则其补事件均大。对这些补事件做正规对角交，再交同构存在的事件，某个 $H$ 既含输出 $y=i_H(x)$，又禁止此值，矛盾。超滤子与真性给出唯一的常值，记为 $j_D(x)$。所有事件由集合参数统一定义，无需选择同构图或任意见证序列。

若 $D\subseteq E$ 都合格，取 $U(E)$ 大的 $K$，使 $K$ 和 $K\cap D$ 同时具有指定坍缩。$K\cap D$ 在 $K$ 内向下封闭，因为 $D$ 传递。故 $K$ 的坍缩限制到 $K\cap D$ 的像是传递的。由上面的唯一性，该限制就是到 $D$ 的坍缩。两个逆坍缩在 $D$ 上相同。把低层常值事件沿投影拉回，与高层事件相交，就有 $j_E(x)=j_D(x)$。任意两层都能放进同一个更高层，故
$$
 j(x)=y\quad\Longleftrightarrow\quad
 \exists D\ (D\text{ 合格}\land x\in D\land
      \{H\subseteq D:i_H(x)=y\}\in U(D))
$$
是总单值的无参数定义，且 $j[D]\subseteq D$。所有含 $j$ 的公式可逐项展开为含 $U$ 的公式，量词域不变。扩展语言分离与替代因此成立，纯核心沿用原结构。

## 初等性

**局部步骤。** 对每一个固定的纯公式 $\varphi$，$U(D)$ 大多数 $H$ 对所有 $H$ 中的有限参数满足 $\varphi^H\leftrightarrow\varphi^D$。原子显然，布尔运算用有限交。考虑 $\exists v\,\psi(v,\vec x)$。对每个固定 $\vec x\in D^n$，若 $D$ 内存在见证，则由细性，含某个见证的事件大。若无见证，蕴涵式自动成立。先将所有参数中的最后一个对角化，继而逐个向前对角化，得到对每个 $\vec x\in H^n$ 同时成立的大集。这里用的是由公式唯一给出的事件集合，逐元组证明其为大，不组成见证函数。再同 $\psi$ 的归纳事件相交，得到两个方向。全称按否定存在处理。对每个标准公式和参数，交上同构事件与有限多个常值事件，即得 $j_D$ 的纯初等性。无需对所有内部公式码取一次无穷交。

**全域步骤。** 只用合格层共尾，不能由局部初等性直接断言并映射初等。先证明若 $D$ 合格，则 $j(D)=D$。取含 $D$ 为元素的合格层 $E$，在上一节的相容事件上加 $i_K(D)=j(D)$。于是对 $y\in K$，
$$
 y\in j(D)\quad\Longleftrightarrow\quad i_K^{-1}(y)\in D
 \quad\Longleftrightarrow\quad y\in K\cap D .
$$
对任意 $y\in E$ 可再交含 $y$ 的大集，$D,j(D)\subseteq E$，外延即证。

给定标准公式和参数，选合格层 $D_0$ 含全部参数。依量词深度向上选有限多层 $D_1,\ldots,D_m$。在第 $s$ 层把该深度各存在子公式的所有 $D_s$ 参数的真见证，以及各全称子公式的所有反例，分别用收集公理取统一集合界。选 $D_{s+1}$ 含这些界和 $D_s$。收集由 ZF 替代、每个集合有秩及最小见证层推出。对零参数也可固定一个界。将每一层的量词限制到下一层。从最深处归纳，得到有界化后的公式与原公式在 $D_0$ 上等值。所有界都由 $j$ 固定，故有界式可在包含这些界及参数的更高合格层中用局部初等性转移。传递性保证有界式绝对。这给全域的纯语言初等性。没有用所有固定点形成闭类的错误断言，也没有用带 $j$ 的初等性。

**非平凡与临界点。** 若 $j$ 恒等，对任一合格 $D$，把 $i_H(x)=x$ 的大集作正规对角交。几乎处处 $i_H$ 固定每个 $x\in H$，而且 $i_H:D\to H$ 是双射。因 $i_H(i_H(u))=i_H(u)$ 且单射，得对每个 $u\in D$ 有 $i_H(u)=u$。这迫使 $H=D$ 几乎处处。由投影每一层都主，矛盾。若所有序数固定，在包含某个移动点的秩层的表上分离出首个坏层。由层递归唯一性及较低层逐点固定，该层及其所有元素固定，矛盾。用含 $j$ 的分离在一个已移动序数及以下取最小移动序数 $\kappa$，保持成员排除 $j(\kappa)<\kappa$。由纯初等性转移较小序数到 $\kappa$ 的假想满射得到模型内基数性。

## 从目标到测度

给定任意目标模型，定义 $s_X=j\mathbin{“}X$ 及
$$
 U_j(X)=\{A\subseteq\mathcal P(X):s_X\in j(A)\}.
$$
含 $j$ 的替代给出 $s_X$，分离给出唯一 $U_j(X)$。纯初等性给 $s_X\subseteq j(X)$、幂集及布尔运算的保持，故为真超滤子。$x\in X$ 蕴涵 $j(x)\in s_X$，给出细性。若 $A_x$ 全大，对角交的像在 $s_X$ 上只需核实 $y\in s_X$，写 $y=j(x)$ 即可。若 $X\subseteq Y$，由成员保持有 $s_Y\cap j(X)=s_X$，故投影正确。$X=\kappa$ 时 $s_X=\kappa\ne j(\kappa)$，排除全主。

任给 $a$，由 ZF 取包含它的秩层。将该层高度的后继 $\alpha$ 沿 $j$ 在内部 $\omega$ 上迭代，令 $\lambda$ 是轨道的并。由序数比较和含 $j$ 的分离，$j$ 不减小序数。$\omega$ 及每个内部自然数固定，取像后轨道移一项，故 $j(\lambda)=\lambda$。层级唯一性给 $j(D)=D$，其中 $D=V_\lambda$ 包含 $a$。$s_D$ 是 $D$ 的子集，$j\upharpoonright D$ 的集合图是 $D$ 到 $s_D$ 的成员同构。由纯语言转移，$U_j(D)$ 对所需同构事件赋值一。对 $U_j$ 的定义展开，所有含 $U$ 的分离和替代均从同一个 $j$ 的模式取得。此论证允许来源内部自然数非标准，不能用外部可数迭代取代内部递归。

## 证明系统与审计点

两个模型变换保留原域及原成员关系，使用一阶类函数语言各自的一组扩展模式。两个方向均已逐向用 [YBridge](../02_Lean库补充/prototype/YBridge.lean) 从一阶语法相容性取模型，再由变换所得模型排除假式推导。此对来源的结论不构成双 rank Berkeley 的反向解释。[正向](../02_Lean库补充/prototype/TowerForward.lean) 与 [反向](../02_Lean库补充/prototype/TowerEquivalence.lean) 均由 Lean 4.36.0 通过。上述局部初等性加有限多层有界化是纸面论证。代码直接证明下面的全域公式归纳，不假设局部到全域的提升规则。

## Lean 证明的具体路径

[FineMeasure](../02_Lean库补充/prototype/FineMeasure.lean) 的 Large 是被某个内部大集蕴含。它允许写外部性质以便作元归纳。超滤二分只对编码集合可用，[NormalValue](../02_Lean库补充/prototype/NormalValue.lean) 的 split 和 diag 用真实分离为给定公式形成事件及关系族。源 [MeasureFormulas](../02_Lean库补充/prototype/MeasureFormulas.lean) 只有核心、全扩展语言的分离和替代、塔闭句。投影写成低层大集拉回仍大，与推前相等由真性、二分和上闭等价。每对图的坍缩相容在 [CollapseGraph](../02_Lean库补充/prototype/CollapseGraph.lean) 用一个内部差异集合的成员极小点证明。由 [TowerFunction](../02_Lean库补充/prototype/TowerFunction.lean) 得同一函数和非平凡性。

对任意 $D$ 合格及纯公式 $p$，存在界 $B$，使对所有合格 $T'\supseteq B$，$U(T')$ 几乎处处有
$$
   \forall\vec x\in D^n\quad p(\vec x)\ \longleftrightarrow\ p(i_H(\vec x)).
$$
两边都在整个模型评价。为避免在 Lean 中选择依赖样本的图，实际用 Linked 表示逐坐标对应。原子由成员同构得出，布尔式取共同上界并作有限交。存在步在 $D$ 的参数上作 [元组收集](../02_Lean库补充/prototype/TupleCollection.lean)，把见证界和 $D$ 同时放进合格层 $E$。由投影，几乎所有高样本的逆坍缩都把 $D,E$ 分别双射到与样本的交。正向取 $E$ 内见证，应用归纳。反向的参数都在 $H\cap D$，由 [正规对角交](../02_Lean库补充/prototype/TupleNormal.lean) 可取 $H\cap E$ 的见证，再由截面满性取 $E$ 内原像，归纳回到原公式。最后只交上给定有限参数的常值事件。见 [TowerTruth](../02_Lean库补充/prototype/TowerTruth.lean)。这种证明不需要同时反射所有公式的高度。

两个定义都是不带参数的二元公式。[DefinedClass](../02_Lean库补充/prototype/DefinedClass.lean) 对任意赋值证明公式逐项展开保真。临界点从 [MovedOrdinal](../02_Lean库补充/prototype/MovedOrdinal.lean) 得到，无外加大基数前提。反向从 [FixedRanks](../02_Lean库补充/prototype/FixedRanks.lean) 得固定层共尾，[DerivedSeed](../02_Lean库补充/prototype/DerivedSeed.lean)、[SeedMeasure](../02_Lean库补充/prototype/SeedMeasure.lean)、[SeedProjection](../02_Lean库补充/prototype/SeedProjection.lean)、[SeedCopies](../02_Lean库补充/prototype/SeedCopies.lean) 分别建立总函数、测度、投影非主和秩层副本。源与目标共用一个单函数签名，两侧额外闭句不同。UF 侧 Lean 内部的 A.j 表示该签名的唯一字段，语义为 $U$。不要求这个字段初等。

## 两次往返

* $j\mapsto U_j\mapsto k$。对每个 $x$ 找一个包含它的固定秩层 $D$。检验 $i_H(x)=j(x)$ 的事件在取像后命中 $s_D$，因为 $j\upharpoonright D$ 正是 $s_D$ 的逆坍缩，送 $j(x)$ 到 $j(j(x))$。常值唯一给 $k(x)=j(x)$。见 [SeedRecovery](../02_Lean库补充/prototype/SeedRecovery.lean)。
* $U\mapsto j\mapsto U_j$。对任意 $X,B$ 取含 $X,B,s_X$ 的高合格层。由两次正规对角交，对几乎所有高样本 $H$，每个 $x\in X\cap H$ 的逆坍缩值属于 $s_X$，反过来每个 $s_X\cap H$ 的元素有原像落在 $X\cap H$。细性保证 $s_X\in H$，于是 $\pi_H(s_X)=X\cap H$。再交 $i_H(B)=j(B)$ 的大集，便有 $X\cap H\in B$ 当且仅当 $s_X\in j(B)$。由投影、超滤二分和上闭恢复原来的每个大集。详见 [SeedSection](../02_Lean库补充/prototype/SeedSection.lean)、[TowerRecovery](../02_Lean库补充/prototype/TowerRecovery.lean)。

两个结论的原始工具输出见 [等一致性日志](../04_验证与日志/runs/20261230-015504-736-TowerEquivalence-4.36.0.log) 和 [往返日志](../04_验证与日志/runs/20261230-015507-134-TowerRecovery-4.36.0.log)。所有顶层公理依赖为 propext、Classical.choice、Quot.sound。类比任何“读回”都需要重证相应的种子等式与投影关系。未使用已撤回的 Round69 结论。

**评价。** 3 档由两边明确的定义和模型解释给出。其意义是把一阶目标刻画为一个可核验的测度塔断言，未解决其相容性，亦未用既有大基数名称宣称外部相对强度的新上下界。若要求独立的已命名大基数作为比较对象，仍以 [单向 2 档](InaccessibleSource.md) 为准。下一最小组件为削弱秩层副本要求，尝试从序数上的次序型和沿投影的集合关系选择推出该条件。
