# 一个 rank Berkeley 与上方的无选择不可达高度

2026-12-30 01:30，中国标准时间。**编码版 2 档单向条件结果**。以下陈述的精确一阶来源见 [InaccessibleSource](../02_Lean库补充/prototype/InaccessibleSource.lean)。不采用 AC、DC，不对来源相容性作断言。标准 rank Berkeley 句子到 SelfGraph 的非标准模型保真仍待审计。

$$
 {\rm Con}(S_{\rm 2RB})\ \Longrightarrow\
 {\rm Con}(S_{\rm RBI})\ \Longrightarrow\
 {\rm Con}(T_{\rm set}^j).
$$

第一箭头是 RJ.Berkeley.two_to_inaccessible，第二箭头是 RJ.Berkeley.inaccessible_relative。RJ.Berkeley.inaccessible_model 同时保留来源模型、$b,k,V_k$、层级表、低图、同一 $j$ 和小于 $b$ 的临界点。[01:21 检查日志](../04_验证与日志/runs/20261230-012120-065-InaccessibleSource-4.36.0.log) 给出准确命令、哈希、类型、退出码 0 及公理输出。顶层只有 propext、Classical.choice、Quot.sound，均属元理论。

## 来源与量词

$S_{\rm RBI}$ 是 ZF 加存在 $b<k$，其中 $b$ 是 [Goldberg §2.2](https://arxiv.org/pdf/2106.05916#page=5) 意义的 rank Berkeley，$k$ 是正则不可数基数，且对每个 $i<k$ 都没有从 $V_i$ 到 $k$ 的满射。后一个定义参见 [Inaccessible Cardinals without Choice，第 27 页](https://www.winterschool.eu/files/1509-Inaccessible_cardinals_without_choice2122420931.pdf#page=27) 有关 honestly inaccessible 的等价刻画。两条分别是秩段初等嵌入条件及低秩集合到序数的大小限制。来源不指定目标语言或替代实例。这里消去了较高的 rank Berkeley，未证明这个消去对应严格的一致性强度下降。嵌入使用 [有限关系族编码](InternalElementarity.md)，普通内部公式码和该编码之间的逐项 Lean 保真仍需另核。

## 不选纤维代表的证明

设 $k$ 正则，且 $g:a\to k$ 的值无严格上界。取 $C=\operatorname{ran}(g)$。在 $i<k$ 处，取 $C$ 中严格超过所有已取值的最小序数 $t(i)$。先前的 $t\upharpoonright i$ 由正则性有严格界，$C$ 共尾给出可用元素。基础和序数比较给出唯一最小元。内部递归用替代只收集唯一值，处理非标准来源时同样成立。见 [RegularExtraction](../02_Lean库补充/prototype/RegularExtraction.lean) 和 [RecursionGraph](../02_Lean库补充/prototype/RecursionGraph.lean)。

$f(x)$ 等于满足 $g(x)=t(i)$ 的唯一下标 $i$，若没有就统一取固定 $e<k$。对每个 $i$，$t(i)\in C$ 给出一个原像，故 $f$ 满射。这里没有选出一列原像。见 [OrdRegular.to_surjection](../02_Lean库补充/prototype/CofinalSurjection.lean)。对 $a\subseteq V_i$，将 $g$ 在其余点补为 $e$ 再应用这一结论，得低秩定义域无共尾图。反向，ClosedHeight 排除较小序数定义域上的共尾图和 $V_i$ 定义域上的满射。含较小归纳序数时两种条件等价。见 [RankRegular](../02_Lean库补充/prototype/RankRegular.lean)。RBInaccessible.iff_models 给的是两个理论在同一个纯结构中的满足等价。

另有文献用 $\Theta(V_{\gamma+1})<k$，参见 [Adkisson 等，第 4 页](https://www.math.ucla.edu/~adkisson/Ultrafilters%20above%20Choiceless%20LCs.pdf#page=4)。若约定 $\Theta(X)$ 是最小不可由 $X$ 满射到的非零序数，则对极限 $k$，上述所有秩层无满射条件也排除 $\Theta(V_{\gamma+1})=k$。否则用 $V_{\gamma+1}$ 上预良序的序型编码每个非零 $i<k$，给非编码对象赋零，关系集合的幂集仍有低于 $k$ 的秩，违背无满射。逆向把任一 $V_i$ 上的满射延到较大后继秩段即可。此处只给纸面说明，Lean 主证明直接采用无满射版本。

## 到目标

在 $V_k$ 上使用 $b$ 的一次量词实例。所得集合图给出纯公式初等性和临界点。来源中把含 $j$ 公式改为该图的相对化，输出的最小层由替代成图，低秩无共尾性给值域统一秩界。其余公理和 Hilbert 可靠性、Henkin 完备性接法见 [双基数证明](TwoRankBerkeley.md)。不需要在 $k$ 再找一张高图。$V_k$ 是来源模型内部的秩域，目标是一阶全部标准公理。没有构造外部真类自嵌入。

**档位边界。** 未从 $T_{\rm set}^j$ 构造出一个 rank Berkeley 上方的这种不可达高度，故不能记为该自然来源的 3 档。最小后续组件是判定能否绕开逐个小集合的正则性需求，例如改用相容测度的全域解释。单个 rank Berkeley 本身仍未给出该桥。
