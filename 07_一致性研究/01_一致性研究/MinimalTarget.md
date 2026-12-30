# 目标模型的秩段归约和不可达高度的障碍

2026-12-30 03:14。对 $T$ 为 **1 档结构归约**。这是从给定目标模型削减集合域的定理。加强目标本身包含 $T$，其遗忘方向不计作独立来源。没有给它另记 2 或 3 档。

## 结论

若一阶 $T$ 相容，则它有一个模型，满足以下所有条件。

* 高于临界点 $\kappa$ 的最小不动序数 $b$ 等于内部临界轨道的上确界 $\kappa_\omega(j)$。
* $b$ 是模型内唯一的 rank Berkeley。它是由内部 $\omega$ 序列共尾的奇异不可数基数，又是该模型全部不可达基数的上确界。
* 该模型中没有任何不可达高度 $\delta$ 允许 $V_\delta$ 上的非平凡集合初等图。

使用项目的 [rank Berkeley 编码](InternalElementarity.md) 和[无选择不可达](InaccessibleSource.md)。证明与 [Goldberg–Schlutzenberg 定理 6.1–6.3 及推论 6.4](https://arxiv.org/pdf/2006.01103#page=31) 的最小化方法相关。这里不取外部模型之间的下降链，也未形式化二阶类域的满足关系。

## 推导

1. [CriticalHeight](../02_Lean库补充/prototype/CriticalHeight.lean) 给出临界点 $\kappa$ 的不可达性。$V_\kappa$ 中每个元素被固定，若从这里的一个集合 $a$ 向 $\kappa$ 有共尾图，转移到 $j(\kappa)$ 后，$a$ 及全部输入输出均固定，因而由 $\kappa$ 严格控制其像，反射即矛盾。
2. 取高于 $\kappa$ 的首个不动序数 $b$，已知它是 [rank Berkeley](TargetToBerkeley.md)。在内部 $\omega$ 上收集 $t(n)=j^n(\kappa)$，每一项都在 $b$ 下。$u=\bigcup\mathrm{ran}(t)$ 为不动序数，因为 $j$ 固定内部 $\omega$ 的所有元素，值域的像是逐点平移。$u\subseteq b$ 且 $\kappa\subseteq u$。若 $u<b$，首个固定点间隙推出 $u<\kappa$，矛盾。故 $u=b$，严格递增的轨道共尾。[LimitInaccessibles](../02_Lean库补充/prototype/LimitInaccessibles.lean) 由初等性转移不可达性，得 $b$ 为不可达的极限。这两步对任意目标模型有效。
3. 令 $P(\delta)$ 表示 $\delta$ 不可达，且在 $V_\delta$ 上有 SelfGraph。若不存在这样的高度，保留原模型。否则由内部纯分离及基础取满足 $P$ 的最小序数 $\delta$。按不可达秩段证明，选用该图的有效部分作为新的 $j$，得到 $V_\delta$ 上满足所有目标公理的模型。该 $j$ 可能不同于原嵌入。
4. 若此秩段中又有 $P(\alpha)$，其序数必有 $\alpha<\delta$。在极限秩域内，传递性与对子集的封闭保证秩层表向上绝对。外域的任意小域序数值函数图可按定义域和高度修剪，得到秩段内的等值图，所以内部无共尾性向上保持，得外部不可达性。另由配对和有序对封闭，将内部栈、关系族、同步图逐个验证为外部见证。因而外域也有 $P(\alpha)$，违背最小性。见 [StackAbsolute](../02_Lean库补充/prototype/StackAbsolute.lean)、[SelfGraphAbsolute](../02_Lean库补充/prototype/SelfGraphAbsolute.lean)、[MinimalHeight](../02_Lean库补充/prototype/MinimalHeight.lean)。这里提升的是特定图的集合见证，绝未把内部的 rank Berkeley 全高度量词转移到外部。
5. 在所得模型中，若 $b$ 上方还有不可达，$b$ 立即给出对应的图，与无 $P$ 矛盾。若有两个不同 rank Berkeley，[双基数论证](TwoRankBerkeley.md) 产生一个高于较小者的不可达与所需的图，也矛盾。故 $b$ 唯一。由 $b$ 奇异且为不可达的极限，得所有不可达都在其下。

见 [NormalizeTarget](../02_Lean库补充/prototype/NormalizeTarget.lean) 的 ModelOfZFJ.normalize、min_last_limit 和 Berkeley.normalize，以及 [03:12 编译](../04_验证与日志/runs/20261230-031231-929-NormalizeTarget-4.36.0.log)。由完备性取给定模型，做上述变换并由可靠性回到一致性。不能据此断言每个给定 $T$ 模型都具有唯一性，更不能在原给定集合域总是恢复上方不可达。改变模型的反向解释仍未排除。

## 最小新问题

尝试把单个 rank Berkeley 与不带含函数替代、但有临界点上方不动序数的中间理论相互解释，检验两条来源的缺口能否精确落在扩展语言替代上。
