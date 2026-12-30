# 一个 rank Berkeley 的下界校准

2026-12-30 02:38。**1 档必要条件**，与 [2 档上界](InaccessibleSource.md) 合用，已核验
$$
 \operatorname{Con}(S_{\rm 2RB})\Longrightarrow
 \operatorname{Con}(S_{\rm RBI})\Longrightarrow
 \operatorname{Con}(T)\Longrightarrow
 \operatorname{Con}(S_{\rm RB}).
$$
$S_{\rm RB}$ 只有一个 rank Berkeley 存在断言加 ZF，使用和上方两条箭头完全相同的内部关系族编码。[TargetBerkeley](../02_Lean库补充/prototype/TargetBerkeley.lean) 的 Berkeley.target_to_single 及其 [02:38 日志](../04_验证与日志/runs/20261230-023806-870-TargetBerkeley-4.36.0.log) 给出最右箭头。从结论的方向看，单个 rank Berkeley 仍然只有必要性，不能报为自然来源到目标的 2 档结果。要取得该来源的 3 档，仍须从单个 rank Berkeley 构造目标。没有假设任何一侧相容。

## 证明

采用 [Goldberg–Schlutzenberg 定理 6.1](https://arxiv.org/pdf/2006.01103#page=30) 的最小反例方法。相关结论也见 [Goldberg 命题 2.1](https://arxiv.org/pdf/2106.05916#page=5)。这里用最小不动序数，并直接构造关系族，处理来源模型可能不标准的情形。

1. 令 $k$ 为临界点。由 [固定序数共尾](../02_Lean库补充/prototype/FixedRanks.lean) 和含函数分离，取 $b$ 为 $k$ 以上最小不动序数。每个低于 $b$ 的不动序数均严格低于 $k$，而 $k$ 高于内部 $\omega$。
2. 若某个更小序数可满射到 $b$，最小的这种 $a$ 由固定参数 $b$ 纯定义，故 $j(a)=a$，于是 $a<k$。满射 $g$ 的像 $j(g)$ 仍为 $a$ 到 $b$ 的满射，各实参固定，每个输出形如 $j(y)$。但 $k$ 不在 $j$ 的像中，矛盾。因此 $b$ 是不可数基数。见 [FirstFixed](../02_Lean库补充/prototype/FirstFixed.lean)。
3. 若 rank Berkeley 量词失败，先取最小失败下界 $a<b$，再取该下界处最小失败高度 $d\ge b$。这两个序数均由固定参数纯定义，故 $a<k$ 且 $j(d)=d$。于是 $D=V_d$ 固定，$j\restriction D$ 具备所需临界点。下面说明内部集合初等性如何取得。
4. 在高于 $D$ 的最小极限秩段 $U$ 工作，$U$ 由 $D$ 纯定义，亦固定。令 $F=\{a\subseteq U:j(a)=a\}$。这是真正的内部集合，由含函数分离得到。用固定参数在 $U$ 上按纯公式分离出的集合都固定，因为其逐点定义经纯初等性转移后相同。栈用有序对，$U$ 对压栈及有序对封闭。因此 $F$ 可以同时用作投影关系族和谓词族。栈首和移位图、原子检测、假、蕴涵、全称运算都由固定参数的纯分离给出。令同步关系 $L=j\restriction U$。取固定的 $D$ 作起始栈，压栈相容来自有序对保持。若 $s\,L\,t$ 且 $a\in F$，有 $t\in a\leftrightarrow s\in a$。这给出 [InternalElem](InternalElementarity.md) 的全部四个集合见证。见 [FixedPredicate](../02_Lean库补充/prototype/FixedPredicate.lean)、[FixedProjection](../02_Lean库补充/prototype/FixedProjection.lean)、[FixedInternal](../02_Lean库补充/prototype/FixedInternal.lean)。

得到的 rank Berkeley 在原目标模型的纯成员约化中成立，未引入任何额外元素。这一步不用另一份内部语法库的约定，也没有从外部标准实例反向推断内部所有码。对任意来源中任意集合初等图的通常公式码与关系族编码的完全机械化对齐仍可继续做。

## 最小缺口

若仅有单个 rank Berkeley，局部图限制不保证含图的反射或替代。已有的高临界提取、上方不可达与纯测度反射都不能省去各自的独立条件。最小问题仍是取得一个可统一限制的图及其含函数收集，或在不同集合宇宙里证明同等强度的性质。
