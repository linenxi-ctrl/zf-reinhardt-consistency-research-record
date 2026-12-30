# 路线 J　序数超滤子扩展子与弱 Reinhardt

2026-12-30 02:59。以下各式都是本项目具名一阶版本的定理，$K=\mathrm{KW}_1^*$ 为[对偶 Kinna–Wagner 原则](WeakInnerModel.md)。文献定义和原型证明见 [Goldberg 第 1 页及命题 2.3](https://arxiv.org/pdf/2107.13119#page=3)。该命题在本文中用直接的模型构造验证，不作外加公理。

$$
 \operatorname{Con}(S_{\rm ultra}+K)\Rightarrow\operatorname{Con}(T)
 \Rightarrow\operatorname{Con}(S_{\rm ultra})
 \Rightarrow\operatorname{Con}(S_{\rm weak}).
$$

**分档。** 第一箭头为 2 档自然来源，独立的超滤子条件与选择弱化原则均有文献定义。后两箭头单独相对裸目标只作为 1 档必要条件及结构归约。另有 $\operatorname{Con}(S_{\rm ultra}+K)\leftrightarrow\operatorname{Con}(T+K)$，不涉及消去 $K$。没有从裸 $T$ 得到带 $K$ 的模型。更没有证明普通可测性、某个正规超滤子或某一个有限长度扩展子已产生全域嵌入。

## 来源是什么

$S_{\rm map}$ 取含 $j$ 的全部 ZF 模式和七项核心，要求临界序数见证、传递类 $H$ 和 $j:V\to H$ 的纯成员初等性。$H=\{x:\exists y\ x\in j(y)\}$ 可定义，等价性见 [HullAlignment](../02_Lean库补充/prototype/HullAlignment.lean)。$S_{\rm ultra}$ 在此之外只要求

* 每个序数 $i$ 上的每个超滤子 $U$ 是 $H$ 中的元素；
* 任意序数 $k$ 上以 $H$ 中元素为值的集合函数图本身属于 $H$。

序数、集合、函数和闭包均按来源模型解释。$H$ 无须事先覆盖所有集合。$i$ 上的超滤子是 $\mathcal P(i)$ 的子集。对一个公式谓词取大，指有一个属于超滤子的集合，其成员全部满足该谓词。定义要求每个成员非空、向上闭、有限交取大及每个集合与其否定二择一。借分离与向上闭得到通常相对补及交的定义。没有要求细性或正规性，和[测度塔](MeasureTower.md)的底集不同。

## 逐层构造

1. 对每个序数 $i$、每个 $\gamma\in j(i)$ 在外域用含 $j$ 分离取
   $D_\gamma=\{B\subseteq i:\gamma\in j(B)\}$。对于纯公式 $p$，事件 $\{a\in i:p(a,\vec u)\}$ 由分离给出。用 $j:V\to H$ 的初等性转移其定义，可得事件取大当且仅当 $H\models p(\gamma,j(\vec u))$。这证明 $D_\gamma$ 是普通超滤子。见 [OrdinalUltra](../02_Lean库补充/prototype/OrdinalUltra.lean)。
2. 成员逐项定义唯一，外域用替代和分离取得 $E_i=\langle D_\gamma:\gamma\in j(i)\rangle$。图中每个元素必须实际是有关定义域、值的有序对，不能只证明图条目的等价。每个值在 $H$，由序列闭包得 $E_i\in H$。事实上只需所有固定底集上的超滤子序列本身在 $H$，称为 Bundles。见 [ExactSequences](../02_Lean库补充/prototype/ExactSequences.lean) 和 [ExtenderFamily](../02_Lean库补充/prototype/ExtenderFamily.lean)。
3. 若 $x\subseteq i$ 非空，取 $a\in x$，则 $x\in D_{j(a)}$。由 $E_i\in H$ 和传递性得 $x\in H$，空集单独证绝对。又 $i\in H$ 来自 $i\le j(i)$ 及对其后继的同一结论。故 $H$ 内的幂集恰好是全 $\mathcal P(i)$。
4. 对 $x\subseteq i$，$H$ 内用 $E_i$ 和 $j(i)$ 读出 $y$，条件是 $y\subseteq j(i)$ 且对每个 $\gamma\in j(i)$ 有 $\gamma\in y\leftrightarrow x\in E_i(\gamma)$。利用传递性和条目绝对性，此条件和外域的 $y=j(x)$ 等价。内层纯替代与分离给出真正的 $j\restriction\mathcal P(i)\in H$。见 [ExtenderRead](../02_Lean库补充/prototype/ExtenderRead.lean)。
5. 给定任意 $B\subseteq\mathcal P(i)$，在 $H$ 中利用该图在 $\mathcal P(i)$ 上分离出值属于 $j(B)$ 的输入。成员关系由初等性反射，故这个集合等于 $B$，从而得到双幂集闭包。见 [RestrictionPreimage](../02_Lean库补充/prototype/RestrictionPreimage.lean)。未将 $j(B)$ 等同于 $j$ 在 $B$ 上的逐点像。
6. 加入 $K$ 后，按[弱来源证明](WeakInnerModel.md)在 $H$ 中取任意非空集合的幂集满射覆盖，以原像编码所有子集，继而由秩层绝对性得 $H=V$。原来源的同一 $j$ 由此是纯全域初等嵌入，保留全部含函数模式，临界点见证给非平凡和内部基数性。反向在目标模型内，由高固定秩覆盖得到 $H=V$，于是序列及超滤子条件自动成立。
7. [UltraSource](../02_Lean库补充/prototype/UltraSource.lean) 将这些模型条件和一阶理论逐一对齐。定理 ultra_to_weak、target_to_ultra、uk_relative、uk_iff_with_kw 分别以 Y 的完备性取源模型，用上述构造转化，再由 Hilbert 可靠性排除目标假式证明。见 [02:58 编译](../04_验证与日志/runs/20261230-025839-835-UltraSource-4.36.0.log)。

## 当前最小缺口

下一步在相同模型中给序数长的超滤子序列编码，核对从双幂集闭包到限制图的逆方向。这可精确定位已经使用的闭包，不会自动推出对任意 $H$ 值序列的封闭。进一步希望去掉 $K$，需要独立保证任意外部子集可恢复，或者转向一个更小、闭于同一函数且满足全部模式的内模型。

## 03:04 反向编码完成

[OrdinalTags](../02_Lean库补充/prototype/OrdinalTags.lean) 在传递类 $H$ 内按序数递归构造表 $t$。对 $\gamma<k$ 取严格高于 $i$ 和前面所有值的最小序数，内部收集给出所有标记的共同严格界 $L$，其中 $i\subseteq L$。取 $s$ 为外部 $k$ 长序列，$s(\gamma)\subseteq\mathcal P(i)$。在外部构造
$$
 C=\{x\cup\{t(\gamma)\}:\gamma<k,\ x\in s(\gamma)\}
 \ \subseteq\mathcal P(L).
$$
由双幂集闭包 $C\in H$，每个 $s(\gamma)\in H$。由于标记均在 $i$ 之外而且互异，可从 $C,t,\gamma,i$ 唯一解出相应的 $s(\gamma)$。内层替代再取整图。外部和内层两张图不仅有相同条目，每个成员都是合法有序对，因此外延相等。见 [TagCode](../02_Lean库补充/prototype/TagCode.lean)、[BundleCode](../02_Lean库补充/prototype/BundleCode.lean)。

由 [DoubleBundles](../02_Lean库补充/prototype/DoubleBundles.lean) 及[编译日志](../04_验证与日志/runs/20261230-030430-672-DoubleBundles-4.36.0.log)，在向传递类的初等嵌入及来源全部扩展模式下，下列四项等价，前三项对每个序数 $i$ 量化。

1. $\mathcal P(\mathcal P(i))\subseteq H$。
2. $j\restriction\mathcal P(i)\in H$，限制图的定义域是外域的整个幂集。
3. $E_i=\langle D_\gamma:\gamma\in j(i)\rangle\in H$。
4. 任意固定序数底集上的每个序数长超滤子序列属于 $H$。

这给出同一模型上的 weak_iff_bundle 和句法 weak_bundle_consistency。对原目标 $T$ 计 **1 档闭包归约**。等价右端和左端都是弱来源，不能当作 $T$ 的双向解释。完全没有推出 $H$ 对任意 $H$ 值序列封闭，也没有从单个弱 Reinhardt 消去 $K$。
