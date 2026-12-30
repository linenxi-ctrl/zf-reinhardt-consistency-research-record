# 第九轮　序列分割与极限点分割

[正规理想的构造](TraceIdeal.md) · [嵌入移动的集合](MovingCells.md) · [项目索引](../README.md)

只研究第八轮的有界正则分支。条件是存在序数可定义的正族 $\mathcal D$，在 HOD 中 $\chi>h>\delta$ 正则。这里“正则”只修饰 $\chi$。对 $v\in\mathcal D$，把有定义的实际命中下标按步骤依次记为 $b_m(v)$，$m<\omega$。于是
$$
 b_m(v)<A(v)=\sup_{m<\omega}b_m(v)<\chi,\qquad
 \operatorname{cf}^{V} A(v)=\omega .
$$
$b_m$ 不一定递增。小族、正族只针对序数可定义的序列族，分别表示能、不能用 $h$ 个输入的统一规则在每条成员上命中无穷多次。使用[引理 AC 与定理 AD](TraceIdeal.md)的两条性质。

* 长度小于 $\chi$ 的一致序数可定义小族列，其并为小族。
* 对任何正子族上的序数可定义函数 $g(v)<A(v)$，有某个值的原像仍为正族。

令 $\mathcal J$ 为[第八轮 §4](TraceIdeal.md)的 HOD 正规理想。写 $\mathcal D_X=\{v\in\mathcal D:A(v)\in X\}$，故 $X\in\mathcal J$ 当且仅当 $\mathcal D_X$ 是小族。$\mathcal J$ 包含 HOD 的非平稳理想。以下均只声明条件性结果。

## 1　每个正序列族都可分成 $\chi$ 份

**定理 AG。** 对任意序数可定义正子族 $\mathcal E\subseteq\mathcal D$，存在同一个 $m<\omega$，使
$$
 T_m=\{\xi<\chi:\{v\in\mathcal E:b_m(v)=\xi\}\text{ 是正族}\}
$$
在 $\chi$ 中无界。因此可以在一个固定的命中序号上得到 $\chi$ 个互不相交的正子族。

证明。每个 $m$ 对应的坏族 $\{v\in\mathcal E:b_m(v)\notin T_m\}$ 为小族，否则对 $b_m$ 用定理 AD 可得矛盾。删去可数个坏族的并后仍有正族。若每个 $T_m$ 都有界，序列 $(T_m:m<\omega)$ 是由序数参数一致定义的序数集序列，属于 HOD。由 $\chi$ 在 HOD 中正则，所有 $T_m$ 有共同界 $\zeta<\chi$。剩余序列全部满足 $A(v)\le\zeta$，违反有界集属于 $\mathcal J$。证毕。

还能把该次命中发生的实际步数固定。对每个 $\xi\in T_m$，按步数细分，取首个仍为正的步数。得到 HOD 中从 $T_m$ 到 $\omega$ 的函数，必有某一个步数在无界多个 $\xi$ 上出现。这里固定的是序号与步数，尚未固定 $u_n$。

**不能省去的区别。** 互不相交的子族取 $A$ 的像以后可能重叠。定理 AG 本身没有分割 $\chi$ 上的正集。下节给出何时可以在极限点本身上完成分割。

## 2　极限点在 HOD 中奇异时的分割

对序数 $\alpha$ 记 $\operatorname{cf}^*(\alpha)=\operatorname{cf}^{\mathrm{HOD}}\alpha$。若 $X\in\mathrm{HOD}$ 为 $\mathcal J$ 正集，先与 $\operatorname{ran}A$ 及 $(h,\chi)$ 取交，不影响正性。令
$$
X_{\rm sing}=\{\alpha\in X:\operatorname{cf}^*(\alpha)<\alpha\}.
$$

**定理 AH。** 若 $X_{\rm sing}$ 为正，则在 HOD 中，$X_{\rm sing}$ 内有 $\chi$ 个互不相交的 $\mathcal J$ 正集。特别地当 $\chi$ 在 HOD 中是后继基数时，每个正集都能如此分割。

证明。按正规性在正子集 $Y$ 上把 $\operatorname{cf}^*(\alpha)$ 固定为同一个 $\nu<\chi$。在 HOD 中为每个 $\alpha\in Y$ 一致选择严格递增共尾映射 $f_\alpha:\nu\to\alpha$。对 $i<\nu$ 令
$$
T_i=\{\xi<\chi:\{\alpha\in Y:f_\alpha(i)=\xi\}\notin\mathcal J\}.
$$
由正规性，$f_\alpha(i)\notin T_i$ 的例外集属于 $\mathcal J$。由 $\chi$ 完备性可同时删去全部例外。若各 $T_i$ 有界，由 HOD 正则性它们有共同界，违反剩余各 $\alpha$ 的共尾性和正集无界性。取一个 $T_i$ 无界的 $i$ 并枚举正纤维，即得分割。若只得到不交子集族，可将剩余点并入首项。

若 $\chi=\nu^+$ 在 HOD 中成立，删去不超过 $\nu$ 的有界部分后，每个 $\alpha<\chi$ 都满足 $\operatorname{cf}^*(\alpha)\le\nu<\alpha$。证毕。

本证明没有在 HOD 中调用真实的 $b_m(v)$。它选的是 HOD 自己拥有的共尾序列，长度 $\nu$ 无须可数。

## 3　如果某个正集不能如此分割

若 $X$ 是 $\mathcal J$ 正集且没有 $\chi$ 个互不相交的正子集，定理 AH 迫使 $\chi$ 在 HOD 中为正则极限基数，且删去零集后 $X$ 集中在
$$
R=\{\alpha\in(h,\chi):\operatorname{cf}^{\mathrm{HOD}}\alpha=\alpha,\
\operatorname{cf}^V\alpha=\omega\}.
$$
这个 $R$ 由外部定义，但作为序数可定义的序数集属于 HOD。以下给出该分支中仍然可在 HOD 中检验的条件。

**引理。** 在 $X$ 上每个 HOD 回退函数都在模 $\mathcal J$ 意义下有界。也就是说若 $g(\alpha)<\alpha$，则存在 $\beta<\chi$ 使 $\{\alpha\in X:g(\alpha)\ge\beta\}\in\mathcal J$。

证明。正纤维指标集若无界便给出所排除的分割。其余纤维的并为零集，因为在此并上若仍为正，正规性会给出一个正纤维。证毕。

于是对每个 HOD 中的 $Z\subseteq\chi$，若 $Z$ 的基数小于 $\chi$，可在丢掉有界部分后使 $Z\subset\alpha$。更有用的是下述同时固定多个候选值的检验。

**定理 AI。** 对每个正子集 $Y\subseteq X\cap R$（$Y\in\mathrm{HOD}$），存在一个固定的 $m$，使下列集合为正：
$$
\left\{\alpha\in Y:\ 
\sup\{b_m(v):v\in\mathcal D,\ A(v)=\alpha\}=\alpha\right\}.
$$

证明。把 $Y$ 先限制在 $\operatorname{ran}A$。对每个 $m$，上述内层候选集 $B_m(\alpha)$ 以及整张表均为序数可定义的序数资料，属于 HOD。若某个 $\alpha$ 处每个 $B_m(\alpha)$ 都有界，则在 HOD 中这可数多个界之上仍有严格小于 $\alpha$ 的共同界，因为 $\alpha$ 在 HOD 中不可数正则。这会界住任何一个真实见证的全部 $b_m(v)$，矛盾。所以每个 $\alpha$ 都在某个所示集合里。$\chi$ 完备性给出一个正集合。证毕。

实际上 AI 只需 $Y\subseteq R$ 为正，不需“不存在分割”。还可把 $\mathcal D$ 换成任一序数可定义正子族并将 $Y$ 限制到其像。在承载所有这些见证的外部宇宙中，没有据此选出一整列同时相容的见证。

## 4　同一极限处有多少条路径

对 $\alpha\in R\cap\operatorname{ran}A$，令 $T_\alpha$ 是所有以此 $\alpha$ 为极限的真实命中下标列的有限前缀树。有限串是 HOD 中的对象，整棵树也属于 HOD。某个节点的直接后继集必在 $\alpha$ 内无界。

反设每个节点的后继集都有界。在 HOD 内对层数归纳，根层大小为一，每个节点的后继数目小于 $\alpha$，正则性保证每层及全树大小均小于 $\alpha$。所有出现过的标签遂在 $\alpha$ 内有共同界，与外部任一真实分支共尾矛盾。这里使用了 HOD 中的正则性来约束整棵树的标签集，没有宣称外部共尾分支在 HOD 中。

更强地，对任意真实分支和任意一个沿途前缀，其上方必有某个节点无界分叉。因为可把证明限制到前缀以上。甚至沿分支本身必有无穷多个无界分叉节点。若从某前缀起沿途分叉都小，则只保留那些在此后始终沿有界分叉节点继续的有限串，包含第一个无界分叉节点但不向其上延伸。所得 HOD 树每个节点都只小分叉，仍保留该分支，矛盾。

这解释了为什么定理 AG 的路径分割可能在投影时丢失。后续分别研究[移动分量](MovingCells.md)与[原子分解](TraceAtoms.md)。

