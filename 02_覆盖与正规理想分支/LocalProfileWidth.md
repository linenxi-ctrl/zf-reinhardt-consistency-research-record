# 高源见证在每个指定截段之后都迫使大分叉

[轮廓下界](ProfileOrbits.md) · [整图检验](ProfileTests.md) · [检验代数 BN](SeparatorLimits.md) · [BC 的双向截断记录](MatchedSuccessors.md)

在项目的 $\mathsf{ZF}(j)$、$h$ 封闭和 BH、BN 下作纸面推导。下文只加一个可预先指定的源高度下界。局部结论中的候选见证无须满足这个新下界，只要求**原见证**满足。全篇的 $\mathrm{OD}(V_h)$ 允许有限个 $V_h$ 元素和有限个序数作参数。

## 1　让源秩段读对有界的 OD 资料

存在只依赖 $h$ 的序数 $R_*$，使每个极限基数 $\tau>R_*$ 都能用同一个公式正确识别 $V_h$ 中的 OD 对象，并正确比较它们的首个定义代码。

具体地，用代码 $(\zeta,m,\vec a)$ 表示在集合结构 $V_\zeta$ 中由公式 $m$ 和有限个小于 $\zeta$ 的序数唯一定义一个元素。先按高度，再按公式码、长度及字典序排列。每个初段是集合。这样的定义必给 OD 对象，反向由有限公式反射。对 $V_h$ 中有代码的元素，以替代收集各自的最小代码。取 $R_*$ 高于 $h+\omega$、这些代码的高度及其满足关系所需的秩并留余量。对任一更高的极限基数源，内部出现的代码都可在外部按同一集合满足关系复算，真正的最小代码也都已出现。因此无误报也无遗漏。这里不声称任意高的秩段对任意公式都正确。

由此在 $V_\tau$ 内对 $\delta<\beta<h$ 计算下列两个对象，答案与 $V$ 一致。

1. 令 $\theta(\beta)$ 为 HOD 中严格大于 $\beta$ 的最小基数。对 $\beta<\lambda<h$，只需检查有无从某个 $\xi<\lambda$ 到 $\lambda$ 的 OD 双射。序数间的 OD 函数属于 HOD。$h$ 是 HOD 极限基数，故答案小于 $h$，并且作为 HOD 后继基数在 HOD 中正则。
2. 对 $\theta=\theta(\beta)$，令 $\vec T(\theta,\delta)$ 为按上述首码最早的 OD 序列，满足它有 $\delta$ 个两两不交的分量，每个分量是 $\theta$ 的子集，只含在 $V$ 中共尾度为 $\omega$ 的点，且与每个 OD 的 $\theta$ 上闭无界集相交。存在性见[轮廓下界 §3](ProfileOrbits.md)。所有候选序列、闭无界集和所需的可数共尾列均在 $V_h$ 内。闭无界性是绝对的。这里用 OD 闭无界集，恰好涵盖 HOD 中全部闭无界集。

这两个定义的公式只取显示的序数作参数。**不把 $h$ 或 $R_*$ 写进定义**。第一个公式直接寻找大于 $\beta$ 的首个没有上述 OD 双射的序数。第二个公式直接按首码寻找满足所述条件的序列。计算正确性才用到答案低于 $h$。

## 2　一个高源外移图的序数作用逃出所有统一短表

取一份真实见证的 $d:V_\tau\to V_\tau$，$\tau>R_*$，$d(h)>h$，$d[h]\subseteq h$，$d(\delta)=\delta$ 且 $c=\operatorname{crit}(d)<\delta$。记 $t_0=d\restriction V_h$。

有无界多个 $\beta<h$ 满足 $\beta>\delta$ 且 $d(\beta)=\beta$。因为 $\operatorname{cf}^V(h)>\omega$，从任意起点迭代普通复合并取可数上确界仍小于 $h$。$d$ 保持这条序列的上确界。共尾度下界来自把假想的可数共尾列沿 $d$ 搬到 $d(h)$。对每个这样的 $\beta$，由 §1 及初等性，
$$
d(\theta(\beta))=\theta(\beta),\qquad
d(\vec T(\theta(\beta),\delta))=\vec T(\theta(\beta),\delta).
$$

**逃逸引理。** 若 $G\subseteq h\times h$ 属于 $\mathrm{OD}(V_h)$ 且
$$
\forall a<h\quad (a,t_0(a))\in G,
$$
则对每个 $\lambda<h$ 都有 $a<h$ 使 $\operatorname{otp} G_a\ge\lambda$，其中 $G_a=\{b:(a,b)\in G\}$。

反设所有行序型小于同一个 $\lambda<h$。取定义 $G$ 的低参数 $v_0\in V_\eta$。把 $v_0$ 换成变量 $v\in V_\eta$。取 §1–2 给出的固定 $\theta>\max\{\delta,\Theta(V_{\max(\eta,\lambda)+\omega})\}$。对每个 $a<\theta$，遍历 $(v,i)\in V_\eta\times\lambda$，收集相应定义给出唯一关系时第 $a$ 行第 $i$ 个值中小于 $\theta$ 的全部序数，记为 $Y_a$。无效输入跳过。

$Y_a$ 一致 OD，且序型小于 $\theta$，因为从所示有界秩输入有部分满射。$t_0(a)\in Y_a$，因为 $d(\theta)=\theta$。在 HOD 中取 $g(a)=\sup Y_a<\theta$。在 $T_c$ 中取一个 $g$ 闭点 $\rho$，则 $d[\rho]\subseteq\rho$，而 $\operatorname{cf}^V(\rho)=\omega$，所以 $d(\rho)=\rho$。但 $d(T_c)=T_{d(c)}$ 与 $T_c$ 不交，矛盾。这里 $g$ 无须属于外移图的固定点集。

特别地，这类 $t_0$ 的**序数作用**都不在 $\mathrm{OD}(V_h)$，因其图每行只有一项。由 BH、BN，$t_0$ 不属于[整图检验](ProfileTests.md)的 $\mathcal L$。所以若在构造起点就限制到这种高源见证，单靠该整图检验无法提供实际轮廓的代码。

**在固定正则基数处的加强。** 对上面每个 $\theta>\Theta(V_\eta)$，事实上存在 $a<\theta$ 使
$$
\operatorname{otp}(G_a\cap\theta)=\theta.
$$
若不然，固定 $a<\theta$，把 $v_0$ 换成 $v\in V_\eta$，只保留唯一给出关系且在 $a$ 处截到 $\theta$ 的行序型小于 $\theta$ 的输入。所有这些行长度构成 OD 序数集，序型小于 $\Theta(V_\eta)$，因而在 HOD 中有共同严格上界 $\lambda_a<\theta$。对每个 $i<\lambda_a$，所有保留行在位置 $i$ 的取值同样组成序型小于 $\Theta(V_\eta)$ 的 OD 序数集。各列由 $a,i$ 及预定序数参数统一给出，整列属于 HOD。由 HOD 正则性，这些取值的并有界于 $\theta$。其上确界给出与上一段相同的 $g(a)$，矛盾。整个论证没有把单个外部短行视为有界集。

## 3　应用到指定目标的每个邻域

固定 BC 的实际步和候选格 $S'$。假定对每个 $\xi<h$，都有 $t'\in S'$ 满足 $t'\restriction V_\xi=t_0\restriction V_\xi$。对 $\eta<h$ 定义
$$
X_\eta=\{t'\in S':t'\restriction V_\eta=t_0\restriction V_\eta\},\qquad
G^\eta=\{(a,b)\in h^2:\exists t'\in X_\eta\ t'(a)=b\}.
$$

**局部分叉定理。** 对任意 $\eta,\lambda<h$，存在 $a\in[\eta,h)$ 使
$$
\boxed{\quad \operatorname{otp}\{t'(a):t'\in X_\eta\}\ge\lambda.\quad}
$$

证明。$S'$ 满足 FixPar，指定截段是一个 $V_h$ 参数。故 $G^\eta$ 经序数配对编码后属于 $\mathcal B_*$，由 BN 有 $G^\eta\in\mathrm{OD}(V_h)$。每个 $a<h$ 用 $\max(\eta,a+1)$ 层的一份见证，就有 $(a,t_0(a))\in G^\eta$。由逃逸引理，某行序型至少为 $\max(\lambda,2)$，而 $a<\eta$ 时该行只有一项。证毕。

更精确地，有无界多个 $\theta<h$，各自存在 $\eta\le a<\theta$，使这些轮廓在 $a$ 处仅计小于 $\theta$ 的取值就有序型 $\theta$。这是 §2 加强式取 $G=G^\eta$ 的结果，须先让 $\theta$ 超过 $G^\eta$ 的低定义参数所需的界。

**推论。**

* 每个指定邻域 $X_\eta$ 都有不同的序数作用，且 $\Theta(X_\eta)\ge h$。还有更直接的严格界。对 $X_\eta$ 中序数作用不同于 $t_0$ 的成员取与 $t_0$ 首次不同的序数。所得值域在 $h$ 中无界，因为对每个 $\xi\ge\eta$，在 $X_\xi$ 取 $\lambda=2$，必有至少一个成员的序数作用与 $t_0$ 不同。故 $\Theta(X_\eta)>\operatorname{cf}^V(h)$，即使 $h$ 正则也成立。此证明允许 $t_0$ 本身已在候选格内。
* 在实际格本身取 $S'$，得到原目标在每个邻域中都有另一张真实轮廓，排除靠原目标为孤立点得到共同见证的路线。对候选格不需要先假定 $t_0\in S'$。
* 可把 $X_\eta$ 再限制为一族，其定义使用任意有限个 FixPar 参数和低参数。只要仍逐层逼近 $t_0$，证明逐字成立。因此寻找小子族时还须检查该子族的定义参数。

## 4　对原目标的意义

[第三轮 §2–3](../01_主线/AdaptiveCover.md) 先给定任意源高度下界再选图，故可在选择两张外移图之前加入 $R_*$。对每条旧序列、每个旧正子族，不能直接假设它仍有高源实现。若只保留高源实现，可重新应用可移动性引理的构造证明全程避开任一给定规则，因为新下界只限制选图时机。最小宽度、理想分支和匹配类都须针对新族重算。

本定理还给出一个与 $(CW_\alpha)$ 无关的反证标准。若从实际递归推出某个允许参数定义的 $G\subseteq h^2$ 覆盖 $d\restriction h$，且各行的序型有共同严格上界 $<h$，则直接与 §2 矛盾。不能仅用每行分别小于 $h$ 代替共同界，也没有由超滤子前缀推出这样的表。
