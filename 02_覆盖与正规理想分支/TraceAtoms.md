# 若不能分出 $\delta$ 份，则只剩少于 $\delta$ 个正规测度

[路径与极限点的区别](IdealSplit.md) · [分割时的嵌入障碍](MovingCells.md) · [项目索引](../README.md)

沿用 $\delta=\sup_{i<\omega}\kappa_i$，$\kappa_i=j^i(\operatorname{crit}(j))$，$h>\delta$，以及 HOD 中 $\chi$ 上的真正规理想 $\mathcal J$。本篇先给 HOD 内的证明，再返回 $V$ 解释真实序列。凡称为“测度”的对象，均指 **HOD 内部**的非主、$\chi$ 完备、正规的超滤子。

## 1　为什么 $\delta$ 是 HOD 中的强极限基数

对每个 $\nu<\delta$，取 $\nu<\kappa_i<\delta$。不存在从 $\kappa_i$ 到 $\mathcal P(\nu)$ 的单射。否则取充分高的 $j$ 不动极限 $\Gamma$，令 $q=j^i(j\restriction V_\Gamma)$，其临界点是 $\kappa_i$。单射的逆可扩充为满射 $g:\mathcal P(\nu)\to\kappa_i$。而 $q$ 固定 $\mathcal P(\nu)$ 及其中每个元素，$q(g)$ 在每个输入上的值仍是原值，却必须满射到 $q(\kappa_i)>\kappa_i$，矛盾。这里 $\Gamma$ 足够高以容纳满射及其检验。

同理每个 $\kappa_i$ 都是 $V$ 中的初始序数，因为若有较小序数满射到 $\kappa_i$ 也会产生同样矛盾。故 $\delta$ 为极限基数，且在 HOD 中对每个 $\nu<\delta$ 都有 $2^{|\nu|}<\delta$。并不需要 $\delta$ 在 HOD 中正则。还需 $|\mathcal P(\delta)|^{\mathrm{HOD}}<\chi$，这由 $h$ 封闭及 $\delta+2<h$ 直接得到。否则 HOD 中已有 $h$ 到 $\mathcal P(\delta)$ 的单射，取逆违反封闭性。

## 2　理想的原子分解

固定 HOD 中任一 $\mathcal J$ 正集 $X$，假设它不包含 $\delta$ 个两两不交的 $\mathcal J$ 正集。以下运算全部在 HOD 中完成。记 $Y\sim Z$ 当 $Y\triangle Z\in\mathcal J$。

**定理 AN。** $\mathcal P(X)/(\mathcal J\restriction X)$ 的大小严格小于 $\delta$。存在 $\nu<\delta$ 和 $\nu$ 个两两不交的正集 $T_i\subseteq X$，覆盖 $X$ 除去一个零集，并且各 $T_i$ 都是原子，即任何子集及其在 $T_i$ 内的补集恰有一个为正。

证明。若有 $\delta$ 个模理想互异的 $Y_i\subseteq X$，用每个点对所有 $Y_i$ 的成员关系把 $X$ 分成至多 $2^\delta<\chi$ 个部分。由 $\chi$ 完备性，所有零部分的并仍为零。正部分的数目 $\nu<\delta$，否则违背假设。每个 $Y_i$ 模零集由一个正部分的指标子集决定，故最多有 $2^\nu<\delta$ 个不同的等价类，矛盾。

现在为商的每个元素取一个代表，对所有代表作同样的成员关系分割。其正部分覆盖模零意义下的 $X$。任给 $Y\subseteq X$，它等价于某个代表，该代表在每个部分上恒为全或空，故每个正部分是原子。证毕。

由此，对每个原子取
$$
U_i=\{Y\subseteq\chi:T_i\setminus Y\in\mathcal J\}.
$$
它是正规测度。超滤性由原子性，$\chi$ 完备性及对角交封闭由理想的完备性和正规性，非主性由有界集为零。对 $Y\subseteq X$ 有
$$
Y\in\mathcal J\quad\Longleftrightarrow\quad
\forall i<\nu\quad \chi\setminus Y\in U_i.
$$
因此若此情形出现，$\chi$ 在 HOD 中可测。特别地若 HOD 中 $\chi$ 不可测，则每个正集都可以分出至少 $\delta$ 份，可用[移动分量论证](MovingCells.md)。

再由[定理 AH](IdealSplit.md)，每个 $U_i$ 都集中在 $R=\{\alpha>h:\alpha<\chi,\operatorname{cf}^{\mathrm{HOD}}\alpha=\alpha,\operatorname{cf}^V\alpha=\omega\}$ 上。$R$ 是由外部定义再看作 HOD 元素的集合。HOD 中的测度不要求对 $V$ 中的任意子集作决定，也不能在 HOD 中把外部的可数共尾列当作现成参数。

## 3　几乎每个极限必须同时支持所有较小标签

固定一个原子 $T$ 及其测度 $U$。若 $\mathcal E\subseteq\mathcal D_T$ 是序数可定义正族，令 $S_{\mathcal E}=\{A(v):v\in\mathcal E\}$。则 $S_{\mathcal E}\in U$，否则 $T$ 的原子性使此像为零，违反正性。

**定理 AO。** 对任意一致序数可定义的 $\chi$ 个正子族 $\mathcal E_\xi\subseteq\mathcal D_T$，有
$$
\{\alpha\in T:\forall \xi<\alpha\ \exists v\in\mathcal E_\xi\
(A(v)=\alpha)\}\in U.
$$
证明。各 $S_{\mathcal E_\xi}$ 为测度一集。像集序列由序数参数统一定义，属于 HOD。取对角交并交 $T$ 即得。可同时要求 $\alpha\in R$。

用[定理 AG](IdealSplit.md)得具体实例。存在固定的命中序号 $m$、实际步数 $n$ 及 HOD 中严格递增的 $e:\chi\to\chi$，使对 $U$ 几乎所有 $\alpha$，每个 $\xi<\alpha$ 都能由同一极限 $\alpha$ 的某条真实序列在第 $n$ 步实现第 $m$ 个命中下标 $e(\xi)$。这里 $e$ 仅为标签枚举，和两图构造中的外图无关。$e(\xi)\ge\xi$，所以同一位置已经容纳在 $\alpha$ 中共尾的下标。

## 4　用上两图的共同固定条件

沿用[第六轮](../01_主线/RightMap.md)的 $C(z)$，每个集合的序型小于 $\delta$。对任意固定前缀长度 $l$，可先把 $(u_i,w_i)_{i<l}$ 固定在一个正子族上，再在该子族中应用 AO。这由[最终可读标签引理](LeastWidth.md)得到。故对每个指定的有限长度，存在一个共同前缀和一个更晚的分叉位置，使测度一的极限都能在保留此前缀的情况下实现上述大量标签。分叉位置必然不早于 $l$，否则该位置的命中下标已经由前缀确定。

还能对所有有限层同时作如下陈述。在 $V$ 内用首个序数代码作递归，为每个有限串 $s\in\chi^{<\omega}$ 指定序数可定义正族 $\mathcal E_s$，从 $\mathcal D_T$ 开始，子节点取定理 AG 的不同正纤维。可要求各次分割的实际步数沿树枝严格增加，因为先在父族内固定足够长的前缀，再用 AG。选择可通过给定实际步数和指标的分离公式进行，整个递归也可直接在序列族的幂集上执行，采用固定公式定义正性和首个分割。这样各兄弟两两不交，子族包含于父族。像集表 $(S_{\mathcal E_s})_s$ 属于 HOD。

在 HOD 中固定将所有有限串编码到 $\chi$ 的单射，取其闭点构成的闭无界集，再对按编码排列的像集作对角交。得到
$$
\boxed{\quad U\text{ 几乎处处 }\alpha\quad
\forall s\in\alpha^{<\omega}\ \exists v\in\mathcal E_s\quad A(v)=\alpha.\quad}
$$
编码闭点存在是因为 $\chi$ 在 HOD 内不可数正则，每个有界初段只有小于 $\chi$ 个有限串。正规测度含该闭无界集。此处每个有限节点都保留一条真实见证。**没有证明某条指定无穷枝上的各个见证能合并为同一条序列。** 第三轮[未实现分支](../03_辅助/Branching.md)正说明不能直接作这种交换。

## 5　与原始目标的距离

现有二分是对理想局部结构的限制。若某正集不能分成 $\delta$ 份，就得到 HOD 可测性和同一极限处的有限层同时实现。若能分割，则可迫使指定正集中的点被相应的嵌入移动。两个结论都还没有推出矛盾，尤其不能把 HOD 中的正规测度当成 $V$ 中的测度。

