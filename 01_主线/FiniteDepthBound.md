# 限制下降次数会损失多少序型

第三十四轮　2026-12-28　[有限下降](OrdinalHulls.md) · [有序上界族](WellorderedBounds.md) · [本轮摘要](Round34Summary.md)

## 1　可以删去专门选取高度的要求

沿用 $J,\eta,\delta,H_\beta,S_\beta$。上篇用根和有限前缀链选出一列特殊高度，并在同一批测试序数的根像上得到相邻各步都严格下降。本篇不要求连续几步紧挨着下降，换来一个对**所有采样序列**以及**任意长度的可良序函数族的像**都适用的结论。证明不使用根方程。

取任何严格递增且共尾的 $\vec\beta=\langle\beta_i:i<\omega\rangle$，其中 $\beta_i<\eta$，无需固定点。定义

$$
N_{\vec\beta}(x)=|\{i<\omega:S_{\beta_{i+1}}(x)<S_{\beta_i}(x)\}|.
$$

由 $H_\beta$ 递增且并为 $\delta$，每个 $x$ 的次数有限。设 $\mathcal G$ 是任意可良序的严格递增函数族，成员从 $\delta$ 到 $\delta$。则

$$
\forall g\in j(\mathcal G)\ \forall \tau<\delta\
\exists u\in(\tau,\delta)\ \forall\vec\beta\ \forall n<\omega\
\exists i\in[\tau,u]\qquad N_{\vec\beta}(g(i))>n.
\tag{1}
$$

也就是说，任意晚开始都可以在一个有界区间内看到任意大的有限下降次数。**区间先选，采样方式后选**。见证 $i$ 仍允许依赖采样方式和 $n$。

## 2　纯序论引理

设 $L$ 是良序，$A_i$ 是递增的子集列，覆盖 $L$，每个 $A_i$ 中都有 $L$ 的最大元。记 $s_i(x)$ 为 $A_i$ 中不小于 $x$ 的最小元。假设每个 $A_i$ 的序型均小于同一无限序数 $\theta$。则至多发生 $n$ 次严格下降的点组成的子序，其序型不超过

$$
\operatorname{otp}\big(\theta\times ((\omega\times\theta)+1)^n,\ <_{\rm lex}\big).
\tag{2}
$$

这里先比较最左坐标，$\omega\times\theta$ 也是先比阶段再比位置，$+1$ 表示添一个比所有记录都大的结束符。幂表示固定长度的元组。

**证明。** 把 $x$ 编为以下记录。先记 $s_0(x)$ 在 $A_0$ 中的位置。每逢第一次严格降到一个新值时，记下出现该值的阶段和它在该阶段集合中的位置。至多记录 $n$ 对，不足处填结束符。相同记录确定相同末值，即 $x$ 本身。

若 $x<y$，首先 $s_0(x)\leq s_0(y)$。两条记录若共享一段历史，设上一次共同值为 $a$。从那时起，只要 $y$ 能降到 $a$ 以下，$x$ 同时或更早就能降到 $a$ 以下，因为每个 $s_i$ 单调。若在同一阶段下降，$x$ 的新值不大于 $y$ 的新值。若一个记录已结束，较小的 $x$ 不能先停在共同值 $a$ 而让 $y$ 继续向下。因此字典序严格保持原来的顺序，得到 (2)。$\square$

只记录下降后的序数而忽略出现阶段，不能直接得到上述保序性。这个证明也不需要对可数个未指定的良序同时作选择，位置由各个给定子序唯一确定。

## 3　各行在 $J(\alpha)$ 以下有一个不含 $j$ 的界

对 $\alpha<\delta$，遍历 $\beta<\eta$ 以及 $\mathcal P(\beta)$ 上所有超滤子 $U$。当 $({}^{\mathcal P(\beta)}(\alpha+1))/U$ 的比较是良序且序型小于 $\delta$ 时，记录该序型加一，否则记零。令 $\theta(\alpha)$ 为这些记录和 $\omega$ 的上确界。

所有 $(\beta,U)$ 都在 $V_\eta$ 中。$\Theta(V_\eta)=\delta$ 及正则性给出 $\theta(\alpha)<\delta$。该函数只由 $\eta,\delta$ 纯定义，所以 $j(\theta)=\theta$。

对任意 $\beta<\eta$，取由 $J$ 和 $J\,''\beta$ 导出的实际超滤子。上段的商序由求值严格保序地映到 $J(\alpha)+1$。像恰好是 $H_\beta\cap(J(\alpha)+1)$，因为任意代表都可逐点截到 $\alpha$。故

$$
\operatorname{otp}\big(H_\beta\cap(J(\alpha)+1)\big)<\theta(\alpha).
\tag{3}
$$

每行都含 $J(\alpha)$，且沿任一共尾采样序列各行的并覆盖 $J(\alpha)+1$。对 $x\leq J(\alpha)$，截断不改变任何一次读数，因为 $J(\alpha)$ 已在每行内。

记 (2) 中以 $\theta(\alpha)$ 为参数的序型为 $\Phi_n(\alpha)$。固定有限长度的序数元组的良序基数小于 $\delta$，故 $\Phi_n(\alpha)<\delta$。令

$$
\Phi(\alpha)=\sup_{n<\omega}(\Phi_n(\alpha)+1)<\delta.
$$

函数 $\Phi$ 也只由固定参数纯定义。由 (2) 和 (3)，对每个 $\vec\beta,n$ 同时有

$$
\operatorname{otp}\{x\leq J(\alpha):N_{\vec\beta}(x)\leq n\}
\leq \Phi_n(\alpha)<\Phi(\alpha).
\tag{4}
$$

这给出原来只以“有限但无统一界”描述的现象的定量限制。

## 4　证明 (1)

对源端的 $g_0\in\mathcal G$ 和 $\rho<\delta$ 列出所有函数

$$
\alpha\longmapsto g_0(\rho+\Phi(\alpha)+1).
$$

序数加法的结果小于 $\delta$。这张表的值域可良序。因为 $j(\Phi)=\Phi$，对给定 $g\in j(\mathcal G)$ 和任意 $\tau<\delta$，函数 $\alpha\mapsto g(\tau+\Phi(\alpha)+1)$ 属于这张表值域的整个 $j$-像。由[第三十三轮定理 2](WellorderedBounds.md)，存在任意高的 $\alpha<\delta$ 使

$$
g(\tau+\Phi(\alpha)+1)<J(\alpha).
$$

取 $u=\tau+\Phi(\alpha)+1$。由于 $g$ 严格递增，$g\,''[\tau,u]$ 在 $J(\alpha)$ 以下，序型严格超过 $\Phi(\alpha)$。对任何采样方式、任何 $n$，由 (4) 这段像都不可能全部只有至多 $n$ 次下降。证毕。

## 5　闭无界集与限制

给定可良序的任意 $\delta$ 上闭无界集族 $\mathcal C$。对每个 $C\in\mathcal C$，以 $h_C$ 表示连续递增枚举，令 $g_C(\xi)=h_C(\omega\cdot(\xi+1))$。其值均有可数共尾度。对 $\{g_C:C\in\mathcal C\}$ 应用 (1)，得到每个 $C'\in j(\mathcal C)$ 的每个尾段都有可数共尾度的点达到任意大的有限下降次数。这里还覆盖了并非 $j(C)$ 的新成员。

相反，$J\,''\delta$ 的闭包在可数共尾度处只含零次下降的点。这对任意采样都成立，因为 $H_0$ 包含于所有后续集合。这明确给出一个不能属于任何这类 $j(\mathcal C)$ 的闭无界集。故前段结论不能替换成对 $V$ 中所有闭无界集都成立。

(4) 是对每个固定 $n$ 的**序型**界。虽然 $\Phi$ 同时超过所有这些界，不能推断可数个交错子序的并仍有相同序型界。事实上这些子序的并就是 $J(\alpha)+1$，且第 4 节的论证给出任意高的 $\alpha$ 使 $J(\alpha)>\Phi(\alpha)$。因此此处直接对 $n$ 取并会导致错误。

## 6　对任意采样，所有精确次数都出现

对 $\xi\mapsto\omega\cdot(\xi+1)$ 这个由固定参数定义的函数应用 (1)。给定采样方式和 $n$，可得任意高的非零极限 $x$ 满足 $N_{\vec\beta}(x)>n$。把它的读数去掉重复，记为 $y_0>\cdots>y_m=x$。每个 $y_i$ 都是极限序数，因为各 $H_\beta$ 对取前驱封闭，极限输入的最小上界不可能是后继。

取第 $n$ 个新值 $y_n$，次数从零开始编号。在它首次出现前，对 $y_n$ 的读数与对 $x$ 的相同，因为 $x\le y_n$ 且先前各读数都大于 $y_n$。出现后恒等于 $y_n$。因此 $N_{\vec\beta}(y_n)=n$。如[有限下降定理第 6 节](OrdinalHulls.md)，还可换成 $y_n+\omega$，次数不变并具有可数共尾度。故任意采样都实现每种精确次数，且这些点与每个 $j(C)$ 共尾相交。

此处为得到精确次数，已经从原来的 $x$ 换到一个新点。对可能来自新索引的 $C'\in j(\mathcal C)$，第 5 节只断言次数无界。[闭无界集上的子列检验](ClubSampling.md)进一步证明，固定成员后有同一条子列实现所有精确次数，并给出不必改动采样的充分条件。

## 7　定义一个有界次数的无界集合要多高的参数

固定任意采样方式。允许有限个序数参数、有限个来自 $j$ 值域的集合参数，以及一个 $y\in V_\rho$，不得额外使用整个采样序列或类 $j$ 作为谓词。定义如下任一对象所需的最小 $\rho$ 恰为 $\eta+1$。

1. 一个无界集 $X\subseteq\delta$，使 $N_{\vec\beta}$ 在 $X$ 上有某个统一有限界。
2. 一个闭无界集 $C\subseteq\delta$，使 $N_{\vec\beta}$ 在 $C$ 的可数共尾度点上有某个统一有限界。

先证下界。第二项能给出第一项。若第一项用 $y\in V_\eta$ 定义，令 $g$ 为其递增枚举。由正则性，定义域是 $\delta$。合并值域参数为 $j(p)$，取序数 $\gamma$ 使所需序数组在 $j(\gamma)^k$ 中。在源端用同一公式、$p$、所有 $\vec\xi\in\gamma^k$ 及 $u\in V_\eta$ 定义 $g_{\vec\xi,u}$，无唯一合法输出时取恒等函数。令

$$
b_{\vec\xi}(\alpha)=\sup_{u\in V_\eta}g_{\vec\xi,u}(\alpha)<\delta.
$$

外层表可良序，取像后某一项逐点压住 $g$。将第 4 节的复合函数表用 $b_{\vec\xi}$ 构造。上界表本身无需严格递增，非支配定理给出 $g(u)<J(\alpha)$，再用实际的 $g$ 严格递增即可原样推出 (1)，矛盾。此下界连对采样方式的事后选择也有效。

对于上界，取 $r=J\restriction V_\eta\in V_{\eta+1}$。由[良序恢复公式](WellorderedBounds.md)，$r$ 唯一决定 $J\restriction\delta$。因此可定义 $J\,''\delta$ 和它的闭包。前者的所有点、后者的所有可数共尾度点在任何采样下都只有零次下降。$\square$

再用[低层恢复公式](LowHullRecovery.md)，整个 $N_{\vec\beta}$ 的最小参数层数也可以精确算出。
