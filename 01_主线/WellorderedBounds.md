# 有序上界族与精确的编码层

第三十三轮　2026-12-28　[本轮摘要](Round33Summary.md) · [根族的局部结构](RootFibres.md)

## 1　问题与量词

在 $\mathsf{ZF}(j)$ 中写 $\kappa=\operatorname{crit}(j)$、$\lambda=\sup_{n<\omega}j^n(\kappa)$。先取任意正则基数 $\delta>\lambda$ 满足 $j(\delta)=\delta$，令 $J=j\restriction V_\delta$。$\mathcal E_\delta$ 是 $V_\delta$ 到自身的非平凡初等嵌入的集合。以下均指集合大小的族，类 $j$ 只用于外部推理及允许含它的分离和替代。转移给 $j$ 的断言只含纯集合语言和集合参数。

对 $X\subseteq\mathcal E_\delta$ 考虑条件

$$
J\in j(X). \tag{1}
$$

称 $B\subseteq X$ **逐坐标有界**，若对每个 $\xi<\delta$ 都有 $\sup_{K\in B}K(\xi)<\delta$。约定空集的上确界为零。写 $f\leq^*g$ 表示存在 $\tau<\delta$ 使所有 $\tau\leq\xi<\delta$ 都有 $f(\xi)\leq g(\xi)$。

[第三十一轮](../work/32_wellordered_collection_bridge.md)用正则性处理了长度小于 $\delta$ 的枚举。这里处理任意序数长度，允许每项是一整族。关键在于控制 $j(F)$ 的**所有**成员，包括并非形如 $j(f)$ 的函数。作为对照，Mohammd 的 Theorem 2.2 处理来自嵌入值域的函数。[原文第 2 节](https://arxiv.org/pdf/2505.00637#page=2)

## 2　只对给定函数族分割

**引理 1（ZF）。** 令 $\delta$ 为正则不可数基数，$S=\{\beta<\delta:\operatorname{cf}^V(\beta)=\omega\}$。对每个可良序的 $F\subseteq{}^\delta\delta$，存在 $c:S\to\delta$ 使得

$$
\forall f\in F\ \forall i,\rho<\delta\ \exists\beta\in S\quad
\rho<\beta,\quad c(\beta)=i,\quad f\,''\beta\subseteq\beta. \tag{2}
$$

**证明。** 在 $V$ 中，任意闭无界集都有严格递增的 $\omega$ 序列，每次取其中大于上项的最小元素即可。由正则性和闭性，上确界还在该集合中，且属于 $S$。

固定 $F$ 的一个序数枚举。把它的索引长度、$\delta$、实际的 $S$ 和枚举中函数的取值表用带标记的有限序数元组编码成一个序数集 $A$。例如用按最大分量优先、再按字典序的规范配对反复编码。取以 $A$ 为单一谓词的 $M=\mathrm{HOD}[A]$。这里用到该内模型满足 ZFC，且能解码出上述所有集合。也可用相同序数集构造 $L[A]$。[HOD 谓词约定及其选择公理](https://arxiv.org/pdf/1106.1951#page=22)

在 $M$ 中，$\delta$ 仍为正则不可数基数，否则反例也在 $V$ 中成立。$M$ 的每个 $\delta$ 上闭无界集在 $V$ 中仍闭无界，因而 $S$ 在 $M$ 中平稳。此处不要求 $M$ 正确计算哪些序数具有可数共尾度。

只在 $M$ 内用 Ulam–Solovay 分割定理，将 $S$ 分成 $\delta$ 个平稳集，记颜色函数为 $c$。[分割定理的陈述](https://arxiv.org/pdf/1106.1951#page=10) 对每个 $f\in F$，集合 $D_f=\{\beta<\delta:f\,''\beta\subseteq\beta\}$ 在 $M$ 中闭无界。闭性由取极限得出，无界性由从任意起点反复取超过当前初段全部函数值的更大序数再取 $\omega$ 步上确界得出。因此每一色都与 $D_f$ 的每个尾段相交。

(2) 的量词只在给定集合上变化，见证在 $V$ 仍有效。没有断言这些颜色在 $V$ 中平稳，也未对内模型应用 $j$。$\square$

## 3　像中任意成员都不能最终支配

> **第三十七轮更新。** 在本篇第 5 节的特选层上，[共同区间定理](StationaryEscape.md)进一步排除任意少于 $\delta$ 项的逐点上确界。适用的起点平稳，区间长度可超过任意预先指定的 $\zeta<\delta$。本节对一般固定正则 $\delta$ 的单函数结论保持不变。

**定理 2。** 在第 1 节的假设下，对每个可良序的 $F\subseteq{}^\delta\delta$，

$$
\forall g\in j(F)\ \forall\tau<\delta\ \exists\xi\in(\tau,\delta)
\qquad g(\xi)<j(\xi). \tag{3}
$$

**证明。** $S$ 从 $\delta$ 纯定义，故 $j(S)=S$。对 (2) 这个集合断言应用初等性。给定 $g\in j(F)$ 和 $\tau<\delta$，在目标侧用颜色 $\kappa$ 和下界 $j(\tau)$，得到

$$
\beta\in S,\qquad \beta>j(\tau),\qquad j(c)(\beta)=\kappa,
\qquad g\,''\beta\subseteq\beta.
$$

若 $j(\beta)=\beta$，则 $\kappa=j(c(\beta))$，与 $\kappa\notin j\,''\delta$ 矛盾。若 $j\,''\beta\subseteq\beta$，取一条共尾映射 $u:\omega\to\beta$，则 $j(\beta)=\sup_n j(u(n))=\beta$，也矛盾。因此有 $\xi<\beta$ 使 $j(\xi)\geq\beta$。由 $j(\tau)<\beta$ 得 $\tau<\xi$，由闭合性得 $g(\xi)<\beta\leq j(\xi)$。$\square$

**推论 3（同时逃逸）。** 给定满足 (1) 的 $X$ 和上述 $F$，令

$$
B_F=\{K\in X:\forall f\in F\quad K\restriction\delta\not\leq^* f\}.
$$

则 $J\in j(B_F)$，特别地 $B_F\ne\varnothing$。这是把 (3) 代入 $j(B_F)$ 的定义。给定 $F$ 后**同一个** $K$ 可以对付所有 $f\in F$，具体的逃逸位置可以依赖 $f$ 和下界。不可把 $K$ 提到 $F$ 前面。

例如，任意序数 $\gamma$ 和映射 $s:\gamma\to\mathcal E_\delta$ 都满足 $J\notin\operatorname{ran}(j(s))$。否则用 $X=\operatorname{ran}(s)$ 以及所有 $s(i)\restriction\delta$ 组成的族即可。无需限制新索引在 $j(\gamma)$ 中的位置。

## 4　允许额外的集合参数

记 $\delta\npreceq^*Y$ 表示从 $Y$ 的任何子集都没有到 $\delta$ 的满射。设 $\gamma$ 为任意序数，并假设 $\delta\npreceq^*Y$。则每个从 $Y$ 的子集到 $\delta$ 的函数都有界。否则其值域作为 $\delta$ 的无界子集，由正则性具有序型 $\delta$，与该序型的逆枚举复合即得部分满射。反向显然。

**定理 4。** 给定任意表 $(A_{i,y}:i<\gamma,\ y\in Y)$，每项为 $\mathcal E_\delta$ 的逐坐标有界子族。令 $U=\bigcup_{i,y}A_{i,y}$。则 $J\notin j(U)$。因此对满足 (1) 的 $X$ 有

$$
J\in j(X\setminus U). \tag{4}
$$

**证明。** 没有定义的格子补空集。逐项、逐坐标取规范上界，再按 $Y$ 合并为

$$
b_i(\xi)=\sup_{y\in Y}\ \sup_{K\in A_{i,y}}K(\xi)<\delta.
$$

内层由假设，外层由上述部分满射判据。$\{b_i:i<\gamma\}$ 可良序，重复函数取最早索引。若 $J\in j(U)$，对 $U$ 应用推论 3 就得到一个不被任何 $b_i$ 最终支配的成员，矛盾。集合差给出 (4)。$\square$

同理，对给定的函数表 $f_{i,y}:\delta\to\delta$，取 $b_i(\xi)=\sup_y f_{i,y}(\xi)$，推论 3 排除它最终支配整个 $X$。反过来，对嵌入的序数限制，给定这种最终上界表可再加一项序数索引 $\tau<\delta$，按从 $\tau$ 起有效的条件分组。每组都有逐点上界 $\xi\mapsto f_{i,y}(\max\{\tau,\xi\})$，因为嵌入在序数上递增。两个序数索引可按字典序重新编号。**单有每组存在某个最终上界的断言时，不能默取一张同时的上界表。**

## 5　无界多个合适的后继层

记 $\Theta(Y)$ 为没有从 $Y$ 到它的部分满射的最小序数。存在性可用 $\mathcal P(Y)$ 的 Hartogs 数。以下只需

$$
\eta>\lambda,\quad j(\eta)=\eta,\quad
\eta\text{ 为极限基数},\quad
\delta=\eta^+\text{ 正则},\quad
\Theta(V_\eta)=\delta. \tag{5}
$$

特别地 $j(\delta)=\delta$。下面给出还满足 $\operatorname{cf}(\eta)=\omega$ 的无界多个例子，分清所用的外部输入。

* Reinhardt 假设下 almost supercompact 基数无界。见 [Mohammd 第 4 节 Propositions 4.3–4.5](https://arxiv.org/pdf/2505.00637#page=6)。
* 若 $\nu$ almost supercompact，则其以上的后继基数的共尾度至少为 $\nu$。见 [Goldberg, Corollary 2.18](https://arxiv.org/pdf/2106.05916#page=10)。

给定任意高度，先从高于它和 $\lambda$ 的序数开始，对普通迭代 $j^n$ 取 $\omega$ 步上确界，得固定点 $\beta$。取 $\eta_0$ 为严格高于 $\beta$ 的最小 almost supercompact 基数，$\eta_{n+1}$ 为严格高于 $\eta_n$ 和 $\Theta(V_{\eta_n})$ 的最小此类基数。每次取最小见证都只用纯集合定义和固定参数，因而每一项都固定。令 $\eta=\sup_n\eta_n$。它是固定的奇异极限基数，共尾度为 $\omega$。

由第二项输入，$\operatorname{cf}(\eta^+)\geq\eta_n$ 对每个 $n$ 成立，故至少为 $\eta$。非零极限序数的共尾度是正则基数，不能等于奇异的 $\eta$，从而 $\delta=\eta^+$ 正则。此处没有假定任意后继基数都正则。

若 $p:V_\eta\rightharpoonup\delta$，则 $p\,''V_{\eta_n}$ 的序型小于 $\Theta(V_{\eta_n})<\eta_{n+1}$，否则用逆枚举和截断即可违反 $\Theta$ 的定义。所以每段的像在 $\delta$ 有界。取各段上确界，再对 $n<\omega$ 取上确界，仍小于 $\delta$。另一方面，每个 $\alpha<\eta^+$ 都能单射进 $\eta\subseteq V_\eta$，反转该单射即得部分满射。于是 (5) 成立。$\square$

## 6　逐坐标有界覆盖的精确层数

**定理 5。** 在 (5) 下，对每个满足 (1) 的 $X$，使下列条件成立的最小序数 $\rho$ 恰为 $\eta+1$。

> 对某个序数 $\gamma$，有一张 $\gamma\times V_\rho$ 编号的逐坐标有界子族表，其并覆盖 $X$。

同一最小值也适用于给定函数表的最终支配覆盖。

**下界。** $\rho\leq\eta$ 时用 (5) 和定理 4。

**上界。** 每个 $K\in\mathcal E_\delta$ 都固定 $\eta$。这是 $V_\delta$ 中的最大基数，因为低于 $\delta$ 的序数之间的双射见证都属于 $V_\delta$。令 $t=K\restriction V_\eta$。有序对的秩只增加有限步，故 $t\subseteq V_\eta$，即 $t\in V_{\eta+1}$。对每个 $A\subseteq V_\eta$，

$$
K(A)=t^+(A):=\bigcup_{\xi<\eta}t(A\cap V_\xi). \tag{6}
$$

事实上每一项是 $K(A)\cap V_{K(\xi)}$，而 $K(\xi)\geq\xi$ 在 $\eta$ 中共尾。

给定 $\alpha<\delta$，取 $D\subseteq\eta$ 和 $R\subseteq D\times D$ 使 $(D,R)$ 良序且序型为 $\alpha$。域须单列，以涵盖空序和单点序。相应的同构见证在 $V_\delta$ 中，因而

$$
K(\alpha)=\operatorname{otp}\big(t^+(D),t^+(R)\big).
$$

每次只为一个 $\alpha$ 作验证，不用同时选择编码。任意两个有相同 $t$ 的嵌入在**所有序数**上相同。因此按 $t\in V_{\eta+1}$ 分组，非空组在每个坐标只有一个值。取 $\gamma=1$ 即完成覆盖。用每组唯一的序数限制、空组用零函数，便得到上界表。$\square$

这里没有断言 $t$ 决定 $K$ 的整张图，也没有给全族一个共同的上界。

## 7　对低秩推理的修正

仅凭一个集合能单射进某个 $\rho<\delta$ 的 $V_\rho$，无法套用“长度小于 $\delta$ 的序数枚举”论证。第 6 节给出比常值函数族更直接的检验。令 $P=\{K\restriction\delta:K\in X\}$，则 $j\restriction\delta\in j(P)$。把 $p\in P$ 送到

$$
\{K\restriction V_\eta:K\in X,\ K\restriction\delta=p\}.
$$

这些是互不相交的非空集合，故给出 $P\hookrightarrow V_{\eta+2}$，且 $\eta+2<\delta$。然而 $P$ 甚至不能由任意可良序的函数族最终支配。此例针对序数作用族，不能移作整个 $X$ 的低秩单射。对完整嵌入的低秩表示需另证。

## 8　相对可定义性与旧尾模型

允许任意有限个序数参数、任意有限个来自 $j$ 值域的集合参数，以及一个 $y\in V_\rho$。在 (5) 的层上，有如下精确的最小参数层数。

| 需要定义的对象 | 最小 $\rho$ |
|---|---|
| 至少一个最终支配 $j\restriction\delta$ 的 $\delta\to\delta$ 函数 | $\eta+1$ |
| $j\restriction\delta$ 本身 | $\eta+1$ |
| 完整的 $J=j\restriction V_\delta$ | $\delta+1$，另用[整图定理](FullGraphCodes.md) |

**证明。** 把有限个值域参数合成 $j(p)$。若某个函数由公式 $\varphi$、这些参数、$y\in V_\eta$ 和某个有限序数组唯一定义，先选序数 $\gamma$ 使目标端的序数组属于 $j(\gamma)^n$。在源端用 $p$、所有 $u\in V_\eta$ 及 $\vec\alpha\in\gamma^n$ 按同一公式造表。仅在有唯一的 $\delta\to\delta$ 函数时输出该函数，其余位置用常零函数。给定公式即可用替代，不需要真谓词。先按 $u$ 逐点取上确界得到可良序的函数族 $F$。由初等性，目标函数被 $j(F)$ 中某一项逐点压住。定理 2 排除它最终支配 $j\restriction\delta$。有限序数组可统一按字典序编号。

反向在 $V_{\eta+1}$ 中取 $r=J\restriction V_\eta$。第 6 节证明了存在唯一的序数作用与 $r$ 相容，它就是 $j\restriction\delta$。完整的 $J$ 若能用 $y\in V_\delta$ 定义，同一构造改为只在唯一输出属于 $\mathcal E_\delta$ 时才定义，就给出定义域包含于 $V_\delta\times\gamma^n$ 的部分函数 $f$，使 $J\in j(\operatorname{ran}f)$。这违反整图定理。上界直接取 $y=J$。$\square$

特别地，令 $A_0=j\restriction\delta$，$A_{n+1}=j(A_n)$。整条尾序列 $\langle A_{n+1}:n<\omega\rangle$ 就是原序列的 $j$-像。以整条尾序列作谓词、再加序数参数和任意单个 $V_\eta$ 参数，仍定义不出一个最终支配 $A_0$ 的函数。这里不需要断言各个尾模型彼此包含。若参数允许升到 $V_{\eta+1}$，前面的 $r$ 已经足够。

[抽象 Lean 检查](../05_Lean形式化/WellorderedBounds.lean) 以 (2) 的转移结果、共尾度为 $\omega$ 处的连续性等为假设。它不形式化内模型、外部定理或整个 $\mathsf{ZF}(j)$。
