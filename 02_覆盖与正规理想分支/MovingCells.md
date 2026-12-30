# 移动分割指标与第一次无界外移

[第九轮的分割](IdealSplit.md) · [正规理想](TraceIdeal.md) · [项目索引](../README.md)

沿用有界正则分支。在 HOD 中 $\chi$ 是大于 $h$ 的正则基数，$\mathcal J$ 是包含非平稳理想的真正规理想。$S=\operatorname{ran} A$ 是序数可定义的序数集，$S\in\mathrm{HOD}$，$\chi\setminus S\in\mathcal J$，每个 $\alpha\in S$ 满足 $\operatorname{cf}^V\alpha=\omega$。以下不要求 $\operatorname{cf}^{V}\chi>\omega$，另有注明处除外。

## 1　从分割得到一个必须移动的正集

本篇只要求 HOD 中存在 $\delta$ 个互不相交的 $\mathcal J$ 正集。它弱于[定理 AH](IdealSplit.md)得到的 $\chi$ 份分割。只须能分出 $\delta$ 份，后面的证明就适用。

选取 HOD 规范良序中首个这样的序列 $\vec S=\langle S_\xi:\xi<\delta\rangle$，要求各项包含在 $S$ 中。若原分割不满足此条件，与 $S$ 取交即可。给定 $\gamma<\delta$、$\beta<\chi$，以及 HOD 中任意闭无界集 $K\subseteq\chi$。取足够高的极限高度 $R$。在 $V_R$ 上考虑固定 $\delta,h,\chi,\beta,\vec S,K$ 且临界点在 $(\gamma,\delta)$ 内的初等自嵌入。设这些图组成 $\mathcal P$。

这里可同时要求 $\mathcal P$ 非空且是序数可定义的集合。具体地，由序数可定义性和反射，选取足够高的 $R$ 使 $K,\vec S$ 的定义正确并包含全部参数与相应计算，尤其 $R>\chi+\omega$。由[第二轮](../01_主线/TestChain.md)的 $Q_i=j^i(j\restriction V_\Gamma)$ 尾列，充分晚的 $Q_i$ 固定 $R$ 及上述有限序数参数，临界点超过 $\gamma$。取限制即得成员。$R$ 可取得任意高。定义 $\mathcal P$ 只需集合结构满足关系；计算 $\mathcal P$ 不要求在 $V_R$ 内进行。

**引理 AJ。** 对每个 $p\in\mathcal P$，令 $c=\operatorname{crit}(p)$，则
$$
\forall\alpha\in S_c\qquad p(\alpha)>\alpha.
$$
事实上 $p(S_c)=S_{p(c)}$，两个集合不交。若 $p(\alpha)=\alpha$，便同时属于二者。序数取像不下降，故得严格不等号。

**要点。** $\vec S$ 作为序列固定不等于每个分量都固定。$S_c$ 是由该图的临界点选出的正集。不能事先把 $c$ 列作这张图必须固定的参数。

## 2　HOD 中没有一个函数能最终控制这张图

对 $\alpha\in S_c$，在 $V$ 中有
$$
p(\alpha)=\sup_{\xi<\alpha} p(\xi).
$$
因为存在从 $\omega$ 到 $\alpha$ 的共尾列，且列及其像都在相应高度内，$p$ 固定自然数。故存在 $\xi<\alpha$ 使 $p(\xi)>\alpha$。这一步只用 $V$ 的共尾度。

**定理 AK。** 对任意 $p\in\mathcal P$ 和任意 $g:\chi\to\chi$ 属于 HOD，
$$
\{\xi<\chi:p(\xi)>g(\xi)\}
$$
在 $\chi$ 中无界。

证明。若从 $\zeta$ 起 $p(\xi)\le g(\xi)$，在 HOD 内取严格超过 $\zeta$ 的 $g$ 闭点构成的闭无界集。存在 $\alpha\in S_c$ 落入其中，因为 $S_c$ 在 HOD 中平稳。对 $\xi<\zeta$ 亦有 $p(\xi)\le p(\zeta)\le g(\zeta)<\alpha$。故 $p[\alpha]\subseteq\alpha$，由共尾度为 $\omega$ 得 $p(\alpha)=\alpha$，与引理 AJ 矛盾。证毕。

一个等价的具体障碍是
$$
r_p(\alpha)=\min\{\xi<\alpha:p(\xi)>\alpha\}\quad(\alpha\in S_c).
$$
这是外部回退函数，每个值 $\xi$ 的原像都被 $p(\xi)<\chi$ 界住。因此它不可能属于 HOD，甚至不能在任何 HOD 中的 $\mathcal J$ 正子集上与一个序数可定义函数一致。否则正规性固定一个值，在正集上出现共同上界。对真实序列也一样，$r_p(A(v))$ 不能在任何相应序数可定义正子族上由序数参数统一定义，否则[定理 AD](TraceIdeal.md)给出同一矛盾。

**若额外知道 $\operatorname{cf}^V\chi>\omega$**，则 $p$ 的闭点在 $V$ 中组成闭无界集。对无界性，从任意点开始反复取 $p$ 的像再加一并取可数上确界即可。这个集避开 $S_c$。因而 $S_c$ 在 HOD 中平稳、在 $V$ 中不平稳。前者不能替代后者来选择 $p$ 的闭点。

## 3　把单图的外部信息转成一族图的序数可定义信息

**定理 AL。** 设 $\mathcal Q\subseteq\mathcal P$ 是任一非空的序数可定义子族，则存在 $\eta<\chi$ 使
$$
\sup_{p\in\mathcal Q}p(\eta)=\chi.
$$
如果没有，$g(\xi)=\sup_{p\in\mathcal Q}p(\xi)$ 就是 $\chi\to\chi$ 的序数可定义函数，属于 HOD。它逐点控制任何一个 $\mathcal Q$ 的成员，违反定理 AK。注意没有选择每个 $\xi$ 的见证图。

更强地，可把 $\mathcal Q$ 限制到具有**同一个**可实现临界点 $c$ 的所有图，或者再加入任意序数可定义的非空限制。此时每张图都移动同一个正集 $S_c$。以下取临界点恰为某个固定可实现 $c$ 的整个子族 $\mathcal P_c$。它对普通复合封闭，复合图仍有临界点 $c$。

令 $\eta$ 是定理 AL 对 $\mathcal P_c$ 的最小见证。则
$$
\boxed{\quad
\max\{h,\beta\}<\eta<\chi,\qquad
\forall p\in\mathcal P_c\quad p[\eta]\subseteq\eta,\qquad
\operatorname{cf}^V\eta\ge c>\gamma .
\quad} \tag{3}
$$

第一个不等式来自 $h,\beta$ 都固定。若 $\xi<\eta$ 且 $p(\xi)\ge\eta$，则 $q(p(\xi))\ge q(\eta)$ 对所有 $q\in\mathcal P_c$ 成立，违反最小性。故有共同闭点。$\eta$ 不能是后继，因为后继取像与加一交换，且 $\chi$ 是极限序数。若有长度 $<c$ 的共尾列，则每张图固定其长度以下的全部下标，由共同闭点得 $p(\eta)=\eta$。这与无界外移矛盾。证毕。

## 4　外移点可以落入任意指定的 HOD 闭无界集

**定理 AM。** 上节的 $\eta$ 必为 $K$ 的极限点，因而属于 $K$。

证明。若 $K\cap\eta$ 在 $\eta$ 内有界，取 $\alpha<\eta$ 使 $K\cap[\alpha,\eta)$ 为空。令 $z=\min(K\setminus\alpha)$，即 $K$ 中首个大于等于 $\alpha$ 的点，故 $z\ge\eta$。由 $p(K)=K$ 及 $\alpha\le p(\alpha)<\eta$，
$$
p(z)=\min(K\setminus p(\alpha))=z
$$
对每个 $p\in\mathcal P_c$ 成立。这会给所有 $p(\eta)$ 一个共同上界 $z<\chi$。矛盾。

**推论。** 对每个固定 $\gamma<\delta$，满足下述条件的 $\eta<\chi$ 构成 HOD 中平稳的序数集。

* $\eta>h$，$\operatorname{cf}^{V}\eta>\gamma$。
* 在某个足够高的 $V_R$ 上，有一族同临界点 $c\in(\gamma,\delta)$ 的初等自图，固定 $h,\delta,\chi$，共同满足 $p[\eta]\subseteq\eta$，且 $\{p(\eta)\}$ 在 $\chi$ 中无界。

这里“足够高”可具体写成 $R>\chi+\omega$，也可预先加上任意给定序数下界。条件用集合满足关系和序数参数表达，所得序数集属于 HOD。给定任何 HOD 闭无界集，用上述构造即可命中。未声称这些点在 $\mathcal J$ 意义下为正，事实上当 $\gamma\ge\omega$ 时它们与 $S$ 不交，故属于 $\mathcal J$。

**附加的约束。** 在固定 $\mathcal P_c$ 下，$\eta\notin S_c$；否则共尾度为 $\omega$ 和共同闭点已产生矛盾。尽管 $\eta$ 可按指定闭无界集定位，这并未把它送入正集 $S_c$。这正是本次固定与移动论证停止的位置。


## 5　直接在真实序列上检验第一次越过极限的时刻

固定 $p\in\mathcal P_c$。对任意 $A(v)\in S_c$，用[定理 AG](IdealSplit.md)的命中下标列定义
$$
N_p(v)=\min\{m:p(b_m(v))>A(v)\}.
$$
它在 $V$ 中存在，因为 $p(A(v))>A(v)$，而 $p$ 保持这条可数列的上确界。$N_p$ 使用了图 $p$ 本身。

**定理 AP。** 设 $\mathcal E\subseteq\mathcal D_{S_c}$ 为任意序数可定义正族，$g:\mathcal E\to\omega$ 由序数参数定义，可读取整条真实序列。存在序数可定义正子族 $\mathcal E'\subseteq\mathcal E$，使
$$
\forall v\in\mathcal E'\quad N_p(v)>g(v).
$$
对给定有限批 $\mathcal P_c$ 中的图，可让同一个 $\mathcal E'$ 同时满足全部不等式。

证明。定义 $r(v)=\max_{i\le g(v)} b_i(v)$。这是序数可定义的回退值，严格小于 $A(v)$。由定理 AD，在某个正子族上 $r(v)$ 固定为 $\xi$。取这有限批图的 $p(\xi)$ 的最大值为 $z<\chi$，再丢掉 $A(v)\le z$ 的部分。丢掉的是小族，因为极限的有界集在 $\mathcal J$ 中。剩余部分可用单个序数参数 $z$ 定义，且对所有 $i\le g(v)$ 都有 $p(b_i(v))\le z<A(v)$。证毕。

特别地，即使知道每个 $v$ 都会在某个有限位置越过极限，也没有序数可定义的统一时间上界在某个正族上有效。若能利用两图的额外结构对某个固定 $p$ 和正族给出这样的界，就能排除相应的分割。这条充分条件针对同一张图，不能针对每条序列另选图。

## 6　若只关心 HOD 中的平稳性

需区分本篇哪些结论真正用到 $\mathcal J$。在 HOD 内，$\{\alpha<\chi:\operatorname{cf}^{\mathrm{HOD}}\alpha=\omega\}$ 是平稳集，因为可在任一闭无界集中递增取可数列再取极限。其元素在 $V$ 中也有可数共尾度。把[定理 AH](IdealSplit.md)的证明用于 HOD 非平稳理想和这个集合，就能得到 $\delta$ 个两两不交的 HOD 平稳集。因此，即使 $\mathcal J$ 没有这么多互不相交的正集，也能单凭 HOD 平稳性重做第 1 至 4 节中关于外移和支配的推导。

真正依赖 $\mathcal J$ 正性的部分，是把必须移动的分量与真实序列的正子族相联系，以及第 5 节的推迟结论。把普通 HOD 平稳分量直接当成真实序列的正集，会在这里遗漏关键前提。


## 7　同一个临界点，越过极限的时间可以相差任意远

固定第 3 节的 $\mathcal P_c$ 和 $\eta$。以下结果需要 $S_c$ 是 $\mathcal J$ 正集。所有图具有同一临界点、同一高度，并固定构造时选定的同一组标记。

**定理 AQ。** 存在 $S_c$ 的一个子集 $Y\in\mathrm{HOD}$，使 $S_c\setminus Y\in\mathcal J$。对每个 $A(v)=\alpha\in Y$，每个充分晚的 $m$，以及每个 $\alpha\le z<\chi$，均有 $p,q\in\mathcal P_c$ 满足
$$
\boxed{\quad
\forall i\le m\quad p(b_i(v))<\alpha,\qquad
q(b_m(v))>z,\qquad p(\alpha),q(\alpha)>\alpha .
\quad}
$$
所以 $N_q(v)\le m<N_p(v)$。即使同时固定临界点、真实序列和待测下标，仍不能仅凭这些信息判断取像是否越过极限。

证明。定义 $g(\xi)=\min\{p(\xi):p\in\mathcal P_c\}$。这是 HOD 中的 $\chi\to\chi$ 函数，因为整个图族是序数可定义的，且取的是序数最小值。令 $Y$ 为 $S_c$ 中严格高于 $\eta$ 且对 $g$ 封闭的点。去掉的部分在 HOD 中非平稳，因而属于 $\mathcal J$。

固定 $v,m$。对 $\xi=\max_{i\le m} b_i(v)<\alpha$，取达到 $g(\xi)$ 的一张 $p$，则所有 $p(b_i(v))\le g(\xi)<\alpha$。另一方面，[命中下标的收敛](TraceLimits.md)保证充分晚的 $m$ 满足 $b_m(v)\ge\eta$。由定理 AL 的最小见证性质，取 $q(\eta)>z$ 即可。最后两个严格不等式来自引理 AJ。这里每次只用有限次存在量词，没有为所有 $m$ 选出一张图表。

**同一条序列上的有限条件。** 令
$$
Z_m(v)=\{p\in\mathcal P_c:\forall i\le m\quad p(b_i(v))<A(v)\}.
$$
于是每个 $Z_m(v)$ 非空，但 $\bigcap_{m<\omega}Z_m(v)=\varnothing$，因为每张图都有有限的 $N_p(v)$。而且没有任何一个 $Z_m(v)$ 可用有限多张图代表所有后续条件。任给有限多张图，越过极限的时刻有一个有限最大值。

**可进一步固定图的有界截段信息吗。** 对任一序数可定义的非空子族 $\mathcal Q\subseteq\mathcal P_c$，把 $\eta$ 换为 $\mathcal Q$ 的第一个无界点，定理 AQ 的证明仍然适用，不需要复合封闭。若一致地给出少于 $\chi$ 个这样的子族，则由 $\chi$ 完备性，可以同时取一个共同的 $Y$，在每个子族内分别应用结论。各子族开始适用的步数不必有共同自然数界。这个说法仅涉及序数可定义的子族，任意指定一张图的整个非序数可定义限制，可能破坏定理 AL 的前提。

