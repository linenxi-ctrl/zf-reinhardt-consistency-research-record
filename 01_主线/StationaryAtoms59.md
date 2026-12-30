# 第59轮　所有相关宽度上的闭无界滤子原子

> **原稿第2节撤回并已另补。** 对 Goldberg 引理2.7 的临界点范围使用过宽。请以[独立修正证明](../04_审计/Round59Correction.md)取代第2节的存在论证。后续引用均须使用修正版，原文保留备查。

2026-12-29　[理论](../04_审计/ConsistencyCalibrationTheory.md) · [指定后继的外部定理核对](SuccessorMeasure.md) · [小族分离](CanonicalLift48.md) · [短行合并](RowQuotient49.md)

## 1　结论

在完整 $T_{\rm set}^j$ 的指定层，令 $\delta=\eta^+$，$\eta=\sup_n\eta_n$，$\lambda=\sup_n\kappa_n<\eta$。若 $B\ge\delta$ 是正则基数，$\tau<B$ 是无限正则基数，记
$$
 S_\tau^B=\{x<B:\operatorname{cf}(x)=\tau\},\quad
 \mathcal F_{B,\tau}=\{X\subseteq B:\exists D\subseteq B\text{ 闭无界},\
                                      D\cap S_\tau^B\subseteq X\}.
$$
称平稳集 $A\subseteq B$ 为原子，当且仅当 $A$ 不能分为两个平稳集。记
$$
                 H_A=\{X\subseteq B:A\setminus X\text{ 非平稳}\}.
$$
原子恰给出普通闭无界滤子限制到 $A$ 后的超滤子。

**定理。** $S_\tau^B$ 模非平稳集可以分成少于 $\lambda$ 个两两不交的平稳原子。每个 $\delta$ 完备、包含 $\mathcal F_{B,\tau}$ 的超滤子恰为其中一项的 $H_A$。反向每项 $H_A$ 都 $\delta$ 完备。当 $B=r_a$、$a<\kappa$ 且 $\tau=\kappa$ 时，原子数严格小于 $\kappa_1$。当 $B=C$ 且 $\tau=\kappa_1$ 时，原子数严格小于 $\kappa_2$。

进一步，若 $B$ 以下的无限正则基数可用长度至多 $\eta$ 的序数列枚举，则有一份长度至多 $\eta$ 的**共同原子划分**，覆盖 $B$ 的一个闭无界集，且与 $B$ 上全部 $\delta$ 完备并含所有闭无界集的超滤子一一对应。特别适用于 $r_a$、$a<\kappa$ 和 $C=r_\beta$。

注意这里的原子只保证 $\delta$ 完备。若 $B>\delta$，全体原子不必都是 $B$ 完备。原子性也没有包含正规性。

## 2　逐项核对外部定理

用 Goldberg [《Measurable cardinals and choiceless axioms》定理3.3、3.12](https://arxiv.org/abs/2106.05916)，采用其第15至16页关于原子的论证。以下将参数写清，未将一般正则宽度直接当成 almost supercompact 基数的后继。定理3.12所需第三个参数取 $\varepsilon=\eta$。

取足够高的固定极限秩段 $V_L$，$k_n=j^n(j\restriction V_L)$。$L$ 留出 $B$、全部相关幂集、图和判定所需余量。由[尾固定证明](AllClubMeasures49.md)，对某个 $n$ 有
$$
             e=k_n,\quad e(B)=B,\quad e(\tau)=\tau,\quad
             c=\operatorname{crit}(e)=\kappa_n<\eta .
$$
在两个指定例子可分别取 $n=1,2$。这里 $j^n$ 是普通复合，$k_n$ 本身是集合图。

令 $p=e\,''B$，$U=\{X\subseteq\mathcal P(B):p\in e(X)\}$。这是 $\mathcal P(B)$ 上正规细超滤子。对角交在 $p$ 的每个元素处用其唯一源下标验证，细性用 $e(\xi)\in p$。所有短于 $c$ 的给定交保留，而前 $c$ 个细性集合的交不保留，因为 $c\in e(c)\setminus p$。故 $U$ 非主且 $\kappa_U=c$。

$\mathcal F_{B,\tau}$ 为真滤子。任一闭无界集含一条长 $\tau$ 的严格递增连续列的上确界，只需按最小下一点递归，故 $S_\tau^B$ 平稳。由于 $\eta$ 是 almost supercompact 且 $\operatorname{cf}(B)=B\ge\eta$，Goldberg 定理3.3给普通闭无界滤子 $\eta$ 完备。对 $X\in\mathcal F_{B,\tau}$ 用 $X\cup(B\setminus S_\tau^B)$ 便得 $\mathcal F_{B,\tau}$ 的相同完备性。这里没有逐项选取闭无界集。$e$ 固定定义参数，所以 $e(\mathcal F_{B,\tau})=\mathcal F_{B,\tau}$。在 $e\restriction B$ 的非零极限闭合点与 $S_\tau^B$ 的交上，用 $e(\tau)=\tau$ 得逐点固定。故 $p$ 包含此交，从而 $p\in\mathcal F_{B,\tau}$，即 $\mathcal F_{B,\tau}\in U$。不需要 $p$ 闭，也不需要固定点集闭。

为核对细超滤子 $W$，在[指定后继补证第4节](SuccessorMeasure.md)中把 $Y$ 取为 $\mathcal P(B)$，把 $\mu$ 取为 $\eta$。所用构造只要求 $Y$ 是给定集合、$c<\eta$ 和 $\eta$ 的反射性质。具体地，取极限高度 $\nu$ 超过全部 $W$ 候选的最小失败秩界，按 Goldberg 引理2.7 的反射取 $\pi:V_{\bar\nu}\to V_\nu$，$\bar\nu<\eta$，$\operatorname{crit}(\pi)>c$，$\pi(\bar Y)=Y,\ \pi(\bar\eta)=\eta$。令
$$
 \bar W=\{A\subseteq\mathcal P(\bar Y):\pi\,''\bar Y\in\pi(A)\},
                      \qquad W=\pi(\bar W).
$$
用 $\pi(f)(\pi\,''\bar Y)$ 嵌入每个源段内序数商，得像端良基性，并由高度余量得实际良基性。$W$ 细且对 $c$ 项交封闭，故 $c^+$ 完备。$\pi\,''\bar Y$ 可单射入某个 $V_b$、$b<\eta$，从而 $W$ 集中在能单射入某个 $V_b$、$b<\eta$ 的集合上。因 $b<\eta$ 时 $\Theta(V_{b+1})<\eta$，此类 $\sigma$ 满足 $\operatorname{hartogs}(\mathcal P(\sigma))<\eta$。这核对了定理3.12的最后输入。

得到少于 $c$ 个 $\mathcal F_{B,\tau}$ 原子的划分，分别与 $S_\tau^B$ 相交即得所需普通平稳原子。$\eta$ 奇异且共尾度为 $\omega$，对给定 $\eta$ 项的交先取 $\eta_n$ 个初项的交，再取可数交，得到 $\delta$ 完备。任何扩张的 $\delta$ 完备超滤子必须包含其中一块，否则交各块的补集即矛盾。一旦包含原子 $A$ 就等于 $H_A$。两个不交原子给不同测度，证明第1节第一部分。

## 3　同时选择原子块只需一次分离

在所列宽度，任一包含全部闭无界集的 $\delta$ 完备超滤子集中于一个共尾度层，因非零极限点构成闭无界集且层数至多 $\eta$。记这类测度全族为 $\mathscr A_B$。由[测度良序](MeasureCodes48.md)有统一良序，对不同共尾度层限制同一良序。由第2节每层的序型小于某个 $\kappa_n<\lambda$，故用层号及层内位置可将全族单射到 $\eta\times\lambda$，可由至多 $\eta$ 个位置枚举。这里是从给定良序取唯一位置，未为各层选一张独立划分。

对 $\mathscr A_B$ 使用[小族分离](CanonicalLift48.md)的长度 $\eta$ 版。具体地，对有序对 $H\ne H'$ 的非空差集 $H\setminus H'$ 用一次 $V_\eta$ 部分表命中，所有位置标签保留。对 $x<B$ 取它在表中的成员比特模式，实际模式族按首次出现排序，由 $\delta$ 不注入 $V_{\eta+1}$ 得其序型 $<\delta$。各 $H$ 的判断模式唯一，不同测度的模式不同。交不合格模式纤维的补集得
$$
               A_H\in H,\qquad A_H\cap A_{H'}=\varnothing
                               \quad(H\ne H').
$$
可把 $A_H$ 再限于对应共尾度层。若有平稳集 $T$，则某层与它的交仍平稳，因为普通闭无界滤子 $\delta$ 完备。由第2节某个 $H$ 含 $T$。因此每个 $A_H$ 都是原子，否则两个平稳子块分别被某些测度包含，而包含其任一子块的测度都只能是 $H$。同理，所有 $A_H$ 的并的补集非平稳。由此得到一份共同划分。

对 $B=r_a,\ a<\kappa$ 或 $B=C$，存在这样的**允许划分**。用 $B,\delta,\eta$ 及全族的纯定义断言共同划分存在。所需参数有序数输入，用[单个允许见证](ClubWitness49.md)取得整个划分函数。每只 $H$ 的序数输入可由 $M$ 上高完备测度良序的一次像，对相应底集的延长测度按共尾度重排得到，位置 $<\delta<s$。也可逐个使用 $H$ 与划分的序数输入。此处只把划分当作允许测试，未称全体非平稳集都有允许的避开它的闭无界集。

## 4　端点及源行的平稳集判据

对任一 $\mathscr A_B$ 中的 $H$，设其原子为 $A_H\subseteq S_\tau^B$、$\tau<\delta$，且 **$H$ 为 $B$ 完备**。由[共尾表判据](LadderRanks49.md)有
$$
 \boxed{\quad
 \operatorname{cf}(a(H))=\tau\quad\Longleftrightarrow\quad
 \exists T\subseteq A_H\text{ 平稳，存在一张表在 }T\text{ 逐点给出长 }\tau
                              \text{ 的严格递增共尾列}.\quad}\tag{1}
$$
由原子性，$T\subseteq A_H$ 平稳等价于 $T\in H$。由此得到两个方向。若有一张表，按递归连续化也可以得到闭共尾列。反向所需短行合并在 $\tau<\delta$ 时适用。

取 $B=C$ 时，对每个 $d\in D_0$ 有 $d\in A_{E_d}$，因为 $A_{E_d}$ 是允许测试且属于 $E_d$。特别地，端点下 $z$ 落在 $S_{\kappa_1}^C$ 的一块上。低支等价于此块有一个平稳子集承载共尾表，高支则禁止**任何**这样的平稳子集。同样在源宽度处，$\rho_G=\kappa$ 等价于 $G$ 的原子有一个这样的平稳子集。

还有一个等价写法。对这些 $H$，若 (1) 成立，**存在一张长 $\tau$ 的函数列 $(f_i)$** 使每一 $i$ 的推前在所取共尾表有相应性质。若 $H$ 是 P 见证或 $F$ 且取低共尾支，则可以更明确，取沿闭点枚举的整张代表表，每一 $i$ 都推到一只含全部闭无界集的 $B$ 完备测度。因此对每个闭无界集 $D\subseteq B$，
$$
         \{x\in A_H:\forall i<\tau\ f_i(x)\in D\}\in H.
$$
这是由短行合并给定的同一张表及完备性得到的。没有对所有 $D$ 同时取交。

**文献边界。** Larson 与 Shelah [《Splitting stationary sets from weak forms of Choice》定理3.1、5.1](https://arxiv.org/abs/1003.2477) 区分了带选择假设的强分裂及 ZF 下的退缩替代结论。这里没有 $\mathrm{DC}_\tau$，也没有整个 $S_\tau^B$ 的共尾表。因此不能用定理3.1否认 (1)。原子上的退缩无界函数不违反本篇任何一步。

本篇使用纯公式初等性及集合限制图、含 $j$ 的分离替代，未用 AC、DC、可数选择、长商截面或一般超幂初等性。
