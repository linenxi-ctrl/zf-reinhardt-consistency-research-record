# 任意长度的测试表保留每一种精确次数

第三十五轮　2026-12-28　[区间定理](FixedGaps.md) · [上一轮的问题](CommonPatterns.md) · [本轮总结](Round35Summary.md)

## 1　结论

沿用[小投影](SmallProjection.md)的指定层和[上界记号](EventualClosure.md)。采样 $\vec\beta$ 可以是任意严格递增、共尾于 $\eta$ 的 $\omega$ 序列。记

$$
P_{\vec\beta}(x)=\{i>0:S_{\beta_i}(x)<S_{\beta_{i-1}}(x)\},
\qquad N_{\vec\beta}(x)=|P_{\vec\beta}(x)|.
$$

对 $\delta$ 上任意可良序的闭无界集族 $\mathcal C$，有

$$
\begin{aligned}
&\forall C'\in j(\mathcal C)\ \forall l<\delta\ \exists L\in(l,\delta)\
\forall\vec\beta\ \forall n<\omega\ \exists x\in C'\cap(l,L)\\
&\hspace{46mm}\operatorname{cf}(x)=\omega,\qquad N_{\vec\beta}(x)=n .
\end{aligned}
\tag{1}
$$

**没有表长上限，也无需抽取子列。** 每个成员和下界可先确定自己的一个有界区间，之后允许任意采样以及任意有限次数。给源表加入全部有限交，可知 (1) 还适用于任意有限多个目标成员的交。给定源端 $\gamma\times Y$ 编号的表且 $\delta\npreceq^*Y$ 时也成立，先按 $Y$ 求交，见[上界交换第 4 节](EventualClosure.md)。

另有更细的结论。对于每条 $\vec\beta$，有同一个无限集 $R\subseteq\omega\setminus\{0\}$，使每个上述 $C'$ 都能找到 $k<\omega$，其后 $R$ 中的**任意有限子集**都能在 $C'$ 的每个尾段作为精确的 $P_{\vec\beta}(x)$ 出现。$R$ 与表及成员无关。下文的构造允许 $k$ 依赖该成员，若许多枚举有共同的交换阈值，$k$ 也可统一。[全记录定理](AllRecords.md)另证闭无界情形能统一取 $k=0$。

## 2　先制造单次下降的序数

固定 $\vec\beta$，写 $s_i=S_{\beta_i}$。从 $r_{-1}=0$ 开始递归。给定前一阶段 $r_{m-1}$，令 $b_m=\beta_{r_{m-1}}$。取[区间定理第 2 节](FixedGaps.md)中适合 $b_m$ 的最小正则基数 $\tau_m$，写 $w_m=\sup j\,''\tau_m$。令

$$
r_m=\min\{i:s_i(w_m)<j(\tau_m)\},\qquad
q_m=s_{r_m}(w_m).
$$

由该文 (3)，$r_m>r_{m-1}$ 且存在。由于 $q_m$ 在 $H_{\beta_{r_m}}$ 中，且 $w_m\le q_m<j(\tau_m)$，

$$
s_i(q_m)=
\begin{cases}
j(\tau_m)& i<r_m,\\
q_m & i\ge r_m.
\end{cases}
\tag{2}
$$

第一行利用 $[w_m,j(\tau_m))$ 在对应高度没有候选，第二行利用集合递增。这里将 $w_m$ 换成它第一次下降后的读数，避免它后来可能继续下降。这一序列只用最小序数递归。令 $R=\{r_m:m<\omega\}$。

## 3　把有限多次变化放进同一个序数

取任意 $m_0<\cdots<m_{k-1}$，$k\ge1$。以序数 $\eta$ 为底，令 $A=\eta^\omega$，$B_0=A$，当 $1\le a<k$ 时令 $B_a=\eta^{k-a}$。定义

$$
v=\sum_{a<k}B_a\cdot q_{m_a}+\omega.
\tag{3}
$$

所有系数严格小于 $\eta$，相应的和按从左到右的序数加法计算。$v<A\cdot\eta<\delta$。最后的 $+\omega$ 保证可数共尾度。每个位置以后剩余的和严格小于该位置的 $B_a$。这是有限序数多项式的直接估计，最低乘数至少为 $\eta$。特别地，

$$
A\cdot w_{m_0}<v<A\cdot j(\tau_{m_0}).
\tag{4}
$$

**逐项求值。** 给定阶段 $i$。若已达到 $r_{m_{k-1}}$，全部系数、乘数和 $\omega$ 都在 $H_{\beta_i}$ 中，故 $s_i(v)=v$。否则取最小 $a$ 使 $i<r_{m_a}$，令 $p=\sum_{e<a}B_e q_{m_e}$。则

$$
s_i(v)=p+B_a\cdot j(\tau_{m_a}).
\tag{5}
$$

理由是 $p,B_a,j(\tau_{m_a})$ 均在该层内，故右端是合格上界。若有更小的候选 $y$，先取唯一的余项 $z$ 使 $p+z=y$，再取 $z$ 对 $B_a$ 的左除商 $c$。这两步都是有给定参数的序数运算，逐点复合代表即可保证结果还在 $H_{\beta_i}$。由 $v\le y<p+B_a j(\tau_{m_a})$ 得
$q_{m_a}\le c<j(\tau_{m_a})$，违反 (2)。

阶段 $i$ 到达某个 $r_{m_a}$ 时，首次未出现的系数向右移动，或全部出现。新读数严格小于 $p+B_a(q_{m_a}+1)$，而这个界不超过旧读数。其余阶段由 (5) 知读数不变。故

$$
P_{\vec\beta}(v)=\{r_{m_0},\ldots,r_{m_{k-1}}\}.
\tag{6}
$$

这个构造已经给出任意采样下次数无界的独立证明。它没有用[上一轮的序型估计](FiniteDepthBound.md)或任意函数族的非支配定理。

## 4　将同一次数与所有指定阶段一起送进测试集

对给定 $C'$，取其连续严格递增枚举 $h$。[上界交换定理](EventualClosure.md)给出阈值 $t<\eta$。取 $M$ 使 $b_m\ge t$ 对 $m\ge M$ 成立。这是可能的，因为 $r_m$ 严格递增且 $\vec\beta$ 共尾。

给定 $l<\delta$，以[区间定理第 4 节](FixedGaps.md)的闭无界集 $D$ 及枚举 $d$ 为参数。它们只依赖 $l,h,j,\delta$，与 $\vec\beta$ 无关。取

$$
L=j(d)(A\cdot\eta).
$$

对满足 $m_0\ge M$ 的任意有限非空记录，按 (3) 构造 $v$，令

$$
z=j(d)(v),\qquad x=h(z).
$$

由 (4) 及区间定理 (5)，$z$ 严格位于 $\rho=d(A\cdot\tau_{m_0})$ 与 $j(\rho)$ 之间。该区间由 $h$ 保持，故 $l<x<L$。$j(d)$ 在所有高度与上界交换，$h$ 在此区间也在所有高度与上界交换。两个函数严格递增、连续，所以

$$
x\in C',\qquad \operatorname{cf}(x)=\omega,\qquad
P_{\vec\beta}(x)=P_{\vec\beta}(z)=P_{\vec\beta}(v).
$$

零次在同一个区间 $(l,L)$ 中另行取点。令 $x=d(\omega)$，它是 $D$ 中可数共尾度点。$h(x)=x$ 且由可数共尾度处的连续性 $j(x)=x$，因此 $x\in C'\cap H_0$。又 $d(\omega)=j(d)(\omega)<L$。没有要求此点在上面的某个开空隙内部。

任取 $n$ 个足够晚的 $r_m$ 即得 (1) 的正次数情形。空记录由零次给出。这也证明第 1 节关于 $R$ 的结论。$\square$

## 5　可以交换哪些量词

* 一条给定的原采样可以用于一切表、一切目标成员以及全部精确次数。不同成员的证人、次数发生在哪些阶段、容纳它们的有界区间可以不同。
* 对固定采样和每个给定成员，甚至在其一个有界区间内，去掉 $R$ 的有限初段后，每个有限记录都出现。
* **后续补强。** [全记录定理](AllRecords.md)证明任意可良序表的像的各成员都实现每一份实际出现的记录。上述原证明还适合推广到不连续枚举。任意给定的可数交能否保留所有记录仍未解决，[上一轮的覆盖障碍](CommonPatterns.md)仍用于此问题。
* 没有证明 $j(D)$ 的某个尾段必定包含在 $C'$ 中。两端点固定只在所构造的区间内给出交换性。更没有把相交结论推广到 $V$ 的所有闭无界集，$J\,''\delta$ 的闭包仍避开正次数的可数共尾度点。

[局部表示与取交](LocalClubCodes.md)给出更广的充分条件和可数交失败的必要条件。[无界集上的正次数](UnboundedPatterns.md)处理枚举不连续的情形。[区间内的次数分布](BlockSpectrum.md)精确计算同一次数能连续出现的长度。
