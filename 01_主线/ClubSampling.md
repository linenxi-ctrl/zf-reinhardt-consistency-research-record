# 固定测试集后，能否同时读到每一种下降次数

第三十四轮　2026-12-28　[序型上界](FiniteDepthBound.md) · [本轮摘要](Round34Summary.md)

沿用 $J,\eta,\delta,H_\beta,S_\beta$ 以及任意严格递增共尾的 $\vec\beta\in{}^\omega\eta$。对 $x<\delta$，把所有严格下降的到达阶段记为

$$
P(x)=\{i\geq1:S_{\beta_i}(x)<S_{\beta_{i-1}}(x)\}.
$$

每个 $P(x)$ 都有限，$N_{\vec\beta}(x)=|P(x)|$。若 $0=a_0<a_1<\cdots$，记 $\vec\beta|a=\langle\beta_{a_k}:k<\omega\rangle$。由单调性，

$$
N_{\vec\beta|a}(x)=|\{k:P(x)\cap(a_k,a_{k+1}]\ne\varnothing\}|.
\tag{1}
$$

## 1　有限集引理（ZF）

设 $\mathcal A$ 是正整数的有限子集组成的族，成员大小无界。则有同一列 $a$，使每个正整数 $n$ 都是某个 $P\in\mathcal A$ 命中的区间 $(a_k,a_{k+1}]$ 的个数。

**证明。** 先构造 $Q\subseteq\omega\setminus\{0\}$。依次决定每个正整数是否属于 $Q$，始终要求与已定初段一致的 $P\in\mathcal A$ 大小无界。两种决定中至少一种可行，否则取两个界的最大值即可反驳此前的无界性。优先取不属于。这样选出的 $Q$ 本身可以有限，甚至为空。

已取 $0=a_0<\cdots<a_s$，并已给 $1,\ldots,n-1$ 都找到证人，其所有元素均不超过 $a_s$。保持 $Q$ 在这 $s$ 个区间中只命中 $t\leq n-1$ 个。起步 $s=t=0$。

取 $P\in\mathcal A$，使它在 $[1,a_s]$ 上与 $Q$ 一致，且在 $a_s$ 以后至少还有 $n-t$ 个元素。取二进制编码最小的可行有限集即可。令 $d=n-t$，将余下元素依次写为 $p_1<\cdots<p_l$。接在 $a_s$ 后面加上

$$
p_1,\ldots,p_{d-1},p_l.
$$

当 $d=1$ 时只加末项。新添 $d$ 个区间都被 $P$ 命中，且已包住 $P$ 的全部元素。因此 $P$ 的最终次数恰为 $t+d=n$，旧证人不再改变。$Q$ 的命中数至多增加 $d$，故至多为 $n$，足以继续。每步至少增加一个界点，不需要依赖选择。$\square$

这条引理不要求存在一条由 $\mathcal A$ 的成员按包含关系组成的无穷链。也不能要求命中零个区间，除非空集属于 $\mathcal A$。

## 2　对像中新索引的统一子列

**定理。** 令 $\mathcal G$ 是任意可良序的严格递增函数 $\delta\to\delta$ 的族，$g\in j(\mathcal G)$。给定 $\vec\beta$ 后，有一条从首项开始的子列 $\vec\beta|a$，使所有正整数 $n$ 都在 $\operatorname{ran}g$ 上作为精确次数共尾出现。更强地，有共尾多个两两分离的有界索引区间 $I$，使

$$
\forall I\ \forall n\ge1\ \exists i\in I
\qquad N_{\vec\beta|a}(g(i))=n.
\tag{2}
$$

**证明。** 用[任意采样定理 (1)](FiniteDepthBound.md)从零开始递归作 $\delta$ 个区间 $I_\nu=[l_\nu,u_\nu]$。令 $l_\nu=\sup_{\xi<\nu}(u_\xi+1)$，由正则性它小于 $\delta$。令 $u_\nu$ 是使区间中 $|P(g(i))|$ 无界的最小右端点，只要求对给定的原序列成立。记

$$
\mathcal A_\nu=\{P(g(i)):i\in I_\nu\}.
$$

这些族全都属于 $V_\eta$。若每一类相同的 $\mathcal A_\nu$ 只在有界多个索引上出现，则将该族映到相应索引加一的上确界，会给出从 $V_\eta$ 的子集到 $\delta$ 的无界函数。由 $\Theta(V_\eta)=\delta$ 和正则性不可能。故有一族 $\mathcal A$ 在共尾多个区间上重复。

对这一份 $\mathcal A$ 用第 1 节的引理，借 (1) 即得 (2)。各区间的具体见证只断言存在，无须同时选出。由 $g(i)\ge i$ 得到共尾性。若原序列逐项被 $j$ 固定，所得子列仍逐项被固定。$\square$

## 3　闭无界集与量词顺序

设 $\mathcal C$ 是任意可良序的闭无界集族，$C'\in j(\mathcal C)$。对 $C$ 的连续递增枚举 $h_C$ 取 $g_C(i)=h_C(\omega\cdot(i+1))$。目标端相应函数的值都属于 $C'$，且共尾度为 $\omega$。第 2 节给出一条子列，所有正次数都在 $C'$ 的可数共尾度点上共尾出现。

零次甚至对任何闭无界集、任何采样都共尾出现。交上 $J\,''\delta$ 的闭包，在交集中从任意起点反复取最小的更大元素，再取可数步上确界。这个点具有可数共尾度，故属于 $J\,''\delta$，见[有限下降第 6 节](OrdinalHulls.md)。

给定有限多个 $C'\in j(\mathcal C)$，可以让它们的交集同时满足结论。在源端列出 $\mathcal C$ 所有有限子族的交，所得族仍可良序，取像后包括这些指定成员的交集。这里使用有限交，没有假定所有可数子族能同时良序编号。

目前得到

$$
\forall C'\in j(\mathcal C)\ \forall\vec\beta\
\exists a\ \forall n<\omega\ \forall\tau<\delta\
\exists x\in C'\setminus(\tau+1)
\quad \operatorname{cf}(x)=\omega,\quad N_{\vec\beta|a}(x)=n.
$$

这里构造的子列对所有 $n$ 通用，但可以依赖 $C'$。把 $\exists a$ 移到 $\forall C'$ 前面的一项充分条件见[共同记录](CommonPatterns.md)。第三十五轮的[精确次数定理](ExactPatterns.md)已直接证明原采样可以用于全部成员，无需先验证这一条件。

## 4　哪些场合可以保留原采样

如果某个闭无界集 $D$ 使 $j(D)$ 的一个尾段包含于 $C'$，则每一条原采样本身就能在 $C'$ 上得到全部精确次数。理由是[原采样的精确次数结论](FiniteDepthBound.md)和[连续枚举交换公式](OrdinalHulls.md)。

特别地，设 $\mathcal C$ 能按 $\delta\times Y$ 列出，且 $Y$ 的任何子集均不能满射到 $\delta$。即使没有给 $\mathcal C$ 指定良序也足够。把未定义处补为 $\delta$。在源端令

$$
D=\{\alpha<\delta:\forall i<\alpha\ \forall y\in Y\quad\alpha\in C_{i,y}\}.
$$

$D$ 是闭无界集。闭性逐个坐标验证。为得无界性，给定 $b<\delta$，取超过 $b$ 及所有 $\min(C_{i,y}\setminus(b+1))$（$i\le b$）的最小序数。它小于 $\delta$，因为先合并 $Y$ 坐标，再用正则性合并 $i$。重复可数次，取上确界即可。将定义随 $j$ 搬运，对于 $C'=j(\vec C)_{i',y'}$，$j(D)$ 在 $i'$ 以上的部分都包含于 $C'$。

这覆盖长度至多 $\delta$ 的有序表，也覆盖低参数 $Y=V_\eta$ 的扩充。对任意长度的有序表，若 $C'$ 的索引可写成 $j(f)(u)$，其中 $f:Y\to\gamma$ 且 $u\in j(Y)$，也可直接对 $\langle C_{f(y)}:y\in Y\rangle$ 作上述处理。

## 5　下一项检验的必要条件

如果原采样确实在某个像成员上漏掉一种精确次数，取能发生这种遗漏的最小源表长度 $\gamma$，允许更换源表，固定采样与漏掉的次数。则 $\gamma$ 是大于 $\delta$ 的初始序数，否则可重编号。任何坏索引 $\xi<j(\gamma)$ 都满足

$$
\sup j\,''\gamma\leq\xi<j(\gamma).
$$

否则截短源表即可。因而 $j$ 必在 $\gamma$ 不连续。特别地 $\operatorname{cf}(\gamma)\ne\omega$，也不能等于 $\delta$。后者因为任一给定的共尾映射 $\delta\to\gamma$ 取像后，在共尾的 $j\,''\delta$ 上仍共尾。

还可排除 $\xi=j(f)(v,u)$，其中 $f:\rho\times Y\to\gamma$，$\rho<\gamma$，$v<j(\rho)$，$u\in j(Y)$，$Y$ 如上。在源端对每行取 $\bigcap_{y\in Y}C_{f(i,y)}$，由第 4 节的上确界证明这是闭无界集。新表的像在 $v$ 处包含于原坏成员，与长度最小性矛盾。

这是对假定反例的限制，未构造反例。单靠有限集引理不能删去子列。比如只含偶数大小初段的族在原分段下漏掉所有奇数。该例属于纯组合问题，不能用它断言嵌入情形有同样的遗漏。

[后续定理](ImageClubFilter.md)将最短反例的下界提高到第一个移动的高基数，并给出同一上界适用于多项测试的条件。
