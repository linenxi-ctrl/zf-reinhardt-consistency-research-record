# 任意长度为 $\eta$ 的区间内，次数恰好从哪里开始

第三十五轮　2026-12-28　[指定时点的构造](ExactPatterns.md) · [无界集上的正次数](UnboundedPatterns.md) · [摘要](Round35Summary.md)

固定任意采样 $\vec\beta$，简写 $H_i^*=H_{\beta_i}$，$s_i=S_{\beta_i}$。对 $x<\delta$ 记 $e(x)=\min\{i:x\in H_i^*\}$。取 $P(x)$ 为所有下降到达阶段，$N(x)=|P(x)|$。若 $P(x)$ 为空则 $e(x)=0$，否则 $e(x)=\max P(x)$。

## 1　左除商和余数怎样决定次数

对 $x<\delta$ 和 $q<\eta$，

$$
s_i(\eta x+q)=
\begin{cases}
\eta\,s_i(x)&i<e(x),\\
\eta x+s_i(q)&i\ge e(x).
\end{cases}
\tag{1}
$$

第一行中任何候选的左除商都在 $H_i^*$ 内且不小于 $x$，故至少为 $s_i(x)$。第二行中 $\eta x$ 已在 $H_i^*$ 内，取余项给出最小性。注意 $s_i(q)<\eta$，因为 $\eta_n$ 在 $\eta$ 下共尾并逐项固定。若 $e(x)>0$，切换时新值严格小于 $\eta(x+1)$，旧值至少为 $\eta(x+1)$。所以

$$
P(\eta x+q)=P(x)\ \cup\ \{i\in P(q):i>e(x)\}.
\tag{2}
$$

取严格大于很重要。切换处的下降已经在 $P(x)$ 中计算过一次。

## 2　有限个额外阶段可以在 $\eta$ 内实现

取[单次下降构造](ExactPatterns.md)中同一个 $R=\{r_m:m<\omega\}$。给定任何有限非空 $F\subseteq R$，可在 $\eta$ 内共尾多个 $q$ 上实现 $P(q)=F$，同时使 $\operatorname{cf}(q)=\omega$。

写 $F=\{r_{m_0}<\cdots<r_{m_{k-1}}\}$。给定下界 $a<\eta$，取一个固定基数 $B=\eta_p$ 严格超过 $a,\omega$ 和全部 $j(\tau_{m_d})$，这里下标 $p$ 表示列号。令

$$
q=\sum_{d<k} B^{k-d}\cdot q_{m_d}+\omega.
$$

这是有限个序数幂的和，$a<q<B^{k+1}<\eta$。各系数和候选上界均小于 $B$，所以与[精确记录式 (5)](ExactPatterns.md)相同的左除证明给出 $P(q)=F$。空记录用超过 $a$ 的某个固定点加 $\omega$ 即可。

## 3　精确区间定理

给定 $u<\delta$，唯一写作 $u=\eta x+a$，$a<\eta$。则 $u+\eta=\eta(x+1)<\delta$，因为 $a+\eta=\eta$。有

$$
\{N(y):u\le y<u+\eta,\ \operatorname{cf}(y)=\omega\}
=\{n<\omega:n\ge N(x)\}.
\tag{3}
$$

去掉共尾度条件，等式仍成立。每一种允许的次数都在区间的每个尾段出现。

下界由 (2)。对 $n\ge N(x)$ 取 $R$ 中严格晚于 $e(x)$ 的 $n-N(x)$ 个阶段，按第 2 节在任意给定下界和 $a$ 以上取 $q<\eta$。令 $y=\eta x+q$ 即可。$\square$

## 4　恒定区间的长度界

若 $n>N(x)$，则对每个 $0<\sigma<\eta$，在 (3) 的区间内任意晚处都有一个长为 $\sigma$ 的子区间，其上每一点的次数都为 $n$。

在第 3 节选取的非空 $F$ 中，使最后一个阶段 $r=\max F$ 满足 $\beta_r>\sigma$。选 $B$ 时也使之超过 $\sigma$。将第 2 节的表达式去掉 $+\omega$，记所得数为 $q_0$。对每个 $d<\sigma$ 和每个 $i<r$，[式 (5)](ExactPatterns.md) 中首次尚未读到的系数不变，后续余段仍小于该位置的乘数，故 $q_0+d$ 与 $q_0$ 的读数相同。在 $r$ 及以后，因为 $d\in H_r^*$，已经读到 $q_0+d$ 本身。故整个 $[\eta x+q_0,\eta x+q_0+\sigma)$ 都符合同一次数要求。

于是对任意给定 $n>0$，在整个 $\delta$ 内，次数恒为 $n$ 的连续区间的长度上确界为 $\eta$，但取不到。正向取共尾多个 $x\in H_0$，有 $N(x)=0$，使用上一段。反向任何长度至少为 $\eta$ 的区间都含有 (3) 的区间，其次数无界。

**零次有可达到的最大值。** 对任意 $\beta<\eta$，写 $m_\beta=\min(\eta\setminus H_\beta)$，其存在也可直接由[固定空隙式 (3)](FixedGaps.md)得到。若 $a\in H_\beta$，对每个 $d<m_\beta$ 都有 $a+d\in H_\beta$，但 $a+m_\beta\notin H_\beta$，否则取左端 $a$ 之后的余项即恢复 $m_\beta$。因此零次集合 $H_{\beta_0}$ 所含连续区间的最大长度恰为 $m_{\beta_0}<\eta$，并且可以在任意晚处达到。

## 5　满足局部条件的稀疏无界集

令 $g$ 是满足[局部表示条件](LocalClubCodes.md)的无界集 $X$ 的递增枚举。对 $n>0$，考察使 $N(g(i))=n$ 恒成立的连续**索引**区间。它们的长度上确界仍为 $\eta$，仍然取不到。

**不能达到 $\eta$。** [不连续枚举公式 (3)](UnboundedPatterns.md)在所有充分晚的采样高度上对每个输入成立，即使输入不在特殊区间内。因此某个统一阶段以后的每次严格下降都由 $g$ 保留。原来的每个长为 $\eta$ 的索引区间上次数无界，删掉有限多个早期阶段以后仍然无界。

**达到每个更小的长度。** 给定 $\sigma<\eta$ 及任意下界。照[无界集定理第 3 节](UnboundedPatterns.md)取辅助闭无界集的枚举 $d$。用[精确记录式 (3)](ExactPatterns.md)选一份长为 $n$ 的非空记录，首位置足够晚以适用固定区间，末位置 $r$ 满足 $\beta_r>\sigma$。记去掉末尾 $+\omega$ 之后的和为 $v_0$。因为每个位置的乘数都至少为 $\eta$，在末次下降之前有
$v_0+\sigma<s_{r-1}(v_0)$。取 $z=j(d)(v_0)$，则

$$
z+\sigma\le j(d)(v_0+\sigma)<j(d)(s_{r-1}(v_0))=s_{r-1}(z).
$$

第一步只用严格递增映射不缩短区间序型。$z$ 可以等于特殊区间左端点 $\rho$，且整个 $[z,z+\sigma)$ 严格低于右端点 $j(\rho)$。[不连续枚举第 3 节](UnboundedPatterns.md)的转移公式包括这个左端点。

对 $e<\sigma$，$z+e$ 在第 $r$ 阶段已属于 $H_r^*$，此前与 $z$ 读数相同。故整个索引区间都给出同一份精确记录，应用 $g$ 后仍然相同。这里断言的是 $X$ 按自身顺序连续的 $\sigma$ 项，未断言 $X$ 含有一段连续序数。$\square$

零次在稀疏集合中甚至可能完全缺失。取[不连续枚举第 2 节](UnboundedPatterns.md)中 $k$ 的向下逆运算 $d_0$，则 $d_0(g(x))=x$。取 $t\ge\beta_0$ 足够大使 $H_t$ 对 $d_0$ 封闭。若 $g(x)$ 是零次点，则 $g(x)\in H_{\beta_0}\subseteq H_t$，从而 $x\in H_t$。故连续零次索引区间的长度至多为 $m_t$。

## 6　多张表的共同输入

给定一列严格递增函数 $g_i:\delta\to\delta$（$i<\delta$），按[不连续枚举第 2 节](UnboundedPatterns.md)构造各自的 $k_i$ 和向下逆运算 $d_i$。若存在 $t<\eta$，使得每个高度 $\beta\in[t,\eta)$ 的 $H_\beta$ 都对全部 $g_i,k_i,d_i$ 封闭，就能同时处理任意预先指定的初段。给定 $a<\delta$，在构造辅助闭无界集时同时对 $j\restriction\delta$ 及 $i<a$ 的全部连续函数 $k_i$ 取闭合点。该列已给定，正则性保证每次求上确界仍低于 $\delta$。所有 $k_i$ 在同一特殊区间上固定两端点。

所以对任意 $\sigma<\eta$、任意 $n>0$，在任意晚处能找到同一个长为 $\sigma$ 的索引区间，其上每个输入与它在所有 $g_i$（$i<a$）下的输出都具有同一份长为 $n$ 的记录。第 5 节的构造对整列只需做一次。没有将共同阈值从逐项存在性推出。
