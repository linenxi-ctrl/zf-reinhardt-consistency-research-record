# 把第一次无界定位到同一个超滤子商中的一项

第三十三轮　2026-12-28　[根族的局部结构](RootFibres.md) · [本轮摘要](Round33Summary.md)

本篇把一族在序数上的无界现象，化为一个固定商良序的读数问题。取[同时分歧定理](RootFibres.md)的 $P,\eta,\delta$，只需 $P\subseteq R(J)$ 在某一坐标无界。用 $c$ 表示 $P$ **最早**无界的坐标。它不必等于该定理中所有短前缀共用的 $a$。

## 1　第一次无界一定出现跳跃

令

$$
c=\min\{\xi<\delta:\sup_{K\in P}K(\xi)=\delta\},\qquad
B=\sup_{\xi<c}\sup_{K\in P}(K(\xi)+1).
$$

由 $\delta$ 正则，$B<\delta$。所有 $K$ 固定 $\eta$，故 $\eta<c<\delta$。$c$ 不能是后继序数，因为 $K(\xi+1)=K(\xi)+1$。若 $\operatorname{cf}(c)=\omega$，沿一条给定共尾序列就有 $K(c)=\sup K\,''c\leq B$，也不可能。令 $\mu=\operatorname{cf}(c)$。由于 $c<\eta^+$，$\mu\leq\eta$，而 $\eta$ 奇异，故

$$
\omega<\mu<\eta,\qquad \mu\text{ 正则}.
$$

只取一条严格递增且连续的共尾映射 $f:\mu\to c$。从任一共尾映射递归构造即可，后继步超过前值与原映射相应项，极限步取上确界，由 $\operatorname{cf}(c)=\mu$ 不会提前到达 $c$。在 $\{K\in P:K(c)>B\}$ 中，每个 $K$ 都有 $\sup K\,''\mu<K(\mu)$，否则由 $K(f)$ 共尾得 $K(c)=\sup K\,''c\leq B$。

## 2　一个前缀、一个位置、一个超滤子

把 $K(c)>B$ 的成员按 $K\restriction V_{\mu+\omega}$ 分组。$\mu+\omega<\eta$，组标记都在 $V_\eta$ 中。若每组的 $K(c)$ 都有界，按组取上确界就得到 $V_\eta$ 的一个部分函数在 $\delta$ 内无界，违反 $\Theta(V_\eta)=\delta$ 和正则性。故有一个组 $Q$ 的 $K(c)$ 无界。

在这个组里 $K(\mu)$ 恒为某个 $\nu<\eta$。各 $K(f):\nu\to K(c)$ 共尾，所以至少存在一个 $x<\nu$ 使 $\{K(f)(x):K\in Q\}$ 在 $\delta$ 无界，否则用 $\nu<\delta$ 和正则性即可合并上界。固定最小的这种 $x$。它不属于共同的 $K\,''\mu$，否则 $K(f)(x)$ 形如 $K(f(i))$，总小于 $B$。

写 $s=\sup K\,''\mu$，这是组内相同的极限序数。对 $y<s$，取 $i<\mu$ 使 $y<K(i)$，于是 $K(f)(y)<K(f(i))<B$。连续性也给出 $K(f)(s)\leq B$。所以 $x>s$。若 $x$ 是极限，按最小性把此前每一项的界取上确界，由 $\delta$ 正则和 $K(f)$ 连续仍能压住第 $x$ 项。因此 $x=y+1$，其中 $s\leq y$，且 $\sup_{K\in Q}K(f)(y)<\delta$。

对 $A\subseteq\mu$ 定义

$$
A\in U\quad\Longleftrightarrow\quad x\in K(A)\quad(K\in Q).
$$

所有 $K$ 在 $V_{\mu+\omega}$ 上相同，故这给出**同一个**非主超滤子。它还可数完备，给定 $\omega$ 长的成员序列，取任一 $K\in Q$，$K$ 固定 $\omega$ 的每一项，$x$ 便属于相应交的像。这里用的是已给序列。

## 3　一个共同的商良序和一个共同的切口

令 $W=({}^{\mu}c)/U$，按模 $U$ 的逐点严格小于排序。对每个 $K\in Q$，定义

$$
e_K:W\longrightarrow K(c),\qquad e_K([g])=K(g)(x).
$$

相等和严格比较都由 $U$ 定义的集合判定，所以 $e_K$ 是良定义的严格序嵌入。仅用任意一个 $K$ 就能推出 $W$ 良序且序型小于 $\delta$。在 ZF 中不必诉诸“没有无限降链就良基”，也不需为每个类选择代表。

令

$$
w=\min_W\{v:\sup_{K\in Q}e_K(v)=\delta\},\qquad
B'=\max\left\{B,\ \sup_{v<_W w}\sup_{K\in Q}(e_K(v)+1)\right\}.
$$

候选至少有 $[f]$。$W$ 的序型小于 $\delta$，所以 $B'<\delta$。于是所有 $K$ 把 $w$ 以前的所有类读到 $B'$ 以下，而 $w$ 本身的读数在 $\delta$ 无界。

* 每个常值类 $[\bar\xi]$ 都严格低于 $w$。否则 $e_K(w)\leq K(\xi)<B$。所以 $w$ 的任一代表 $g$ 都满足 $\{i:g(i)>\xi\}\in U$ 对每个 $\xi<c$ 成立。特别地，$\{i:i>\zeta\}\in U$ 对每个 $\zeta<\mu$ 成立，因为 $g\,''(\zeta+1)$ 在 $c$ 有界。$U$ 是均匀的。
* $w$ 没有立即前驱。若前驱为 $[h]$，则 $i\mapsto h(i)+1$ 仍取值于极限 $c$，其类为 $[h]$ 的立即后继，故 $e_K(w)=e_K([h])+1$ 一致有界，矛盾。
* 若在 $U$ 意义下 $g$ 几乎处处为后继序数，逐点取前驱、例外处填零就得到 $w$ 的立即前驱。因此 $g$ 几乎处处为非零极限序数。

## 4　根方程把跳跃严格推过常值类的上确界

令 $\tau_\beta$ 是 $({}^\mu\beta)/U$ 的序型，$\beta\leq c$。这些商都是 $W$ 的初段。具体地，$0<\beta<c$ 时，低于 $[\bar\beta]$ 的类在 $U$ 意义下几乎处处小于 $\beta$，把例外值换成零即可。$\beta=0$ 时初段为空。于是 $[\bar\beta]$ 在 $W$ 中的位置恰为 $\tau_\beta$。

**先证 $\tau_\beta<c$ 对每个 $\beta<c$ 成立。** 任取 $K\in Q$。由初等性，$K(\tau_\beta)$ 是 $({}^{\nu}K(\beta))/K(U)$ 的序型。所有相关函数、商及同构见证都在 $V_\delta$，因为各自涉及的秩只比有限个序数参数的最大值高有限步。利用根方程，将 $U$ 的定义随 $K$ 搬运，得到

$$
K(U)=\{A\subseteq\nu:K(x)\in J(A)\}.
$$

这里取 $K\restriction V_{\mu+\omega}$ 作定义参数，它的 $K$-像恰为 $J\restriction V_{K(\mu+\omega)}$。所以新商可由 $[u]\mapsto J(u)(K(x))$ 严格保序地嵌入 $J(K(\beta))$。从而

$$
K(\tau_\beta)\leq J(K(\beta))\leq J(B)<\delta.
$$

若 $\tau_\beta\geq c$，就会一致压住 $Q$ 中无界的 $K(c)$。这证明了断言。因为 $\tau_\beta\geq\beta$，常值类的位置上确界恰为 $c$。

**再证 $w$ 的位置严格超过 $c$。** 令 $h(i)=f(\operatorname{pred}(i))$，其中后继取前驱，其余输入取零。由 $x=y+1$ 得

$$
e_K([h])=K(f)(y).
$$

因为 $y\geq s$，这个值超过每个 $K(f(i))$，从而超过所有 $K(\xi)$，$\xi<c$。因此 $[h]$ 高于全部常值类，位置至少为 $c$。但这项读数在整个 $Q$ 上有界，故 $[h]<_W w$。设 $\sigma$ 为 $w$ 的位置，结合第 3 节的无立即前驱性质，得

$$
c+\omega\leq\sigma<\tau_c<\delta. \tag{1}
$$

这里真正用到 $K[K]=J$ 的是固定的上界 $J(B)$。只用序嵌入 $e_K$ 时，只能从 $K(\beta)<B$ 推出 $\tau_\beta<B$，并不能把界降到 $c$。

## 5　任意再给一个短前缀，仍可保留同一项的无界性

对每个已出现的 $(\alpha,t)$，$\alpha<\eta$，在 $Q$ 中考虑前缀为 $t$ 的组。若它在 $w$ 的读数上有界，记录读数上确界，否则记录零。这些记录用 $V_\eta$ 中的参数编号，故它们和 $B'$ 有共同上界 $D<\delta$。令

$$
Q^*=\{K\in Q:e_K(w)>D\}.
$$

$Q^*$ 非空。若 $K\in Q^*$ 且 $\alpha<\eta$，原组 $Q(K,\alpha)$ 必在 $w$ 上无界。删去读数不超过 $D$ 的元素后仍然无界。因此

$$
\forall K\in Q^*\ \forall\alpha<\eta\ \forall b<\delta\
\exists L\in Q^*\quad
L\restriction V_\alpha=K\restriction V_\alpha,\qquad
e_L(w)>b.
$$

同时，$Q^*$ 中每个 $K$ 都有 $\sup K\,''c\leq B<K(c)$，并且在共同商良序中 $\sup e_K\,''(W\restriction w)\leq B'<e_K(w)$。这里 $W\restriction w$ 表示 $w$ 的严格初段。取 $w$ 的任一代表即可把最后的统一读数写成 $L(g)(x)$。

## 6　哪些信息没有随之保留

$Q^*$ 是经过局部取组及截尾的子族。这个子族必然失去 $J\in j(Q^*)$，直接理由来自公共前缀。

对 $K\in Q^*$，$K[K]=J$，故 $K(\operatorname{crit}(K))=\kappa$。所有 $K$ 在 $\mu$ 处不连续，所以 $\operatorname{crit}(K)\leq\mu$，临界点由公共前缀唯一确定为 $\rho$。于是 $j(Q^*)$ 的每个成员的临界点都为 $j(\rho)$，不可能等于 $\kappa$。这直接给出 $J\notin j(Q^*)$。不能再用 $J\in j(P)$ 的工具处理这个局部族。

**可继续检验的缺口。** 这里的 $e_K$ 只证为序嵌入，未证对 $W$ 的极限点连续。若能从 $K[K]=J$ 推出在上述特殊 $w$ 处的连续性，就与共同跳跃矛盾。仅由 $U$ 相同、可数完备或 $W$ 良序推不出所需的连续性。必须利用根方程的额外内容。
