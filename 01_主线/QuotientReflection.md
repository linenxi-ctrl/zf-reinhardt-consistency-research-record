# 用比较秩固定小超滤子，再拼合相容的等价类

第四十二轮　2026-12-28　[小投影](SmallProjection.md) · [全局应用](GlobalProjection.md) · [本轮总结](Round42Summary.md)

## 1　不含类符号的拼合定理

以下定理只在 ZF 中使用集合参数。假设 $\eta$ 是不可数 almost supercompact 基数，$\delta=\eta^+$ 正则。给定无限封闭序数 $\mu<\eta$ 和 $\mu$ 上的超滤子 $W$。封闭沿用[比较秩证明第 2 节](../../large-cardinal-research/berkeley/No-Berkeley.md)的定义，要求 $\mu$ 是极限序数，且每个 $a<\mu$ 都没有从 $V_a$ 的子集到 $\mu$ 的满射。假设 $\mu^\mu/W$ 按模 $W$ 的严格小于关系良序。

记
$$
\mathcal T_\alpha={}^{\mu}\mathcal P(\alpha),\qquad
(T\!\upharpoonright_\alpha)(i)=T(i)\cap\alpha,\qquad
S=_W T\ \Longleftrightarrow\ \{i<\mu:S(i)=T(i)\}\in W .
$$
在 $\mathcal T_\alpha$ 中取等价类。逐行限制给出商之间的映射，因为相等的行限制后仍相等。

**定理。** 若 $x=\langle x_\alpha:\alpha<\delta\rangle$ 中各项都是相应的等价类，且
$$
\alpha<\beta<\delta\quad\Longrightarrow\quad
\forall T\in x_\beta\quad T\!\upharpoonright_\alpha\in x_\alpha ,
\tag{1}
$$
则存在 $S\in\mathcal T_\delta$ 满足
$$
\forall\alpha<\delta\quad S\!\upharpoonright_\alpha\in x_\alpha .
\tag{2}
$$
给定的是一列等价类。定理不预设有一列代表元。全局表的等价类唯一，见第 5 节。

## 2　给反射嵌入指定哪些序数

用 [Goldberg 的定义](https://arxiv.org/pdf/2106.05916#page=6)，对任意 $a<\eta$ 和 $\nu>\eta$ 可取 $\bar\nu<\eta$ 及初等嵌入 $e:V_{\bar\nu}\to V_\nu$ 使 $e(a)=a$。这里只用固定一个序数的版本。

**秩界。** 每个无限 almost supercompact 基数 $\sigma$ 都满足 $\Theta(V_a)<\sigma$（$a<\sigma$）。给定 $a$，取足够高的极限 $\nu>\sigma$，其中存在一个序数无法由 $V_a$ 的子集满射。这样的序数存在，取纤维即把任一部分满射的目标单射进 $\mathcal P(V_a)$。用 $\sigma$ 取固定 $a$ 的嵌入。源段因无最大序数而有极限高度，所反射的序数 $\zeta$ 及 $a$ 都在段内。若外部有相应部分满射，其图只比 $\max(a,\zeta)$ 高有限秩，也在段内。故 $\Theta(V_a)\le\zeta<\sigma$。特别地，[指定层](WellorderedBounds.md)的每个 $\eta_n$ 可作封闭的 $\mu$，$\eta$ 本身也符合这个秩界。

在 $\mu$ 处用[上游引理 2](../../large-cardinal-research/berkeley/No-Berkeley.md)的良基关系 $\lhd_\mu$。其定义域 $\mathcal W_\mu$ 是所有使 $\mu^\mu/D$ 良序的超滤子 $D$。对 $i<\mu$，$\mathcal W_i$ 要求对每个 $\zeta<\mu$ 都有 $\zeta^i/D$ 良序。令 $\rho$ 是顶层关系的秩函数，$\chi=\operatorname{ran}\rho$ 是序数。由 $\mathcal W_\mu\subseteq V_{\mu+3}$ 和上述秩界，$\chi<\eta$。本段只用上游在 ZF 内的良基关系引理，不用其反证假设。上游证明用到封闭性给出的 $\Theta(V_a)<\mu$，在应用 $\mu=\eta_n$ 时已由上一段直接保证。

取无限基数 $b<\eta$ 严格超过 $\mu,\chi$。存在性也可由上述秩界得到，任意 $s<\eta$ 可良序的所有子域上的良序关系码都在某个 $V_{s+\omega}$ 内，取序型覆盖 $|s|^+$ 以下全部序数，故 $|s|^+<\eta$。这里 $s+\omega<\eta$ 来自 $\eta$ 为不可数初始序数。

以序数参数
$$
c=b+\operatorname{pair}(\mu,\rho(W))<b^+\le\eta
$$
取 $e:V_{\bar\nu}\to V_{\delta+\omega}$，使 $\bar\nu<\eta,\ e(c)=c$。配对按最大分量、第一分量、第二分量依次比较，取严格前驱的序型。两分量都小于 $b$ 时前驱集的基数小于 $b$，配对值也小于 $b$。这里仅用了无限良序基数的有限笛卡尔幂等势。两段高度都为极限，$c$ 的基数、删去初段 $b$ 后的序型、配对的前驱良序与同构在两段中都算对，所需图只增加有限秩。故
$$
e(b)=b,\qquad e(\mu)=\mu,\qquad e(\rho(W))=\rho(W).
\tag{3}
$$
特别地，$V_{\bar\nu}$ 和 $V_{\delta+\omega}$ 均包含 $W$、全部相关函数商、检验良序性的全部子集、见证 $\lhd_\mu$ 的序列和外部的秩函数图。秩图是递归式的唯一解，两段都从 $\mu$ 算出同一张图，故 $e(\rho)=\rho$。没有从固定一个序数直接推断该序数以下逐点固定。

## 3　为何反射嵌入有足够多的固定点

下列论证是[上游引理 3](../../large-cardinal-research/berkeley/No-Berkeley.md)的局部形式。这里 $e$ 的两端高度不同，故把需要的部分展开。

令 $F=\{i<\mu:e(i)=i\}$。若 $F\notin e(W)$，在 $e(W)$ 几乎所有 $i$ 处都有 $i<e(i)$。在这些位置令
$$
w_i=\{A\subseteq i:i\in e(A)\}.
$$
其余位置填空集。每个有效的 $w_i$ 是超滤子，$[f]\mapsto e(f)(i)$ 把 $\zeta^i/w_i$ 严格保序地映入 $e(\zeta)$，故 $w_i\in\mathcal W_i$。对任意 $A\subseteq\mu$，在有效位置有
$$
A\cap i\in w_i\quad\Longleftrightarrow\quad i\in e(A)\cap e(i)
\quad\Longleftrightarrow\quad i\in e(A).
$$
因此 $A\in W$ 当且仅当 $\{i:A\cap i\in w_i\}\in e(W)$。这正是 $W\lhd_\mu e(W)$，从而
$$
\rho(W)<\rho(e(W))=e(\rho(W))=\rho(W),
$$
矛盾。故 $F\in e(W)$。在 $F$ 上，$A$ 与 $e(A)$ 逐点相同，由 $A\in W\iff e(A)\in e(W)$ 即知
$$
e(W)=W,\qquad F\in W .
\tag{4}
$$
这里只证明 $W$ 意义下几乎处处固定，不要求 $\operatorname{crit}(e)>\mu$。$\mu$ 上的比较秩只花费一个额外序数标记。

## 4　从一个端点拉回整张表

假设定理失败。在 $V_{\delta+\omega}$ 中下列纯集合断言为真，以 $\mu,W$ 为参数。

> 最大无限基数 $\theta$ 正则且大于 $\mu$。存在长度 $\theta$ 的相容等价类列满足 (1)，没有满足 (2) 的表。

$\delta$ 是该段最大无限基数。序列、等价类、所有可能的表以及见证基数和共尾度的函数图，都只需在 $\delta$ 之上增加有限秩。由 (3)–(4)，源段满足同一断言。取源段的最大无限基数 $\bar\delta$ 和其中一个反例 $\bar x$。于是
$$
e(\bar\delta)=\delta,\qquad
\mu<\bar\delta<\bar\nu<\eta,\qquad
x'=e(\bar x)\text{ 满足 (1)}.
$$
源段为极限高度，同一有限秩核查保证它包含 $\mathcal T_{\bar\delta}$ 的每个外部成员，且相容性与无解判断绝对。目标端的 $x'$ 可以与最初的反例不同。

置 $\beta=\sup e\,''\bar\delta<\delta$。严格不等号用 $\delta$ 正则及 $\bar\delta<\delta$。对每个 $\alpha<\bar\delta$ 有 $e(\alpha)<\beta$。**只在 $\beta$ 处取一个代表** $T\in x'_\beta$，定义
$$
S(i)=\{z<\bar\delta:e(z)\in T(i)\}\qquad(i<\mu).
\tag{5}
$$
$S$ 的定义使用外部的 $e,T$，但 $S$ 自身是 $\mathcal T_{\bar\delta}$ 中的一张表，故在源段内。

任意固定 $\alpha<\bar\delta$，只为验证这一项取 $Q\in\bar x_\alpha$。则 $e(Q)\in x'_{e(\alpha)}$。由 (1)，
$$
G=\{i<\mu:T(i)\cap e(\alpha)=e(Q)(i)\}\in W.
$$
对 $i\in G\cap F$ 及 $z<\alpha$，
$$
z\in S(i)
\iff e(z)\in e(Q)(i)
\iff e(z)\in e(Q(i))
\iff z\in Q(i).
$$
第二个等价使用 $e(i)=i$，第一个使用 $e(z)<e(\alpha)$。这对所有 $z<\alpha$ 同时成立，故 $S\!\upharpoonright_\alpha=_W Q$。于是 $S\!\upharpoonright_\alpha\in\bar x_\alpha$。这个结论不含 $Q$，对每个 $\alpha$ 分别成立，违反源端无解。$\square$

## 5　唯一性和适用范围

两张全局表若在每个初段模 $W$ 相同，对每个不同的行取最小分歧位置。由 $\mu<\delta$ 和正则性，全部位置都有同一严格上界 $\alpha<\delta$。因而初段 $\alpha$ 的相等行已经是整行相等的行，得到模 $W$ 唯一性。

第 4 节没有把 $\bar x$ 的代表元组成序列，也没有把 $e\,''\alpha$ 当作 $e(\alpha)$。只用目标表在 $e\,''\bar\delta$ 上的读数。这里不需要 $W$ 正规、$\delta$ 完备、外部超幂初等性或 $\delta$ 上的正规测度。若把底集 $\mu$ 改为任意集合，尚须另证 (4) 中所需的逐点固定结论。没有直接的任意底集推论。
