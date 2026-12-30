# 在一段区间同时恢复所有高度的交换公式

第三十五轮　2026-12-28　[阈值以上的封闭性](EventualClosure.md) · [指定变化时点](ExactPatterns.md) · [摘要](Round35Summary.md)

记号同[小投影](SmallProjection.md)。本篇的输入是连续严格递增的 $h:\delta\to\delta$ 和某个 $t<\eta$，满足

$$
\forall\beta\in[t,\eta)\quad S_\beta\circ h=h\circ S_\beta.
\tag{1}
$$

目标是在同一段非平凡区间上让 (1) 同时对所有 $\beta<\eta$ 成立。该区间可以任意高，不取决于采样方式。还要保留区间内部的结构，以便下一篇逐次指定读数下降。

## 1　低层中有任意高的被移动正则基数

对每个 $a<\eta$，存在正则不可数基数 $\tau$，满足

$$
a<\tau<\eta,\qquad \tau<j(\tau).
\tag{2}
$$

**证明。** 取固定的 $\nu=\eta_n>\max(a,\lambda)$。在 $\nu$ 之上按从零开始编号，取第 $\kappa$ 个正则基数。需要先知道有足够多个这样的基数小于 $\eta$。

[Goldberg 定理 2.20](https://arxiv.org/pdf/2106.05916#page=11)给出正则基数无界。故有充分高的 $V_\sigma$，$\sigma>\eta$，其中有严格递增的 $\nu+1$ 长序列，各项是大于 $\nu$ 的正则基数，末项加 $\omega$ 仍为该层的序数。利用 $\eta$ 的 almost supercompact 性，取 $\bar\sigma<\eta$ 和 $\pi:V_{\bar\sigma}\to V_\sigma$ 使 $\pi(\nu)=\nu$。该纯集合断言带参数 $\nu$ 下移成立。末项以上的秩余量保证关于这些序数的双射及短共尾函数都在 $V_{\bar\sigma}$ 内，故正则性向外绝对。此处也可用[引理 2.6(2)](https://arxiv.org/pdf/2106.05916#page=6)。

于是该第 $\kappa$ 项 $\tau$ 低于 $\eta$。由于起点 $\nu$ 固定，$j(\tau)$ 是同一枚举的第 $j(\kappa)$ 项，严格更大。$\square$

## 2　在低层造一个空隙

给定 $b<\eta$，可取 $\tau$ 如 (2) 且 $\tau>\max(b,\Theta(\mathcal P(b)))$。后一个量小于 $\eta$，因为 $\mathcal P(b)$ 包含在某个 $V_{\eta_n}$ 中且 $\Theta(V_{\eta_n})<\eta$。令

$$
w_\tau=\sup j\,''\tau.
$$

$j(\tau)$ 在 $V$ 中正则且大于 $\tau$，因此 $w_\tau<j(\tau)<\eta$。有

$$
S_\beta(w_\tau)=j(\tau)\quad(\beta\leq b),\qquad
w_\tau\in H_\tau.
\tag{3}
$$

若 $j(f)(a_b)<j(\tau)$，在源端把 $f$ 不小于 $\tau$ 的值换成零，不影响该点求值。修改后函数值域在 $\tau$ 中有界，否则利用正则性及逆枚举会得到从 $\mathcal P(b)$ 到 $\tau$ 的满射。故该值严格小于某个 $j(\alpha)$，$\alpha<\tau$。这证明 $H_b$ 不碰 $[w_\tau,j(\tau))$。另一个端点 $j(\tau)$ 一开始就在 $H_0$。最后用 $v\mapsto\sup v$ 在 $a_\tau=j\,''\tau$ 处求值得到 $w_\tau$。$\square$

## 3　乘上一个固定的序数

固定 $A=\eta^\omega$，上标表示**序数幂**。$A<\delta$ 且 $j(A)=A$。例如可将小于 $A$ 的序数写为有限个以 $\eta$ 为底的系数，系数均小于 $\eta$。无限初始序数的有限序列仍可用该初始序数编码。这里只处理可良序的集合。以下的非零乘数、加法和乘法均是序数运算，在 $\delta$ 以下封闭。

若 $B>0$ 属于 $H_0$，则对于每个 $\beta<\eta$ 和 $v<\delta$，

$$
S_\beta(B\cdot v)=B\cdot S_\beta(v).
\tag{4}
$$

右端属于 $H_\beta$。若存在更小的候选 $y\in H_\beta$，取 $y$ 对 $B$ 的左除商，即唯一的 $q$ 使 $Bq\le y<B(q+1)$，会得到 $q\in H_\beta$ 且 $v\le q<S_\beta(v)$。封闭性来自[逐点复合](EventualClosure.md)。这也说明 $v\notin H_\beta$ 时，$[Bv,B(v+1))$ 内没有 $H_\beta$ 的点。

## 4　把两个端点都变成 $h$ 的固定点

给定任意下界 $l<\delta$。取 $D$ 为严格超过 $l$ 的非零极限序数 $\rho<\delta$ 中同时满足

$$
j\,''\rho\subseteq\rho,\qquad h\,''\rho\subseteq\rho
$$

者。它是闭无界集。闭性直接验证，无界性用正则性反复越过两个函数在当前初段上的全部值，取可数步上确界即可。这里 $j\restriction\delta$ 为集合参数。记 $d$ 是 $D$ 的连续严格递增枚举。对 $\rho\in D$，有 $\sup j\,''\rho=\rho$ 和 $h(\rho)=\rho$。前者没有说 $j(\rho)=\rho$。

对第 2 节满足 $b\ge t$ 的任意 $\tau$，令

$$
\rho=d(A\cdot\tau).
$$

因为 $d\,''(A\cdot\tau)$ 在 $\rho$ 中共尾，$\sup j\,''(A\cdot\tau)=A\cdot w_\tau$，连续性给出

$$
\rho=j(d)(A\cdot w_\tau),\qquad
j(\rho)=j(d)(A\cdot j(\tau))>\rho.
\tag{5}
$$

由 (3)、(4) 及 $j(d)$ 在每个高度都与上界交换，

$$
S_\beta(\rho)=j(\rho)\quad(\beta\le b).
\tag{6}
$$

只在高度 $t$ 使用一次 (1)，便有

$$
h(j(\rho))=h(S_t(\rho))=S_t(h(\rho))=S_t(\rho)=j(\rho).
\tag{7}
$$

**区间定理。** 在 $[\rho,j(\rho)]$ 的每一点 $x$、每个 $\beta<\eta$ 都有

$$
S_\beta(h(x))=h(S_\beta(x)).
\tag{8}
$$

对 $\beta\ge t$ 这是已知的。对 $\beta<t$，由 (6) 和 $j(\rho)\in H_0$，整个闭区间的上界恒为 $j(\rho)$。$h$ 固定两端点，严格递增，故 (8) 两边都是 $j(\rho)$。$\square$

## 5　一个区间族共用一个界

先固定 $h,t,l,D,d$。允许随后改变 $b\ge t$、$\tau$ 和采样方式。所有 (5) 的区间同时包含在

$$
(l,\ j(d)(A\cdot\eta)).
\tag{9}
$$

这是因为 $j(\tau)<\eta$。右端严格小于 $\delta$。因此可以把有界区间选在决定各次具体变化的位置之前。

不能把 (8) 直接推广到整个尾段。对正次数，后续只在上述空隙中构造点。若采样首项 $\beta_0\le b$，则开区间内没有 $H_{\beta_0}$ 的点，零次须单独处理。
