# 短支撑首次失效以前必须有多少个可测基数

第四十三轮　2026-12-28　[分解定理](SeedDisintegration.md) · [整表投影](GlobalProjection.md) · [本轮总结](Round43Summary.md)

> **第 44 轮更新。** [合并短支撑后取像](ShortSupportLift.md)证明 $\Gamma\le M$。结合本文 §§3–4 得 $\Gamma=M$。下文保留第 43 轮的二分和当时的条件推论。

## 1　不用假设能把底集编码到幂集

仍取[指定层](SmallProjection.md)。在本文中，可测基数指携带自身完备非主超滤子的不可数初始序数。称 $\xi<j(\gamma)$ 有短支撑，若
$$
\exists A\subseteq\gamma\quad |A|<\eta,\qquad \xi\in j(A).
\tag{1}
$$
大小在 $V$ 中计算。给定 $U=U_\xi$ 和[分解定理](SeedDisintegration.md)的 $\pi,W,D_i$。以下三项等价。

1. (1) 成立。
2. $W$ 几乎所有 $D_i$ 为主超滤子。
3. 有一个 $U$ 成员，其上 $\pi$ 单射。

由 1，对 $W$ 几乎所有 $i$ 有 $A\in D_i$。$\delta^+$ 完备性和 $|A|<\eta$ 迫使 $D_i$ 含有一个单点。由 2，对主超滤子取唯一主点 $q(i)$，例外处填零。由纤维集中性，$\{a:q(\pi(a))=a\}\in U$，得 3。由 3 和 $\mu<\eta$ 得 1。若 3 成立，则同一个 $\pi$ 模 $U$ 可以分解以 $\gamma$ 为定义域、取值于**任意集合**的函数，只需沿该单射反解，未用位置补函数在 $0$ 处的值。

## 2　非主纤维测得的基数

若 (1) 失败，在一个 $W$ 成员上 $D_i$ 非主。对每个这样的 $i$，令 $c_i$ 是存在 $f:\gamma\to c_i$ 在模 $D_i$ 意义下不等于任何常数的最小序数。恒等函数说明 $c_i\le\gamma$。若能重新编号到更小序数就违背最小性，故 $c_i$ 是初始序数。由 $\delta^+$ 完备性，$c_i>\delta$。

$D_i$ 是 $c_i$ 完备的。否则一列长度 $<c_i$ 的成员的交不在其中，在交的补集上取首个遗漏位置就会违背最小性。对一个见证 $f$ 取推前，得到 $c_i$ 上的 $c_i$ 完备非主超滤子。因此 $c_i$ 可测，特别是正则。确实任何大小小于 $c_i$ 的集合都不属于这个推前，若有更短的共尾列，用其初段的补集取交即可矛盾。这里只对单个 $i$ 取一个见证。

**固定值的纤维。** 若 $\{i:c_i=c\}\in W$，则 $j(c)>c$。对这批 $i$ 的所有见证函数的非空集合，用[分解定理第 4 节](SeedDisintegration.md)同样的命中论证得到一张表，逐点取上确界得 $p:\gamma\to c$。这里 $c$ 正则且 $c>\delta>\Theta(V_{\eta_m})$。每个真正的见证都把 $D_i$ 推到包含 $c$ 的全部尾段的超滤子，因此对任意 $t<c$，$\{a:p(a)>t\}\in U$。于是
$$
\sup j\,''c\le j(p)(\xi)<j(c).
$$
若 $j(c)=c$，则左端等于 $c$，矛盾。

## 3　下界

**定理。** 若某个 $\xi<j(\gamma)$ 没有短支撑，则 $(\delta,\gamma]$ 中的可测基数按递增次序至少有 $\kappa=\operatorname{crit}(j)$ 项。

否则所有 $c_i$ 都在一条长度 $<\kappa$ 的确定列内，由 $W$ 的 $\kappa$ 完备性有某个值 $c$ 集中。它是严格大于 $\delta$ 的第 $\zeta$ 个可测基数，$\zeta<\kappa$，从零开始编号。因 $j(\delta)=\delta$ 且 $j(\zeta)=\zeta$，这个纯集合定义给出 $j(c)=c$，与第 2 节矛盾。$\square$

特别地，任意这样的见证 $\gamma$ 必须达到严格大于 $\delta$ 的前 $\kappa$ 个可测基数的上确界。这个结论不以 $\gamma\hookrightarrow\mathcal P(\delta)$ 为前提。若该单射存在，[整表投影](GlobalProjection.md)已经保证所有目标索引有短支撑。

## 4　上界与一个更细的限制

记 $r_\alpha$ 为严格大于 $\delta$ 的第 $\alpha$ 个无限正则基数，取到 $\alpha=j(\kappa)$。存在性用 [Goldberg 定理 2.20](https://arxiv.org/pdf/2106.05916#page=11) 的正则基数无界性，亦可用[反射界第 2 节](ReflectedBounds.md)所列的外部输入。对 $\alpha<\kappa$ 有 $j(r_\alpha)=r_\alpha$，而
$$
r=r_\kappa,\qquad j(r)=r_{j(\kappa)}>r.
$$
以 $\gamma=r$ 及 $\xi=\sup j\,''r$，由 $j(r)$ 正则而有 $\xi<j(r)$。每个大小 $<\eta$ 的 $A\subseteq r$ 有界，故 $j(A)$ 不含 $\xi$。于是第 3 节适用，且 $(\delta,r)$ 本身已经有 $\kappa$ 个可测基数。如果 $r$ 是其中必须计入的一项，且它以前不足 $\kappa$ 个，则总数仍小于极限基数 $\kappa$，矛盾。

令 $m_\alpha$ 从零开始列出严格超过 $\delta$ 的前 $\kappa$ 个可测基数。令 $\Gamma$ 为首次出现缺少短支撑的索引时的底集长度，即满足 $\exists\xi<j(\Gamma)\ \neg (1)$ 的最小底集长度。得到
$$
\Lambda=\aleph_{\zeta+\kappa}\ \le\
M=\sup_{\alpha<\kappa}m_\alpha\ \le\ \Gamma\ \le\ r_\kappa,
\qquad \delta=\aleph_\zeta .
\tag{2}
$$
首个不等式只用可测基数是初始序数。$M<r_\kappa$ 来自后者的正则性。$\Gamma$ 也是初始序数，否则沿双射缩短并搬运支撑。由于 $m_\alpha$ 是 $r_\beta$（$\beta<\kappa$）的严格递增子列且有 $\kappa$ 项，其下标无界，故
$$
M=\sup_{\alpha<\kappa}r_\alpha,\qquad
\operatorname{cf}(M)=\kappa,\qquad
r_\kappa=\min\{t>M:t\text{ 是正则基数}\}.
$$

## 5　中间的底集长度全部排除

**二分定理。** $\Gamma=M$ 或 $\Gamma=r_\kappa$。后一种情形还要求 $r_\kappa$ 可测。

在 $\Gamma$ 上取一个缺少短支撑的索引，保留第 2 节的记号。对每个非零 $\theta<\Gamma$，每个 $p:\Gamma\to\theta$ 都模 $U$ 等于某个 $h\circ\pi$。确实，$j(p)(\xi)<j(\theta)$ 有短支撑 $A\subseteq\theta$，因而 $p^{-1}(A)\in U$，在该集上可以把值域编码进 $\eta$，使用[原小投影](SmallProjection.md)。

断言对每个 $\theta<\Gamma$ 都有
$$
\{i:c_i>\theta\}\in W ,
\tag{3}
$$
始终只计非主纤维。否则在 $I\in W$ 上有 $c_i\le\theta$，将 $I$ 与纤维集中的大集相交。用一次按 $V_{\eta_n}$ 子集编号的命中表为每个 $i\in I$ 命中至少一个第 2 节的见证函数，取 $\eta_n>\mu$。令 $\mathcal T$ 为保留下来的全部见证。在 $i=\pi(a)\in I$ 处令
$$
p(a)=\sup\{f(a):f\in\mathcal T,\ f\text{ 是对 }D_i\text{ 见证 }c_i\text{ 的函数}\},
$$
其余处填零。因 $c_i>\delta$ 正则且 $\Theta(V_{\eta_n})<\eta$，有 $p(a)<c_i\le\theta$。对每个 $i\in I$，$p$ 在对应纤维上模 $D_i$ 无界于 $c_i$，特别地不等于任何常数。于是对每个 $h:\mu\to\theta$，$\{a:p(a)=h(\pi(a))\}$ 都不在 $U$ 中，与前段矛盾。这一步允许 $c_i$ 随 $i$ 改变，没有同时选择各 $f_i$。

若 $\Gamma>M$，取 $\theta=M$。由 (3)，$W$ 几乎所有 $c_i$ 都在 $(M,\Gamma]$ 中。它们正则，而该区间内唯一可能的正则基数是 $r_\kappa$。故 $\Gamma=r_\kappa=c_i$ 几乎处处，且 $r_\kappa$ 可测。若 $\Gamma=M$，则 $c_i=m_{\alpha_i}$ 的序号 $\alpha_i<\kappa$ 模 $W$ 无界。将无效位置补零，把 $W$ 依此推到 $\kappa$，得到包含全部尾段的 $\kappa$ 完备超滤子。

## 6　正则情形还需要正规测度

假设 $\Gamma=r=r_\kappa$。专取 $\xi=\sup j\,''r$。它的 $U$ 对任意模 $U$ 退缩的 $f:r\to r$ 都使 $f$ 模 $U$ 有界。因为 $j(f)(\xi)<\xi$，有 $t<r$ 使 $j(f)(\xi)<j(t)$。同时
$$
\{a<r:\operatorname{cf}(a)>\eta\}\in U
$$
由 $\operatorname{cf}(\xi)=r$ 和 $j(\eta)=\eta$ 得到。共尾度的计算只需沿 $j\restriction r$ 取首个越过位置。

由第 5 节，$W$ 几乎所有 $D_i$ 都是 $r$ 完备非主超滤子，集中于相应纤维和上式的高共尾度集。若在一个 $I\in W$ 上不正规，则每个 $i\in I$ 都有一个在非零点退缩、模 $D_i$ 无界的函数。对原本只在大集上退缩的见证，在其余位置填零即可。有界的退缩见证会因 $r$ 完备性在某个值上集中，所以可要求无界。

再取一次按 $V_{\eta_n}$ 子集编号的命中表，$\eta_n>\mu$，只保留这些退缩见证。在 $\operatorname{cf}(a)>\eta$ 的点取所有保留函数在 $a$ 处的上确界，其余填零。该上确界严格小于 $a$，因为 $\Theta(V_{\eta_n})<\eta$。所得函数模每个 $i\in I$ 的 $D_i$ 无界，故模 $U$ 无界，矛盾。因此 $W$ 几乎所有 $D_i$ 正规。

更具体地，$M<r$，而 $M$ 以上、$r$ 以下没有正则基数。于是 $a\mapsto\operatorname{cf}(a)$ 在 $(M,r)$ 上退缩。在上述正规测度上它几乎处处等于一个固定的 $\tau_i$，且 $\eta<\tau_i<r$。这些 $\tau_i$ 不能模 $W$ 集中于任何一个值，否则设该常值为 $\tau$，由[分解式 (1)](SeedDisintegration.md)有 $j(\tau)=\operatorname{cf}(\xi)=r$，但 $r$ 以下的正则基数中超过 $\eta$ 的每一个均由 $j$ 固定。所以由 $W$ 的 $\kappa$ 完备性，在任一 $W$ 大集上 $\tau_i$ 取至少 $\kappa$ 个不同值，事实上在 $r_\alpha$（$\alpha<\kappa$）中下标无界。各测度还集中于两两不交的纤维。本结论仅在正则分支下给出。

**进一步取最小索引。** [首个无短支撑索引](FirstUnsupportedSeed.md)证明，对于这个特定索引，两种情形都能得到相应的正规测度，并确定它所在的整段空隙。

**边界。** 这里讨论任意序数底集上恒等函数的短支撑。可良序闭无界集表的像滤子问题已在第四十二轮解决。不能把这里的失效种子误作那里的反例。尚未判定两个候选中的哪一个是 $\Gamma$。
