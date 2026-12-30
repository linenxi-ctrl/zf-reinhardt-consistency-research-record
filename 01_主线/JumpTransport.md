# 高处的跳跃怎样由同一个低处的跳跃产生

第三十四轮　2026-12-28　[上轮的目标函数](RootOrdinalCut.md) · [更换求值参数](SeedRefinement.md) · [本轮摘要](Round34Summary.md)

## 1　结论与输入

本篇在 $\mathsf{ZF}(j)$ 工作。沿用[第三十三轮的层](WellorderedBounds.md)，$\eta$ 为固定奇异极限基数，$\eta_n$ 严格递增、逐项由 $J$ 固定且上确界为 $\eta$，$\delta=\eta^+$ 正则，$\Theta(V_\eta)=\delta$，$J=j\restriction V_\delta$。取 $P\subseteq R(J)$，$K[K]=J$ 表示应用平方。$c$ 是 $P$ 最早无界的坐标，$\eta<c<\delta$。每个 $K$ 固定 $\eta$。

对严格递增函数 $G$ 及其定义域内的非零极限序数 $u$，写 $G^-(u)=\sup_{\xi<u}G(\xi)$。若 $G^-(u)<G(u)$，称 $G$ 在 $u$ 跳跃。

**结论。** 对上轮产生的同一个 $F$，可以在保留 $K(c)$ 无界的子族中找到同一个非零极限序数 $r<\eta$。每个高处的 $K(\sigma)$ 都是 $r$ 在一张严格递增连续表 $v_K$ 下的像。另有一张严格递增连续表 $m_K$，满足

$$
v_K(r)=K(\sigma),\qquad F\circ v_K=m_K\circ(F\restriction(r+1)).
\tag{1}
$$

因此 $F$ 在 $r$ 跳跃，且区间 $[F^-(r),F(r)]$ 的两个端点经 $m_K$ 分别变为 $F^-(K(\sigma)),F(K(\sigma))$。中间每个极限点的连续性也一并传递。这里没有断言 $m_K$ 把区间满射到另一个区间。

证明先在源端处理一般集合上的求值，再用根方程得到 (1)。使用一般底集是为了下一篇将一个序数参数换成集合参数。

## 2　从一份编码同时造出短共尾表

固定一份双射 $b:\eta\to c$。对每个非零极限 $\gamma<c$，可以用同一规则给出一个极限序数 $\ell_\gamma<\eta$ 和严格递增连续共尾函数 $a_\gamma:\ell_\gamma\to\gamma$。

* 若有某个 $n$ 使 $b\,''\eta_n\cap\gamma$ 共尾于 $\gamma$，取最小的 $n$，令 $s$ 为该集合的递增枚举。其序型小于 $\eta$，因为 $\eta$ 为极限基数。在零和后继位置沿用 $s$，在非零极限位置 $\xi$ 改为 $\sup_{\zeta<\xi}s(\zeta)$。所得函数严格递增、连续且共尾。
* 否则各段的上确界都小于 $\gamma$，且共同趋于 $\gamma$。从第一个上确界出发，反复取最早严格超过前一值的段，得到一条严格递增的 $\omega$ 序列。

给每张表添上末项 $a_\gamma(\ell_\gamma)=\gamma$。表在末项连续。整族表属于 $V_\delta$。此处不必同时为各 $\gamma$ 选择最短共尾列，$\ell_\gamma$ 也不必等于 $\operatorname{cf}(\gamma)$。

## 3　共同商与首次无界

设 $\mathcal Q\subseteq P$。令 $Y\in V_\eta$ 非空，固定 $a\in K(Y)$。假设 $\mathcal Q$ 中的 $K$ 在足够高的一个 $V_\xi$（$\xi<\eta$）上一致，从而

$$
U=\{B\subseteq Y:a\in K(B)\}
$$

对全组相同。$U$ 是可数完备超滤子，证明只需把一条已给的可数序列随任一 $K$ 搬运。对 $\alpha\le c$ 令 $\tau_\alpha=\operatorname{otp}({}^Y\alpha/U)$。对 $W={}^Y c/U$ 用商序位置编号，记 $[h]$ 的位置为 $|h|_U$。定义

$$
E_K(|h|_U)=K(h)(a).
$$

这是到 $K(c)$ 的严格序嵌入，所以商序良基且 $\tau_c<\delta$。常值 $\beta<c$ 的位置恰为 $\tau_\beta$。不需要给所有商类同时选择代表。

假设某一项的读数在 $\mathcal Q$ 中无界，令 $\sigma<\tau_c$ 为最早的一项。由正则性，

$$
B_*=\sup_{t<\sigma}\sup_{K\in\mathcal Q}(E_K(t)+1)<\delta.
\tag{2}
$$

零和后继位置不可能最早无界。取一份 $g:Y\to c$ 代表 $\sigma$。在 $U$ 意义下 $g$ 几乎处处是非零极限序数，否则取逐项前驱就有立即前驱。把例外值改成 $\omega$。

令 $\ell(i)=\ell_{g(i)}$，令 $A(i)$ 为第 2 节中含末项的表。由 $U$ 可数完备，某个 $\eta_n$ 使 $\{i:\ell(i)<\eta_n\}\in U$。在补集把 $g$ 改为 $\omega$，并对这些位置改用恒等表 $\omega+1\to\omega+1$。可取统一的 $\zeta<\eta$ 使所有 $\ell(i)<\zeta$。记

$$
d=|\ell|_U,\qquad q_K=K(\ell)(a)=E_K(d).
$$

$d$ 是非零极限，$d\leq q_K<K(\zeta)<\eta$。$d$ 以下的每个类都有取值低于 $\zeta$ 的代表，例外位置填零即可。

可进一步把 $\mathcal Q$ 限制到一个共同的短前缀，使 $E_K\restriction(d+1)$ 对所有 $K$ 相同，同时保留 $E_K(\sigma)$ 无界。只要前缀覆盖所有 $Y\to\zeta$ 的函数即可。每个前缀可用 $V_\eta$ 中的对象编号。若所有组的读数都有界，按组取上确界将违反 $\Theta(V_\eta)=\delta$ 和正则性。上轮已有局部无界时，也可直接固定其中任一已实现的足够长前缀。下文沿用 $\mathcal Q$，写

$$
E^0=E_K\restriction(d+1),\quad q=E^0(d),\quad
p=(E^0)^-(d).
$$

## 4　等式同时控制两个端点

定义 $v:d+1\to\sigma+1$。对 $t=|h|_U\leq d$，先逐点用 $\min(h(i),\ell(i))$ 截断代表，再令

$$
v(t)=|i\mapsto A(i)(h(i))|_U.
$$

定义不依赖代表，$v(d)=\sigma$。$v$ 严格递增且连续。为验证连续性，取非零极限 $t=|h|_U$，则 $h(i)$ 几乎处处为非零极限。若 $|u|_U<v(t)$，在满足对应比较的这些位置取最小 $\alpha<h(i)$ 使 $u(i)<A(i)(\alpha)$，其余填零。所得位置低于 $t$，其 $v$ 值严格超过 $|u|_U$。这给出所需共尾性。

令 $M_K=K(A)(a)$，它是从 $q+1$ 到 $E_K(\sigma)+1$ 的严格递增连续函数，末项为 $E_K(\sigma)$。由函数求值的初等性，

$$
E_K(v(t))=M_K(E^0(t))\quad(t\le d).
\tag{3}
$$

因此对每个非零极限 $t\le d$，

$$
E_K^-(v(t))=M_K((E^0)^-(t)),\qquad
E_K(v(t))=M_K(E^0(t)).
\tag{4}
$$

第一式先用 $v\,''t$ 在 $v(t)$ 共尾，再用 $M_K$ 在相应上确界连续。由严格递增，$E_K$ 在 $v(t)$ 跳跃当且仅当 $E^0$ 在 $t$ 跳跃。特别地

$$
M_K(p)=E_K^-(\sigma)\leq B_*,\qquad
M_K(q)=E_K(\sigma).
\tag{5}
$$

若 $p=q$，则 (5) 排除了第 $\sigma$ 项无界。故 $p<q$，且所有满足 $E_K(\sigma)>B_*$ 的成员都出现这个跳跃。事实上由共同的 $p<q$ 和 (4)，组内其余成员也在 $\sigma$ 跳跃。$v$ 还给出 $\operatorname{cf}(\sigma)=\operatorname{cf}(d)$。这里没有从外部的可数共尾度擅自推出商求值连续。

## 5　用根方程搬到同一个目标函数

再取一个足够长的共同前缀，保留无界读数，并使 $z=K(a)$、$Y'=K(Y)$、$K(d),K(p),K(q)$ 及 $K(E^0)$ 固定。它们都只需要一个低于 $\eta$ 的前缀。设

$$
U'=\{D\subseteq Y':z\in J(D)\}=K(U).
$$

等号来自 $K(K\restriction V_\rho)=J\restriction V_{K(\rho)}$，其中 $\rho$ 足够容纳所用的源集合。令 $T(\alpha)=\operatorname{otp}({}^{Y'}\alpha/U')$，$\alpha\le\delta$。每个 $Y'\to\delta$ 的函数都有界，因为 $Y'\in V_\eta$，$\Theta(V_\eta)=\delta$ 且 $\delta$ 正则。因此函数属于 $V_\delta$，可按 $[u]\mapsto J(u)(z)$ 求值。所得序嵌入的定义域序型是 $\delta$，下界来自常值，上界来自求值本身。记这张表为 $F$，有

$$
F(T(\alpha))=J(\alpha),\qquad
K(E_K)=F\restriction T(K(c)).
\tag{6}
$$

第二式中，取 $c+\omega<\rho<\delta$，用参数 $K\restriction V_\rho$ 定义 $E_K$。搬运后可处理整个 $Y'\to K(c)$ 的函数集，故等式覆盖整个初段。没有把高于 $V_\delta$ 的整张 $F$ 作为 $K$ 的输入。对 $Y=\mu,\ a=x$，这正是[上轮第 4 节](RootOrdinalCut.md)的 $F$，取子族没有改变它。

将 (3)–(5) 随 $K$ 搬运。记

$$
r=K(d),\quad v_K=K(v),\quad m_K=K(M_K).
$$

由 (6)，$K(E^0)=F\restriction(r+1)$。得到 (1) 及

$$
F^-(r)=K(p)<K(q)=F(r),\qquad
F^-(K(\sigma))=m_K(K(p))<m_K(K(q))=F(K(\sigma)).
\tag{7}
$$

$r<\eta$ 与组内成员无关。上轮的 $K(c)<K(\sigma)<T(K(c))$ 依然成立，故在无界多个分离的区间中，(7) 都来自同一个低处跳跃。相应高处跳跃点还有相同的共尾度 $\operatorname{cf}(r)$。

## 6　边界

这里消除了把不同区间的跳跃当作彼此独立条件的必要。给定低处求值，(3) 已强制相应位置的连续性或不连续性。证明没有说 $F$ 的每一个跳跃都来自这一个 $r$，也没有证明低处不能跳跃。下一篇检验扩大求值参数能否解决问题。
