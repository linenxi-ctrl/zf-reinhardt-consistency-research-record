# 同一个嵌入上的有限次下降与无界深度

第三十四轮　2026-12-28　[摘要](Round34Summary.md) · [跳跃传递](JumpTransport.md) · [分支与极限](../work/35_refinement_tree.md)

前两篇比较了随参数改变的求值表。使用像集作参数时，目标参数恰好是 $J\,''\beta$。这样可以把所有比较放进由同一个 $J$ 确定的递增集合族里。本篇给出独立于共尾表传递的直接证明。

## 1　单个序数只能下降有限次

沿用[上轮所选的层](WellorderedBounds.md)。$\lambda<\eta<\delta=\eta^+$，$\eta$ 为极限基数，$\eta_n$ 是趋于 $\eta$ 的递增固定点列，$\delta$ 正则，$\Theta(V_\eta)=\delta$，$J=j\restriction V_\delta$。对 $\beta<\eta$ 定义

$$
H_\beta=\{J(f)(J\,''\beta):f:\mathcal P(\beta)\to\delta,\
                     \operatorname{ran} f\text{ 有界于 }\delta\}.
$$

式中函数按有序对的图理解，有界保证它属于 $V_\delta$。这些函数实际上自动有界，因为 $\mathcal P(\beta)\in V_\eta$。若 $\beta<\gamma$，用投影 $u\mapsto u\cap\beta$ 即得 $H_\beta\subseteq H_\gamma$。并且

$$
H_0=J\,''\delta,\qquad \bigcup_{\beta<\eta}H_\beta=\delta.
\tag{1}
$$

第一式来自单点定义域。为证第二式，给定 $y<\delta$，取 $\xi$ 使 $y<J(\xi)$，并取一张满射 $s:\eta\to\xi$。某个 $t<\eta$ 满足 $J(s)(t)=y$。取 $t<\beta<\eta$，令 $f(u)=s(\operatorname{otp}(u\cap t))$。则 $J(f)(J\,''\beta)=y$。这里只为给定的 $y$ 取一张表。

对 $x<\delta$，记 $S_\beta(x)=\min(H_\beta\setminus x)$，即 $H_\beta$ 中大于等于 $x$ 的最小序数。它存在，因为 $H_0$ 共尾。随 $\beta$ 增加，该值不增，最终等于 $x$。其不同取值只有有限多个，否则反复取最早的严格下降位置就得到序数的无限降列。这里没有使用 DC。

## 2　严格下降次数没有统一的有限界

**定理。** 有一条严格递增共尾序列 $0=\beta_0<\beta_1<\cdots<\eta$，各项都由 $J$ 固定。记 $s_i=S_{\beta_i}$。对每个 $n<\omega$，在 $\delta$ 内有共尾多个 $x$ 满足

$$
s_0(x)>s_1(x)>\cdots>s_n(x)>x.
\tag{2}
$$

还可以取一个统一的 $B<\delta$。对每个固定的 $b\in[B,\delta)$ 和 $n<\omega$，(2) 的见证可从同一个集合 $\{K(b):K\in R(J)\}$ 中共尾取得。

**推论。** 令 $N(x)$ 为这条固定序列上严格下降的次数。每个 $N(x)$ 都有限。对每个自然数 $n$，$N(x)=n$ 的解在 $\delta$ 内共尾，甚至可同时要求 $x$ 的共尾度为 $\omega$。证明见第 6 节。

## 3　同一条上界适用于所有前缀

令 $P=R(J)$。因为 $J\in j(P)$，存在最早无界坐标 $c$，$\eta<c<\delta$。以下只用这一事实、所有 $K\in P$ 固定 $\eta$、以及 $K[K]=J$。固定一份双射 $b_0:\eta\to c$，用下标与定理中的测试序数 $b$ 区分。

以 $t_0$ 表示没有限制的起点，标记高度为 $0$，$P_{t_0}=P$。其余节点 $t=(\beta,p)$ 满足

* $\beta<\eta$ 为非零极限序数，$p$ 是某个根在 $V_{\beta+\omega}$ 上的限制。
* $P_t$ 由所有具有该限制并固定 $\beta$ 的 $K\in P$ 组成，$\sup_{K\in P_t}K(c)=\delta$。

所有这样的节点都能编码在 $V_\eta$ 中。每个 $K$ 都有共尾多个可用于分组的固定点，因为对 $m\geq1$ 有 $K^m(\alpha)=J^{m-1}(K(\alpha))$。从极限 $\alpha<\eta$ 起取可数次迭代的上确界，会被某个大于 $K(\alpha)$ 的 $\eta_n$ 压住。这个上确界是固定点。若 $K(\beta)=\beta$，则 $J(\beta)=K(K(\beta))=\beta$。

对节点 $t$，在 $Y=\mathcal P(\beta)$ 上用 $a=K\,''\beta$ 定义共同超滤子 $U_t=\{D\subseteq Y:a\in K(D)\}$，并把 $({}^Y(c+1))/U_t$ 按商序位置编号。起点同样用 $\beta=0$，超滤子为单点上的主超滤子。令 $E_{K,t}$ 将 $[f]$ 的位置送到 $K(f)(a)$。注意本篇特意保留常值 $c$ 这一末项。

每张表严格递增，商序型至多 $K(c)+1<\delta$。末项读数 $K(c)$ 在组内无界，所以存在第一次无界的位置 $w_t$。记

$$
r_t(K)=E_{K,t}(w_t),\qquad
B_t=\sup_{\xi<w_t}\sup_{K\in P_t}\big(E_{K,t}(\xi)+1\big)<\delta.
$$

$r_{t_0}(K)=K(c)$。每个 $r_t(K)$ 都是非零极限序数，并且

$$
K(\alpha)<r_t(K)\leq K(c)\quad(\alpha<c).
\tag{3}
$$

因为各常值 $\alpha<c$ 的读数在整个 $P$ 内有界，它们的位置严格早于 $w_t$。若代表在超滤子意义下几乎处处为后继，逐点取前驱会给出更早的无界位置，矛盾。超滤子排除其余非极限情况。

**统一上界。** 每个 $B_t$ 唯一确定，节点集可编码进 $V_\eta$，故 $\sup_t B_t<\delta$。可取 $B>\max(c,\sup_t B_t)$ 且 $B<\delta$，甚至可再取 $J$ 固定的这种 $B$。未对各节点同时选择商类代表。

## 4　每个节点均有严格下降的后继

给定 $t$ 和任意 $\alpha<\eta$，可以找到更长的节点 $u$，其高度超过 $\alpha$ 和 $t$ 的高度，$P_u\subseteq P_t$，并且

$$
\forall K\in P_u\qquad r_u(K)<r_t(K). \tag{4}
$$

若 $r_t(K)<K(c)$ 已在 $P_t$ 恒成立，还可使某个固定 $k<\eta$ 满足 $K(b_0)(k)=r_t(K)$ 对全组 $P_u$ 成立。从起点经过至少一步 (4) 到达的每个节点都满足 $r_t(K)<K(c)$，因为起点的读数等于 $K(c)$。

**证明。** $K(b_0)$ 是从 $\eta$ 到 $K(c)$ 的双射。对每个 $K\in P_t$，全部低于 $r_t(K)$ 的 $K(b_0)(i)$ 共尾于 $r_t(K)$。若对每个 $i<\eta$，满足 $K(b_0)(i)<r_t(K)$ 的这些值都在 $\delta$ 有界，则由正则性可取共同界，矛盾。因此可以固定一个 $i$ 使这些值无界。需要固定 $k$ 时，按 $r_t(K)$ 在 $K(b_0)$ 中的唯一原像再分组，由正则性仍可保留无界性。

对所得成员取高于 $i,k,\alpha$ 和旧高度的极限固定点 $\gamma<\eta$，再按 $(\gamma,K\restriction V_{\gamma+\omega})$ 分组。用 $\Theta(V_\eta)=\delta$ 和正则性，至少有一组的 $K(b_0)(i)$ 仍无界。令 $u$ 为这组的前缀节点。起点处不用 $k$。

需检验不等式对整个 $P_u$ 都成立。新参数 $K\,''\gamma$ 能读出旧参数 $K\,''\beta$，用交 $\beta$ 的投影即可。它也能读出 $i$。取 $f_i(v)=b_0(\operatorname{otp}(v\cap i))$，因 $K\,''\gamma\cap K(i)=K\,''i$，有 $K(f_i)(K\,''\gamma)=K(b_0)(i)$。故 $K(b_0)(i)$ 和 $r_t(K)$ 都由新商内两个固定位置求值，大小关系在全组一致。需要的等号对 $k$ 同理。前一个位置已无界，所以新商的首个无界位置至迟是该位置，得 (4)。$\square$

## 5　把前缀选择消去

对任意这样的节点和 $K\in P_t$，根方程给出

$$
K(K\,''\beta)=J\,''\beta. \tag{5}
$$

事实上 $K\,''\beta$ 是 $K\restriction\beta$ 的值域，而 $K(K\restriction\beta)=J\restriction K(\beta)=J\restriction\beta$。因此

$$
\operatorname{ran}(K(E_{K,t}))=H_\beta\cap(J(K(c))+1).
\tag{6}
$$

左端的表把目标商上定义在 $\mathcal P(\beta)$、取值于 $K(c)+1$ 的函数在 $J\,''\beta$ 处求值。该计算只需对 $K\restriction V_\rho$ 取像，其中 $c+\omega<\rho<\delta$。右端若用更高值域的函数给出不超过 $J(K(c))$ 的值，逐点与 $K(c)$ 取最小即可把函数截到指定范围而不改该值。故等号两向都成立。

由初等性，$K(E_{K,t})$ 在 $K(w_t)$ **以前的整个初段**都严格小于 $K(B)$。于是对每个 $b\in[B,\delta)$，

$$
r_t(K)>b\quad\Longrightarrow\quad S_\beta(K(b))=K(r_t(K)).
\tag{7}
$$

现在只用序数递归选择高度。令 $\beta_0=0$。已选到 $\beta_n$ 时，取高于 $\eta_n,\beta_n$ 的最小 $\beta_{n+1}$，使存在一条从起点出发、具有这串高度且每一步满足第 4 节条件的**有限**节点链。每次只需取一条有限见证并应用第 4 节，故最小值存在。这里没有选择一列互相延续的前缀，未使用 DC。

固定 $b,n$ 和任意下界 $a<\delta$，取一条实现前 $n+1$ 个高度的有限链。在末组取 $K$ 使 $r_{t_n}(K)>\max(a,b)$。由 (4) 和 (7)，$x=K(b)$ 处得到 (2)。而且 $K(c)\ge r_{t_n}(K)>a$ 且 $b>c$，所以 $K(b)>a$。$\square$

## 6　精确次数、共尾度和闭无界集

给定 (2) 的 $x$，写 $y_i=s_i(x)$。对 $i\le n$，有

$$
s_i(y_n)=y_i,\qquad s_j(y_n)=y_n\quad(j\ge n).
$$

第一式由 $x\le y_n\le y_i$ 和 $y_i$ 的最小性，第二式由集合递增。故 $N(y_n)=n$。这些 $y_n$ 可共尾取得。

还可把 $y_n$ 换成 $z=y_n+\omega$。每个 $y_i=K(r_{t_i}(K))$ 是非零极限。各 $H_\beta$ 在加 $\omega$ 和“取严格低于给定序数的最大非零极限，若不存在则取零”下封闭，只需逐点作用在代表上。对 $n>0$，$y_n$ 不在 $H_{\beta_{n-1}}$，所以 $z$ 也不在其中。由 $y_{n-1}$ 为极限，$z\le y_{n-1}$，且不能等号。因此 $s_i(z)=y_i$ 对 $i<n$ 成立，从 $n$ 起值为 $z$，故 $N(z)=n$ 且 $\operatorname{cf}(z)=\omega$。$n=0$ 直接用 $H_0$ 的封闭性。

**相对相交性质。** 对每个闭无界 $C\subseteq\delta$、每个 $n<\omega$，集合

$$
D_n=\{z<\delta:\operatorname{cf}(z)=\omega,\ N(z)=n\}
$$

与 $j(C)$ 共尾相交。取 $C$ 的严格递增连续枚举 $h:\delta\to\delta$。$H_\beta$ 对 $j(h)$ 以及其向下逆运算封闭。后者在有前项时返回使 $j(h)(\xi)\le y$ 的最大 $\xi$，不存在时取零，最大值的存在用到连续性。封闭性由与源函数逐点复合得到，复合后的值域仍有界。故 $S_\beta(j(h)(z))=j(h)(S_\beta(z))$，因为任何较小的候选经向下逆运算都会违反最小性。于是 $N(j(h)(z))=N(z)$，且可数共尾度保持。

**外部平稳性边界。** 对 $n>0$，$D_n$ 在 $V$ 中并不平稳。取 $J\,''\delta$ 的闭包，其中所有可数共尾度的点都在 $J\,''\delta$ 里。对极限点，只要沿一条可数共尾列在值域中逐段取最小更大元素，再取原像的上确界并用 $j$ 在可数共尾处的连续性即可。这些点都满足 $N=0$。因此相交结论不能用来声称已得到外部平稳分割。

## 7　结论的适用范围

证明得到同一个 $J$、同一列高度及精确有限次数。$x$ 随次数而变化。有限前缀都有见证并不产生同一条无限见证链。即使另有无限的相容前缀，也不能推断存在一个同时实现这些前缀的高层嵌入。[分支检验](../work/35_refinement_tree.md)区分这两层条件。[次数的序型界](FiniteDepthBound.md)则绕开前缀树，处理任意采样序列。
