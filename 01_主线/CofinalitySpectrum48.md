# 第 48 轮　任意种子上的商初段与正则共尾度

2026-12-29　[方向 O](../work/48_directions.md) · [重复测度](RepeatedSeeds48.md) · [回读定理](SeedRecovery48.md)

## 1　公理、适用范围与记号

**已证，适用于完整目标的指定层。** 原始公理为 ZF、含 $j$ 的分离替代、非平凡性与临界点、纯公式初等性。沿用前文的正则列、命中引理、商序和首次下降。各项均不用 AC、DC、可数选择、商截面或一般超幂的 Łoś 定理。以下并未声称这些结论在 $H_1$ 片段也成立。

设 $P=\prod_{i<\kappa}r_i$，$b<\kappa_1=j(\kappa)$。记 $q_b$ 为 $U_b$ 下的商秩，$\chi_b$ 为商序型，$\ell_b(q_b(f))=j(f)(b)$，$L_b=\operatorname{ran}(\ell_b)$。设
$$
K_b=\{j(a)(b):a:\kappa\to\kappa\},\qquad
S_b=\sup L_b .
$$
这里 $S_b$ 是序数，不指平稳集。$\operatorname{cf}(S_b)=\operatorname{cf}(\chi_b)$，因为 $L_b$ 没有最大元。若 $b<\kappa$，$\chi_b=r_b=S_b$。若 $\kappa\le b<\kappa_1$，[重复测度定理](RepeatedSeeds48.md)已给 $R\le\operatorname{cf}(\chi_b)\le r_b$。所以存在唯一函数
$$
d:\kappa_1\to\kappa_1,\qquad r_{d(b)}=\operatorname{cf}(\chi_b).
$$
$d(b)\le b$，且 $d(b)=b$ 等价于 $\chi_b=r_b$。$d$ 在 $\kappa$ 以下为恒等，$\kappa$ 及以上的值均不低于 $\kappa$。第 45 轮的 $\beta$ 就是使 $d(b)<b$ 的最小位置。$S_\beta=s$，$d(\beta)$ 记作 $\gamma$。

## 2　所有 $\kappa$ 完备测度都由种子得到

**结论。** 对任一 $\kappa$ 上的 $\kappa$ 完备超滤子 $D$，
$$
\{c<\kappa_1:U_c=D\}\in j(D). \tag{1}
$$
把[重复测度引理 1](RepeatedSeeds48.md)中的 $U_b$ 换为 $D$ 即可。证明只用 $j(D)$ 的 $\kappa_1$ 完备性及 $X\in D\iff j(X)\in j(D)$。即使 $D$ 为主，这两条也都成立。非主时集合 (1) 含任意高的位置，因 $j(D)$ 包含尾段。这里“任意高”限于 $\kappa_1$ 以下。

于是 $\kappa$ 上全体 $\kappa$ 完备超滤子可由各自首次出现的位置良序，且其序型小于 $\kappa_1$。因此
$$
\sup\{\chi_b+1:b<\kappa_1\}<j(M),\qquad
\sup\{d(b)+1:b<\kappa_1\}<\kappa_1 . \tag{2}
$$
第一项可用每个 $D$ 的首次出现位置 $\alpha_D$ 来界定，$\chi_D\le r_{\alpha_D}$，而这些位置在正则的 $\kappa_1$ 内有界。第二项也可同样证明。式 (1) 还使任意 $\kappa$ 完备非主 $D$ 都满足
$$
P/D\ \text{为良序},\qquad
\operatorname{cf}(\operatorname{otp}(P/D))\ge R.
$$
按首次出现良序的是这批超滤子，并非它们在 $P$ 上的全部等价类的成员。

## 3　任意位置的初段公式

**定理。** 对每个 $b<\kappa_1$，
$$
\boxed{\qquad \{\nu<\kappa_1:r_\nu<\chi_b\}=d\,''(K_b\cap b).\qquad} \tag{3}
$$
更精确地，若 $\xi<\chi_b$ 为非零极限，且 $\operatorname{cf}(\xi)>\delta$，则
$$
\operatorname{cf}(\ell_b(\xi))=r_c,\qquad
\operatorname{cf}(\xi)=r_{d(c)}
\quad\text{对唯一的 }c\in K_b\cap b . \tag{4}
$$
反之，$\operatorname{cf}(\ell_b(\xi))>\delta$ 时亦然。对应的 $\ell_b$ 在 $\xi$ 连续，当且仅当 $d(c)=c$。

**证明。** 固定一张 $h\in P$，$q_b(h)=\xi$。如[回读定理 §3](SeedRecovery48.md)，$h(i)$ 几乎处处为非零极限，$p(i)=\operatorname{cf}(h(i))$ 满足 $j(p)(b)=\operatorname{cf}(\ell_b(\xi))$。若 $p(i)<\delta$ 在大集上成立，用[低共尾度的命中及求值](QuotientCofinality48.md)得到两共尾度均小于 $\delta$。该处只使用 $U_b$ 可数完备，$j(\eta)=\eta$，$j(\eta_n)=\eta_n$，以及逐项给定的有界命中表。若 $p(i)=\delta$ 在大集上成立，常值情形给出两个共尾度均为 $\delta$，因为 $j\,''\delta$ 在 $\delta$ 共尾。两步均不需要 $b\le\beta$。

余下情形有 $I\in U_b$ 及 $a:\kappa\to\kappa$，使每个 $i\in I$ 满足 $p(i)=r_{a(i)}$ 且 $a(i)<i$。令 $c=j(a)(b)<b$，则 $\operatorname{cf}(\ell_b(\xi))=r_c$。对这一个 $h$ 的所有有效坐标，用[命中引理](SmallProjection.md)得一张域包含于某个 $V_{\eta_n}$ 的表，值域命中各行的递增共尾列集合。逐坐标、逐位置取该行命中的列值的上确界，得到单调共尾 $v_i:r_{a(i)}\to h(i)$，域外填空图。上确界严格低于 $h(i)$ 用 $\Theta(V_{\eta_n})<\eta<r_{a(i)}$。

令 $P_a=\prod_{i<\kappa}r_{a(i)}$，$Z=\{j(w)(b):w\in P_a\}\subseteq r_c$。它无最大元。首先
$$
L_c\subseteq Z,\qquad\sup Z=S_c . \tag{5}
$$
第一项用 $w=f\circ a$。对第二项，任取 $w\in P_a$，因值域包含于 $M$ 且大小至多为 $\kappa$，$j(w)(b)$ 属于第 45 轮的支撑并 $H$。由[同轮 §2](SingularSeedRank.md)，$H\cap r_c$ 的任一值均严格低于某个 $L_c$ 的成员。故两边共尾。这一步对超过首次下降的 $c$ 也成立。

对每个 $w\in P_a$，在 $I$ 上令 $g_w(i)=v_i(w(i))$，其余填零。$q_b(g_w)<\xi$。给定 $q_b(g)<\xi$，在 $I\cap\{i:g(i)<h(i)\}$ 上取使 $g(i)<v_i(t)$ 的最小 $t$，其余填零，就得到 $w\in P_a$ 使 $q_b(g)<q_b(g_w)$。由
$$
\ell_b(q_b(g_w))=j(\vec v)(b)(j(w)(b)),
$$
这给出了从 $Z$ 到 $\xi$ 的单调共尾映射。相同的输入值必得相同商秩，所以没有对 $Z$ 选代表。对无最大元的良序，单调共尾映射保持共尾度，两向分别用共尾列的像和首次严格越过位置即可。由 (5)，
$$
\operatorname{cf}(\xi)=\operatorname{cf}(S_c)=r_{d(c)}.
$$
若 $S_c=r_c$，由 $j(\vec v)(b)$ 的单调共尾性，$\ell_b$ 在 $\xi$ 连续。若 $S_c<r_c$，全部这些值均不超过 $j(\vec v)(b)(S_c)<\ell_b(\xi)$，故不连续。$r_c$ 正则，$S_c=r_c$ 当且仅当 $\chi_c=r_c$。得 (4) 及连续性判据。

给定 $r_\nu<\chi_b$，用 $\xi=r_\nu$ 得 $\nu=d(c)$。反过来，若 $c\in K_b\cap b$，取一张 $a$ 使 $j(a)(b)=c$，在大集 $a(i)<i$ 上用 $h(i)=r_{a(i)}$，域外补零。此时 $\ell_b(q_b(h))=r_c$。商秩 $q_b(h)$ 为非零极限，因为该处因子 $r_{a(i)}$ 没有最大元，任一较小商秩都能在该大集上逐点严格提高而仍低于 $h$。所以 (4) 给 $r_{d(c)}=\operatorname{cf}(q_b(h))\le q_b(h)<\chi_b$。得 (3)。$\square$

## 4　首次下降处的两个不同问题

当 $b\le\beta$ 时，每个 $c<b$ 满足 $d(c)=c$，所以 (3) 退化为[原回读公式](SeedRecovery48.md)。特别地，$\gamma=d(\beta)<\beta$，$\theta=r_\gamma$。有精确等价
$$
\gamma\in K_\beta\quad\Longleftrightarrow\quad\theta<\chi_\beta .
$$
若 $\chi_\beta=\theta$，则 $\chi_\beta$ 本身正则，$K_\beta\cap\beta=\gamma$，所有更小下标均已回读。若 $\theta<\chi_\beta$，则 $\gamma$ 可以由 $\beta$ 投影得到。因为 $R<\chi_\beta$，在 $\gamma=\kappa$ 时一定属于后者。这个分界仍未判定何者可能。

式 (3) 不要求 $d$ 严格保序。例如 $c>\kappa$ 且 $U_c=U_\kappa$ 时，$d(c)=d(\kappa)=\kappa$。所以把 $c$ 改成 $d(c)$ 虽降了一次，第二次便可能停止。不能据此得到无穷降列。

