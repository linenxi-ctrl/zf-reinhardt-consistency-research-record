# 扩大求值参数后，第一次无界落在旧跳跃的内部

第三十四轮　2026-12-28　[跳跃的传递](JumpTransport.md) · [分支检验](../work/35_refinement_tree.md) · [本轮摘要](Round34Summary.md)

## 1　输入与要证的严格不等式

沿用[上篇](JumpTransport.md)的 $P,c,\mathcal Q,Y,a,U,\sigma,E_K,d,p,q,v,M_K$。特别地，$\mathcal Q$ 中 $E_K(\sigma)$ 无界，所有更早位置有共同上界 $B_*$。$E_K$ 在 $d$ 的低处跳跃通过连续表送到 $\sigma$，且 $p=E_K^-(d)<q=E_K(d)<\eta$。第一个实例取[第三十三轮](FirstUnboundedClass.md)的 $Y=\mu,a=x$。

把原参数扩为一份更长的像集 $a_\beta=K\,''\beta$，其中 $\beta<\eta$ 是组内共同固定的极限序数。可以取任意高的这种 $\beta$，同时选一个保持旧读数无界的子族。令 $\pi$ 为旧商序到新商序的比较映射，$\sigma_\beta$ 为新表第一次无界的位置。则

$$
\boxed{\quad \sup_{\xi<\sigma}\pi(\xi)<\sigma_\beta<\pi(\sigma).\quad}
\tag{1}
$$

新求值表在 $\pi(\sigma)$ 连续。旧不连续性出现在比较映射 $\pi$ 上，旧跳跃的内部又必有更早的无界读数。以下给出构造和两边严格性的证明。

## 2　为什么可选任意高的共同固定点

$J$ 在 $\eta$ 以下有共尾的固定点 $\eta_n$。对任意 $K\in R(J)$，由 $K[K]=J$ 有 $K(K(u))=J(K(u))$。对 $\alpha<\eta$ 和 $m\geq 1$，普通复合满足

$$
K^m(\alpha)=J^{m-1}(K(\alpha)).
$$

取 $\eta_n>K(\alpha)$，右边各项都小于 $\eta_n$。故 $\sup_m K^m(\alpha)<\eta$，由可数序列的初等性，这个上确界由 $K$ 固定。若要求极限固定点，从一个更高的极限序数开始即可。这里不能只用 $\operatorname{cf}(\eta)=\omega$ 保证迭代不出界，关键是根方程。

给定任意 $\alpha<\eta$，先取超过 $\alpha,q,\operatorname{rank}(Y),\operatorname{rank}(a)$ 及所有已用前缀高度的界。把每个 $K\in\mathcal Q$ 按高于此界的一个极限固定点 $\beta<\eta$ 分组，再按 $K\restriction V_{\beta+\omega}$ 分组。可用最小这样的 $\beta$，也可将所有可能都列入。组标记是 $V_\eta$ 中的对象，故至少一组的旧读数无界。记选出的组为 $\mathcal R$。

有两种允许的旧参数。初始时 $Y=\mu$，$a=x<K(\mu)$。其后每次 $Y=\mathcal P(\beta_0)$，$a=K\,''\beta_0$，$\beta_0<\beta$ 固定。第 2 节的分组可从任一已有组继续做。

## 3　较大的求值表固定整个低初段

置 $Y_\beta=\mathcal P(\beta)$，$a_\beta=K\,''\beta\in K(Y_\beta)$。新超滤子 $U_\beta=\{B\subseteq Y_\beta:a_\beta\in K(B)\}$ 在 $\mathcal R$ 内相同。以 $E_K^\beta$ 表示相应求值表。

对 $t<\beta$ 考虑函数 $u\mapsto\operatorname{otp}(u\cap t)$，定义域为 $\mathcal P(\beta)$。它在新参数处的像值为

$$
\operatorname{otp}(K\,''\beta\cap K(t))=t.
$$

所以新表的值域包含所有 $t<\beta$。又常值 $\beta$ 的读数为 $K(\beta)=\beta$。严格递增性给出

$$
E_K^\beta(t)=t\qquad (t\leq\beta).
\tag{2}
$$

现在构造 $s:Y_\beta\to Y$ 使 $K(s)(a_\beta)=a$。初始时用 $u\mapsto\operatorname{otp}(u\cap x)$，超过或等于 $\mu$ 的值改为零。虽可能 $x\geq\mu$，在目标端有 $x<K(\mu)$，故所需的值保留。后续步骤用 $u\mapsto u\cap\beta_0$。这两种投影都只用源端的集合参数。

由求值可知 $s$ 把 $U_\beta$ 推到 $U$。于是下式给出与成员 $K$ 无关的严格序嵌入，且

$$
\pi(|h|_U)=|h\circ s|_{U_\beta},\qquad
E_K=E_K^\beta\circ\pi .
\tag{3}
$$

因为 $q<\beta$，(2)–(3) 蕴涵 $\pi(t)=E_K(t)$ 对 $t\leq d$ 成立。特别是 $\pi(d)=q$，$\pi^-(d)=p$。

## 4　两个端点都可准确计算

用 $A\circ s,\ell\circ s,g\circ s$ 代替上篇第 4 节的表、长度及末项函数。逐点取值给出严格递增连续的

$$
v':q+1\longrightarrow\pi(\sigma)+1.
$$

对 $t\le d$，由函数复合的定义有 $v'(\pi(t))=\pi(v(t))$。对 $u\le q$，(2) 及 $K(s)(a_\beta)=a$ 给出
$E_K^\beta(v'(u))=M_K(u)$。从而

$$
\begin{aligned}
\pi^-(\sigma)&=v'(p)<v'(q)=\pi(\sigma),\\
E_K^\beta(\pi^-(\sigma))&=M_K(p)=E_K^-(\sigma)\leq B_*,\\
E_K^\beta(\pi(\sigma))&=M_K(q)=E_K(\sigma).
\end{aligned}\tag{4}
$$

第一式用 $v\,''d$ 的共尾性及 $v'$ 在 $p$ 的连续性。$p$ 是严格递增的极限长序列的上确界，$q$ 是非零极限序数。由于 $M_K$ 和 $v'$ 在这两处连续，$E_K^\beta$ 在 $\pi^-(\sigma)$ 及 $\pi(\sigma)$ 都连续。中间的区间并未被 (4) 控制。

第一个端点的读数有共同上界，所以第一次无界严格在它之后。第二个端点的读数无界，且所有新表都在这个端点连续。若此前每一项都有界，$\pi(\sigma)<\delta$ 与正则性给出的统一上界也会压住第二个端点。故第一次无界严格在它之前，证明了 (1)。

## 5　扩大后还剩什么

### 5.1　新跳跃的低处来源必上移

对 $(\mathcal R,Y_\beta,a_\beta)$ 应用上篇第 3–5 节，进一步缩小前缀组时保留第 $\sigma_\beta$ 项的无界性。该项仍是第一次无界。新的源端低跳跃点 $d_\beta$ 必满足

$$
\beta<d_\beta<\eta,
$$

否则与 (2) 冲突。目标端低跳跃点 $K(d_\beta)$ 也在 $(\beta,\eta)$ 中。故可以越过任何预给的低高度，但不同步骤使用的是不同的求值表。

### 5.2　新代表不允许宽度为 $\beta$ 的统一共尾表

取 $g_\beta$ 代表 $\sigma_\beta$，照旧将例外值改成 $\omega$。不存在一张表 $A$，使得在 $U_\beta$ 意义下几乎处处，$A(i):\beta\to g_\beta(i)$ 且值域共尾。这里甚至没有要求 $A(i)$ 递增。

若有此表，补齐例外位置。对任意 $t<\beta$，以第 3 节的函数 $f_t$ 读出 $t$。令 $h_t(i)=A(i)(f_t(i))$。因为 $f_t(i)\leq t<\beta$，有 $|h_t|_{U_\beta}<\sigma_\beta$。对每个 $K\in\mathcal R$，

$$
K(h_t)(a_\beta)=K(A)(a_\beta)(t).
$$

所有这些值都受第 $\sigma_\beta$ 项以前的共同上界控制。$K(\beta)=\beta$，故它们在 $E_K^\beta(\sigma_\beta)$ 内共尾，矛盾。

另一方面，[短表构造](JumpTransport.md)和可数完备性给出某个 $\zeta<\eta$ 及一张宽度 $\zeta$ 的共尾表，将短行以零填充即可。于是允许任意行的**最小共同宽度**严格在 $\beta$ 与 $\eta$ 之间。不能从这里推出几乎每行的真实共尾度都超过 $\beta$，因为逐行存在性没有提供同一张表。

### 5.3　搬回目标端

在保留新读数无界的短前缀组内，令 $F_\beta$ 为上篇第 5 节以 $K(Y_\beta)$ 和 $K(a_\beta)$ 作参数得到的目标求值表。令 $\Pi$ 是用 $K(s)$ 在目标商上给出的比较映射。它可从 $K$ 无关的投影数据和 $J$ 定义，因为 $K(s)$、$K(a_\beta)$、$K(Y_\beta)$ 已由公共前缀确定，且 $J(K(s))(K(a_\beta))=K(a)$。于是 $F=F_\beta\circ\Pi$。对每个 $K$，$K(\pi)$ 恰是 $\Pi$ 在 $T(K(c))$ 上的限制，理由与上篇 (6) 一样。

将 (1)、(4) 随 $K$ 搬运，即得

$$
\Pi^-(K(\sigma))<K(\sigma_\beta)<\Pi(K(\sigma)).
\tag{5}
$$

$F_\beta$ 在两个端点都连续，却在中间的 $K(\sigma_\beta)$ 跳跃。$F_\beta$ 在原跳跃位置的像处连续，与原来的 $F$ 在 $K(\sigma)$ 跳跃相容，差异已由 $\Pi$ 的跳跃解释。

## 6　不能无限沿用同一个见证

每步都能再选子族并扩大参数。对新组内任意 $K$，由 (1)–(3) 有

$$
E_K^\beta(\sigma_\beta)<E_K^\beta(\pi(\sigma))=E_K(\sigma).
$$

故可任意有限次重复，却不能在同一个 $K$ 上实现无限多步。更强的分支结论及不依赖选择的有限层构造见[分支检验](../work/35_refinement_tree.md)。
