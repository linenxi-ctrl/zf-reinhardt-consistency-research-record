# 固定首个缺口和种子超滤子后，同一函数的求值仍然无界

第四十五轮　2026-12-29　[乘积判据](SingularSeedRank.md) · [外部基数](SeedCardinality.md) · [本轮审计](../04_审计/Round45Audit.md)

本篇固定奇异候选 $\Gamma=M$。沿用 $s,C=r_\beta,P,U_b,\chi_b$，置 $\chi=\chi_\beta$、$\theta=\operatorname{cf}(s)=\operatorname{cf}(\chi)\ge\delta$。$U$ 是 $M$ 上由 $s$ 导出的种子超滤子，$N$ 是[第 43 轮参数判据](SeedHOD.md)中的 $C$ 完备非主测度。仍只用项目的 $\mathsf{ZF}(j)$。

## 1　$U$ 本身可作允许参数

将[分解](SeedDisintegration.md)缩到一个 $W$ 大集 $I$，其上 $E_i=D_i\restriction c_i$ 是 $c_i$ 上的正规非主测度，集中于共尾度 $\tau_i$。这里 $\delta\le\tau_i<c_i<M$，$c_i,\tau_i$ 均是 $j$ 固定的正则基数。详见[乘积判据 §4](SingularSeedRank.md)。对其余行令 $E_i=\varnothing$。

**固定性。** 对 $i\in I$ 记 $c=c_i$、$\tau=\tau_i$。$j\restriction c:c\to c$ 的非零极限闭合点构成闭无界集。无界性可从任意点起递归取超过当前初段全部函数值的界，再取可数上确界。正规非主 $c$ 完备测度包含所有闭无界集，因为在补集上取先前闭无界点的上确界是退缩函数，固定值的纤维有界。

这里在足够高的尾段上使用退缩性，避开零点和闭无界集首项。

在上述闭合点中，共尾度为 $\tau$ 的 $x$ 满足 $j(x)=x$。只为这个 $x$ 取一条共尾列，利用 $j(\tau)=\tau$ 及 $j\,''\tau$ 在 $\tau$ 内共尾。于是 $\operatorname{Fix}_j(c)$ 同时属于 $E_i$ 和 $j(E_i)$。对任意 $A\subseteq c$，$A$ 与 $j(A)$ 在这个固定点集上一致，从而
$$
A\in E_i\iff j(A)\in j(E_i)\iff A\in j(E_i).
$$
因此 $j(E_i)=E_i$。此处只固定了限制到 $c_i$ 的测度，原 $D_i$ 的底集 $M$ 会移动。

记 $\vec E=\langle E_i:i<\mu\rangle$。由
$$
E_i=j(\vec E)(j(i))
$$
可以从像参数 $j(\vec E)$ 和低秩参数 $j\restriction\mu$ 恢复整列。类似地可用 $j(\vec c)$ 恢复有效行上的 $c_i$。$I,W,\mu$ 也在 $V_\eta$。由
$$
A\in U\iff\{i\in I:A\cap c_i\in E_i\}\in W
$$
知 $U$ 能从允许参数定义。因此下文的测试可以使用 $U$，无需把 $s$ 当作定义参数。

## 2　实际嵌入的候选集合

固定足够高的极限序数 $L$，$j(L)=L$，容纳以下全部集合及所需的有限秩余量。可从足够高处对 $j$ 作普通有限迭代再取可数上确界，并取更高固定点。记 $J=j\restriction V_L$。$L$、$j(J)$ 是允许的像参数。候选取实际的初等嵌入 $e:V_{L+\omega}\to V_{L+\omega}$。使用集合结构的满足关系定义初等性，$J$ 本身无需属于 $V_L$。

令 $\nu_n=\eta_n$，保留 $\nu_n>\kappa_1$ 的尾段。对 $z<C$，定义 $\mathcal E_n(z)$ 为满足下列条件的候选。

1. $e(L)=L$，$e(e\restriction V_L)=j(J)$，$e\restriction V_{\nu_n}=j\restriction V_{\nu_n}$。$e$ 固定 $\eta,\delta$ 和各 $\nu_m$。
2. $e(M)=j(M)$、$e(\vec r)=j(\vec r)$，$e(z)=j(s)$。这里 $j(s)$ 是允许的像参数。由第一项已经有 $e(\kappa)=\kappa_1$ 且 $e$ 与 $j$ 对 $\mathcal P(\kappa)$ 的作用相同。
3. 对 $H_e=\bigcup\{e(A):A\subseteq M,\ |A|<\eta\}$ 要求 $H_e\cap C=z$。
4. $\{A\subseteq M:z\in e(A)\}=U$ 且 $e(U)=j(U)$。

这些都是纯集合条件。左侧变量是 $z$。定义族时没有加入 $s$ 或 $J$ 作为额外参数。条件 1 中 $L,\eta,\delta,\langle\nu_m:m<\omega\rangle$ 都是固定的像参数，另用 $j(J)$ 与一个低秩限制。$e\restriction V_L$ 的图在 $V_{L+\omega}$ 中，因此其取值有定义。因为 $j(L+\omega)=L+\omega$，把纯公式的集合结构满足关系取像，即知 $j\restriction V_{L+\omega}$ 对该秩段初等。它在每个 $\mathcal E_n(s)$ 中。

**共用的秩。** 对每个 $e\in\mathcal E_n(z)$，各 $f\in P$ 在 $\beta$ 处的值 $e(f)(\beta)$ 按同一个商 $P/U_\beta$ 比较。因为比较集合是 $\kappa$ 的子集，所有候选在这些集合上的作用都已固定。记
$$
\ell_e:\chi\longrightarrow z,\qquad
\ell_e(\xi)=e(f)(\beta)\quad
\text{当 } [f]_{U_\beta}\text{ 的秩为 }\xi .
$$
这是单值定义，无须选择代表。它严格递增且共尾。确实，各值来自短支撑且小于 $e(\vec r)(\beta)=C$。若 $y<z$，取 $y\in e(A)$ 的短支撑，再用[乘积判据 §2](SingularSeedRank.md)的 $f_A$ 得到更大的值。例如可取 $L>j(j(M))+\omega+\omega$ 的固定极限高度，集合 $A,f_A$ 和所有比较图仍在所取秩段内。

## 3　一个固定秩已经可以在同一个缺口内无界变化

**定理。** 存在单个 $f\in P$，使
$$
\boxed{\ \forall n<\omega\quad
\sup\{e(f)(\beta):e\in\mathcal E_n(s)\}=s.\ }
\tag{1}
$$
还可要求每个 $\alpha<\kappa$ 满足 $j(f(\alpha))=f(\alpha)$。

**证明。** 先固定一个 $n$。反设对每个 $\xi<\chi$ 都有
$$
b_\xi=\sup\{\ell_e(\xi):e\in\mathcal E_n(s)\}<s.
$$
这是唯一上确界组成的集合列。令
$$
B_\xi=\{z<C:\mathcal E_n(z)\ne\varnothing,\
       \forall e\in\mathcal E_n(z)\ \ell_e(\xi)\le b_\xi\}.
$$
对给定的 $\xi$，允许使用 $\xi,b_\xi$ 两个小于 $s$ 的序数。$\chi,U_\beta$ 可由允许参数定义。$s\in B_\xi$，故由[点判据](SeedHOD.md)有 $B_\xi\in N$。这里没有用整列 $\langle b_\xi\rangle$ 作判据的参数。

由于 $\chi<s<C$，对这列已给的 $B_\xi$ 使用 $N$ 的 $C$ 完备性。再与 $(s,C)$ 相交取 $z$。尾段属于 $N$ 只用非主性与完备性，未对含参数 $s$ 的尾段使用点判据。现在 $\mathcal E_n(z)$ 非空。取其中一个 $e$，则 $\ell_e$ 的全部值均小于 $s<z$，与其共尾性冲突。

因此对每个 $n$ 都有最小的秩 $\xi_n<\chi$，使在 $\mathcal E_n(s)$ 上该秩求值无界于 $s$。因 $\operatorname{cf}(\chi)=\theta>\omega$，有 $\xi_*=\sup_n\xi_n<\chi$。在这个秩只取一个代表 $f_0\in P$。各 $\ell_e$ 递增，同一个 $f_0$ 对所有 $n$ 均有效。

最后逐坐标定义 $f(\alpha)=\sup_{m<\omega}j^m(f_0(\alpha))$，这里 $j^0$ 为恒等。$r_\alpha$ 固定且不可数正则，故 $f(\alpha)<r_\alpha$。对每个已给的迭代列取像即得 $j(f(\alpha))=f(\alpha)$。由 $f_0\le f$，原来的无界性保留。$\square$

**这张 $f$ 也能作为允许参数。** 对 $\alpha<\kappa$ 有 $j(f)(\alpha)=j(f(\alpha))=f(\alpha)$，因此 $f=j(f)\restriction\kappa$。再给候选加上条件 $e(f)=j(f)$，它仍由允许参数定义且原嵌入仍在其中。重复上面证明，必有另一张函数产生无界变化，其商秩严格超过 $[f]$。这说明任意预先固定的有限批此类取值不能穷尽全部秩。没有从逐次存在直接选取一条无限函数列。

## 4　逐层可行与共同见证的区别

令 $B_n=\{z<C:\mathcal E_n(z)\ne\varnothing\}$。每个 $B_n$ 都含 $s$，故 $\bigcap_n B_n\in N$。但若同一个 $e$ 属于全部 $\mathcal E_n(z)$，则 $e\restriction V_\eta=j\restriction V_\eta$。由[跨层比较](SeedCardinality.md)可知 $\operatorname{otp}(H_e\cap C)=s$。又 $H_e\cap C=z$，故 $z=s$。反向由原嵌入成立。因此
$$
\{z<C:\exists e\ \forall n\ e\in\mathcal E_n(z)\}=\{s\},
\qquad
\{z<C:\forall n\ \exists e\ e\in\mathcal E_n(z)\}\in N .
$$
即使只考虑满足上述限制的真正秩段嵌入，交换量词仍然失败。这个论证不涉及一般超积的初等性。

**反证所需的额外输入。** 若能从独立理由找到一个允许参数定义的候选限制，保留原嵌入，并使每个固定秩在同一缺口上的求值均有界，则第 3 节直接给出矛盾。现有固定条件下已经证明相反的无界性。未证明所有允许的候选都受这样的上界控制，故未排除奇异分支。
