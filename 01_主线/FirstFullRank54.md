# 第54轮　第一次保留整个商长的秩

2026-12-29　[理论](../04_审计/ConsistencyCalibrationTheory.md) · [退缩上界](RegressiveBound50.md) · [同构类短编号](CommonHull53.md) · [低商长补证](../04_审计/第48与49轮独立复核/05_低商长源行推前补证.md)

## 1　无需原测度含闭无界集

用完整 $T_{\rm set}^j$ 和指定层。设 $B=r_a$、$a<\kappa$，$D$ 是 $B$ 上的 $B$ 完备超滤子，$\Lambda_B(D)=C$。定义
$$
 t=t(D)=\min\{r<C:\Lambda_B(P_D(r))=C\},\qquad G=P_D(t).
$$
恒等秩提供候选。要求 **$G$ 含全部闭无界集并集中于 $S_\kappa^B$**，即它是 P 见证。对 $D$ 不作相同要求。记 $A=a(G)$，$\rho(D,t)=\operatorname{otp}(\mathcal B_D\cap t)$。则
$$
\begin{aligned}
 & A\le t\le M,\qquad
 r<t\ \Longrightarrow\ \Lambda_B(P_D(r))<M,\\
 & t=M\iff\operatorname{cf}(t)=\kappa\iff\rho(D,t)=\kappa,\\
 & t<M\iff\operatorname{cf}(t)\ge\delta\iff\rho(D,t)<\kappa\iff j(t)=t .\tag{1}
\end{aligned}
$$
还有
$$
 \boxed{P_{j(D)}(t)=G\iff t=M,\qquad
 r<t\Longrightarrow P_{j(D)}(r)=P_D(r),\ \ T^D_{J_B}(r)=j(r).}\tag{2}
$$
只用纯公式带集合参数的初等性，$J_B=j\restriction B$。不用 AC、DC、可数选择、长商截面或一般超幂初等性。

## 2　为何 $t<s$

对 $B$ 上所有商长为 $C$ 的 $B$ 完备测度，用[低商长补证第4节](../04_审计/第48与49轮独立复核/05_低商长源行推前补证.md)的纯命题转移一次。$B=k(B)$、$k(C)=C$ 且 $C<j(M)$，故每个这样的 $D'$ 均有 $k(D')=(k\restriction B)_*D'$。按[共同求值集第2节](CommonHull53.md)的同构类证明，整个类族及每个类被 $k$ 固定。用测度良序按最早成员排序，总长 $<\kappa_1$。选用的是 $B$ 上高完备测度良序的一次普通像，所以类枚举由有序数输入的参数 $B,C$ 及该像纯定义。各类由低下标取得，均有序数输入。

同一类有相同的 $P_D$ 及全部 $T_f^D$ 运算（作为以 $f$ 为变元的整图）。从而 $P_D$ 和 $t$ 具有序数输入，即使 $D$ 的恒等秩在 $s$ 以上也成立。因此 $t<s$。一个附加用法是，取类内最小恒等秩 $A_*$。同一类的该秩只对应一个测度，它及 $A_*$ 有序数输入，故 $t\le A_*<s$。

## 3　第一次保留商长之前

选一张 $q_D(d)=t$ 的函数。由沿 $d$ 的商序嵌入 $l:\Lambda_B(G)\to\Lambda_B(D)$，$l(A)=t$，故 $A\le t$。对 $r<t$，$P_D(r)$ 的完整商长 $\ell$ 至多为 $C$，由最小性严格小于 $C$。$P_D,r$ 均有序数输入，故 $\ell<s$。常宽度乘积给 $h(\ell)=\ell$，$h(M)>s$ 排除 $\ell\ge M$。

定义 $\Phi_D=T_{J_B}^D$。按[允许拉回](RegressiveBound50.md)有 $h(r)\le\Phi_D(r)$，而 $d_*D=G$ 含 $\operatorname{Cl}(J_B)$。因此 $q_D(f)=r<t$ 使 $J_B(f(x))<d(x)$ 模 $D$，即
$$
                    h(r)\le\Phi_D(r)<t .
$$
若 $t>M$，取 $r=M$ 即矛盾。于是 $t\le M$ 且 $j\,''t\subseteq t$。对 $r<t$，由低商长推前在 $P_D(r)$ 上取偏逆代表，按[逐秩回收](ProjectionIdentity50.md)得 $I_D$ 的值域含整个 $t$，故 $I_D$ 在此前恒等。由 $I_D(j(r))=\Phi_D(r)$ 和允许测试分离得到 (2) 的退缩部分。这里 $I_D$ 的输入为 $\mathcal O\cap j(C)$，$P_D(r)$ 的序数输入来自第2节，并未要求 $D$ 本身允许。

## 4　临界下标与等号

$t$ 是投影闭点。每个 $r\in\mathcal B_D\cap t$ 对应商长 $<M$ 的闭无界测度，故它集中于被 $j$ 固定的共尾度层，含 $\operatorname{Fix}_j(B)$。因此 $\Phi_D(r)=r$，从而 $j(r)=r$。严格下方闭点的连续枚举不能在 $t$ 前出现下标 $\kappa$，否则该点的共尾度为 $\kappa$ 而又固定。$t$ 是非零极限秩，因为 $d$ 在大集上取共尾度 $\kappa$ 的值。若其共尾度低于 $\delta$，短行判据给其为 $\kappa$，由投影下一点共尾度下界得前面的闭点在 $t$ 共尾，所以 $\rho(D,t)=\kappa$。反向同样用连续性。此处 $\mathcal B_D$ 的首点也可从 $0$ 用下一点公式，因 $P_D(0)$ 为主测度。

若 $t<M$ 且 $\operatorname{cf}(t)=\kappa$，上述枚举取普通像，其第 $\kappa$ 项在 $\mathcal B_{j(D)}$ 中仍为 $t$，而 $j(t)>t$ 是更高的投影闭点。沿低共尾度秩 $t$ 投影 $j(D)$，得一只含闭无界集、集中在 $S_\kappa^B$ 的测度。其商长 $\le j(t)<M$，因为嵌入的各值均在上方闭点 $j(t)$ 以下。与低商长判据矛盾。若 $t<M$ 且共尾度高，则其共尾度为 $\delta$ 或某 $r_i$、$i<\kappa$，由闭合性得 $j(t)=t$。此时 $P_{j(D)}(t)=j(G)\ne G$。这完成 (1) 及 (2) 的一向。

若 $t=M$，用秩 $r_i$、$i<\kappa$ 的短行合并取 $(f_i)$，在 $D$ 大集上 $\langle f_i(x):i<\kappa\rangle$ 严格递增共尾于 $d(x)$。定义
$$
              b(y)=\sup_{i<\kappa}j(\vec f)(i)(y)\quad(y<B).
$$
$G$ 含 $J_B$ 的闭合点集，故 $D$ 几乎处处 $b(j(x))=d(x)$。这是到 **$d(x)$** 的共尾列，未得到到 $x$ 的列。允许的 $b$ 给 $I_D(q_{j(D)}b)=M$，结合此前的恒等性得 $q_{j(D)}b=M$。允许分离遂给 $P_{j(D)}(M)=G$。这是 (2) 的剩余一向。

## 5　全部尾段的目标秩

在端点 $Q=j(C)$，对每个 $y\ge z$ 令
$$
 t(y)=\min\{r<j(C):\Lambda_C(P_{E_y}(r))=j(C)\}.
$$
[第49轮末点投影](TerminalProjection49.md)给 $P_{E_y}(t(y))=F$，$F$ 含全部闭无界集且集中于 $S_{\kappa_1}^C$。把 (1)、(2) 写成对所有 $B,D$ 的纯蕴含式，用 $J=j\restriction V_L$ 作参数取一次普通像。$C=r_\beta$、$\beta<\kappa_1$，故可代入 $C,E_y$，得到
$$
\begin{aligned}
 a(F)&\le t(y)\le j(M),\\
 r<t(y)&\ \Longrightarrow\ \Lambda_C(P_{E_y}(r))<j(M),
       \quad P_{k(E_y)}(r)=P_{E_y}(r),\\
 t(y)=j(M)&\iff \operatorname{cf}(t(y))=\kappa_1
 \iff \operatorname{otp}(\mathcal B_{E_y}\cap t(y))=\kappa_1
 \iff P_{k(E_y)}(t(y))=F.
\end{aligned}
$$
若 $t(y)<j(M)$，则 $k(t(y))=t(y)$ 且 $P_{k(E_y)}(t(y))=k(F)$。由于 $L_y$ 在允许的投影闭点上给出到 $J_y\cap D_0$ 的序同构，得到
$$
             t(y)=j(M)\ \Longleftrightarrow\ J_y\cap z
                            \text{ 在 }z\text{ 中共尾}.\tag{3}
$$
正向使用 $\kappa_1$ 个严格在 $z$ 之前的公共点。反向若 $J_y\cap z$ 共尾，$L_y(t(y))=z$，故 $\operatorname{cf}(p(t(y)))=\kappa_1$。若 $\operatorname{cf}(t(y))\ge\delta$，则允许序数的共尾度传递和支撑合并给 $\operatorname{cf}(p(t(y)))\ge\delta$，矛盾。

特别在低共尾端点，**所有** $y\ge z$ 都满足 $t(y)=j(M)$，而高共尾端点的 $t(z)=a(F)<j(M)$。本篇尚未从 $t(y)=j(M)$ 倒推出 $a(F)=j(M)$，也未证明高共尾下各 $t(y)$ 相同。
