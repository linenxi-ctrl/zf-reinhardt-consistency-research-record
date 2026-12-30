# 第50轮　所有 P 见证的移秩与临界种子表示

2026-12-29　[退缩上界](RegressiveBound50.md) · [投影恒等](ProjectionIdentity50.md) · [移秩运算](ClubTransfer49.md)

## 1　适用范围

用 $T_{\rm set}^j$、指定层、[独立复核](../04_审计/第48与49轮独立复核/00_独立复核报告.md)的分量与点判据、商良序与精确二分。只对带集合参数的纯公式取像，$J=j\restriction V_L,\ k=j(J)$，$L$ 为留有充分余量的固定极限高度。$j^2$ 是普通复合。命中、低秩模式交、单个见证及短行合并均在其已证范围内。无 AC、DC、可数选择、长商截面或一般超幂初等性。

令 $B=r_a,\ a<\kappa$，$G$ 见证 P，记 $A=a(G)$、$P_B=J\restriction B$、$u=q_G(P_B)$。这里不预设 $G$ 来自 $z$ 的分解。设
$$
X^\sharp_G=\{t<C:X\in P_G(t)\},\quad R_G(H)=\{X\subseteq B:X^\sharp_G\in H\},\quad
T^G_f(q_G(g))=q_G(f\circ g).
$$
如[移秩第2节](ClubTransfer49.md)，$H$ 为 $C$ 完备超滤子时 $R_G(H)$ 为 $B$ 完备超滤子，且
$$
q_{R_G(H)}(f)\longmapsto q_H(T^G_f)
$$
是完整商之间的序嵌入。下文不假定它满射。

## 2　不指定分解时仍有的下界

对每个 P 见证有
$$
\boxed{j(G)=R_G(E_u),\qquad z\le u<C,\qquad \operatorname{cf}(u)=\kappa_1.}\tag{1}
$$

**测度等式。** [前篇](ProjectionIdentity50.md)末节的共同闭合点论证给 $u\ge s$，不需要 $A<M$。任给允许的 $X\subseteq B$，$X^\sharp_G$ 由 $G,B,C,X$ 纯定义而允许。由点判据和允许测试的拉回，
$$
X\in R_G(E_u)\iff u\in X^\sharp_G
\iff P_B^{-1}[X]\in G\iff X\in j(G).
$$
$E_u$ 有序数输入，尽管 $u$ 本身没有。$G$ 的序数输入由分层编号得到。因此等号两端都有序数输入，若不同则有允许的区别集合，矛盾。于是
$$
j(C)=\Lambda_B(j(G))\le\Lambda_C(E_u)\le Q\le j(C).
$$
[公共闭点下一点公式](../04_审计/第48与49轮独立复核/03_公共闭点与精确二分.md)现在给 $u\ge z$。

**临界共尾度。** $k(B)=B$，$k(\kappa)=\kappa$，$G,k(G)$ 都含 $\operatorname{Cl}(k\restriction B)\cap S_\kappa^B$。在此集合上 $k(x)=x$，由对每个 $X\subseteq B$ 比较 $X$ 与 $k(X)$，得 $k(G)=G$。故对任意 $f:B\to B$，
$$
k(q_G(f))=q_G(k(f))=q_G(k\circ f).
$$
第二个等号只在模 $G$ 意义下使用 $k(f)(x)=k(f(x))$。因 $k(j(x))=j^2(x)$，
$$
k(u)=q_G(P_B\circ P_B)=\Phi_G(u)>\Phi_G(A)=u .
$$
严格性用 $P_B(x)>x$ 在 $S_\kappa^B$ 上成立，因而 $u>A$。若 $t<u$，取一张秩为 $t$ 的 $g$。对 $G$ 几乎处处的 $x$ 有 $g(x)<j(x)$ 且 $x\in\operatorname{Cl}(P_B)$。后者取像给 $j(x)\in\operatorname{Cl}(k\restriction B)$，故 $k(g(x))<j(x)$，于是 $k(t)<u$。这证明 $k\,''u\subseteq u$。$u$ 为非零极限，因 $P_B$ 几乎处处取非零极限值。若 $\operatorname{cf}(u)\ge\delta$，则它是 $\delta$ 或 $r_c$（$c<\beta<\kappa_1$），故被 $k$ 固定，与 $k(u)>u$ 及闭合性矛盾。由低共尾判据，$\operatorname{cf}(u)$ 等于 $G$ 几乎处处的 $\operatorname{cf}(j(x))=j(\kappa)=\kappa_1$。证毕。

进一步，任取一张 $G$ 大集上给 $j(x)$ 的 $\kappa_1$ 长严格递增共尾表 $b_i(x)$，此表由刚得的低共尾判据存在。无需该表允许。为使表的一次转移得到可用的端点，以下用另一种允许表。

## 3　从任意 P 见证读出低共尾的像点

> **第3节全节假设 $A=M$。** 第2节一般结论只涉及 $u$ 本身的共尾度。

在 $C$ 上，$a(E_u)$ 的共尾度也恰为 $\kappa_1$。用上节 $b_i$ 及 $P_B$ 的偏逆虽能在点像上给表，但该偏逆未必允许。这里改用 $D=j(G)$ 和 $I$ 的商秩。由 $I(j(A))=u$，$u$ 有序同构下的指定原像。如果 $A=M$，一张模 $D$ 的共尾秩列可以按下述方式转成允许表。

**本节需要额外前提 $A=M$。** 取[前篇第3节](ProjectionIdentity50.md)中 $f_i$ 的表，源端在 $G$ 大集上的 $x$ 有 $\langle f_i(x):i<\kappa\rangle$ 共尾于 $x$。故在每个这样的 $x$，像表 $\langle j(\vec f)(i)(j(x)):i<\kappa_1\rangle$ 共尾于 $j(x)$。令
$$
b_i(y)=T^G_{j(\vec f)(i)}(y)\qquad (i<\kappa_1,\ y<C).
$$
整张表由像及有序数输入的 $G,\kappa_1$ 给出，所以允许。于是 $b_i(u)$ 严格递增且共尾于 $u$。严格性用模 $G$ 比较，共尾性对每个较小秩的一张代表逐点取首次严格越过下标，用 $B$ 完备性使其在大集恒定。所述性质在 $y=u$ 成立，其合格集合允许，故属于 $E_u$。低共尾判据即得 $\operatorname{cf}(a(E_u))=\kappa_1$。若 $A<M$，本文没有从第2节的 $\operatorname{cf}(u)=\kappa_1$ 得到此结论。

## 4　把序数输入缩至临界点

以下结论无须 $\Lambda_B(G)=C$，只用 $G$ 含全部闭无界集、$S_\kappa^B\in G$ 及 $B$ 完备性。则
$$
\boxed{G=j(\vec H)(\kappa)}
\tag{2}
$$
其中 $\vec H$ 为长 $\kappa$ 的 $B$ 上 $B$ 完备超滤子表，$U_\kappa$ 几乎每个 $H_i$ 含全部闭无界集，集中于 $S_i^B$。这里 $U_\kappa=\{Y\subseteq\kappa:\kappa\in j(Y)\}$。

**证明。** 由短编号，先写 $G=j(\vec K)(v)$，$\vec K$ 的域为 $0<\nu<\eta$，$v<j(\nu)$。可令每个 $K_i$ 是 $B$ 上 $B$ 完备超滤子，不合格者改为主超滤子。对
$$
\widehat G=\{X\subseteq B:j(X)\in G\}
$$
有 $\widehat G=\sum_{U_v^\nu} K_i$，按集合成员判断定义此和。合并相同的 $K_i$，在原非空值域上取最早位置的顺序重编号，得到无重复的短表 $\langle D_i:i<\mu\rangle$ 和 $w<j(\mu)$，使 $G=j(\vec D)(w)$。对这张短表用[小族分离](CanonicalLift48.md)得到两两不交的 $A_i\in D_i$。其证明只需 $B>\delta$ 的完备性及短命中。由唯一行号并在余处补零得到 $\pi:B\to\mu$，$\pi^{-1}\{i\}\in D_i$。转移该纯全称句，在 $w$ 处得
$$
\{x<B:j(\pi)(x)=w\}\in G .
$$
取这个大集与 $S_\kappa^B,\operatorname{Cl}(P_B)$ 的交中的一个 $x$。为这个 $x$ 取一条连续严格递增共尾列 $c:\kappa\to x$。临界位置的连续性及闭合性给
$$
j(c)(\kappa)=\sup_{i<\kappa}j(c(i))=x .
$$
于是 $w=j(\pi\circ c)(\kappa)$。置 $\vec H=\vec D\circ\pi\circ c$（复合记号按函数读取），便得 (2)。再把“行含全部闭无界集且集中于共尾度等于行号的层”的行集取像，在 $\kappa$ 处检验即可。无须为所有 $x$ 挑出 $c$。此论证也表明取迹和的测度是 $\widehat G$，不能把它当作 $G$ 本身。

若 $G$ 见证 P，则在同一 $U_\kappa$ 大集上，$\Lambda_B(H_i)=r_{b(i)}$，某 $b:\kappa\to\kappa$ 满足 $j(b)(\kappa)=\beta$。由 $j(B)=B$ 和 $C=r_\beta<j(M)$ 在该处检验即得。故这批商长在 $M$ 共尾，且逐行固定。特别，单个有效宽度已经给出 $\beta\in K_\kappa$。这与[用全部公共点枚举得到的回读](CompositeTable49.md)相互核对。

若 $A=M$，还可在 $U_\kappa$ 大集上要求 $a(H_i)=\sup_{h<i}r_h$。若 $A<M$，由 $j(A)=A$，可要求 $a(H_i)=A$。两者均通过在 $\kappa$ 处检验一条行集定义得到，没把 $j(\vec H)$ 在临界位置的值替换成点像。
