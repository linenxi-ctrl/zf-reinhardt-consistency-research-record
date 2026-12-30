# 第57轮　投影秩与推前测度恒等秩的低共尾度完全同步

2026-12-29　[理论](../04_审计/ConsistencyCalibrationTheory.md) · [短行与共尾表](LadderRanks49.md) · [首保长秩](FirstFullRank54.md) · [普通求值界](OrdinaryGap56.md)

## 1　关键等价

用完整 $T_{\rm set}^j$ 中的指定层。第1节只用 ZF 及指定层给出的短行合并和商良序。设 $B>\delta$ 正则，$D$ 是 $B$ 上 $B$ 完备超滤子，$d:B\to B$，$G=d_*D$。记
$$
 t=q_D(d),\qquad A=a(G)=q_G(\mathrm{id}_B).
$$
对每个无限正则 $\nu<\delta$ 有
$$
 \boxed{\qquad \operatorname{cf}(t)=\nu\quad\Longleftrightarrow\quad
                     \operatorname{cf}(A)=\nu .\qquad}\tag{1}
$$
不要求 $G$ 或 $D$ 含全部闭无界集，不要求 $d$ 允许。

**从 $t$ 传到 $A$。** 由[低共尾度判据第2节](LadderRanks49.md)得到一张表 $b:\nu\times B\to B$，使
$$
 X=\{x<B:i\mapsto b(i,x)\text{ 严格递增且共尾于 }d(x)\}\in D .
$$
这里共尾列的值严格低于终点。于是 $Y=d\,''X\in G$，因为 $d^{-1}[Y]\supseteq X$。对每个 $w\in Y$ 定义
$$
 m(w)=\min\{x\in X:d(x)=w\},\qquad c(i,w)=b(i,m(w)).
$$
在 $w\notin Y$ 处补零。这是对序数非空子集取最小元。它不涉及在函数等价类中取代表，更未从逐个 $w$ 的共尾列存在性抽取一列。对 $w\in Y$，$c(\cdot,w)$ 严格递增共尾于 $w$。因此由同一判据，$\operatorname{cf}(A)=\nu$。

**从 $A$ 传到 $t$。** 给出 $G$ 大集 $Y$ 上的共尾表 $c$ 后取 $b(i,x)=c(i,d(x))$。在 $d^{-1}[Y]\in D$ 上得到要求的表，故 $\operatorname{cf}(t)=\nu$。也可不用判据的反向引用，给任意秩小于 $t$ 的 $f$，在合格且 $f(x)<d(x)$ 的大集上取第一个越过 $f(x)$ 的位置。$D$ 完备性使位置在大集恒定，故 $q_D(b(i,\cdot))$ 在 $t$ 内共尾。

两端为非零极限这一点在有表的一侧自动成立，因代表几乎处处取非零极限值，较小代表逐点取后继仍可严格小于该值。也可以把 $G$ 主测度的情形包括进来。此时 $d$ 模 $D$ 常值，两个秩相等。

## 2　对任意保序投影嵌入的推广

设 $l:\Lambda_B(G)\to\Lambda_B(D)$ 是 $l(q_G(f))=q_D(f\circ d)$。对每个 $r<\Lambda_B(G)$ 及无限正则 $\nu<\delta$，
$$
             \operatorname{cf}(l(r))=\nu
                    \quad\Longleftrightarrow\quad
             \operatorname{cf}(r)=\nu .\tag{2}
$$
只取一个 $q_G(f)=r$。两次用 (1)，一次对 $d$ 后接 $f$，一次对 $f$，中间的测度同为 $f_*G$。在此情形还必有
$$
                       l(r)=\sup l\,''r.
$$
给定 $r$ 的低共尾表，代入 $d$ 后的表每一列之秩都是相应原秩的 $l$ 像，且它们在 $l(r)$ 中共尾。没有得出高共尾度的相等或连续性。尤其不能对来自 $R_G(H)$ 的一般移秩嵌入套用 (2)，除非另证它由一张底集函数的推前给出。

## 3　首次保留商长时的等号

设 $B=r_a$、$a<\kappa$，$D$ 的商长为 $C$，$t$ 是第一处保留商长的秩，$G=P_D(t)$ 是 P 见证。由[第54轮](FirstFullRank54.md)和 (1) 得
$$
 \boxed{\quad t=M\quad\Longleftrightarrow\quad a(G)=M,\qquad
           t<M\quad\Longleftrightarrow\quad a(G)<M.\quad}\tag{3}
$$
前一向使用 $\operatorname{cf}(M)=\kappa$ 和[第50轮等号刻画](RegressiveBound50.md)。反过来也可只用 $a(G)\le t\le M$。因此低共尾见证的任何这一类扩张都保持它的恒等秩。高共尾时只证明 $a(G)\le t<M$，尚未断言两个秩相等。

## 4　端点内没有混合尾段

若 $Q=j(C)$，令 $F=E_z$，对每个 $z\le y<C$ 令 $t(y)$ 为 $P_{E_y}(t(y))=F$ 的唯一秩。它由[第49轮](TerminalProjection49.md)存在，按第54轮有 $a(F)\le t(y)\le j(M)$。直接在底集 $C$ 上用 (1)，$\nu=\kappa_1$，并用第54轮的共尾性刻画，得下列各条等价。
$$
\boxed{
 \begin{aligned}
  a(F)=j(M)&\iff t(y)=j(M)
       \iff J_y\cap z\text{ 在 }z\text{ 共尾} \\
       &\iff \operatorname{otp}(J_y\cap D_0\cap z)=\kappa_1
                             \qquad(z\le y<C).
 \end{aligned}}\tag{4}
$$
最后一条由 $L_y$ 在投影闭点上的同构、$\operatorname{cf}(z)=\kappa_1$ 和 $\operatorname{otp}(D_0\cap z)=\kappa_1$ 给出。于是只要**有一个**尾段实际点读到 $z$ 下共尾序数，就迫使所有尾段实际点都有此性质。若 $a(F)<j(M)$，每个 $J_y\cap z$ 都在 $z$ 内有界，包括用任意有限个额外序数和 $z$ 编码得到的点。这里没有关于所有 $y$ 的同一个严格界，那会与有序对的第一投影冲突。

第56轮给 $L_z^0\cap z$ 及 $N$ 几乎处处的 $L_y^0\cap z$ 有界，与 (4) 中的 $J_y$ 有别。现在高共尾端点的一个反证目标可改为找到任一个序数 $u<C$，使得允许函数在 $(u,z)$ 处的求值包含一条 $z$ 下共尾列，不再要求只用 $z$ 作输入。任意 $\kappa_1$ 长的序数列不能直接编码成一个这样的 $u$。

全部推理未用 AC、DC、可数选择、商截面或一般超幂初等性。仅使用第50、54轮已转移好的纯集合结论，无须对含嵌入符号的公式取像。
