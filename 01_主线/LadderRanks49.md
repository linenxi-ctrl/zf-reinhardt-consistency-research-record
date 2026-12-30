# 第 49 轮　恒等秩的低共尾度与端点的两种可能

2026-12-29　[方向 BQ1、BR1、CV1、DS1 至 DW1](../work/49_directions.md) · [高完备行的合并](RowQuotient49.md) · [投影的闭集](ProjectionOrder49.md) · [端点移动秩](ClubTransfer49.md)

## 1　原始公理、选择及范围

**完整目标下的必要条件，未证明低共尾度本身。** 使用 ZF、含 $j$ 的分离替代、临界点及带集合参数的纯初等性。调用指定层、短行合并、单个见证、允许序数与实际求值的同构、公共闭集的复合定理。无 AC、DC、可数选择、序数族选择、商截面。第 2 节也可在 ZF 加相应命中、大小、完备性和函数商良序的条件下使用。

记 $F=E_z$，$z=\max D_0$，$a(F)=q_F(\mathrm{id}_C)$。第 4 节起另假设端点栏 $Q=j(C)$，这时 $\operatorname{cf}(z)=\kappa_1$，$D_0=\{y_i:i\le\kappa_1\}$，按从零开始的递增顺序排列。将证明
$$
 \boxed{\quad \operatorname{cf}(a(F))<\delta
       \quad\Longleftrightarrow\quad a(F)=j(M).\quad}                \tag{1}
$$
后一条件还迫使 $P_{k(F)}(j(M))=F$。$k=j(J)$，$J=j\restriction V_L$，$L$ 为足够高的固定高度。

## 2　什么条件给出统一的共尾映射

设 $B>\delta$ 正则，$G$ 为 $B$ 上 $B$ 完备超滤子，$B^B/G$ 良序。给一张 $g:B\to B$，令 $t=q_G(g)$ 为非零极限序数。以下等价。

* $\operatorname{cf}(t)=\nu<\delta$。
* $\nu<\delta$ 是无限正则基数，且有**一张表**在 $G$ 大集的每个 $x$ 上给出从 $\nu$ 到 $g(x)$ 的严格递增共尾映射。

正向取一条给定的严格递增共尾列 $\langle t_i:i<\nu\rangle$。对 $\nu$ 行，测度都用 $G$，每行指定一个秩 $t_i$。由[短行合并](RowQuotient49.md)得一张代表表 $h_i$。反复使用完备性，$G$ 几乎处处所有 $h_i(x)<g(x)$ 且严格递增，因为比较数至多 $\nu^2<B$。若有大集使这些值不共尾，取逐点上确界，在其余位置补零，就得一个商秩严格小于 $t$ 又不小于每个 $t_i$ 的函数，矛盾。

反向，将给定表转置为 $h_i:B\to B$，不合格处补零。给任一 $q_G(f)<t$，每个合格且 $f(x)<g(x)$ 的位置取首次严格越过 $f(x)$ 的下标。$G$ 完备使其在大集上常值。故各 $q_G(h_i)$ 在 $t$ 内严格递增且共尾，得 $\operatorname{cf}(t)=\nu$。没有从每点的共尾度独自推出共用的映射表。

特别在 $\operatorname{cf}(a(F))<\delta$ 时，它必等于 $\kappa_1$，因为 $F$ 集中在共尾度 $\kappa_1$ 的层。另一项无需这条假设。由 $q_F(k\restriction C)=j(z)$ 和 $q_G(J\restriction B)=z$ 的[移动秩定理](ClubTransfer49.md)，可分别在对应的大集上统一给出到 $k(x)$ 的 $\kappa_2$ 长共尾映射及到 $J(x)$ 的 $\kappa_1$ 长共尾映射。其终点不等于 $x$，不能据此宣称恒等秩的低共尾度。

## 3　全部闭无界投影在实际点上出现

沿用 $\mathcal B_H=\{t<\Lambda(H):P_H(t)\text{ 含全部闭无界集}\}$ 和实际求值
$$
         L_y:\mathcal O\cap\Lambda_y\longrightarrow J_y,\qquad
         L_y(q_{E_y}(g))=g(y)
                 \quad(g:C\to C\text{ 允许}).
$$
不同于只用普通像的 $\ell_y^0$。对任一 $s\le y<C$，
$$
 \boxed{\quad
    \mathcal B_{E_y}\subseteq\mathcal O,\qquad
    L_y\restriction\mathcal B_{E_y}:
        \mathcal B_{E_y}\simeq J_y\cap D_0 .\quad}                    \tag{2}
$$
确实，$\mathcal B_{E_y}$ 及其递增枚举都从 $C,E_y$ 唯一给出，有序数输入表示。该集合中每个允许的 $t$ 由[单秩推前](TerminalProjection49.md)对应一个 $E_{L_y(t)}$，所以 $L_y(t)\in D_0$。反向对 $J_y\cap D_0$ 的每一项亦成立。若 $\mathcal B_{E_y}$ 序型大于 $\kappa_1+1$，前 $\kappa_1+2$ 项因下标均小于 $\eta$ 而全允许，这已有太多不同的 $D_0$ 点。故其序型至多 $\kappa_1+1$，从而每一项都允许。这个证明未对所有秩取代表。

**低共尾度的连续性。** 设 $t\in\mathcal O\cap\Lambda_y$，其共尾度 $\nu<\delta$。则
$$
                  L_y(t)=\sup_{r\in\mathcal O\cap t}L_y(r).          \tag{3}
$$
对 $E_y,C,t,\nu$ 要求同时存在一张秩为 $t$ 的函数 $g$、一条共尾秩列和实现该列的代表表，且在一个 $E_y$ 大集上逐点严格递增、共尾于 $g$。第 2 节证明该纯存在式成立。参数均有序数输入表示，故[单个见证](ClubWitness49.md)给出一个允许的联合元组。每个 $i<\nu$ 都小于 $s$，故其对应的秩和函数均允许。合格点集合允许且在 $E_y$ 中，故包含 $y$ 本身。由此得到 (3)，并知此处的实际值共尾度也正好为 $\nu$。这一步要求联合取见证，不是对任意允许参数多次施用见证引理。

## 4　端点处如果恒等秩低共尾，就能对齐两张闭集枚举

另假定 $Q=j(C)$。由 $F=E_z$ 含全部闭无界集，$\max\mathcal B_F=a(F)$。在端点栏有
$$
                      a(F)<j(s).                                    \tag{4}
$$
其证明用[移秩引理 2](ClubTransfer49.md)，$L_z(j(s))\in k(D_0)$，且该点不小于 $\sup J_z^{(2)}$。$z$ 自身在 $J_z^{(2)}$ 内，该集无最大元，故 $L_z(j(s))>z=L_z(a(F))$。此处 $j(s)$ 不是二次允许秩。

假设 $\operatorname{cf}(a(F))<\delta$。这时 $\operatorname{cf}(a(F))=\kappa_1$。$\mathcal B_F\cap a(F)$ 在 $a(F)$ 中共尾。否则若非空，因闭性有最大点，下一点 $a(F)$ 将有至少 $\delta$ 的共尾度，见[投影顺序 §2](ProjectionOrder49.md)。若为空，取 $t=0$ 用该篇式 (1)，亦会得到下一点的共尾度至少 $\delta$，因为 $a(F)\ge C>0$。由 (2)，可将 $\mathcal B_F$ 枚举为
$$
              \langle t_i:i\le\kappa_1\rangle,\qquad
              t_{\kappa_1}=a(F).
$$
该枚举严格递增且在极限下标连续。在每个非零极限位置 $i\le\kappa_1$，$\operatorname{cf}(t_i)=\operatorname{cf}(i)<\delta$，故 (3) 表明 $L_z(t_i)$ 也对前面的该列连续。共尾性只需此前 $t_m$ 在 $t_i$ 下共尾。由 (2)，可写
$$
                L_z(t_i)=y_{\sigma(i)} .
$$
于是 $\sigma$ 为 $\kappa_1+1$ 到自身的严格递增连续映射，$\sigma(\kappa_1)=\kappa_1$。因此 $\sigma\restriction\kappa_1$ 的固定点集闭无界。在 $U'=j(U_\kappa)$ 大集上，
$$
                      P_F(t_i)=E_{y_i} .                             \tag{5}
$$
这一步必须先对齐序数下标。分量等式不能仅从两列都共尾推出。

## 5　为何早先的秩都被 $k$ 固定

由[源端读回](ClubTransfer49.md)对一份原分解，$W$ 大集的行 $B,G$ 满足
$$
 B=r_a<M,\qquad\Lambda_B(G)=C,\quad G\text{ 含全部闭无界集}.
$$
按[投影顺序式 (8)](ProjectionOrder49.md)，每个 $r\in\mathcal B_G\cap a(G)$ 满足 $r<M$ 及 $h(r)=r$。因 $j(r)<M$，其下全部序数允许，所以 $h(r)=j(r)$。在该行上得到一句全称的纯集合公式，使用 $J$ 作集合参数，
$$
              \forall r\in\mathcal B_G\cap a(G)\quad
                   r<M\ \land\ J(r)=r .
$$
将这句在有效行上取像，$J$ 变为 $k$，$M$ 变为 $j(M)$，故
$$
              \forall r\in\mathcal B_F\cap a(F)\quad
                   r<j(M)\ \land\ k(r)=r.                            \tag{6}
$$
(6) 不依赖恒等秩低共尾。读回也得到
$$
         \forall r<a(F)\qquad \Lambda_C(P_F(r))<j(M).                \tag{7}
$$

## 6　恒等秩必须恰为 $j(M)$

在低共尾度假设下，(6) 和共尾性给 $a(F)\le j(M)$。将 $\langle t_i:i<\kappa_1\rangle$ 取 $k$ 像在位置 $\kappa_1$ 处读出 $a(F)$。严格说，先把完整连续枚举取像，因临界点前各项由 (6) 固定，像枚举的第 $\kappa_1$ 项只能是它们的上确界。再限制定义域即可。

对 (5) 取 $k$ 像并在 $\kappa_1$ 处求值，按[整张分量表 §3](CompositeTable49.md)的 $k(\langle E_{y_i}:i<\kappa_1\rangle)(\kappa_1)=F$ 得
$$
                 \boxed{\quad P_{k(F)}(a(F))=F.\quad}                \tag{8}
$$
$k(F)$ 与 $F$ 含全部闭无界集，且 $\Lambda_C(k(F))=k(j(C))=j^2(C)>j(C)=\Lambda_C(F)$。所以 (8) 中的秩严格小于 $a(k(F))$，由严格退缩的投影上界，
$$
               j(C)\le a(k(F))=k(a(F)).
$$
若 $a(F)<j(M)$，可取 $i<\kappa_1$ 使 $a(F)<r_i$，于是 $k(a(F))<k(r_i)=r_i<j(M)$，矛盾。合用上界得到 $a(F)=j(M)$。反之 $\operatorname{cf}(j(M))=\kappa_1$，即得 (1)。

对 (8) 按同一原分解读回，$W$ 几乎所有源行同时满足
$$
          a(G)=M,\qquad P_{j(G)}(M)=G,\qquad q_G(J\restriction B)=z.  \tag{9}
$$
其中 $j(G)$ 在源端用集合图 $J(G)$ 表示。不能从一般共尾序列擅自推出 (9)，这里用了在 $F$ 上已经验证的 (5) 与 (8)。

## 7　不具低共尾度时的明确边界

若 $\operatorname{cf}(a(F))\ge\delta$，由允许序数坍缩的共尾度界，$\operatorname{cf}(p(a(F)))\ge\delta$。具体证明同[商上界 §7](QuotientEdge49.md)，先以允许共尾映射归约到 $\operatorname{cf}(a(F))$，再用短支撑合并。又 $\operatorname{otp}(J_z\cap z)=p(a(F))$，$\operatorname{cf}(z)=\kappa_1$，故 $J_z\cap z$ 在 $z$ 内有界。反之若恒等秩低共尾，(3) 给 $J_z\cap z$ 在 $z$ 内共尾。因此
$$
 \begin{array}{c|c}
    a(F)=j(M) & \sup(J_z\cap z)=z\\
    \operatorname{cf}(a(F))\ge\delta & \sup(J_z\cap z)<z .
 \end{array}
$$
第二栏中有界的 $J_z\cap z$ 无最大值，但其上确界不必在 $J_z$ 中。这里未从 $a(F)<j(s)$ 得到 $a(F)<j(M)$，也没有排除任一栏。
