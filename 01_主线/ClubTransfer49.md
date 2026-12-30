# 第 49 轮　把闭无界集送入完整函数商，端点的移动秩精确值

2026-12-29　[方向 CO1 至 CU1](../work/49_directions.md) · [分量表的复合](CompositeTable49.md) · [单秩推前](TerminalProjection49.md) · [候选的固定性](FixedRanks49.md)

## 1　输入和结论

**第 2 节为 ZF 条件引理。第 3 节以后为完整目标在端点栏的必要条件。** 用 ZF、含 $j$ 分离替代、临界点和带集合参数的纯初等性，及指定层、完整商序、单个存在见证、全部闭无界测度的编号和复合分量表。不用 AC、DC、可数选择、序数族选择、商截面或一般超幂初等性。特别没有指定逐秩或共尾的函数代表列。

本篇假定
$$
 \kappa<\beta<\kappa_1=j(\kappa),\qquad Q=j(C),\qquad
 D_0=\{y_i:i\le\kappa_1\},\quad y_{\kappa_1}=z,\quad F=E_z .
$$
$y_i$ 为严格递增枚举。于是 $\Lambda(F)=j(C)$，$\operatorname{cf}(z)=\kappa_1$。$J=j\restriction V_L,\ k=j(J)$，其中 $L$ 取足够高的固定极限高度。结论是
$$
 \boxed{\qquad q_F(k\restriction C)=j(z),\qquad
 k(F)=\{A\subseteq C:A^\sharp_F\in j(F)\}.\qquad}                 \tag{1}
$$
右式使用下节定义的秩集。$j(F)$ 在 $j(C)$ 上而 $k(F)$ 在 $C$ 上，两者的完整商序型同为 $j^2(C)$。本篇并不将两者视为同一个测度。

## 2　秩上的闭无界集

给定正则不可数 $B$ 和 $B$ 上的 $B$ 完备均匀超滤子 $G$。假定 $B^B/G$ 良序，序型为 $\Xi$，秩函数为 $q_G$。对 $A\subseteq B$，定义
$$
 A^\sharp_G=\{t<\Xi:\ \exists f:B\to B\
           (q_G(f)=t\ \land\ f^{-1}[A]\in G)\}
             =\{t<\Xi:A\in P_G(t)\} .                              \tag{2}
$$
$P_G(t)$ 是秩 $t$ 的任一函数对 $G$ 的推前，同秩函数给出相同的推前。因此 (2) 对补和给定的长度 $<B$ 的交都保真。若 $\mathcal H$ 是 $\Xi$ 上至少 $B$ 完备的超滤子，则
$$
       R_G(\mathcal H)=\{A\subseteq B:A^\sharp_G\in\mathcal H\}
$$
为 $B$ 完备超滤子。

**引理 1。** 若 $D$ 在 $B$ 中闭无界，则 $D^\sharp_G$ 在 $\Xi$ 中闭无界。因此 $\mathcal H$ 含所有闭无界集时 $R_G(\mathcal H)$ 也含所有闭无界集。

无界性由 $f$ 与 $x\mapsto\min(D\setminus(f(x)+1))$ 的比较得到。为证闭性，给 $t\notin D^\sharp_G$ 单独取一个 $q_G(f)=t$。$G$ 几乎处处 $f(x)\notin D$。若 $\{x:f(x)<\min D\}\in G$，则 $D^\sharp_G$ 在 $t$ 以下为空。否则 $G$ 几乎处处
$$
          \min D<f(x),\qquad d(x)=\sup(D\cap f(x))<f(x).
$$
后一不等式用 $D$ 闭，例外处补零。任何 $r<t$ 且 $r\in D^\sharp_G$ 的一个代表均模 $G$ 小于等于 $d$。于是这些 $r$ 有同一上界 $q_G(d)<t$，$t$ 不是非零极限点。整个证明只使用一张给定函数及逐个比较。

对 $g:B\to B$ 定义
$$
       T^G_g(t)=q_G(g\circ f)\quad(q_G(f)=t).
$$
这仍是与代表无关的唯一关系。若相关函数商良序，则有序嵌入
$$
   q_{R_G(\mathcal H)}(g)\longmapsto q_{\mathcal H}(T^G_g),
   \qquad
   \Lambda_B(R_G(\mathcal H))\longrightarrow\Lambda_\Xi(\mathcal H).
                                                                    \tag{3}
$$
这是因为 $\{t:T^G_f(t)<T^G_g(t)\}=\{x:f(x)<g(x)\}^\sharp_G$，等号也一样。恒等函数送到恒等函数，所以相应的恒等秩满足小于等于。这里没有主张 (3) 满射。

## 3　两种取像与一个严格递增的实际求值

记 $\mathcal O$ 为原允许序数。由[序同构](QuotientEdge49.md)有严格递增双射
$$
        L_z:\mathcal O\cap j(C)\longrightarrow J_z,\qquad
        t\longmapsto g(z)\quad(g\text{ 允许},\ q_F(g)=t).           \tag{4}
$$
函数 $L_z$ 使用完整的秩 $t$ 作输入，区别于以 $p(t)$ 为输入的 $l_z$。记
$$
        \bar E_t=j(\vec E)(t)\quad(t<j(C)),\qquad
        \vec E=(E_y:y<C).
$$
由分量判据以集合图表述后取像，对于全部 $k$ 低输入测试 $X\subseteq j(C)$ 有
$$
                     t\in X\iff X\in\bar E_t .                     \tag{5}
$$
精确地，原来的 $C$ 低于 $j(M)$，判据可对所有 $n<\omega$、表 $T:V_{\eta_n}\to\mathcal P(M)$、$v\in V_{\eta_n}$ 和 $y<C$ 写成一个带 $J,\vec E,C,M,\langle\eta_n\rangle$ 的集合公式，测试为 $J(T)(v)\cap C$。取像后用 $k$、$j(M)$ 及 $\bar E$ 替代。任何由有限个 $k$ 像和低参数唯一得到的相关测试都可先在段内按表表示，段的余量保证所需图与满足计算正确。无需关于含嵌入符号的扩展语言初等性。

**引理 2。** 对每个 $t\in j(D_0)$，有
$$
        t\in\mathcal O,\qquad L_z(t)\in D^{(2)}=k(D_0),\qquad
        E^{(2)}_{L_z(t)}=R_F(\bar E_t).                             \tag{6}
$$

首先 $j(D_0)$ 有枚举 $j(\vec y)$，长度 $\kappa_2+1$，$\kappa_2=j(\kappa_1)<\eta$。枚举本身为像，每个下标都是低参数，故每个 $t$ 都在 $\mathcal O$ 中。$\bar E_t$ 是 $j(C)$ 完备、包含全部闭无界集的超滤子，由 $D_0$ 的测度判据取像可知。由引理 1，$H=R_F(\bar E_t)$ 属于 $C$ 上全部高完备闭无界测度组成的 $\mathscr B$，故有[二次序数输入表示](CompositeClosure49.md)。

固定一张二次允许测试 $A\subseteq C$。$A$ 是 $k$ 低输入测试，因为 $j^2(T)=k(j(T))$。又 $C=k(C)$，$F=k(\langle E_{y_i}:i<\kappa_1\rangle)(\kappa_1)$，后一项由[分量表公式 (4)](CompositeTable49.md)。所以 $A^\sharp_F$ 也是一个 $k$ 低输入测试。具体地，在 $V_L$ 中按 (2) 形成这个由 $A,F,C$ 唯一确定的集合，将上述表述的低参数编成一个输入，源端不合格处补空，值域限于 $\mathcal P(j(M))$，因为目标中的秩集包含于 $j(C)\subset k(j(M))$。由 (5) 和一张符合 (4) 的允许函数 $g$，
$$
 \begin{aligned}
 A\in H
  &\iff A^\sharp_F\in\bar E_t
   \iff t\in A^\sharp_F
   \iff g^{-1}[A]\in F\\
  &\iff g(z)\in A
   \iff L_z(t)\in A .
 \end{aligned}
$$
倒数第二步用原允许测试及 $F=E_z$。$H$ 与 $E^{(2)}_{L_z(t)}$ 都有二次序数输入表示，由二次允许区别见证得两者相等。再用 $H$ 包含全部闭无界集得 (6)。

## 4　末点由序型唯一确定

$j(D_0)$ 与 $k(D_0)$ 的序型均为 $\kappa_2+1$，因为 $k(\kappa_1)=j(\kappa_1)=\kappa_2$。由 (4)、(6)，$L_z$ 把前者严格保序地送入后者。最大项只能送到最大项，否则把 $\kappa_2+1$ 序嵌入 $\kappa_2$。所以
$$
                       L_z(j(z))=k(z).                              \tag{7}
$$
这一步没有使用中间各项逐一对应或映射满射。由于 $k\restriction C$ 允许，在 $z$ 的值即为 $k(z)$，用 (4) 反解得 (1) 第一式。又 $\bar E_{j(z)}=j(F)$ 及 $E^{(2)}_{k(z)}=k(F)$，由 (6) 得 (1) 第二式。

另有 $L_z(j(s))$ 是 $J_z$ 中严格超过其二次允许初段的最小值，并属于 $k(D_0)$。这由 $\mathcal O^{(2)}\cap j(C)=\mathcal O\cap j(s)$、$F$ 有二次序数输入表示及 (4)、(6) 得出。它不小于 $\sup J_z^{(2)}$，此处不声称等号。

## 5　源端读回

仍在端点栏。对 $z$ 的一份原始分解，按[源宽度回读](CompositeTable49.md)可在 $M$ 以下任意高处取得 $b=r_a$ 和 $G$，使得
$$
 \begin{gathered}
     j(b)=b,\quad G\text{ 是 }b\text{ 完备、均匀、含全部闭无界集的超滤子},\\
     S_\kappa^b\in G,\quad\Lambda_b(G)=C,\qquad
     \boxed{\quad q_G(J\restriction b)=z,\qquad j(G)=R_G(F).\quad}    \tag{8}
 \end{gathered}
$$
为核对最后两式，在源端写入参数 $J,z,F$ 和当前行的 $b,G$。$J$ 是集合，在所需范围内 $J(G)=j(G)$。取像后 $J,z,F$ 变为 $k,j(z),j(F)$，当前行在分解的同一个低序数位置变为 $C,F$。于是 (1) 正是这两式的目标检验。与其余要求以及任意预先给定的 $a_0<a<\kappa$ 一起只需作有限交。$\Lambda_b(j(G))=j(C)=\Lambda_C(F)$，由 (3) 还有
$$
                       j(a(G))\le a(F)<j(z).
$$
右侧严格不等式因为 $z<k(z)$，比较恒等函数与 $k\restriction C$ 即得。

**界限。** (8) 没有证明存在统一选定的 $b\mapsto G_b$，也未证明 $j_*G=j(G)$。$J\restriction b$ 本身不允许，否则它的模 $G$ 秩也允许，违反 $z\notin\mathcal O$。这里 $G$ 有原允许表示，因为 $b=j(b)$，共尾度层 $\kappa$ 被 $k$ 固定，按[小编号](AllClubMeasures49.md)同一证明用 $b$ 上高完备测度良序的像及低序号即可。没有从 (8) 得出端点矛盾。
