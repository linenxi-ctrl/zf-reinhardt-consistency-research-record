# 第53轮　正规测度几乎处处有同一个完整求值集

2026-12-29　[理论](../04_审计/ConsistencyCalibrationTheory.md) · [低商长推前补证](../04_审计/第48与49轮独立复核/05_低商长源行推前补证.md) · [第49轮正规极限](NormalTrace49.md) · [单点投影](TerminalProjection49.md)

## 1　结论

在指定层，两种分支均有如下结果。$Q$ 是第 $C$ 个允许序数，$\epsilon:C\to\mathcal O\cap Q$ 是递增枚举。设 $D$ 为 $C$ 上任意正规非主 $C$ 完备超滤子，特别可取 $N=E_s$。则存在一个实际点 $w$，$z\le w<C$，使
$$
\boxed{\quad \{y\ge z:J_y=J_w,\ L_y=L_w,\ E_y\simeq E_w\}\in D .\quad}\tag{1}
$$
这里 $L_y:\mathcal O\cap Q\simeq J_y$ 是允许函数的实际求值，$E_y\simeq E_w$ 指有一个在大集上单射的函数投影。尤其 $J_w\in D$。在同一个大集上还可要求
$$
 L_w(\epsilon(y))=y,\qquad
 E_y=P_{E_w}(\epsilon(y)),\qquad
 P_{E_y}=P_{E_w},\quad T_f^{E_y}=T_f^{E_w}\quad(f:C\to C).\tag{2}
$$
端点且 $D=N$ 时 $\epsilon(y)=j(y)$ 在大集上成立。整个图 $L_w$ 或 $J_w$ 未断为允许参数。

理论为完整 $T_{\rm set}^j$，使用指定层、低商长推前、商良序、测度良序、允许区分与单点见证、分量点判据和精确二分。只用带集合参数的纯初等性，不用 AC、DC、可数选择、商截面及一般超幂初等性。

## 2　再转移一次以覆盖端点

取足够高的固定极限段，$J=j\restriction V_L$，$k_n=j^n(J)$。$k_1=k$，$k_2$ 的临界点是 $\kappa_2$。补证第4节的纯蕴含式转移**两次普通像**，给出
$$
 \delta\le B<j^2(M),\quad k_2(B)=B,\quad U\text{ 为 }B\text{ 上的 }\delta\text{ 完备超滤子},
 \quad\Lambda_B(U)<j^2(M)
 \quad\Longrightarrow\quad
 k_2(U)=(k_2\restriction B)_*U .\tag{3}
$$
另保留良序商条件。在本篇 $B=C=r_\beta$，有 $k_2(C)=C$。由 $Q=r_b$、$b\le j(\beta)<\kappa_2$，有 $k_2(Q)=Q$，且 $Q\le j(C)<j^2(M)$。因此 (3) 对 $C$ 上全部商长为 $Q$ 的 $C$ 完备超滤子适用。在端点不能用 $k$ 代替 $k_2$。内部原已可用 $k$。

这些测度的同构类全族按纯定义集合固定，各类也由 (3) 逐个固定。用高完备测度良序按最早成员为类排序。若类数不小于 $\kappa_2$，其一个子集可满射到 $\kappa_2$。子集由全族集合固定及逐类固定得到固定。满射取 $k_2$ 像后在相同域的每个值仍小于 $\kappa_2$，却要满射到更大序数，矛盾。因此类数 $<\kappa_2<C$。所有图及其满射检验均在上述秩段内。这里没有从 $k_2$ 固定某同构类推出固定每一只测度。

若 $U\simeq V$，取实现此事的一张函数及偏逆，得两函数商的满序同构。两个序数商之间的满序同构恒等。由复合推前及后接运算即得
$$
 V=P_U(a(V)),\qquad P_V=P_U,\qquad T_f^V=T_f^U\quad(f:C\to C).\tag{4}
$$
特别地，$U$ 的任一秩为 $a(V)$ 的代表都模 $U$ 等于那份在大集单射的代表，故仍在一个大集上单射。

## 3　从同构类到同一个实际点

对 $y\ge z$，$\Lambda(E_y)=Q$。按第2节短编号分组，由 $D$ 完备性有一个 $D$ 大集 $Y$，所有 $E_y$ 在其上同构。只取一个 $y_0\in Y$，记 $V=E_{y_0}$，$\xi=a(V)$。$\xi$ 有序数输入，因 $V$ 本身有此输入。对 $y\in Y$ 定义
$$
 w_y=L_y(\xi).
$$
这是一个唯一的实际序数。按 (4)，存在 $g,h:C\to C$ 满足
$$
       q_{E_y}(g)=\xi,\qquad h\circ g=_{E_y}\mathrm{id}_C .
$$
对这一**联合**存在式用 $C,E_y,\xi$ 作参数，取一份允许的元组。由点判据知
$$
       g(y)=w_y,\qquad h(w_y)=y,\qquad E_{w_y}=P_{E_y}(\xi)=V.
$$
最后一式由逐次允许测试及允许分离，或直接用[单点投影](TerminalProjection49.md)。因此 $w_y\ge z$，且两向允许复合给 $J_{w_y}=J_y$。二者的 $L$ 是相同良序间的唯一递增同构，故 $L_{w_y}=L_y$。此处只有 $E_{w_y}=V$ 还不够，必须先用联合逆函数核对实际点的可回收性。

在 $l_z=L_z\circ\epsilon$ 的闭合点尾段上，有
$$
        p(a(E_y))=\operatorname{otp}(J_y\cap y)=y .
$$
这是因为 $z\in J_y$，$J_z\subseteq J_y$，前 $y$ 个 $l_z$ 值全在 $y$ 内。正规非主测度含全部闭无界集，故可在 $Y$ 中再限制到此大集及 $y>p(\xi)$。于是 $a(E_y)>\xi$，
$$
                  w_y=L_y(\xi)<L_y(a(E_y))=y .
$$
对这个唯一值函数用 $D$ 正规性，得一份常值 $w$ 在大集上成立。上述实际点回收和 (4) 立即给 (1)、(2)。$y\in J_y$，故 $J_w\in D$。没有选择 $y\mapsto(g_y,h_y)$。

## 4　规范最小点与极限

令
$$
 \xi_*=\min\{t<Q:P_{E_w}(t)\simeq E_w\}.
$$
此序数有序数输入，因为由 $E_w,C,Q$ 纯定义。将 (1) 中的 $w$ 换成 $w_*=L_w(\xi_*)$，仍保持 (1)、(2)，且 $a(E_{w_*})=\xi_*$。对 $x\in J_w$，若 $E_x\simeq E_w$ 且 $x=L_w(t)$，由单点投影 $P_{E_w}(t)=E_x$，故 $t\ge\xi_*$。于是 $w_*$ 是该求值集中生成相同同构类的最小实际点。若 $w_*=z$ 则 $J_z\in D$。此处没有假定每个同构类都有含闭无界集的代表。

对任意两个满足 (1) 的候选点，两大集相交，故相应的 $J$、$L$ 及同构类相同。从而第49轮正规极限表恰为 $L_w\circ\epsilon$ 的**整张图**，不只与几乎每个 $l_y$ 有相同的前 $y$ 项。

## 5　端点的正规极限等式

另设 $Q=j(C)$ 且 $D=N$。记 $U=E_w$，则
$$
                     \boxed{R_U(j(N))=N.}\tag{5}
$$
其中 $X^\sharp_U=\{t<j(C):X\in P_U(t)\}$。第49轮给 $a(E_y)=j(y)$ 在 $N$ 大集上成立。故对允许 $X\subseteq C$，
$$
 X\in N
 \iff\{y<C:X\in E_y\}\in N
 \iff\{y<C:j(y)\in X^\sharp_U\}\in N
 \iff X^\sharp_U\in j(N).
$$
第一步按分量点判据，第二步按 (2)，最后一步按[允许测试的拉回](ProductPullback49.md)，因 $X^\sharp_U$ 允许。这一拉回只需 $N$ 的 $\delta$ 完备性且底集的像为 $j(C)$，不用 $j(C)=C$。等式两端均有序数输入，由允许分离得 (5)。没有把 $j(N)$ 换成 $(j\restriction C)_*N$。

**边界。** (1) 的强处在于一次正规压低把同构类识别为同一个求值集。即使 $w_*$ 在 $N$ 几乎处处可由 $y$ 用允许函数读出，仍未得到一张共同的允许逆函数，亦未得到少于 $C$ 张已给函数的覆盖。下一步考察同构类短编号能否在源行上直接固定整张分解。
