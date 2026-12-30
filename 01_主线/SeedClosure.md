# 低参数能生成哪些种子，以及原右坐标何时进入

[右秩函数 O、P](RightMap.md) · [投影引理 G](../03_辅助/Marginal.md) · [取值范围 E](SeedGap.md) · [固定序数](FixedRanks.md)

在项目的 $\mathsf{ZF}(j)$ 中作条件推导。固定满足右秩函数篇高度要求的一份原始见证。全篇用同一对 $d,e$，没有给递归增加坐标。沿用比较秩保护和定理 O。可定义性均指指定集合结构中的可定义性。

## 1　允许事后加任意有限低序数

写 $R=R(h)$、$H=H(h)$、$k=d(h)<L=e(h)$。对每个 $z<L$，记
$$
U_z=\{A\subseteq h:z\in e(A)\},\qquad v(z)=\rho_h(U_z).
$$
即使 $z<h$，求值仍给出商良序，故 $v(z)<H$。固定 $u\in I_h$，沿用右秩函数篇的 $\mathcal P_B(\{u\})$。这些是 $V_R$ 上固定 $\delta,h,u$ 和有限 $B\subset h$ 各点、临界点小于 $\delta$ 的初等自图。定义
$$
C^+(u)=\bigcup_{B\in[h]^{<\omega}}\widehat C_B(\{u\}),\qquad
K(u)=\{z<L:v(z)\in C^+(u)\}.
$$
$\widehat C$ 在 $H$ 以下计算，包括低序数。由秩保护与秩的可定义性，
$$
z\in K(u)\iff
\exists B\in[h]^{<\omega}\ \forall p\in\mathcal P_B(\{u\})\quad p(U_z)=U_z. \tag{1}
$$
有限多个点的标记可以取并。若 $u'\in I_h\cap C^+(u)$，则 $C^+(u')\subseteq C^+(u)$，所以 $K(u')\subseteq K(u)$。

**两个基本界。** $h\subseteq K(u)$，且 $C^+(u)$ 可单射到 $h$。

第一条需检查非主超滤子。给定 $z<h$，取 $\beta=z+1<h$，则 $z<e(\beta)$。$U_z$ 是 $\beta$ 上超滤子沿包含映射的像。把 $\beta$ 上所有超滤子这样推到 $h$，只保留商良序者并收集其秩。所得序数集 $Y_\beta$ 在 $V_R$ 由 $h,\beta$ 定义，包含 $v(z)$。因 $h$ 封闭，$\operatorname{otp}Y_\beta<h$，否则从 $\mathcal P(\mathcal P(\beta))$ 的子集可满射到 $h$。把 $\beta$ 及 $v(z)$ 在 $Y_\beta$ 中的位置加入 $B$ 即可。没有假设 $v(z)$ 自身低于 $h$。

第二条由每个 $\widehat C_B$ 的序型小于 $\delta$。用序数配对给有限 $B$ 作小于 $h$ 的规范编码，对每个点取可用的最小编码，再附上该点在相应集合中的位置。整个单射由 $h,\delta,u$ 定义，不用选择。

## 2　关键封闭性

给定有限元组 $\vec z$，每项均在 $K(u)$。允许附加有限个参数 $e(a_i)$，其中 $a_i\in V_R$，各有有限低标记使所有相应的 $p$ 固定 $a_i$。例如可用 $L=e(h),\delta,e(u)$，当 $u=\rho_h(D)$ 时也可用 $e(D)$。记 $M=V_{e(R)}$。

**定理。** 若 $y<L$ 在 $M$ 中可由 $\vec z$、上述附加参数和有限个任意 $V_h$ 参数唯一定义，则 $y\in K(u)$。

**先证函数封闭。** 若 $f:h^m\to h$ 在某组标记下被所有相应的 $p$ 固定，则
$$
e(f)(z_0,\ldots,z_{m-1})\in K(u).
$$
把全部标记合并。令 $W$ 为沿 $e$ 由 $\vec z$ 在 $h^m$ 上导出的联合超滤子。其边缘 $U_{z_i}$ 全被 $p$ 固定，由引理 G 的有限元组形式，$p(W)=W$。所求点导出的超滤子恰为 $f_*W$，故也固定。空元组可添一个无效的零坐标。

**再消去任意低集合参数。** 将它们打包为 $v\in V_\eta$，$\eta<h$。固定定义公式。在 $V_R$ 中对 $\vec i\in h^m$ 用同一公式、原参数 $a_i$、$\vec i$ 和每个可能的 $v'\in V_\eta$，收集公式唯一指定的小于 $h$ 的序数，记作 $T(\vec i)$。不合条件的输入跳过。定义
$$
f(\vec i,\xi)=
\begin{cases}
T(\vec i)\text{ 的第 }\xi\text{ 项},&\xi<\operatorname{otp}T(\vec i),\\
0,&\text{其余情形}.
\end{cases}
$$
这是 $h^{m+1}\to h$ 的函数，其图属于 $V_R$。每个固定 $\eta$ 和原参数的 $p$ 固定 $f$。这里对给定公式分别构造函数，没有使用 $V_R$ 内部关于自身的真值谓词。

由 $e:V_R\to M$ 初等，$e(f)$ 按同一规则读取把参数范围扩大到 $V_{e(\eta)}$ 后的行。它包含 $y$，因为 $\eta\le e(\eta)<h$。这一行在外部的序型仍小于 $h$，因为它是 $V_{e(\eta)}$ 的部分函数像。令 $x<h$ 为 $y$ 在该行的位置。由 §1 有 $x\in K(u)$，故函数封闭给出
$$
y=e(f)(\vec z,x)\in K(u).
$$
这里使用的是新增辅助种子 $x$，没有假定 $x$ 是某个 $e(\xi)$，也没有要求任何一张图逐点固定 $V_\eta$。

**短表版本。** 允许以同样参数定义任意 $T\subseteq L$。则
$$
y\in T,\quad \operatorname{otp}(T\cap y)\in K(u)
\quad\Longrightarrow\quad y\in K(u). \tag{2}
$$
只要把位置也作为种子参数即可。尤其是每张这样的表的前 $h$ 项均在 $K(u)$，即使整张表非常长。没有自动把序数 $h$ 加进目标结构的参数。

## 3　整个未来的右投影秩都在当前范围之外

对原始递归记
$$
K_n=K(u_n),\qquad y_i=d(u_i),\qquad w_i=v(y_i)=\Phi(u_i).
$$
则对每个 $n$，
$$
\boxed{\quad b_n\in K_n,\qquad
K_n\subsetneq K_{n+1},\qquad
\{z<L:v(z)=w_i\}\cap K_n=\varnothing\quad(i\ge n).\quad} \tag{3}
$$
而 $v^{-1}[\{w_n\}]\subseteq K_{n+1}$。

证明。$v(b_n)=u_n$。固定 $u_{n+1}$ 即固定 $E_{n+1}$，从两个投影读回 $u_n,w_n$。所以有包含关系和最后一条。由定理 O，对每个有限 $B$ 都有
$$
\theta_B(u_n)<c_B(w_n).
$$
若 $w_n\in\widehat C_B(\{u_n\})$，则 $c_B(w_n)\le c_B(u_n)\le\theta_B(u_n)$，矛盾。对 $i>n$，由定理 P 和原递归左投影，$w_n\in C(w_i)$，故 $w_i\in C^+(u_n)$ 也会导致 $w_n\in C^+(u_n)$。这证明 (3)，并由 $y_n$ 见证严格性。

因此，即使允许整个 $K_n$ 中的任意有限组辅助种子、$e(E_n)$、$e(u_n)$ 和任意有限个 $V_h$ 参数，在 $M$ 中也不能唯一定义一个导出右秩 $w_i$ 的种子，哪怕只要求猜中某个 $i\ge n$。若按 §2 定义的表 $T$ 命中这样的 $z$，则
$$
\operatorname{otp}(T\cap z)\notin K_n,\qquad \operatorname{otp}(T\cap z)\ge h. \tag{4}
$$
特别地，对 $a\in K_n$ 且 $a<z$，可取表 $[a,L)$，得到 $\operatorname{otp}[a,z)\notin K_n$。这同时适用于原右坐标以外所有给出同一右秩的种子。

## 4　同一个最小临界点见证同时移动整条尾列

给任意有限 $Z\subseteq K_n$，合并其标记得到 $B$，再任选有限低标记加入 $B$。取 $p\in\mathcal P_B(\{u_n\})$ 使临界点 $c=c_B(u_n)$ 最小。令 $q=e(p)$，它是 $M$ 的初等自图，临界点为 $d(c)=e(c)$，在 $V_L$ 上为 $e(p\restriction V_h)$。则
$$
q\restriction(Z\cup\{b_n\})=\mathrm{id},\qquad
\forall i\ge n\quad q(d(u_i))>d(u_i). \tag{5}
$$
事实上 $p$ 固定相关超滤子，对角论证给出 $F_p=\{\xi<h:p(\xi)=\xi\}$ 属于每一个。$e(F_p)$ 正是 $q$ 在 $L$ 以下的不动点集，得到左式。

若 $q$ 固定某个 $d(u_i)$，$i\ge n$，由 $a(d(u_i))=k$ 得它固定 $k$。在高度 $k$ 用秩保护以及左投影逐级读回 $d(u_n)$。它也固定 $d[B]$ 各项。于是 $q\restriction V_{R(k)}$ 是计算 $d(\widehat C_B(\{u_n\}))$ 的图之一，同时 $q$ 固定这个集合及其枚举。由[固定序数引理 1](FixedRanks.md)的枚举论证，
$$
d(\theta_B(u_n))<\operatorname{crit}(q)=d(c),
$$
与 $c\le\theta_B(u_n)$ 矛盾。这里 $R(k)+\omega<L$ 保证局部计算绝对。式 (5) 没有从 $q(z)=z$ 反推 $p(U_z)=U_z$。

## 5　在原函数商内精确计算交集

令 $D=E_n$，$b=b_n$，$\epsilon_b:o(D)\to J_b$ 为求值的递增枚举。则
$$
\boxed{\quad J_b\cap K_n=\epsilon_b\big[C^+(u_n)\cap o(D)\big].\quad} \tag{6}
$$
给定 $z=e(f)(b)$，记 $\xi=[f]_D$ 为商中的序号。若 $z\in K_n$，在适当标记下 $p$ 固定 $D,U_z$，由引理 G 固定 $W=U_{\pi(b,z)}$。此时 $\xi=[r]_W$，因为截面 $i\mapsto\pi(i,f(i))$ 给出商同构，故 $p$ 固定 $\xi$。反之，若 $p$ 固定 $D,\xi$，则 $U_z=f_*D$ 由 $D,\xi$ 唯一确定。所有该位置的代表给同一推前，无须选择代表系。取标记并使用 $o(D)\le H$ 即得 (6)。

从而 $J_b\cap K_n$ 可单射到 $h$，又含全部 $e[h]$，因为常值函数的位置由 $D$ 和一个低序数定义。故其外部基数恰为 $h$。对可恢复的原步骤，真正的商位置必在 (6) 的编码范围以外。对不可恢复的原步骤，(3) 仍直接适用。

## 6　对反证目标还缺哪一步

有一个具体的充分条件。若能对某份真实见证找到 $n\le i$，并在 $M$ 里按 §2 的参数限制定义一张表，使某个右秩为 $w_i$ 的种子出现在前 $h$ 项，就与 (4) 矛盾。表不必唯一确定 $d(u_i)$，也不必排除其余秩。另一路是证明某个后续右坐标在 $J_{b_n}$ 内且商位置落进 (6) 的可编码部分。

目前两个存在断言都没有证明。尤其不能把 $e(E_n)$ 换成 $d(E_n)$，后者直接读出 $d(u_n)$。也不能仅从 $z<k$ 就把 $z$ 当作 §1 的低种子。区间 $[h,k)$ 正是第一处尚未获得普遍包含的范围。

## 7　固定一张外图后，直接在其序数像上作逐步对角化

取[第三轮 §2](AdaptiveCover.md)有无界外移延伸的限制 $s$。先固定其中任意一张满足高度余量的 $d$，$k=d(h)$。从此不随规则更换 $d$。记
$$
X=d[I_h]\subseteq[k,H(k)).
$$
给定任意纯序数可定义部分函数
$$
G:\bigcup_{n<\omega}\big([k,H(k))^n\times V_h\big)\rightharpoonup\mathrm{Ord},
$$
存在一列 $\vec y\in X^\omega$，使
$$
\forall n<\omega\quad y_n\notin
\{G(\vec y\restriction n,x):x\in V_h,\ G(\vec y\restriction n,x)\downarrow\}. \tag{7}
$$
可让 $\vec y$ 严格递增。

**证明。** 先取反射高度 $\zeta$，使 $V_\zeta$ 从有限序数参数 $\vec a$ 正确且唯一定义整个集合函数 $G$。将 $\zeta,\vec a$ 编为序数 $z$，可加填充坐标使 $z>H(k)$。再选延伸 $s$ 的 $e$ 使 $L>z$ 且源有足够余量。用 $b_0=\pi(k,z)$ 和原递归生成 $u_n$，令 $y_n=d(u_n)$。这里用第三轮 §4 允许的任意第二坐标。定理 O 不要求 $z$ 是 $d$ 的像。

对所有 $n$，$K_n$ 包含 $b_n$，从而通过有限逆投影包含 $k,z,\zeta,\vec a$ 各项和以前的 $y_i$。在 $M$ 中将定义公式相对化到 $V_\zeta$，即可读回 $G$。故若有 $x\in V_h$ 命中 $y_n$，由 §2 得 $y_n\in K_n$，与 (3) 矛盾。同样允许低输入给出一整张序数表，且第 $n$ 步表的前 $h$ 项同时避开所有 $y_i$，$i\ge n$。由原递归的退缩左投影得 $u_n<u_{n+1}$，而 $d$ 严格保序，故 $y_n<y_{n+1}$。

**量词。** 同一个 $e$ 还可同时服务一组通过同一公式和 $V_h$ 索引列出的规则。对任一预先给定的有限序数元组，可让首种子把它也编码进去。这里并未得到一列同时对全部事后指定的序数参数逃逸。特别是若输入直接提供 $d$，上述相对化推理并不成立。

## 8　多张固定外图可以共用同一列输入

在选 $G$ 前固定任意非空有限族 $d_j$，每张都延伸同一 $s$，满足高度余量，$k_j=d_j(h)>h$。甚至不要求各 $k_j$ 相同。把规则的历史输入改为有限列
$$
\big\langle(u_i,(d_j(u_i))_{j<m}):i<n\big\rangle.
$$
则可构造同一条严格递增的 $\vec u\in I_h^\omega$，使每步规则在全部 $V_h$ 输入上的输出同时避开 $\{d_j(u_i):j<m,\ i\ge n\}$。同样允许每个输入给出一张表并读前 $h$ 项。

这一次明确改动种子递归。选 $e$ 使 $L$ 超过 §7 的反射代码及全部 $H(k_j)$。首种子编码它们需要的序数参数及全部 $k_j$。固定一种有限配对编码，令
$$
u_n=v(b_n),\qquad b_{n+1}=\pi\big(b_n,\operatorname{code}(u_n,(d_j(u_n))_{j<m})\big).
$$
每个 $b_n\ge h$，故 $U_{b_n}$ 含全部尾段，$u_n\in I_h$。退缩左投影仍使 $u_n$ 严格增加。当前 $K(u_n)$ 包含全部历史坐标。对于任意 $i\ge n$，固定 $u_i$ 的图通过左投影固定 $u_n$，所以 $K(u_n)\subseteq K(u_i)$。对每对 $(d_j,e)$ 分别用定理 O 得 $d_j(u_i)\notin K(u_i)$。现在用 §2 的表封闭性即得所述结论。没有把修改后的序列算入原族。

**对原族的另一条推论。** 预先固定一张较低的 $d_*$，再选原 $d$ 使 $H(k_*)<k$，最后才选 $e$，三张图都延伸 $s$。不用改动原递归，对每个 $n$ 已有
$$
k_*\le d_*(u_n)<H(k_*)<k,\qquad d_*(u_n)\notin K_n .
$$
因此 §6 留下的 $[h,k)$ 并不总能整体加入低种子。甚至对每个 $\xi<k$，$\pi(d_*(u_n),\xi)<k$ 由逆投影可知也不在 $K_n$，所以 $|k\setminus K_n|=k$。这里的低外图无需作为参数交给任何预测器。

