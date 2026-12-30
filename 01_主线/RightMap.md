# 第六轮　同一对嵌入给出的右秩函数

[项目索引](../README.md) · [第五轮固定序数](FixedRanks.md) · [覆盖的等价改写](OrbitCover.md)

在 $\mathsf{ZF}(j)$ 下作条件推导。记 $\delta=\sup_i j^i(\operatorname{crit}(j))$。使用[第三轮](AdaptiveCover.md)的封闭高度 $h>\delta$ 和一对合格图 $d,e$。它们固定 $\delta$，在 $V_h$ 上相同，且把 $V_h$ 映入自身。写 $h<k=d(h)<L=e(h)$，$k,L$ 封闭。本篇只用纯集合语言的初等性，不要求两图与 $j$ 交换。比较秩的保护使用[上游引理 3](../../large-cardinal-research/berkeley/No-Berkeley.md)。

为控制绝对性，全文要求两图的源足够高，包含下面的 $R(h)+\omega\cdot 3$ 和全部低层计算。这一要求可在第三轮选择 $d,e$ 时预先加入。后文提到真实序列均指满足这些高度要求的见证，递归等式照旧。

## 1　把所有可能的输入装进一个函数

沿用 $H(s)=\operatorname{ran}\rho_s$，在封闭 $s>\omega$ 上令
$$
R(s)=\max\{s,H(s)\}+\omega\cdot 4,\qquad
I_s=[s,H(s)).
$$
对任何更高封闭高度 $v>s$，$H(s)<v$，因为比较秩是有界秩集合上的函数，且值域为序数。函数商的长度也可由有界秩预良序控制。在 $V_v$ 内能正确计算 $H(s),R(s)$、$V_{R(s)}$ 的满足关系和其全部自嵌入。特别地 $d(R(h))=R(k)$，$R(k)+\omega\cdot 3<L$。这些界足够讨论下文固定集合的枚举。

对 $x\in I_h$ 定义
$$
D_x=\{A\subseteq h:d(x)\in e(A)\},\qquad
\Phi(x)=\rho_h(D_x).
$$
$D_x$ 是本文的临时记号，与第二轮单图的 $D_n$ 无关。由于 $k\le d(x)<H(k)<L$，求值给出商良序；$e(i)<h$ 对 $i<h$ 成立，所以 $D_x$ 包含全部尾段，$\Phi(x)\in I_h$。对同一对图产生的原递归，$P_n=D_{u_n}$ 且 $w_n=\Phi(u_n)$。改变见证时，函数 $\Phi$ 也可能改变。

记 $a(y)$ 为不大于 $y$ 的最大封闭序数，空时填零。封闭高度的极限仍封闭，且 $H(k)$ 严格低于 $k$ 以上首个封闭高度。因此
$$
a(d(x))=k\quad(x\in I_h).
$$
在 $h$ 上使用 $a$ 的限制，沿 $e$ 取像后在 $d(x)$ 处得到同一答案。这个等式使我们能从一个右种子读出 $k$，下文的输入元组均非空。

## 2　固定右秩时临界点必须升高

令 $R=R(h)$。对非空有限 $A\subset I_h$ 及有限 $B\subset h$，考虑 $p:V_R\to V_R$ 初等，固定 $\delta,h$ 及 $A,B$ 的每一项，临界点小于 $\delta$。记全体为 $\mathcal P_B(A)$。令
$$
c_B(A)=\min_{p\in\mathcal P_B(A)}\operatorname{crit}(p),\quad
C_B(A)=\{y\in I_h:\forall p\in\mathcal P_B(A)\ p(y)=y\}.
$$
为了让枚举长度同时控制低处缺口，另记 $\widehat C_B(A)$ 使用相同的图但允许 $y<H(h)$，$\theta_B(A)=\operatorname{otp}\widehat C_B(A)$。省略 $B$ 表示 $B=\varnothing$，单参数时略去花括号。由[第五轮引理 1](FixedRanks.md)，图族非空且
$$
c_B(A)\le\theta_B(A)<\delta .
$$
前一不等式因为 $c_B(A)$ 以下逐点固定，后一不等式使用高处的 $Q_i$ 固定枚举。定义 $C_B$ 时取固定高度 $R(h)$，不随预测规则改变。

**定理 O（对整个函数的严格界）。** 逐点像写成 $\Phi[A]$。对上述全部 $A,B$，
$$
\boxed{\quad\theta_B(A)< c_B(\Phi[A]).\quad} \tag{O}
$$

证明。任取 $p\in\mathcal P_B(\Phi[A])$，记 $t=p\restriction V_h$ 和 $q=e(t)$。对 $x\in A$，$p$ 固定 $\rho_h(D_x)$，因而固定 $D_x$。由[固定超滤子的对角论证](TestChain.md)，$F_t=\{i<h:t(i)=i\}\in D_x$。按 $D_x$ 的定义，
$$
q(d(x))=d(x)\quad(x\in A).
$$
故 $q$ 固定 $k$，也固定 $\delta,R(k)$ 和 $d[B]$ 的每一项，最后一点用 $e\restriction V_h=d\restriction V_h$。记 $c=\operatorname{crit}(p)$，则 $\operatorname{crit}(q)=e(c)=d(c)$。

现在 $q\restriction V_{R(k)}$ 是计算 $d(\widehat C_B(A))$ 所使用的图之一。这里 $d(A)=d[A]$，$d(B)=d[B]$，因为集合有限。计算对 $V_L$ 绝对。因此 $q$ 逐点固定 $d(\widehat C_B(A))$。同时 $q$ 在 $V_L$ 中固定定义该集合的全部参数，所以也固定集合本身和它的递增枚举。长度不能大于临界点，否则枚举的临界点位置被移动；也不能等于临界点，因为长度本身固定。故
$$
d(\theta_B(A))<\operatorname{crit}(q)=d(c).
$$
反映序数次序并对 $p$ 取最小，得 (O)。整个论证未要求 $p$ 或 $q$ 固定两张外图。

**直接推论。** 不可能有 $\Phi[A]\subseteq C_B(A)$。否则每个固定 $A,B$ 的图也固定 $\Phi[A],B$，有 $c_B(\Phi[A])\le c_B(A)$，与 (O) 冲突。特别地，对每个 $x$ 和任意有限个低序数 $B$，
$$
\Phi(x)\notin C_B(x).
$$
若 $G$ 在 $V_R$ 中由 $h,\delta,x$ 和有限个低序数参数定义，允许输入 $i<h$，则 $\Phi(x)$ 不属于它的序数输出。因为可再把 $i$ 加进 $B$。输入 $V_h$ 时按[第三轮 §5](AdaptiveCover.md)把输入高度和层内序号加入 $B$ 即可，要求所用输出集及枚举在该高度正确计算。这里只处理指定高度上的可定义性，未把任意高的序数参数降到 $h$ 以下。

## 3　共同固定关系沿 $\Phi$ 保持

**定理 P。** 同一组参数下，
$$
\boxed{\quad y\in C_B(A)\ \Longrightarrow\
\Phi(y)\in C_B(\Phi[A]).\quad} \tag{P}
$$
此外，若 $A=\{x\}$ 且 $y<x$，则 $D_y$ 是 $D_x$ 的退缩函数像，因而 $\Phi(y)<\Phi(x)$。

证明。将 $A$ 依递增次序写成 $x_0,\ldots,x_{m-1}$，让 $\xi$ 为 $y$ 在 $\widehat C_B(A)$ 中的位置。它小于 $\theta_B(A)<\delta$。在 $h^m$ 上定义函数 $f$。给定元组 $v$，先从 $v_0$ 取 $s=a(v_0)$。若 $s>\delta$ 封闭、$B\subset s$、各分量属于 $I_s$，就在高度 $R(s)$ 按第 2 节同一公式计算
$$
\widehat C^{\,s}_B(\{v_0,\ldots,v_{m-1}\}),
$$
取其第 $\xi$ 项。无效处填零。这里上标 $s$ 表示把底集高度 $h$ 换成 $s$，参数 $\delta$ 保留，使用全称条件定义固定点集，不要求每个低层都有候选图。对 $s<h$，所需计算均在 $V_h$，输出小于 $h$。

由于 $e(\delta)=d(\delta)=\delta$、$e(B)=d(B)$ 且 $e(\xi)=d(\xi)$，沿 $e$ 搬运这个定义，在 $v=(d(x_i))_{i<m}$ 处读出的正是 $d(y)$。令 $W$ 为这组种子沿 $e$ 在 $h^m$ 上导出的超滤子。它的各边缘为 $D_{x_i}$，而 $f_*W=D_y$。

取任意 $p\in\mathcal P_B(\Phi[A])$。它固定所有边缘，故固定 $W$。具体地，$p(W)$ 的每个坐标都集中在 $p$ 的不动点集上，有限交使 $p(W)$ 集中在逐坐标固定的元组上，在那里任意集合和它的像一致，见[引理 G](../03_辅助/Marginal.md)。由 (O) 得 $\xi<\operatorname{crit}(p)$，故 $p$ 固定 $f$ 的所有定义参数，进而固定 $D_y$ 和 $\Phi(y)$。这就证明 (P)。

单输入情形可直接用一元函数 $f$。若 $y<x$，在种子处 $e(f)(d(x))=d(y)<d(x)$，故 $f$ 模 $D_x$ 退缩，以相应主超滤子作求和表示得 $D_y\lhd D_x$。证毕。

**范围提醒。** 只对满足共同固定关系的有序对证明了严格保序。没有证明 $\Phi$ 在整个 $I_h$ 上单调。定理 P 也没有从 $F_t\in D_y$ 直接推出 $p(D_y)=D_y$，这里专门构造 $f$ 并固定联合超滤子来完成这个方向。


## 4　右投影的整列都受限制

对任一真实序列，若 $i<n$，反复取左投影可得 $u_i\in C(u_n)$。还由引理 G 得 $w_i\in C(u_n)$。应用定理 O、P 及 $u_i<u_n$ 得
$$
\boxed{\quad D_{u_i}\lhd D_{u_n},\qquad
w_i<w_n,\qquad w_i\in C(w_n),\qquad
\theta_B(u_n)<c_B(w_n)\le c_B(u_{n+1}).\quad} \tag{1}
$$
最后一项用到固定 $u_{n+1}$ 即固定 $w_n$。此处没有恢复性假设。

令 $A$ 为由有限个序数参数和一个 $V_\delta$ 参数定义、序型小于 $\delta$ 的序数集。则
$$
\{n:w_n\in A\}\text{ 有限} .
$$
事实上，照[第五轮定理 M](LimitOrder.md)取足够高的 $Q_i$，固定 $u_0,h,\delta$ 并逐点固定 $A$。若无穷多个 $w_n$ 落入 $A$，由 (1) 限制到 $V_R$ 即知这张图固定全部 $w_i$。由引理 G 和 $u_0$ 递推固定全部 $u_n$，违反[第二轮 §5](TestChain.md)的全交为空。因而第五轮对无穷指标子集的右秩逃逸结论加强到整列。对第五轮的最小尾界还有
$$
N(w_n)\le N(w_{n+1}),\qquad N(u_{n+1})=\max\{N(u_0),N(w_n)\}.
$$
这没有给出 $N(w_n)$ 每步严格上升。

## 5　与起始标记无关的一条下界序列

固定这对 $d,e$，令 $z_0=h$，$z_{i+1}=\Phi(z_i)$。它是有定义的，因为 $D_h$ 存在且其秩至少为 $h$，所以 $H(h)>h$。有
$$
z_i<z_{i+1},\quad z_i\in C(z_{i+1}),\qquad
\forall x\in I_h\quad z_i\le\Phi^i(x),\quad z_i\in C(\Phi^i(x)).
$$
初始时 $h$ 总被固定，$\Phi(h)=h$ 被定理 O 排除。其余逐步使用定理 P，等号时直接取像。更一般地，对 $m\ge i$ 也有 $z_i\in C(\Phi^m(x))$，因为可从 $\Phi^{m-i}(x)$ 开始。

这条下界序列本身也逃出第 4 节的每个短集。否则同一张高处图固定全部 $z_i$，其在 $V_h$ 上的限制通过全部 $D_{z_i}$ 测试。若存在全通过者，在固定 $\delta$、临界点小于 $\delta$ 的 $V_h$ 自图中取全通过者临界点最小的 $t$，记其临界点为 $c$。则 $e(t)$ 固定每个 $d(z_i)$，因而固定 $k=d(z_0)$ 和每个 $d(D_{z_i})$，后者的秩正是 $d(z_{i+1})$。逐项固定可数列即固定序列本身。计算最小值的定义只用 $h,\delta$ 和该超滤子列，沿 $d$ 搬运后在 $V_L$ 内绝对，故 $e(t)$ 固定 $d(c)$，与 $e(t)(d(c))=e(t(c))>d(c)$ 矛盾。

因此同一对图上的**每条**轨道 $\langle\Phi^i(x)\rangle$ 都最终避开每个这样的短集。甚至对固定短集和固定两图，进入尾段的步数可以对所有起点 $x$ 一致。否则同一张高处图固定任意晚步数的某些轨道值，从而固定所有 $z_i$。这里无须选择一列起点。

这给出了仅用单个右种子迭代的测试，省去了原来为读回前史而增加的种子配对。它仍未提供能从低输入统一枚举正向像的公式。

