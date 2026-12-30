# 在同一批秩上同时避开所有共享低限制的外图预测

[种子封闭性](SeedClosure.md) · [右秩函数 O](RightMap.md) · [投影引理 G](../03_辅助/Marginal.md) · [固定序数 J](FixedRanks.md)

本文在项目的 $\mathsf{ZF}(j)$ 中作条件推导。先给出不依赖预测器的序关系，再把单列逃逸加强到该关系的整个上锥。默认 $H=H(h)$、$I=I_h=[h,H)$、$R=R(h)$。$\mathcal W_h$ 仍按原来的 $h^h/D$ 良序条件定义，比较秩不变。

## 1　加强其中一个因子的良序性

令
$$
\mathcal W^\infty=\{D\in\mathcal W_h:\forall\eta\in\mathrm{Ord}\quad
\eta^h/D\text{ 良序}\},\qquad
P=I\cap\rho_h[\mathcal W^\infty].
$$
这是外部 $V$ 的集合定义。没有要求 $V_R$ 正确判断 $\mathcal W^\infty$，也没有把任意 $\mathcal W_h$ 成员都算进去。

**固定种子引理。** 固定[第三轮 §2](AdaptiveCover.md)中有无界外移延伸的低限制 $s$。给定任意有限组序数 $z_j$，在 $e(h)$ 无界高的延伸 $e$ 上，可以让所有
$$
U^e_{z_j}=\{A\subseteq h:z_j\in e(A)\}
$$
同时不变。这些固定下来的超滤子全在 $\mathcal W^\infty$ 中。

只看 $e(h)$ 大于所有种子的延伸。超滤子元组的可能值构成一个集合，若每一值的延伸高度都有界，用替代取各自最小界就有共同界。固定一种仍有无界延伸的值。给定任意 $\eta$，可另取具有这个值且源足够高的 $e$。由 $[f]\mapsto e(f)(z_j)$ 把该商保序嵌入 $e(\eta)$。同一超滤子适用于每个 $\eta$，不需选择一列延伸。若 $z_j\ge h$，因 $e[h]\subseteq h$，该超滤子含全部尾段，其秩至少为 $h$。特别地 $P\ne\varnothing$。

## 2　Fubini 积给出共同上界

写
$$
a\preceq t\iff a\in C(t),\qquad
\uparrow a=\{t\in I:a\preceq t\}.
$$
这里用[右秩函数 §2](RightMap.md)在固定高度 $R$ 的 $C$，不加低标记。即每张固定 $\delta,h,t$ 且临界点低于 $\delta$ 的 $V_R$ 初等自图都固定 $a$。这是预序。若 $a\preceq t$，加入相同有限标记后蕴含仍成立，所以对同一张 $e$ 有 $K(a)\subseteq K(t)$。

**乘积引理。** 若 $D\in\mathcal W^\infty$，$W\in\mathcal W_h$，令
$$
A\in D\otimes W\ \iff\
\{i<h:\{j<h:\pi(i,j)\in A\}\in W\}\in D.
$$
则 $D\otimes W\in\mathcal W_h$。若 $W$ 也属于 $\mathcal W^\infty$，积也属于 $\mathcal W^\infty$。

证明。对满足 $\eta^h/W$ 良序的 $\eta$，取其序型 $\nu$。给 $f:h\to\eta$ 配函数
$$
g_f(i)=[j\mapsto f(\pi(i,j))]_W<\nu,
$$
右侧为商序号。直接按两层定义核对，$[f]\mapsto[g_f]_D$ 将 $\eta^h/(D\otimes W)$ 保序嵌入 $\nu^h/D$。后者良序。取 $\eta=h$ 或所有 $\eta$ 即得两项结论。没有对一族商类同时选代表，没有假定 $o(W)\le h$。

给定 $a\in P$ 与任意 $x\in I$，分别取相应的 $D,W$，令 $t=\rho_h(D\otimes W)$。两个坐标投影及引理 G 给出
$$
p(t)=t\quad\Longleftrightarrow\quad p(a)=a\ \land\ p(x)=x. \tag{1}
$$
这里只须 $p$ 看对原 $\mathcal W_h$ 的秩计算。因此 $t$ 是预序下的最小共同上界之一。且 $t>\max(a,x)$。事实上两个因子都非主，因为主超滤子的秩低于 $h$，由下段的论证，积几乎处处两个坐标都无限。对这样的 $i,j$，在最大坐标为 $m=\max(i,j)$ 的块中，$(0,m)$ 在 $(i,j)$ 之前，而此前较小块已有序型至少 $m$。所以 $\pi(i,j)>m$，两个投影都严格退缩，给出严格前驱。后文只需 $t\ge\max(a,x)$。若 $x\in P$，可让 $t\in P$。

**关于严格性的细节。** 非主本身在 ZF 中不足以排除集中在 $\omega$ 上。这里的商良序排除了这种情形。若包含 $\omega$ 且非主，则 $i\mapsto\max(i-n,0)$ 在 $\omega$ 上定义并在其余处填零，随 $n$ 给出严格下降商列。主超滤子在 $\xi<h$ 处的秩小于 $h$ 也可由[定理 D 的证明](Fibre.md)中 $\rho(W)<o(W)$ 与主商长为 $h$ 直接得到。

## 3　上锥有多大

以 $a\in P$ 为底的上锥在 $H$ 中无界。任意有限多个这样的上锥的交仍含一个以 $P$ 中元素为底的上锥。还可要求新底严格高于给出的全部底。只需有限次用 §2。

而且对 $S=I$ 和 $S=P$ 均有
$$
|S\cap\uparrow a|=|S|
$$
在 $V$ 和 HOD 中分别成立。对每个 $x\in S$，取 $S$ 中满足 (1) 且大于 $a,x$ 的最小 $t$，再记录 $x$ 在 $C(t)$ 内的位置。位置小于 $\delta$，故有 OD 单射 $S\hookrightarrow(S\cap\uparrow a)\times\delta$。为消去因子 $\delta$，注意 $P$ 至少包含 $h$ 个不同秩。取 §1 含尾段的 $D$，用 $i\mapsto\pi(i,\xi)$ 的截面推前，$\xi<h$ 时由[定理 D](Fibre.md)所得秩严格递增。每个推前仍有所有序数商良序，因为函数拉回给出保序嵌入。故 $P$ 的序型至少为 $h$，在两个宇宙中基数都大于 $\delta$。对良序基数的乘法即得等式。这里没有要求实际超滤子属于 HOD。

## 4　对一整个外图类的统一逃逸

令 $\mathcal D_s$ 为所有延伸 $s$、满足[右秩函数篇](RightMap.md)源高度余量且 $d(h)>h$ 的合格外图。固定一个由序数和有限个 $V_h$ 参数定义的集合部分函数 $G$，允许低秩输入 $v\in V_h$，输出序数集。单序数输出视为单点集。写
$$
Y_G=\bigcup_{v\in V_h,\ G(v)\downarrow}
\{\alpha\in G(v):\operatorname{otp}(G(v)\cap\alpha)<h\}.
$$

**上锥定理。** 有 $a\in P$，使
$$
\boxed{\qquad \forall t\in\uparrow a\quad
\forall d\in\mathcal D_s\qquad d(t)\notin Y_G.\qquad} \tag{2}
$$
选择 $a$ 时不必先给出 $d$，也不必给所有 $d(h)$ 设界。允许给 $G$ 预先固定任意有限序数元组作为历史输入。

证明。取反射高度 $\zeta$，使 $V_\zeta$ 含整个 $G$ 和所需参数，且正确唯一定义 $G$。取 $z\ge h$ 编码 $\zeta$ 和全部序数参数。由 §1 选延伸 $e$，使 $L=e(h)>\max(z,\zeta)$，且 $U^e_z\in\mathcal W^\infty$。置 $a=\rho_h(U^e_z)$，则 $a\in P$。

任取 $t\in\uparrow a$。按[种子封闭性 §1–2](SeedClosure.md)，$z\in K(a)\subseteq K(t)$。在 $V_{e(R)}$ 中从 $z$ 逆读序数参数，将定义相对化到 $V_\zeta$，加入任意低集合输入再按位置读取，得到
$$
Y_G\subseteq K(t).
$$
这里所有实际表项均小于 $\zeta$，读表时所需的任意位置 $<h$ 也都在 $K(t)$。这一步只用 $e$。

若有 $d(t)\in Y_G$，则 $h<d(h)\le d(t)<\zeta<L$。因此这张 $d$ 与同一张 $e$ 自动构成可用的两图见证。定理 O 对每组有限低标记都给出 $\rho_h(U^e_{d(t)})\notin C^+(t)$，即 $d(t)\notin K(t)$，矛盾。证毕。

对有限多个不同的 $s$ 或不同的规则，可用 §3 交上锥。没有把无穷多个上锥的交当作非空。

## 5　允许每一步重新选择外图

令 $G$ 读取任意有限历史
$$
r=\langle(t_i,y_i):i<n\rangle
$$
及任意 $v\in V_h$，输出序数表。$G$ 仍为集合函数，超出定义域的输入跳过。对任一历史，(2) 给出使全部同限制外图同时逃逸的上锥。由 §3 可把底进一步取在 $P$ 中，严格大于且在预序下支配历史中全部 $t_i\in P$。还可支配前面各步选过的底。

于是有一条从 $s,G$ 定义的规则。令 $t_n$ 为满足这些条件及 (2) 的最小合格底。选定 $t_n$ 后才允许外部任意选 $d_n\in\mathcal D_s$，返回 $y_n=d_n(t_n)$。每一步对方可以看见当前的 $t_n$，可以更换外图。得到的每一条对局都满足
$$
\forall n\ \forall i\ge n\qquad
y_i\notin Y_{G(r_n,\,\cdot\,)}.
$$
这是因为以后的底一直留在旧上锥中。规则由集合上的分离和最小序数定义，量化外图用秩段满足关系。固定一张 $d$ 反复回应即可在 ZF 中递归得到一条完整对局。并未用依赖选择把任意一串非空回应集变成序列。

与[种子封闭性 §8](SeedClosure.md)不同，这里允许事后更换外图，所用 $t_i$ 也无需由一对图的原种子递归产生。规则可以读到过去的全部 $t_i,y_i$。尚未允许预测器在第 $n$ 步读当前的 $t_n$。

## 6　一个可直接检验的反证条件

对固定 $s$ 和表 $G$，令
$$
B_{s,G}=\{t\in P:\exists d\in\mathcal D_s\quad d(t)\in Y_G\}.
$$
则 $B_{s,G}$ 在 $(P,\preceq)$ 中不共尾。换言之，若能找一张合格的表，使每个 $a\in P$ 都能延伸到某个 $t\in P$，且只须有一张依赖 $t$ 的合格外图命中表，就得到矛盾。这里的共尾必须使用固定序数关系。仅有序数大小上的无界性，甚至与 $P$ 等势，都没有证明足够。

一个仍需补上的环节是把当前 $t$ 本身降到表可以读取的参数中。证明给出 $z\in K(t)$ 和 $e(t)$ 可用，却没有给出 $t\in K(t)$。把这两种参数混同会使 (2) 失去依据。
