# 第 49 轮　任意高完备序数乘积的商长固定，端点栏的纯商判据

2026-12-29　[方向 DC1 至 DI1](../work/49_directions.md) · [单个见证](ClubWitness49.md) · [先前的单边比较](FixedComparison49.md) · [端点的源宽度](CompositeTable49.md)

## 1　公理与状态

**完整目标的必要条件。** 使用 ZF、含 $j$ 的分离与替代、临界点和带集合参数的纯公式初等性。调用指定层、序数小族命中、[高完备序数商良序](CanonicalLift48.md)和[允许序数判据](QuotientEdge49.md)。不用 AC、DC、可数选择、序数族选择、商截面或一般超幂初等性。第 2 节不需要 $\beta>\kappa$ 的额外结论。第 3 节起回到这一未决分支的精确二分。

对任一序数 $\xi$ 定义
$$
 p(\xi)=\operatorname{otp}(\mathcal O\cap\xi),\qquad h(\xi)=p(j(\xi)).
$$
每次只在所需集合范围内计算。$h$ 严格递增且 $h(\xi)\ge\xi$，因为 $j\,''\xi\subseteq\mathcal O\cap j(\xi)$。不假设整张 $h$ 允许。

## 2　拉回允许函数

设 $B$ 是任意非零序数，$G$ 是 $B$ 上 $\delta$ 完备超滤子，$b:B\to\mathrm{Ord}\setminus\{0\}$ 是一张给定表。写
$$
       P_b=\prod_{x<B}b(x),\qquad
       \Xi=\operatorname{otp}(P_b/G).
$$
若需核对良序性，可将此商序嵌入一个固定大序数值域的函数商，后者的证明只要求目标处能交小于 $\eta$ 个模式块的补集。在[良序证明 §5](CanonicalLift48.md)的反射中将完备性条件直接取为 $\delta$ 完备即可。也可把下述引理先表述为以商良序为明确前提。

**定理 1。** 若 $\{x<B:j(b(x))=b(x)\}\in G$，则
$$
                         \boxed{\quad h(\Xi)=\Xi.\quad}              \tag{1}
$$
无需 $j(B)=B$，也无需 $G$、$b$ 或 $\Xi$ 有允许表示。

先证明对每个允许的 $A\subseteq j(B)$，有
$$
                 A\in j(G)\quad\Longleftrightarrow\quad
                 \{x<B:j(x)\in A\}\in G .                            \tag{2}
$$
写 $A=j(T)(v)$，$T:V_{\eta_n}\to\mathcal P(B)$，$v\in V_{\eta_n}$。对 $x<B$ 令
$$
  d(x)=\{u\in V_{\eta_n}:x\in T(u)\},\qquad
  D=\{u\in V_{\eta_n}:T(u)\in G\}.
$$
实际出现的 $d(x)$ 在 $V_{\eta_n+1}$ 中，按最早出现的 $x$ 排序，其序型小于 $\eta$。每个不同于 $D$ 的模式块不在 $G$ 中，因为至少有一个坐标与 $G$ 判断相反。交所有这样的块的补集即得 $d(x)=D$ 在 $G$ 大集上成立。对这些 $x$，
$$
  j(x)\in A\iff v\in j(d)(j(x))=j(D)\iff j(T)(v)\in j(G).
$$
这证明 (2)。不要求 $v$ 属于 $j$ 的点像，也未为每个模式选择辨别位置。

给定 $t\in\mathcal O\cap j(\Xi)$，关于 $j(b),j(G),t$ 的纯存在式“有 $f\in j(P_b)$ 的模 $j(G)$ 秩为 $t$”为真。三个参数都有序数输入表示，故有一张允许的 $f$。在 $\{x:j(b(x))=b(x)\}$ 上令 $\widehat f(x)=f(j(x))$，其他位置填零。于是 $\widehat f\in P_b$。对两张允许 $f,g$ 的比较集应用 (2)，得
$$
 q_{j(G)}(f)\ \square\ q_{j(G)}(g)
       \quad\Longleftrightarrow\quad
 q_G(\widehat f)\ \square\ q_G(\widehat g)
                   \qquad(\square\ \text{为 }=\ \text{或 }<).
$$
因此“存在这样一张允许的 $f$ 且 $q_G(\widehat f)=u$”给出从 $\mathcal O\cap j(\Xi)$ 到 $\Xi$ 的单值严格保序关系。由此 $h(\Xi)\le\Xi$，结合反向得 (1)。关系在给定的像函数空间内用表表示分离，不把代表列当作集合参数。

**逐个秩的推论。** 对任意一个 $g\in P_b$，令 $t=q_G(g)$。上面的序嵌入在 $j(t)$ 处可以用 $j(g)$ 求值，得
$$
           t\le h(t)\le q_G(x\mapsto j(g(x))) .                      \tag{3}
$$
在不满足宽度条件的点照旧补零。若 $g(x)$ 在 $G$ 几乎处处被 $j$ 固定，则 $h(t)=t$。这不能反向推出整张 $g$ 固定。

## 3　完整商长的禁区

回到 $\kappa<\beta<\kappa_1$。一般有 $h(M)=p(j(M))\ge p(C)+1=s+1>M$。故 (1) 蕴含
$$
        \boxed{\quad\Xi<M\quad\text{或}\quad\Xi>p(j(M)).\quad}       \tag{4}
$$
若 $\Xi=M$，违反 $h(M)>M$。若 $\Xi>M$，由 $h(\Xi)=\Xi$ 和严格单调性得 $\Xi>h(M)$。此外对每个 $c<\kappa_1$ 都有
$$
          \chi_c\le p(r_c)<p(j(M)).
$$
第一式用[第 45 轮的求值像](SingularSeedRank.md)包含于 $\mathcal O\cap r_c$，第二式用 $r_c\in\mathcal O$。因此每个 $\chi_c\ge M$ 都不能是定理 1 的高完备乘积商长。这没有排除较低完备性的 $U_c$ 所给的乘积。

由 $Q\in\mathcal O,\ p(Q)=C$ 和[精确二分](CompositeClosure49.md)有
$$
  Q<j(M)\ \Longleftrightarrow\ p(j(M))>C,\qquad
  Q=j(C)\ \Longleftrightarrow\ p(j(M))<C\ \Longleftrightarrow\ h(C)=C.
$$
两侧所比序数均在 $\mathcal O$ 中，$Q$ 不等于 $j(M)$。因此有如下**等价判据**。
$$
 \boxed{\begin{aligned}
 Q=j(C)
 &\ \Longleftrightarrow\ \text{某个满足定理 1 条件的乘积商长为 }C\\
 &\ \Longleftrightarrow\ \text{某个 }B=r_a<M\text{ 上的 }B\text{ 完备均匀测度 }G\\
 &\hspace{59pt}\text{含全部闭无界集、集中在共尾度 }\kappa
                   \text{ 的层，且 }\Lambda_B(G)=C .
 \end{aligned}}                                                     \tag{5}
$$
末项蕴含中项用常宽度 $B=j(B)$，中项蕴含首项用 (1)。首项蕴含末项是[端点回读](CompositeTable49.md)式 (6)，甚至可令 $B$ 在 $M$ 中任意高。这里的中项使用含 $j$ 的宽度固定条件，末项在指定序数参数下只涉及纯集合运算。没有把 (5) 写成任一栏实际存在的结论。

## 4　移动共尾度的源测度

给定 $B=r_a<M$，$G$ 是 $B$ 上的 $B$ 完备测度且含全部闭无界集，集中于共尾度 $\tau$ 的层。若 $j(\tau)>\tau$，则
$$
       t=q_G(j\restriction B)\notin\mathcal O,\qquad
       t\ge s,\qquad \Lambda_B(G)>p(j(M)).                           \tag{6}
$$
$G$ 本身有序数输入表示。可用 $B$ 上高完备测度的一份良序的像，按共尾度重排。与[全部闭无界测度 §2–3](AllClubMeasures49.md)同样，各层被某个 $k_n$ 逐点固定，枚举总长小于 $\delta$。此处 $B$ 是每个 $k_n$ 的固定点，所需正则共尾度层至多 $\eta$ 个。故每个位置小于 $s$。

若 $t\in\mathcal O$，对 $B,G,t$ 的一次允许见证给出允许的 $g:B\to B$，秩为 $t$。写 $g=j(T)(v)$，$T:V_{\eta_n}\to B^B$。对全部 $u\in V_{\eta_n}$，$G$ 几乎处处同时有 $T(u)\,''x\subseteq x$。这可以直接对各闭合点集的成员判断用 (2) 证明中的模式交，也可在源端将全部 $T(u)$ 在每点的后继值取上确界得到一个 $B$ 值函数，再取其闭合点集。又 $G$ 几乎处处 $j(x)>x$，因为固定 $x$ 会固定 $\operatorname{cf}(x)=\tau$。于是对这样的一个 $x$ 将全称式取像，有 $g(x)<j(x)$。这与同秩矛盾。由 $s$ 是第一缺口，得 $t\ge s$，再由 (4) 得 (6) 末式。

因此若 $\Lambda_B(G)<M$，则 $j(\tau)=\tau$，进而 $j(G)=G$，因为 $G$ 与 $j(G)$ 均集中在同一个共尾度层，均含 $j\restriction B$ 的闭合点集。又对任何这种 $G$，$\Lambda_B(G)<j(M)$ 时若 $j(G)=G$ 则 $\Lambda_B(G)<M$，由 $j$ 严格递增及 $j(M)>M$ 得出。

在内部栏把 $F=E_z$ 的一份分解读回，目标完整商序型为 $Q=r_b<j(M)$，故在有效的大集上源行测度 $G_i$ 的商长是某个 $r_{c(i)}<M$。各行都含全部闭无界集，故上述证明得到这些 $G_i$ 逐项被 $j$ 固定。没有说 $j(\vec G)$ 的每个非点像位置都被 $j$ 固定。
