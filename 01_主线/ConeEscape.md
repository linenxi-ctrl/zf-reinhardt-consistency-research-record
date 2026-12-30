# 允许读当前秩时，同一张右秩函数在整个上锥上逃逸

[上锥与 Fubini 积](RankCones.md) · [定理 O、P](RightMap.md) · [高标记判据](OrbitCover.md) · [固定序数引理 1](FixedRanks.md)

在项目的 $\mathsf{ZF}(j)$ 下作纸面推导。上锥篇的被猜对象为 $d(t)$。本篇改回主线的 $\Phi(t)$，允许规则读到 $t$ 本身，并允许同一张表服务所有位置。两篇最后的参数限制不同。

## 1　结论

沿用 $I=[h,H(h))$、$R=R(h)$、$P$ 和 $\preceq$。固定序数关系 $\preceq$ 始终在 $V_R$ 计算，$x\preceq t$ 意为固定 $t$ 的基础图都固定 $x$。令 $\mathcal M$ 为所有右秩函数篇的两图见证给出的、值域包含于 $P$ 的函数 $\Phi:I\to P$。这是用 $h,\delta$ 定义的函数集合。没有要求具体的 $\Phi$ 是 OD。

给定任意由序数参数定义的集合部分函数 $G(x,v)$，其中 $x\in I$，$v\in V_h$，答案为序数。令 $Y_x=\{G(x,v):v\in V_h,\ G(x,v)\downarrow\}$。

**定理。** 存在 $a\in P$ 和同一张 $\Phi\in\mathcal M$，满足
$$
\boxed{\qquad
\forall t\in\uparrow a\quad\forall x\in I\quad
x\preceq t\ \Longrightarrow\ \Phi(t)\notin Y_x .
\qquad} \tag{1}
$$
特别地可取 $x=t$。可让 $a$ 正是这对图的一条高起点真实序列的 $u_0$，并使全部 $E_n$ 的每个序数值函数商良序。对给定的任意 $a_*\in P$，把锥底改为 $a,a_*$ 的共同上界仍有 (1)，此时新底未必是原序列的首秩。

同样允许输出序数表而计其前 $h$ 项，或给出任意有限组 $\preceq t$ 的秩作为输入。后者在证明中逐项固定即可。规则若允许有限个 $V_h$ 参数，打包进低输入。

## 2　固定一张能传递高标记的图

由反射取极限高度 $\tau>R+\omega$，使 $G$ 在 $V_\tau$ 中由有限序数元组 $\vec m$ 唯一定义且计算正确。取 $\tau$ 足够高，使 $G$、输出集及所需枚举都在其内。把 $R$ 加到标记中。取 $z$ 编码 $\tau,\vec m,R$ 并使 $z>H(h)$。按[第三轮 §2](AdaptiveCover.md)取具有无界延伸的 $s$，先取延伸 $d$，源高过 $\tau,z$ 和下述定义计算所需的秩，再取延伸 $e$，使
$$
k=d(h),\quad b=\pi(k,d(z)),\quad
L=e(h)>\max\{b,d(\tau)+\omega\cdot 3,H(k)\}.
$$
特别地 $b>H(k)$。令 $a=\rho_h(U^e_b)$。

这里可额外保证 $\Phi[I]\subseteq P$ 和 $a\in P$。具体地，固定一个大于 $b,H(k)$ 的无限初始序数 $\sigma$。沿 $e$ 的无界延伸，同时固定整张表 $\langle U^e_\xi:\xi<\sigma\rangle$。其可能值属于一个函数集合，故[固定种子引理](RankCones.md)的有界性证明逐字适用。对任意 $\eta$ 用同一张表的一份足够高延伸验证 $\eta$ 值函数商良序。于是 $\sigma$ 以下每个种子都给出 $\mathcal W^\infty$ 成员。所有 $d(t)<H(k)$，且由配对封闭，原递归的 $b_n$ 也都低于 $\sigma$。没有同时选代表或对真类取交。

## 3　高标记下的严格不等式

对有限 $B\subset h$，记 $\mathcal P^\tau_B(t)$ 为 $V_\tau$ 上临界点低于 $\delta$、固定 $\delta,h,\vec m,R,B$ 各项及 $t$ 的初等自图。设
$$
c=\min\{\operatorname{crit}(p):p\in\mathcal P^\tau_B(t)\},\qquad
C=\{\xi<H(h):\forall p\in\mathcal P^\tau_B(t)\ p(\xi)=\xi\},\qquad
\theta=\operatorname{otp}C.
$$
由尾固定性该图族非空，且 $c\le\theta$，因为 $c$ 以下的序数逐点固定。

任取 $t\in\uparrow a$。若 $p\in\mathcal P^\tau_B(t)$ 还固定 $\Phi(t)$，则
$$
\theta<\operatorname{crit}(p). \tag{2}
$$

证明。$p$ 固定 $R$，所以 $p\restriction V_R$ 是定义原上锥所用的基础图。由 $a\preceq t$ 得 $p(a)=a$。于是 $p$ 固定 $U^e_b$ 和 $U^e_{d(t)}$，分别用秩保护即可。令 $q=e(p\restriction V_h)$。由固定超滤子的对角论证
$$
q(b)=b,\qquad q(d(t))=d(t).
$$
第一式给出 $q$ 固定 $k,d(\tau),d(\vec m),d(R)$。因为 $d,e$ 在 $V_h$ 一致，$q$ 也逐点固定 $d[B]$，且临界点是 $d(\operatorname{crit}(p))$。故 $q\restriction V_{d(\tau)}$ 属于计算 $d(C)$ 所用的图族。$q$ 还固定定义 $d(C)$ 的全部参数。高度余量保证在 $V_L$ 内计算该集合和枚举正确。于是 $q$ 既逐点固定 $d(C)$，又固定它的递增枚举。若长度超过临界点，临界点位置会被移动，若相等，长度本身被移动。得到
$$
d(\theta)<d(\operatorname{crit}(p)),
$$
即 (2)。

因此取达到最小临界点 $c$ 的 $p$，它必移动 $\Phi(t)$。与定理 O 相比，这里固定 $t$ 的要求一直保留。高参数由上锥底的种子传递，无须从 $d(t)$ 单独逆读。

## 4　读入当前秩和全部低参数

反设 $\Phi(t)=G(x,v)$，$a\preceq t$ 且 $x\preceq t$。取 $\eta<h$ 使 $v\in V_\eta$。收集 $G(x,V_\eta)$ 中的序数输出，序型小于 $h$，否则违反 $h$ 封闭。令 $\xi<h$ 为 $\Phi(t)$ 在此集中的位置。取 $B=\{\eta,\xi\}$，令 $p$ 达到 §3 的最小临界点。

$p$ 固定 $G$ 及 $t$，由限制到 $V_R$ 得它固定 $x$。因而它固定输出集及位置 $\xi$，故固定 $\Phi(t)$，与 (2) 矛盾。这里 $v$ 可以依赖 $t$，没有要求 $p(v)=v$。这就证明了 (1)。

对这对图的原序列，$a=u_0\preceq u_i\preceq u_n$ 对 $i\le n$ 成立。故 $w_n$ 同时避开此前所有 $Y_{u_i}$ 及当前 $Y_{u_n}$。更一般地，对任何 $t\in\uparrow a$ 和任何 $t'\succeq t$，$\Phi(t')\notin Y_t$，无需 $t,t'$ 同属一条种子递归。

## 5　先固定一个真实起点，再对付任意规则

称 $(a,\Phi)$ 可用，若同一高起点见证产生首秩 $a$ 和函数 $\Phi$，且 $\Phi\in\mathcal M$、原列各项都在 $\mathcal W^\infty$ 中。此集合由 $h,\delta$ 定义。

存在一个可预先固定的 $a\in P$，对每个 OD 规则 $G(t,v)$，都有可用对 $(a,\Phi)$ 满足
$$
\forall t\in\uparrow a\qquad\Phi(t)\notin Y_t. \tag{3}
$$
若每个实际起点都失败，用[分支篇 §1](../03_辅助/Branching.md)的首码法，为每个起点 $b$ 取反例规则。给定 $t$，从 $C(t)$ 按任意低序号读取可能的 $b$，再运行相应反例规则。因为 $\operatorname{otp}C(t)<\delta$，位置与额外低输入可合并为一个 $V_h$ 元素。这给出单个 OD 规则。对它用 (1) 并保留真实首秩，所得起点本身位于每个相应 $C(t)$，矛盾。

这里固定的是整个上锥的底。后面的规则不能再把命中位置移到同一锥上的别处规避 (3)。

## 6　保留有限次任意问答后，整个共同上锥仍有大分叉

固定 §5 的 $a$，令 $\mathcal F$ 为与之配对的全部可用函数。令 $\lambda=(h^+)^{\mathrm{HOD}}$。存在非空 OD 子族 $\mathcal F_*\subseteq\mathcal F$，满足下列性质。

任取 $\Phi\in\mathcal F_*$，任取有限组输入 $x_j\in I$，把实际回答 $y_j=\Phi(x_j)$ 记入表 $r$。不要求这些问答沿着轨道发生。只要
$$
a\preceq t,\qquad x_j\preceq t,\qquad y_j\preceq t\quad(j<m),
$$
就有
$$
\boxed{\quad
\operatorname{otp}\{\Psi(t):\Psi\in\mathcal F_*,\ \Psi\supseteq r\}\ \ge\ \lambda .
\quad} \tag{4}
$$
还可预先指定一个 OD 标记 $\ell(r,t,\Psi(t))<h$，只计与 $\Phi$ 在该处同标记的函数，得到相应的非空子族。

**证明。** 从 $\mathcal F$ 递减删除。每阶段对每个 $t\in\uparrow a$ 和每张有限问答表 $r\subseteq C(t)^2$ 以及标记 $i<h$，收集该阶段延伸 $r$、且在 $t$ 处标记为 $i$ 的函数在 $t$ 的全部答案。若答案集非空且序型小于 $\lambda$，删除该格中的全部函数。极限取交，至迟在起始族幂集的 Hartogs 界前稳定。

固定 $t,r,i$，只记录该格首次触发删除时的答案集。整段递归 OD，故每个这样的集是 OD 序数集，能由 $h$ 统一枚举，见分支篇 §1。运行预测器时只读 $t$，用低输入提供 $r$ 各坐标在 $C(t)$ 中的位置、标记和枚举位置。全部是有限个低序数。于是被删的每张函数都会在 $\uparrow a$ 的某一点被这同一个规则命中。由 (3) 必有幸存者。稳定性给出 (4)。

事实上对任何另给的 OD 规则，仍可在 $\mathcal F_*$ 中找一张函数在整个上锥逃逸。将该规则与删除预测器加一位标签合并，重新用 (3) 即可。

**共同上界确实存在的情形。** 若所有 $x_j\in P$，则 $y_j\in P$。由[乘积引理](RankCones.md)可在 $P$ 中取共同上界，且能严格超过所有输入、输出及任意预先指定的 $P$ 中元素。之后整条上锥都适用 (4)。对一般 $I$ 中的有限样本，(4) 只在已经满足所列条件的 $t$ 上断言。

**原递归检验。** 对保留函数任取一份可用见证。因 $u_i,w_i\preceq u_n$ 对 $i<n$ 成立，取 $r=\{(u_i,w_i):i<n\}$、$t=u_n$ 即得大分叉。这些函数与给定见证有相同的首秩和这些问答。它们在自己见证里的第 $n$ 项未必也为 $u_n$，所以尚未推出相同超滤子前缀下的新下界。

## 7　上锥不能直接作可数次合并

对任一可用函数取 $z_0=h$、$z_{n+1}=\Phi(z_n)$。由[右秩函数 §5](RightMap.md)，$z_n\preceq z_{n+1}$，且 $z_n\in P$ 对 $n\ge1$ 成立。即使允许上界在整个 $I$ 内，也有
$$
\bigcap_{1\le n<\omega}\uparrow z_n=\varnothing.
$$
否则取一张固定共同上界的基础图，存在性由尾固定性。它固定所有 $z_{n+1}$，从而固定所有相应右超滤子。其低限制通过全部右投影测试，违反同篇 §5 的最小临界点论证。若需把这些锥都限制在 $\uparrow a$ 内，可逐次取严格增大的共同上界，取最小可用秩即可。

因此 (4) 给出了有限问答以后的同时分叉，但没有给定任意一串相容问答的极限见证。要完成反证，现在一个充分目标是在每个可能的固定底上构造一条 OD 规则，对每个可用函数命中锥内某一点。比逐项覆盖弱，允许命中点依赖整张函数。

## 8　再加强到保留同一实际超滤子前缀

本节补上 §6 最后一段的限制。改用对超滤子本身开放的预测器，删除的对象也改成同时记录函数和原序列的见证资料。

对 $t\in I$ 令
$$
\mathcal A_t=\{A\in V_R:\exists B\in[h]^{<\omega}\ 
\forall p\in\mathcal P_B(\{t\})\quad p(A)=A\}.
$$
这里的图在原高度 $V_R$ 上。该集合族从 $h,\delta$ 定义。允许有限元组合并标记。若 $x\preceq t$，则 $\mathcal A_x\subseteq\mathcal A_t$。特别地，对每个 $D\in\mathcal W_h$，只要 $\rho_h(D)\in C(t)$，就有 $D\in\mathcal A_t$。

**参数加强。** 存在一个固定实际起点 $a$，对任意 OD 部分函数 $G(t,A,v)$，都存在一个可用见证，使
$$
\forall t\in\uparrow a\ \forall A\in\mathcal A_t\ \forall v\in V_h
\qquad G(t,A,v)\downarrow\ \Longrightarrow\ G(t,A,v)\ne\Phi(t). \tag{5}
$$

先允许起点依赖 $G$。照 §§2–4 证明，若有一次命中，固定该次的 $A$。在 §4 的 $B$ 中再加入使 $A$ 固定的有限标记。每张参与最小化的高图限制到 $V_R$ 都满足相应条件，所以固定 $A$。只需对这一份 $A$ 的 $V_\eta$ 输入取输出集，位置仍低于 $h$。由 (2) 矛盾。整个证明不要求 $\mathcal A_t$ 本身能由 $h$ 枚举。

再照 §5 取首个失败规则，候选底仍通过 $C(t)$ 中的位置读出，额外输入 $A$ 原样传给对应的规则。于是得到 (5)。可从一开始就用这个加强的底执行 §§5–6。

**保留定理。** 固定任意 OD 检验关系 $T(t,A,\Phi,\vec E)$。对上述 $a$，存在非空 OD 族 $\mathcal B$，每个成员 $(\Phi,\vec E)$ 来自同一份可用见证，首秩为 $a$。对所有 $t\in\uparrow a$ 和 $A\in\mathcal A_t$，集合
$$
S(t,A)=\{\Phi(t):(\Phi,\vec E)\in\mathcal B,\ T(t,A,\Phi,\vec E)\}
$$
若非空，就不能由使用 $A$ 和有限序数参数定义的 $V_h$ 部分函数满射得到。特别地 $\operatorname{otp} S(t,A)\ge\lambda$。可在 $A$ 中加一个自然数标签，同一关系兼容多种检验。

证明。所有可用记录构成集合，因为只保存函数和超滤子列，高处图仅作为存在见证。对每个 $(t,A)$，一旦该格的当前答案集非空且有上述覆盖，就删除此格的全部记录。极限取交。整个过程一阶可定义，稳定性同 §6。用[分支篇 §1](../03_辅助/Branching.md)按 $(t,A)$ 读首次触发删除时的首个覆盖代码。所得 $G(t,A,v)$ 整体 OD，若记录被删，它就会被此规则在允许参数处命中，违反 (5) 所给的见证逃逸。因此稳定族非空。若有非空短格，取从 $h$ 到其序型的 HOD 满射，再用 $A,t$ 定义的递增枚举，即得覆盖，矛盾。此处并未假设带参数 $A$ 的答案集本身属于 HOD。

**具体应用。** 取 $T$ 要求 $\vec E$ 延伸给定的有限超滤子前缀 $v$，并且 $\Phi$ 延伸给定的有限问答表 $r$。令 $A=(v,r)$。对保留族中任一记录取 $v=(E_0,\ldots,E_n)$，$r$ 为该函数的任意有限样本。只要 $u_n\preceq t$ 且 $r$ 各坐标均在 $C(t)$，就有 $A\in\mathcal A_t$。这是因为固定 $u_n$ 即固定 $E_n$，并通过左投影固定整个前缀。于是
$$
\operatorname{otp}\{\Psi(t):(\Psi,\vec F)\in\mathcal B,\
\vec F\restriction(n+1)=v,\ \Psi\supseteq r\}\ge\lambda. \tag{6}
$$
取 $r=\varnothing,t=u_n$，这里每个答案都是真正在同一超滤子前缀之后发生的右秩。取其他 $t$ 时，得到的是保持该前缀的整张函数在 $t$ 处的可能值，不主张 $t$ 必为那条序列的某一项。

**尚未闭合。** (5) 把证明目标进一步具体化。只要对每个候选首秩给出一个 OD 规则，使每份可用见证都在该锥的某个 $t$ 上能由某个 $A\in\mathcal A_t$ 和低输入算出 $\Phi(t)$，便有矛盾。不能直接取 $A=\Phi$ 或 $A=U^e_{d(t)}$，否则固定 $A$ 及 $t$ 会固定 $\Phi(t)$，已被定理 O 排除。

## 9　允许低标记后，实际前缀还可以和右超滤子样本一起保留

记 $x\preceq^+ t$ 当且仅当 $x\in C^+(t)$，即准许另加任意有限低序数标记。有限标记取并给出传递性。(1)、(3)、(5) 和 §8 的保留定理仍可把全部上锥条件改为 $\preceq^+$。

具体地，若 $a\preceq^+ t$，将见证此事的一组低标记加入 §3 的 $B$，求最小临界点时始终保留它们。同样处理每一个输入 $x\preceq^+ t$。固定底时改用[种子封闭性 §1](SeedClosure.md)的编码，从 $t$ 和一个低序数统一读取 $C^+(t)$ 的任意成员。因此逐底选择反例规则仍能合成一个预测器。此处只断言逃逸和保留结论。§7 的可数交证明用到同一张图无需逐项添加标记，不能照搬到新关系。

还可在记录里同时保存 $D^\Phi_x=U^e_{d(x)}$ 的全表 $\mathcal D$。此记号按见证计算，不要求仅从函数值就能确定超滤子。定义记录时明确要求 $\mathcal D,\Phi,\vec E$ 取自同一见证。令 $T$ 要求超滤子前缀为 $v$，并要求 $\mathcal D$ 在有限多个指定输入 $x_j$ 上分别等于指定的 $D_j$。将 $A=(v,\langle(x_j,D_j):j<m\rangle)$ 作为参数。对有这种记录的格，只需
$$
u_n\preceq^+ t,\qquad x_j\preceq^+ t,\qquad \rho_h(D_j)\preceq^+ t
$$
就可用秩保护和有限合并得到 $A\in\mathcal A_t$。因此在专为此检验得到的稳定族中，保留这些**超滤子本身**后，答案 $\Phi(t)$ 仍有至少 $\lambda$ 的序型。

当所有查询输入来自 $P$ 时，$u_n$ 和每个 $\rho_h(D_j)$ 也都在 $P$，实际可用乘积选出共同的 $t$。所以对任一保留记录，可以任意追加有限个 $P$ 上的查询并保留其真实回答，到所有这些秩的一个共同上界再观察新分叉。没有要求该上界本身出现在原序列中。

