# 同一极限、同一超滤子前缀上的真实右秩分叉

[测度原子与参数消去](AtomOracle.md) · [第九轮有限树](TraceAtoms.md) · [项目索引](../README.md)

取任意序数可定义正族 $\mathcal E\subseteq\mathcal D_T$。真实联合序列只记录秩，具体的超滤子前缀则由见证 $d,e,b_0$ 决定。允许同一秩列有不同见证。对 $s=(n,u)$、$D\in X_u$ 和 $\alpha<\chi$ 定义
$$
Y_D(s,\alpha)=\{y:\ \exists v\in\mathcal E\quad
 A(v)=\alpha,\ s_n(v)=s,\ w_n(v)=y,\
 \text{某个实现整个 }v\text{ 的见证满足 }E_n=D\}.
$$
每项定义都量化同一对图产生的整条序列。$D$ 决定所有 $E_i$（$i<n$），因为 $E_i=(l^{n-i})_*D$。固定 $D$ 就固定了**整个实际超滤子前缀**。但没有固定见证图本身，固定两张图与首种子后后继唯一。

## 1　从超滤子参数到有限宽度的序数表

**引理 AV。** 设 $\theta$ 在 HOD 中是大于 $h$ 的正则基数，$s=(n,u)$ 固定。对每个 $D\in X_u$ 给出一个序数集 $Y_D\subseteq I$，整族由序数参数统一定义，允许使用 $D$ 作变量。则
$$
B=\bigcup\{Y_D:D\in X_u,\ \operatorname{otp}Y_D<\theta\}
\quad\text{满足}\quad\operatorname{otp} B<\theta .
$$

证明。考虑所有小于 $\theta$ 的实际长度。这是一个序数可定义的序数集，且由 $X_u$ 的子集满射，故由[引理 AT](AtomOracle.md)序型小于 $\delta$。它在 HOD 中有共同严格上界 $\zeta<\theta$。对每个 $\xi<\zeta$，收集所有这些短集合的第 $\xi$ 项。所收集的序数集同样由 $X_u$ 的子集满射，序型小于 $\delta$。整张按 $\xi$ 编号的表是序数可定义的序数资料，属于 HOD。于是 $B$ 在 HOD 中大小小于 $\theta$，序型也小于 $\theta$。空族时直接成立。证毕。

不能直接把 $X_u$ 本身在 HOD 中排成短列。这里仅对长度、各位置可能的序数答案作了排序。

## 2　每条实际序列上都须有无穷多个宽分叉

在这节固定 $\alpha\in\operatorname{ran}(A\restriction\mathcal E)$，要求 $h<\alpha<\chi$ 且 $\operatorname{cf}^{\mathrm{HOD}}\alpha=\alpha$。这个条件在 $U$ 几乎处处成立。定义
$$
B(s,\alpha)=\bigcup\{Y_D(s,\alpha):D\in X_u,\
\operatorname{otp}Y_D(s,\alpha)<\alpha\}.
$$
它是 HOD 中由 $s,\alpha$ 给出的序数集，序型小于 $\alpha$，由引理 AV 得到。

**定理 AW。** 对每条 $v\in\mathcal E$ 且 $A(v)=\alpha$，有无穷多个 $n$ 满足
$$
\boxed{\quad w_n(v)\notin B(s_n(v),\alpha).\quad} \tag{1}
$$
在这样的同一步，对**每一个**实现 $v$ 的见证，取其父项 $D=E_n$ 都有 $\operatorname{otp}Y_D(s_n,\alpha)\ge\alpha$。

证明。反设从 $m$ 起每个 $w_n$ 都在所示短表中。用序数参数 $m,u_m,\alpha$ 在 HOD 中造一棵树。根是状态 $(m,u_m)$。在节点 $(n,u)$ 处遍历 $y\in B((n,u),\alpha)$，再遍历
$$
u'\in J(u,y)
$$
得到下一状态 $(n+1,u')$，边上记录 $y$。这里 $J$ 为[第五轮定理 J](../01_主线/FixedRanks.md)的两边投影秩对应的完整秩集合，其序型小于 $\delta$，与本轮理想 $\mathcal J$ 记号不同。树允许多余分支，只要保留这条真实尾列即可。

每个节点的后继数在 HOD 中小于 $\alpha$。由 HOD 的不可数正则性逐层归纳，全树的节点和边合起来仍少于 $\alpha$。对每条边 $(s,y)$，若存在 $i<\chi$ 使 $F(s,i)=y$，则取最小这样的 $i$。只收集其中 $i<\alpha$ 的值。因为 $F$ 是序数可定义的序数资料，得到 HOD 中小于 $\alpha$ 个小于 $\alpha$ 的序数，有共同严格上界。实际尾部所有有定义的 $p_n$ 都在其中，违反 $\sup_{p_n\downarrow}p_n=\alpha$ 和沿命中位置收敛到 $\alpha$。这只用 HOD 对整棵树的大小估计，不要求真实分支属于 HOD。

最后，若某个真实见证给出一个短的 $Y_D$，则它包含真实 $w_n$，故 $w_n\in B$，与 (1) 矛盾。证毕。

**适用范围。** AW 对任何允许的 $\alpha$ 和实际序列逐条成立。没有要求这些宽分叉都恰好是规则 $F$ 命中的步骤。如果能额外控制 $F$ 从未命中的其余步骤的分叉，才可进一步限制命中处的分叉。

## 3　同一个具体父超滤子在测度一的极限上允许哪些秩

对固定 $(s,y)$，将[定理 AU](AtomOracle.md)用于
$$
P_{s,y}(\alpha)=\{D\in X_u:y\in Y_D(s,\alpha)\}.
$$
记其在测度一集合上的共同值为 $P^*_{s,y}$。令
$$
Y^*_D(s)=\{y\in I:D\in P^*_{s,y}\}.
$$
对单个 $y\in Y^*_D(s)$，存在一个 HOD 测度一集，在每个所含极限 $\beta$ 处，都有整条来自 $\mathcal E$ 的真实序列在父项 $D$ 上实现 $y$。这是对同一具体 $D$ 的陈述。证明依靠整个真值表在一个测度一集上相同，未对使用任意 $D$ 参数定义的集合直接施加 $U$。

**引理 AX。** 对每个固定状态 $s$，存在 $K_s\in U$，使对每个 $\alpha\in K_s$ 及每个 $D\in X_u$，同时成立
$$
\forall \xi<\alpha\quad
\big(\xi<\operatorname{otp}Y_D^*(s)\ \Longrightarrow\
Y_D^*(s)[\xi]\in Y_D(s,\alpha)\big).
$$
方括号表示递增枚举的位置。$K_s$ 可以由 $s$ 及先前固定的序数参数统一确定。

证明。对每个 $\xi<\chi$ 收集各 $D\in X_u$ 的 $Y_D^*(s)$ 的第 $\xi$ 项，忽略无定义处。所得序数集 $L_\xi$ 序型小于 $\delta$，因为由 $X_u$ 的子集满射。对 $y\in L_\xi$，有
$$
K_{s,y}=\{\beta<\chi:P_{s,y}(\beta)=P^*_{s,y}\}\in U.
$$
整张序数表与相应测度一集列均属于 HOD，于是可先对 $y\in L_\xi$ 取交，再对 $\xi<\chi$ 取对角交。所得 $K_s$ 即可。若 $y=Y_D^*(s)[\xi]$ 且 $\xi<\alpha\in K_s$，则 $D\in P^*_{s,y}=P_{s,y}(\alpha)$。证毕。

**不能直接倒推。** 即使在许多 $\alpha$ 处 $Y_D(s,\alpha)$ 的序型达到 $\alpha$，其每一项仍可能随 $\alpha$ 改变，且该项未必小于 $\alpha$。例如抽象集合表 $Y(\alpha)=[\alpha,\alpha+\alpha)$ 对无限 $\alpha<\chi$ 的长度是 $\alpha$，但没有一个固定序数在测度一的 $\alpha$ 上属于 $Y(\alpha)$。这是对一般倒推的反例，不声称这种表由两图实现。下面对**真实经过的状态**先用引理 AR 去掉例外，再对剩余族重做第 2 节的树论证。

## 4　主结论，保留实际前缀和实际极限

**定理 AY。** 可从 $\mathcal E$ 删去一个小族，得到正子族 $\mathcal E'$。对每条 $v\in\mathcal E'$，令 $\alpha=A(v)$，则有无穷多个共同位置 $n$，使对于每一个实现 $v$ 的见证的父项 $D=E_n$，在 $s=s_n(v)$ 处同时有
$$
\boxed{\quad
w_n(v)\in Y_D^*(s),\qquad
\operatorname{otp}Y_D^*(s)\ge\chi,\qquad
\{Y_D^*(s)[\xi]:\xi<\alpha\}\subseteq Y_D(s,\alpha).
\quad} \tag{3}
$$
在这些位置上，对剩余族 $\mathcal E'$ 自己计算的 $Y_D^{\mathcal E'}(s,\alpha)$ 也有序型至少 $\alpha$。式 (3) 中带星号的表和右边 $Y_D(s,\alpha)$ 均按原来的 $\mathcal E$ 计算。

证明分三步。

1. 对每个 $s=(n,u)$，由引理 AV 取
$$
\zeta_s=\operatorname{otp}\bigcup
\{Y_D^*(s):D\in X_u,\ \operatorname{otp}Y_D^*(s)<\chi\}<\chi .
$$
由引理 AR，可删去一个小族，使每个剩余成员在**所有**步骤都满足
$$
\alpha\in K_s\cap K_{s,w_n},\qquad \zeta_s<\alpha .
$$
这里 $s$ 当步可列出，$(s,w_n)$ 下一步可列出，超过 $\zeta_s$ 的尾段也在 $U$ 中。同时要求 $\alpha>h$ 且在 HOD 中正则，因 $U$ 集中于这些点。所得族记为 $\mathcal E'$。

2. 对任意固定 $s,\alpha,D$，凡由 $\mathcal E'$ 在该处实现的 $y$，都有 $D\in P_{s,y}(\alpha)=P^*_{s,y}$，因为实现这一项的那条序列满足第 1 步的要求。故
$$
Y_D^{\mathcal E'}(s,\alpha)\subseteq Y_D^*(s).
$$
只要该处确实经过 $\mathcal E'$ 的成员而 $\operatorname{otp}Y_D^*(s)<\chi$，则左侧序型至多 $\zeta_s<\alpha$。

3. 对 $\mathcal E'$ **重新应用**定理 AW，取所给的无穷多个位置。每一个对应的真实 $D$ 都满足 $\operatorname{otp}Y_D^{\mathcal E'}(s,\alpha)\ge\alpha$。第 2 步迫使 $\operatorname{otp}Y_D^*(s)\ge\chi$，同时给出真实 $w_n$ 的成员关系。最后由 $\alpha\in K_s$ 和 AX 得到 (3) 的末项。证毕。

## 5　结果解释与下一处障碍

这次可把极限 $\alpha$、当前实际步数、此前全部超滤子同时固定。对一个这样的具体前缀，在原族中有长度 $\chi$ 的右秩列表。每个表项分别在一个 HOD 测度一集合的极限上有完整见证。表的前 $\alpha$ 项又全都可以在当前的同一个极限 $\alpha$ 上实现。没有断言 $\chi$ 个表项能共用同一个测度一集合，也没有从存在见证推出一列见证可同时选取。

如果能用同一对图递归的特殊等式证明，每条真实序列从某处起总有一个实现该前缀的父项，使它的可持续右秩表序型小于 $\chi$，就会与 AY 冲突。这里“实现”必须包括给定实际序列的全部条件。另一个方向是把 (3) 的候选进一步限定到同一对 $d,e$ 的某段共同限制。任意改变外图或仅仅计算投影后继的总数，都会失去这一层信息。

这还没有排除测度原子。特别是 $U$ 对 HOD 的正规性没有直接给出外部可数共尾列的一致选择。

