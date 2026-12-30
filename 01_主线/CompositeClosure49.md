# 第 49 轮　普通复合下的公共闭点固定性与有界性缺口

2026-12-29　[方向 I、L、V 至 X](../work/49_directions.md) · [单点见证](ClubWitness49.md) · [下一点公式](QuotientEdge49.md) · [全部闭无界测度](AllClubMeasures49.md)

## 1　公理与结论

**完整目标的必要条件。** 使用 $T_{\rm set}^j$ 中的 ZF、允许含 $j$ 的分离与替代、临界点与带集合参数的纯公式初等性，及已得的指定层、[支撑合并](ShortSupportLift.md)、点判据、[超滤子良序](MeasureCodes48.md)与商秩。全篇不用 AC、DC、可数选择、序数族选择、商截面或一般超幂初等性。这里只在完整理论派生的指定层证明，未移到校准片段。下文的「有界」指在 $C$ 中有界。

固定记号
$$
 \kappa_1=j(\kappa),\quad M=\sup_{i<\kappa}r_i,\quad
 C=r_\beta=|s|^+,\quad
 \kappa<\beta<\kappa_1,\quad s<C<j(M).
$$
令 $\mathcal O$ 为原来的允许序数，$p(a)=\operatorname{otp}(\mathcal O\cap a)$，$Q$ 为其中从零计第 $C$ 项。已知 $C<Q\le j(C)$，$Q$ 正则。$D_0$ 是全部允许闭无界集的交，最小元 $s$。对 $s\le y<C$，$E_y$ 为分量，$\Lambda_y$ 为 $C^C/E_y$ 的序型。

本篇严格得到：若 $y\in D_0$ 不是最大点，则 $k(y)=y$。原稿曾进一步声称 $D_0$ 有界并给出下列二分，但第5节审计发现缺少集合级固定性引理。故下面二分只作为条件性分析保留。

## 2　两次普通复合对允许序数的影响

区分三种映射。$j^2$ 是普通复合 $j\circ j$。$k$ 是把 **集合** $J$ 取一次像得到的自嵌入。在 $V_L$ 内有
$$
 k(j(x))=j^2(x),\qquad k(C)=C,\qquad
 k(\eta_n)=\eta_n,\quad k(\delta)=\delta,\quad
 \operatorname{crit}(k)=\kappa_1 .
$$
所有相关集合、表、限制图、商秩及其正确性检验放在足够大的段内。对一个固定类型的允许参数，可以用[表述引理](CanonicalLift48.md) §3 先限在某一源集内，故不要求一份 $L$ 容纳全域的任意描述。$j^2$ 对纯公式初等，并且由原 $j$ 给出含复合的分离替代。各 $\eta_n,\eta,\delta$ 仍固定。

分别用 $j^2,k$ 替代 $j$ 定义 $\mathcal O^{(2)},\mathcal O_k$。以「二次允许」指由有限个 $j^2(A)$ 及 $V_\eta$ 元素通过纯公式唯一得到的对象。二次允许蕴含原来允许。对所需界内的序数有
$$
 \mathcal O^{(2)}\subseteq\mathcal O\cap\mathcal O_k,\qquad
 \mathcal O_k\cap j(C)=j(s) .
 \tag{3}
$$
第一个包含用 $j^2(F)=j(j(F))=k(j(F))$，两种写法中源表域都小于 $\eta$。第二式把 $\mathcal O\cap C=s$ 作为以 $J$ 限制图为集合参数的等式取像，详见[比较主文 §2](FixedComparison49.md)。右端是由所有小于 $j(s)$ 的序数组成的初段。

**引理 1。** 在 $j(C)$ 以下恰有
$$
 \boxed{\quad \mathcal O^{(2)}\cap j(C)=\mathcal O\cap j(s).\quad} \tag{4}
$$

一向是 (3)。若 $t\in\mathcal O$ 且 $t<j(s)$，取 $t=j(f)(v)$，$f:\nu\to s$，$0<\nu<\eta$。对越界值改为零即可作这一限制。$B=\operatorname{ran}(f)$ 是 $s$ 内大小小于 $\eta$ 的序数集，每个点有 $M$ 上的短支撑。用[合并引理 §2](ShortSupportLift.md)得 $A\subseteq M$，$|A|\le\eta$，满足 $B\subseteq j(A)$。于是
$$
             t\in j(B)\subseteq j^2(A).
$$
只为这个非空 $A$ 取一份满射 $a:\eta\to A$。因 $j^2(\eta)=\eta$，存在一个 $w<\eta$ 使 $t=j^2(a)(w)$。取 $\eta_n>w$，则 $t=j^2(a\restriction\eta_n)(w)$，所以 $t\in\mathcal O^{(2)}$。注意合并后的 $A$ 可以有大小 **恰好** $\eta$。用来缩短的是求一个点时的一段枚举，并未把整批点置于同一短支撑。$\square$

特别地，$\mathcal O^{(2)}\cap C=s$，且 $C\in\mathcal O^{(2)}$。后一项也可由 $C=j^2(\vec r)(\beta)$ 直接得到。单点见证引理对 $j^2$ 原样成立，因其纯初等性及小族命中所需诸条件均成立。

## 3　把每个闭无界测度放回较小的允许族

记 $\mathscr B$ 为 $C$ 上所有 $C$ 完备且包含每个闭无界集的超滤子。由[全部闭无界测度 §2–3](AllClubMeasures49.md)，任一份按共尾度分层重排的良序的序型都小于 $\delta$。从源端 $M$ 上 $\delta$ 完备超滤子的一份良序出发，改取它的 **两次** 像。把 $C$ 上的测度延长到底集 $j^2(M)$，限制良序到 $\mathscr B$，再按层重排。所得枚举由两次像、$C$ 和 $\delta$ 唯一定义，因此有 $j^2$ 的序数输入表示。每个位置 $i<\delta<s$ 由 (4) 也有这种表示。故
$$
 F\in\mathscr B\quad\Longrightarrow\quad
 F,\ \Lambda(F)=\operatorname{otp}(C^C/F)
       \text{ 均有 }j^2\text{ 的序数输入表示}. \tag{5}
$$
特别地，$\Lambda(F)<j(C)$ 时一定有 $\Lambda(F)<j(s)$，由 (4) 可知。这里绝不声称一切 $C$ 完备超滤子都属于该族。

取 $y\in D_0$。由[遗漏闭无界集的判据](ClubWitness49.md)有 $E_y\in\mathscr B$。记
$$
 J_y=\{g(y):g:C\to C\text{ 允许}\},\quad
 J_y^{(2)}=\{g(y):g:C\to C\text{ 二次允许}\}.
$$

**引理 2。** 若 $y\in D_0$ 且 $\Lambda_y<j(C)$，则
$$
                         J_y=J_y^{(2)}. \tag{6}
$$

包含 $J_y^{(2)}\subseteq J_y$ 显然。反向固定一张允许函数 $g$，令 $t=q_{E_y}(g)$ 为它的完整商秩。此秩由允许参数唯一定义，故 $t\in\mathcal O$。由 (5) 与 (4)，
$$
 t<\Lambda_y<j(s),\qquad t\in\mathcal O^{(2)} .
$$
参数 $C,E_y,t$ 都有二次序数输入表示。对“存在函数的模 $E_y$ 秩为 $t$”使用二次版本的[单个见证引理](ClubWitness49.md)，得到一张二次允许的 $g'$，其秩为 $t$。于是 $\{x<C:g(x)=g'(x)\}\in E_y$。这个相等集是原来允许的，所以原点判据给 $g(y)=g'(y)$。只对当前 $g$ 使用一次存在消去，没有选择 $t\mapsto g'_t$。$\square$

**严格端点。** 若 $y\in D_0$ 且 $\Lambda_y=j(C)$，则 $j(s)$ 自身是一个原来允许的商秩，却由 (4) 不在 $\mathcal O^{(2)}$ 中。因此 (6) 在此必定失败。确切地，按[秩与实际值同构](QuotientEdge49.md) §3 的同一证明，二次允许函数的实际值集序型变成
$$
 \operatorname{otp}(J_y^{(2)})=p(j(s))<p(j(C)).
 \tag{7}
$$
用 (5) 保证对每一个二次允许秩都有相应见证。故即使两次使用同一个 $E_y$，也不能自动断言两种函数值集共用同一个无界性。

## 4　每个有后继的公共闭点都固定

令 $D^{(2)}$ 为全部二次允许闭无界集的交。显然 $D_0\subseteq D^{(2)}$。对每个 $y\in D_0$，还有
$$
                    k(y)\in D^{(2)}. \tag{8}
$$
为核对低参数，给定一张二次允许的闭无界集 $A\subseteq C$。将它看成 $j^2(M)$ 的子集，由表述引理可写 $A=j^2(T)(v)$，$T:V_{\eta_n}\to\mathcal P(M)$，$v\in V_{\eta_n}$。对每个 $w\in V_{\eta_n}$，若 $j(T)(w)$ 是 $C$ 中闭无界集，则 $y\in j(T)(w)$，因为这张表的各项都原来允许。这是 $V_L$ 内的一句带集合参数的全称断言。用 $k$ 转移该断言，域仍为 $V_{\eta_n}$，表变成 $j^2(T)$，$C$ 固定。代入 $v$，得到 $k(y)\in A$。没有要求 $v=k(w)$。

同样，$D_0$ 中每个点都在 $k\restriction C$ 的非零极限闭合点集内，因为这是由像参数 $k$ 与 $C$ 唯一定义的闭无界集。反向对 $t\in D^{(2)}$ 且 $k\,''t\subseteq t$，任意原来允许的 $g:C\to C$ 都满足 $k(g)$ 二次允许。具体地，把 $g$ 补成 $j(M)$ 上的图，写成一份像表在低输入处的值后转移，再限回固定的 $C$。对 $x<t$ 有
$$
                  g(x)\le k(g(x))=k(g)(k(x))<t.
$$
取每个原来允许闭无界集的严格下一点函数即得 $t\in D_0$。所以
$$
 D_0=D^{(2)}\cap\operatorname{Cl}(k\restriction C), \tag{9}
$$
其中 $\operatorname{Cl}$ 只取非零极限闭合点。

**命题 3。** 若 $y\in D_0$ 不是最大点，则 $k(y)=y$。

设 $v$ 为 $D_0$ 中严格超过 $y$ 的最小点。由[下一点公式与相邻点共尾度](QuotientEdge49.md) §4、7，
$$
             v=\sup J_y,\quad \operatorname{cf}(v)\ge\delta,
             \quad \Lambda_y<Q\le j(C).
$$
$\operatorname{cf}(v)$ 是 $\delta$ 或某个 $r_i$（$i<\beta<\kappa_1$），故被 $k$ 固定。$v$ 是 $k$ 闭合点，所以由一条共尾列取像有 $k(v)=v$。若 $k(y)>y$，则
$$
                 y<k(y)<v,\qquad k(y)\in D^{(2)}.
$$
每张二次允许函数的非零极限闭合点集都二次允许，因而 $\sup J_y^{(2)}\le k(y)<v$，与 (6) 矛盾。$\square$

完全相同的论证在 $y=\max D_0$ 且 $Q<j(C)$ 时使用 $v=C=k(C)$，给出 $k(y)=y$。此处必须保留严格不等式 $Q<j(C)$。

## 5　有界性与最后一个位置

**审计校订（2026-12-29）。** 本节原证明有一个关键缺口。由命题3只能得到：若 $D_0$ 无界，则每个 $y\in D_0$ 都满足 $k(y)=y$。原文接着把 $D_0$ 的第 $\kappa_1$ 个点 $w$ 固定，直接推出 $k(\kappa_1)=\kappa_1$。这一步没有证明递增枚举 $e$ 满足 $k(e)=e$，也没有证明 $k(D_0)=D_0$。即使每个元素 $y\in D_0$ 被 $k$ 固定，集合像 $k(D_0)$ 仍可能包含新的非点像元素，且 $k(e)(\kappa_1)$ 不由 $e\restriction\kappa_1$ 决定。

因此本节的“$D_0$ 有界”、$\operatorname{otp}(D_0)=\alpha+1$ 及后续二分，在补上以下独立引理前都只能标为未解决：

* $k(D_0)=D_0$，或
* 递增枚举 $e$ 的集合级固定性 $k(e)=e$，或
* 一个能由式(9)推出上述固定性的替代引理。

以下保留原稿推导作为条件性分析，不再把它当作完整理论中已证明的有界性。

**条件性推导（若补上上述固定性引理）。**
若 $D_0$ 无界，则它是 $C$ 中闭无界集，递增枚举的序型是 $C$。其中从零计第 $\kappa_1$ 个点 $w$ 为前 $\kappa_1$ 项的极限，$\operatorname{cf}(w)=\kappa_1$。这里 $\kappa_1$ 正则，闭性保证枚举在极限位置连续。由命题 3 得 $k(w)=w$，这会给 $k(\kappa_1)=\kappa_1$，与临界点矛盾。故 $D_0$ 有界。其最大点记为 $z$。同理若 $\operatorname{otp}(D_0)=\alpha+1$ 且 $\alpha>\kappa_1$，第 $\kappa_1$ 点不是最大点，又有矛盾。得 (1)。

若 $\alpha=\kappa_1$，则 $\operatorname{cf}(z)=\kappa_1$，$k(z)>z$。按命题 3 后面的末点论证，必有 $Q=j(C)$。若 $\alpha<\kappa_1$，分别考虑最小元、后继位置和非零极限位置。最小元共尾度 $\theta=r_\gamma$ 固定，后继位置的共尾度至少 $\delta$ 因而固定，极限位置的共尾度是 $\operatorname{cf}(\alpha)<\kappa_1$ 也固定。由闭合性得到 $k(z)=z$。于是 $k(E_z)=E_z$，因为 $E_z,k(E_z)$ 都含所有闭无界集且集中在同一个固定共尾度层，详见[全部闭无界测度 §2](AllClubMeasures49.md)。由 $\Lambda_z=Q$ 即有 $k(Q)=Q$。但 $k(j(M))=j^2(M)>j(C)$，故 $Q<j(M)$。这完成 (2)。

**附带结论。** [重复判据](ClubWitness49.md)中的四项现在全都失败。特别地
$$
    I_N=\{y\in[s,C):E_y=N\}\notin N,\qquad
    \{y<C:\Lambda_y=Q\}=[z,C).
$$
[第 48 轮局部二分](LocalImages48.md)只剩第二种情形。这里用[唯一提升 §5 式 (3)](CanonicalLift48.md)在 $N$ 意义下比较 $U^y=U^s$ 与 $E_y=N$。无界分支的矛盾不能外推到 $\beta>\kappa$ 的所有情形。









