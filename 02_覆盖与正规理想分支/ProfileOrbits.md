# 固定后继以后，真实两图轮廓仍可满射到整个高度

[见证定义](../01_主线/AdaptiveCover.md) · [右秩函数](../01_主线/RightMap.md) · [BC](MatchedSuccessors.md) · [固定参数](FixedTests.md) · [移动分量](MovingCells.md)

本文在项目的 $\mathsf{ZF}(j)$ 和既有秩保护引理下作纸面推导。沿用 $\delta,h$、取值迭代的尾固定性和 $h$ 的封闭性。$\Theta(X)$ 表示不能由 $X$ 的子集满射到的最小序数。下文只讨论给定真实见证的情形，无须额外选取一列见证。

## 1　结论和适用范围

固定 BC 中的序数可定义族 $\mathcal E$ 及其极限函数 $A$。固定 $n,\alpha,z,D,W'$，令 $S$ 收集所有满足下式的完整见证的共同限制 $t=d\restriction V_h=e\restriction V_h$：

$$
v_{\mathfrak w}\in\mathcal E,\quad A(v_{\mathfrak w})=\alpha,\quad
E_n=D,\quad E_{n+1}=W',\quad w_n=z.
$$

见证取 [OrbitCover 开头](../01_主线/OrbitCover.md) 的高起点版本。这里没有指定某个外部低限制，也没有另加任意见证检验。对有限个序数对组成的表 $F\subset h\times h$ 记
$$
S_F=\{t\in S:\forall(a,b)\in F\ t(a)=b\}.
$$

**定理（轮廓下界）。** 对每个非空 $S_F$ 都有
$$
\boxed{\quad S_F\twoheadrightarrow h,\qquad \Theta(S_F)>h.\quad}
$$
特别地，对每个 $\eta<h$，在 $S_F$ 中有两张轮廓在 $V_\eta$ 上完全相同、在某个 $h$ 以下的序数上不同。即使只要求从有界截段恢复整条序数作用，也没有在全格上有效的恢复函数。

证明分为两步。先让同一个高处自嵌入以两种方式作用在见证上，再利用 HOD 中的平稳分割迫使读出的序数集合有大序型。

## 2　同一张图产生两张轮廓

固定一个非空 $S_F$，只取其中一份见证，记其轮廓为 $t$，两图的源高度为 $\tau_d,\tau_e$。$S_F$ 可由 $D,W'$ 和有限个序数参数定义。由 [BH](FixedTests.md) 和反射，存在一组有限序数标记和一个临界点下界 $\gamma<\delta$，在足够高的 $V_R$ 上，符合标记的自嵌入 $p$ 固定 $S_F$ 整体。把 $h,\delta,\tau_d,\tau_e$ 和 $F$ 的各坐标也加入标记，取 $R$ 足够高以包含见证及全部用到的秩计算。以后可以提高高度并保留旧高度为标记。始终要求 $\gamma<\operatorname{crit}(p)<\delta$。

第一张轮廓为 $t_1=p(t)\in S_F$。第二张取
$$
d_2=(p\restriction V_{\tau_d})\circ d,\qquad
e_2=(p\restriction V_{\tau_e})\circ e,\qquad
b^2_0=p(b_0),\qquad t_2=p\circ t.
$$
两张限制因源高度固定而初等。复合仍固定 $\delta$ 且临界点小于 $\delta$，并在 $V_h$ 上相同且映入自身。新高度为 $p(k),p(L)$，仍满足所需的次序与封闭性。配对、可读的首坐标和高起点不等式随 $p$ 保留，源高度余量不变。由于 $p$ 固定 $F$ 的各个输出，$t_2$ 也满足 $F$。

这里要核对**原始递归**。若 $b^2_m=p(b_m)$，则对每个 $B\subseteq h$，
$$
b^2_m\in e_2(B)\ \Longleftrightarrow\
p(b_m)\in p(e(B))\ \Longleftrightarrow\ b_m\in e(B).
$$
故 $E^2_m=E_m$，从而 $u^2_m=u_m$。于是
$$
b^2_{m+1}=\pi(p(b_m),p(d(u_m)))=p(b_{m+1}).
$$
同理，任意 $x\in I_h$ 都有 $d_2(x)\in e_2(B)\iff d(x)\in e(B)$，故整张 $\Phi$ 不变，三列联合序列 $v$ 不变。这证明 $t_2\in S_F$。此处既没有要求 $p$ 固定整列 $v$，也没有要求它逐点固定 $\mathcal P(h)$。

两个结果满足
$$
\boxed{\qquad t_1(p(a))=p(t(a))=t_2(a)\qquad(a<h).\qquad} \tag{1}
$$
因为 $t_1$ 单射，从 $a,t_1,t_2$ 可以唯一读回 $p(a)$。通常 $p(t)$ 与 $p\circ t$ 不同。第一张用到了格的整体固定，第二张用到了实际生成规则。

## 3　可以读出多长的序数集

取 $\delta<\theta\le h$，假设 $\theta$ 在 HOD 内正则且为基数。再加入标记 $\theta$。在 HOD 内对 $\{\beta<\theta:\operatorname{cf}^{\mathrm{HOD}}(\beta)=\omega\}$ 取 $\delta$ 个两两不交的平稳子集，组成序列 $\vec T$。

具体地，该集合在 HOD 内平稳，因为每个闭无界集都包含其内部严格递增可数列的上确界。为每个这样的 $\beta$ 选一条递增共尾列 $f_\beta$。若每个 $m<\omega$ 对应的平稳纤维指标 $\{\xi:\{\beta:f_\beta(m)=\xi\}\text{ 平稳}\}$ 都有界，则按 HOD 正则性有共同界。对每个 $m$，未落在平稳纤维中的点集非平稳，否则按回退函数定理有平稳纤维。删去这可数批例外后，共同界违反共尾性。因此某一列有无界多个平稳纤维，取其中前 $\delta$ 个。操作均在 HOD 中进行，参见 [AH](IdealSplit.md)。

$\vec T$ 序数可定义。通过反射和有限标记使 $p$ 固定 $\vec T$。在一个已固定的充分高的 $V_R$ 上，用全部这些**序数**标记定义自嵌入族 $\mathcal Q$。它序数可定义且非空，因为在更高的 $j$ 不动极限高度上充分晚的 $Q_i$ 固定 $R$ 及全部标记，限制到 $V_R$ 即可。定义 $\mathcal Q$ 时不用实际的 $t,d,e,D,W'$ 作集合参数。

照 [AK、AL](MovingCells.md)，有 $a<\theta$ 使
$$
U_a=\{p(a):p\in\mathcal Q\}\text{ 在 }\theta\text{ 中无界}.
$$
否则 $g(a)=\sup U_a$ 是 HOD 中的 $\theta\to\theta$ 函数。固定一张 $p\in\mathcal Q$，令 $c=\operatorname{crit}(p)$。在 HOD 中取 $T_c$ 上的 $g$ 闭点 $\beta$。有 $p[\beta]\subseteq\beta$，且 HOD 中的可数共尾列也在 $V$ 中，所以由 $p$ 的初等性 $p(\beta)=\beta$。这与 $p(\beta)\in T_{p(c)}$ 矛盾。由于 $U_a$ 本身是 OD 序数集，其序型在 HOD 内为 $\theta$，在 $V$ 中也为 $\theta$。没有对外部子集套用 HOD 正则性。

## 4　从两张轮廓的读数回到单张轮廓

记 $X=S_F$。对 $a,b<h$ 定义两类序数集
$$
Y_a(X)=\{t(a):t\in X\},\qquad
Z_b(X)=\{x<h:\exists t\in X\ t(x)=b\}.
$$
两者都由单张轮廓的部分函数满射得到。第二个函数只在 $b$ 属于轮廓的序数像时有定义，用单射性取唯一逆值。由 (1)，第 3 节给出的 $a$ 满足
$$
U_a\subseteq\bigcup_{b\in Y_a(X)} Z_b(X). \tag{2}
$$

**任意给定的 $\lambda<h$。** 必有某个 $Y_a(X)$ 或 $Z_b(X)$ 的序型至少为 $\lambda$。否则对右边的每个 $x$，取使 $x\in Z_b(X)$ 的最小 $b\in Y_a(X)$。用 $b$ 在 $Y_a(X)$ 中和 $x$ 在 $Z_b(X)$ 中的位置编码，给出 $U_a\hookrightarrow\lambda\times\lambda$。先取 HOD 正则基数
$$
\max(\delta,\Theta(V_{\lambda+\omega}))<\theta<h
$$
再执行第 3 节，这个单射的逆与 $U_a$ 的序型映射复合，给出 $V_{\lambda+\omega}$ 到 $\theta$ 的部分满射，矛盾。这样的 $\theta$ 存在，因为 $h$ 封闭，在 $V$ 中是极限基数，因而在 HOD 中也是极限基数。这里对每个 $\lambda$ 单独论证。

**若 $h$ 在 $V$ 中正则。** 第 3 节直接取 $\theta=h$。若全部 $Y_a,Z_b$ 的序型都小于 $h$，则 (2) 右边有界于 $h$。先对每个 $Z_b$ 取上确界再按 $Y_a$ 的递增枚举取共同界即可。于是有一项的序型为 $h$。

**若 $\nu=\operatorname{cf}^V(h)<h$。** 先用 $\lambda=\nu$ 得到一个正向或逆向读数，其前 $\nu$ 个值把部分 $X$ 分成非空的 $X_i$，$i<\nu$。每个 $X_i$ 恰由再加一个序数等式 $t(a)=b$ 给出，即使读数为逆向也如此。故可对每个 $X_i$ 重用上面关于任意 $\lambda<h$ 的结论。

在 $V$ 中固定一条共尾列 $f:\nu\to h$。对每个 $i$，在两类读数中取**首个**序型至少 $f(i)+1$ 的读数，按坐标再按方向排序。对 $t\in X_i$，输出它在该读数下的值在值域中的序号，未定义处填零。这个函数的值域包含 $[0,f(i)]$。各 $X_i$ 不交，合并后其余处填零，得到 $X\twoheadrightarrow h$。这里只选择序数最小的坐标，未选择任何一列轮廓。共尾列只用于构造外部满射。

以上两种情况均得到 $\Theta(X)>h$。若对某个 $\eta<h$，$t\restriction V_\eta$ 唯一决定 $t$ 在 $h$ 以下的序数作用，先固定一项实际值 $t(\eta)=b$，得到非空的子格 $X'$。这时截断全在 $V_{\max(\eta,b)+\omega}$ 内。刚才构造的满射只读取序数作用，故经截断分解，违反 $h$ 封闭性。定理得证。

## 5　这对共同见证意味着什么

对原始 BC 的每个非空候选格，上述结论排除 $\Theta(S)\le\operatorname{cf}^V(h)$，也排除在全格上以一个有界截断唯一决定整张轮廓。若格另有限制，必须重验第 2 节的两种作用。全格有分叉并不说明原来的目标轮廓在每个邻域都有分叉，更不说明它不属于候选格。

有一个局部正面结论。设实际格 $X$ 与候选格 $Y$ 在同一 $\alpha$ 处有相同的 BC 截断记录。若实际轮廓 $t_0$ 是 $X$ 的孤立点，即某个 $V_\eta$ 截断在 $X$ 中只由 $t_0$ 实现，则 $t_0\in Y$。先取 $t'\in Y$ 匹配这一层。对任意 $\xi<h$，由反向记录相等可取 $t''\in X$ 匹配 $t'$ 的 $V_{\max(\eta,\xi)}$ 截断。孤立性迫使 $t''=t_0$，故 $t'$ 与 $t_0$ 在每一层都相同。这个证明使用了 BC 的双向记录相等。

下一步可把整张图的可定义性加入检验，见[整图检验](ProfileTests.md)。本文没有证明一般 $(CW_\alpha)$ 成立或失败，也没有排除测度原子分支。
