# 第 49 轮　固定点集上的函数商比较与右端点

2026-12-29　[方向 J、M 至 P](../work/49_directions.md) · [完整函数商的上界](QuotientEdge49.md) · [低秩测试](CanonicalLift48.md) · [见证引理](ClubWitness49.md)

## 1　公理、范围和结果

**已证的必要条件，完整理论未判定。** 使用完整 $T_{\rm set}^j$ 中的 ZF、含 $j$ 的分离替代、带集合参数的纯公式初等性及临界点，采用指定层、序数小族命中、点判据和 $C$ 完备性。均不用 AC、DC、可数选择、商截面或一般超幂初等性。只处理由完整目标得到的指定层，并未下放至有限片段。

符号见[上界主文](QuotientEdge49.md)。$j(M)>C$，$s<C$，$C=r_\beta$ 是 $s$ 以上第一个正则基数，$\kappa<\beta<\kappa_1=j(\kappa)$。$Q$ 是允许序数中从零计第 $C$ 项。记 $\Lambda(F)=\operatorname{otp}({}^C C/F)$，$\Lambda_y=\Lambda(E_y)$。下文证明
$$
 \boxed{\quad D_0\text{ 有界}\ \Longrightarrow\
       Q<j(M)\ \ \text{或}\ \ Q=j(C).\quad} \tag{1}
$$
本结论删除了 $[j(M),j(C))$，**没有**删除右端点。前一种情况有比 $\beta$ 更高的旧种子 $b$，其商序型恰为 $C$。后一种情况给出 $M$ 以下同一宽度函数商达到 $C$ 的例子。

## 2　用集合嵌入表示第二个观察位置

在足够高且固定的极限高度 $L$ 取 $J=j\restriction V_L$ 及 $k=j(J)$。$k$ 是 $V_L$ 到自身的纯初等嵌入，属于允许的像参数。对 $X=\mathcal P(C)$ 及 $X={}^C C$ 等固定的集合域取
$$
 \mathcal H_k(X)=\{k(F)(v):n<\omega,\ F:V_{\eta_n}\to X,\ v\in V_{\eta_n}\}.
$$
本篇中 $k(C)=C$，$k(\eta_n)=\eta_n$，$k(\delta)=\delta$。$k$ 的临界点是 $\kappa_1$，并且 $k(j(M))=j(j(M))$。要求 $L$ 足够容纳所有相关参数、函数、秩图、各自的幂集及有限次所需像。比较商序型可以先取所有相关商类集合的 Hartogs 数为界，再取足够高的固定极限秩段。秩计算和序同构均正确。

令 $\mathcal O_k$ 为用 $k$ 代替 $j$ 以非零小序数作输入所产生的序数，在接下来所需的各个界内使用。定义 $p_k(t)=\operatorname{otp}(\mathcal O_k\cap t)$。可以先把目标序数限制到 $k(X)$ 内，再把各源表值限制到 $X$ 内。特别有
$$
 \mathcal O_k\cap j(C)=j(s),\qquad
 p_k(k(j(C)))=j(p(j(C))). \tag{2}
$$
第一式是把 $\mathcal O\cap C=s$ 的集合表达取像。先限定源表值小于 $M$，用对应的 $J$ 限制图表示求值。取像后的源表界为 $j(M)$，目标上界 $k(j(M))$ 大于 $j(C)$。第二式对 $\mathcal O\cap j(C)$ 的序型使用同一操作，源表值可限定在 $C$ 内。两式都只对集合参数公式取像。特别是 $j(s)$ 这里表示严格初段。

$k$ 版本的单个秩见证仍成立。如果 $t\in\mathcal O_k$，且 $t<\Lambda(k(F))$，则存在 $h\in\mathcal H_k({}^C C)$，其模 $k(F)$ 的秩恰为 $t$。写 $t=k(a)(v)$，以 $a(i)$ 为源秩，在每个有效输入上用所有该秩的函数组成非空见证集合，对至多 $\nu<\eta$ 个输入用一次命中。取像后在 $v$ 处取一个见证即可。见证函数源表、取值和秩计算只涉及先前已列入的集合域。无须把 $k$ 当成全域类嵌入。

## 3　关键比较不要求 $k(F)=F$

令 $F$ 为 $C$ 上的 $C$ 完备超滤子，且
$$
 P_k=\{x<C:k(x)=x\}\in F . \tag{3}
$$
假定相关序数商良序，此处对 $E_y$ 已由[良基性证明](CanonicalLift48.md)给出。则
$$
 \forall A\in\mathcal H_k(\mathcal P(C))\quad A\in F\iff A\in k(F). \tag{4}
$$

**证明。** 取单张 $T:V_{\eta_n}\to\mathcal P(C)$。置
$$
 b(x)=\{v\in V_{\eta_n}:x\in T(v)\},\qquad
 B=\{v\in V_{\eta_n}:T(v)\in F\}.
$$
所有实际的 $b(x)$ 属于 $V_{\eta_n+1}$，按首次出现的位置良序后有小于 $\eta$ 种。每个不等于 $B$ 的模式块不在 $F$ 中，因为它有一个坐标的判断相反。直接交所有这些模式块的补集，得到 $\{x:b(x)=B\}\in F$。这里不对不同模式选取辨别坐标。于是在 (3) 与此集合的交上，
$$
 \{v\in V_{\eta_n}:x\in k(T)(v)\}=k(b)(k(x))=k(B)
      =\{v\in V_{\eta_n}:k(T)(v)\in k(F)\}.
$$
逐个 $v$ 检验便得 (4)。没有使用 $P_k\in k(F)$。$\square$

由 (4)，两张 $k$ 产生的函数按模 $k(F)$ 的相等与严格次序，同按模 $F$ 的比较完全一致，因为比较集合也在上述测试族内。若 $q_F$ 表示商秩，对任一 $t\in\mathcal O_k\cap k(\Lambda(F))$，把它送到一个对应的 $k$ 测试函数在 $F$ 下的秩。第 2 节保证非空，(4) 保证单值和严格保序。这得到序嵌入
$$
  d_F:\mathcal O_k\cap k(\Lambda(F))\longrightarrow\Lambda(F).
$$
具体地，图的定义为 $\exists h\in\mathcal H_k({}^C C)\ (q_{k(F)}(h)=t\land q_F(h)=u)$。它没有选择代表。另一方面 $k\,''\Lambda(F)$ 为定义域的子集，序型恰为 $\Lambda(F)$。因此
$$
 \boxed{\qquad p_k(k(\Lambda(F)))=\Lambda(F).\qquad} \tag{5}
$$

对单张函数 $f$ 还可保留以下逐秩结论，记 $\alpha=q_F(f)$。
$$
 q_F(k(f))=d_F(k(\alpha))\ge p_k(k(\alpha))\ge\alpha. \tag{6}
$$
首个等号由 $q_{k(F)}(k(f))=k(\alpha)$。最后一个不等式用 $k\,''\alpha$。若 $f$ 的值在 $F$ 几乎处处被 $k$ 固定，则在 $P_k$ 上相交后 $k(f)=_F f$，于是两个不等式都成为等式。一般只保证 $k(f)(x)=k(f(x))\ge f(x)$ 对 $x\in P_k$ 成立。固定 $x$ 与固定 $f(x)$ 不是同一要求。

## 4　排除中间区间

**推论。** 在 (3) 下，
$$
  \Lambda(F)<j(M)\qquad\text{或}\qquad \Lambda(F)\ge j(s).
  \tag{7}
$$
若 $\Lambda(F)\ge j(M)$，则
$$
  k(\Lambda(F))\ge j(j(M))>j(C).
$$
由 (2)，$\mathcal O_k$ 包含 $j(s)$ 的每个元素，故 (5) 给 $\Lambda(F)\ge j(s)$，证明 (7)。对 (6) 中值几乎处处固定的函数，完全相同的比较表明其秩不能在 $[j(M),j(s))$ 内。

取 $F=E_y$。因为 $P_k$ 是用 $k,C$ 定义的允许测试，对每个 $y\in[s,C)$，
$$
 k(y)=y\quad\Longrightarrow\quad P_k\in E_y .
$$
$k$ 在 $C$ 有无界多个固定点。可取其闭合点中共尾度为 $\omega$ 的点，或用固定点集属于 $N$，后者来自 $\operatorname{cf}(s)=\theta$ 固定且 $s$ 是闭合点。若 $D_0$ 有界，取任一超过其最大点且被 $k$ 固定的 $y<C$。由[整个尾段公式](QuotientEdge49.md)得 $\Lambda_y=Q$，故 $Q<j(M)$ 或 $Q\ge j(s)$。而 $Q$ 正则，$j(C)$ 是严格超过 $j(s)$ 的首个正则基数。$j(s)$ 非正则，故 $Q\le j(C)$ 推出 (1)。

这里不能把 (7) 的下界直接加强为 $>j(C)$。若 $Q=j(C)$，则 $p(j(C))=C$，由 (2) 恰得
$$
  p_k(k(j(C)))=j(C),
$$
与 (5) 完全相容。此时 (5) 自身不能证明矛盾。

## 5　右端点的源行含义

假设 $D_0$ 有界且 $Q=j(C)$。取上节中被 $k$ 固定的一个 $y$，并可同时要求 $\operatorname{cf}(y)=\theta$，因为这样的固定点构成 $N$ 大集。取这一个点的[分解](SeedDisintegration.md) $\pi,\vec D,W,u$。在有效行上用 $b_i=r_{a_i}<M$ 表示宽度、$F_i=D_i\restriction b_i$。由[完备性证明](CanonicalLift48.md)在 $W$ 几乎处处 $F_i$ 为 $b_i$ 完备均匀超滤子，且 $j(\vec F)(u)=E_y$。例外行统一用占位输入，在纯公式中加有效性条件。对有效行定义
$$
 \lambda_i=\operatorname{otp}({}^{b_i}b_i/F_i).
$$
若需检验良序性，直接取像“函数商是良序”这条性质的有效行集，其像包含 $u$，其余位置填零。于是 $j(\vec\lambda)(u)=\Lambda_y=j(C)$，所以
$$
 \{i:\lambda_i=C\}\in W . \tag{8}
$$
这里是源端序数 $C$ 本身，使用它的像 $j(C)$ 作比较，并非把 $u$ 当成一个点像。

在源端用 $J$ 定义 $P_i=\{x<b_i:J(x)=x\}$。取像后在 $u$ 处恰是 $P_k$，因此 (3) 给 $\{i:P_i\in F_i\}\in W$。同理从 $\operatorname{cf}(y)=r_\gamma$ 得 $W$ 大集上的集中层 $\operatorname{cf}(x)=r_{h_i}$，$h_i<a_i<\kappa$。由于 $j(\vec b)(u)=C$，对任何 $\xi<M$ 都有 $j(\xi)<M<C$，这些有效宽度在 $M$ 内共尾。还可要求 $b_i$ 是后继基数，因为 $C$ 是后继。

故有无界多个 $b=r_a<M$ 满足
$$
\begin{aligned}
 &b\text{ 是可测后继基数},\quad
 F\text{ 是 } b\text{ 完备均匀超滤子},\\
 &\{x<b:j(x)=x\}\in F,\qquad
 \{x<b:\operatorname{cf}(x)=r_h\}\in F\quad(h<a),\\
 &\operatorname{otp}({}^b b/F)=C,\qquad j(F)\ne F .
\end{aligned}
\tag{9}
$$
最后的不等式因 $j(b)=b$ 而 $j(C)>C$。这样的 $F$ **不含全部闭无界集**。若包含，则它和 $j(F)$ 都包含 $j\restriction b$ 的非零极限闭合点集，且都集中于固定的共尾度 $r_h$。两者于是都含 $j$ 的固定点集，逐个比较 $A$ 与 $j(A)$ 得 $j(F)=F$，矛盾。故 (9) 中固定点集的单边成员性确实不能被用作双边成员性。

**未解决。** 还没有排除 (9)。从 $C$ 可测可知 $C$ 不注入 $\mathcal P(b)$，但 (8) 给出的是由函数到 $C$ 的满射。即便把商的所有秩看成有序索引，也不能由此把它倒转为从 $C$ 到函数集的单射。
