# 第60轮　平稳反射、移秩和重复下标的双向刻画

2026-12-29　[理论](../04_审计/ConsistencyCalibrationTheory.md) · [原子命题](StationaryAtoms59.md) · [所用修正](../04_审计/Round59Correction.md) · [修正复核](../04_审计/Round59Audit.md) · [末点移秩](ClubTransfer49.md)

## 1　反射的两个基本引理

本篇用完整 $T_{\rm set}^j$ 和指定层，短行合并、允许测试与已核定的原子定理。第2节是给定商良序与短行合并下的 ZF 论证。不使用 AC、DC、可数选择、长商截面或一般超幂初等性。初等性中的限制图均为集合参数，秩段留出相关函数、全幂集和商的余量。

对 $X\subseteq B$ 记
$$
 \operatorname{Tr}_B(X)=\{v<B:\operatorname{cf}(v)>\omega,\
                    X\cap v\text{ 在 }v\text{ 平稳}\}.
$$
平稳指与每个闭无界集相交。对 $\operatorname{cf}(v)=\nu>\omega$，若给定 $c:\nu\to v$ 连续严格递增共尾，则
$$
 v\in\operatorname{Tr}_B(X)\quad\Longleftrightarrow\quad
                   \{i<\nu:c(i)\in X\}\text{ 在 }\nu\text{ 平稳}.\tag{1}
$$
闭无界集的连续像是闭无界集。逆像的无界性可由交替取最小较大点再取可数上确界证明，闭性由连续性得到。这里没有要求为各 $v$ 同时选取 $c$。若 $X$ 与 $Y$ 模非平稳集相同，则二者的迹也模非平稳集相同，在避开对称差的一个闭无界集的极限点上即可比较。

设 $e$ 为足够高的秩段自嵌入，$e(B)=B$，$B$ 为不可数正则基数。若 $H$ 是含所有闭无界集的超滤子，集中于 $S_\tau^B$，$e(\tau)>\tau$，则
$$
            X\in H\quad\Longrightarrow\quad
                  \operatorname{Tr}_B(X)\in e(H).\tag{2}
$$
这是 Goldberg [引理4.9](https://arxiv.org/abs/2106.05916) 在这里的直接形式。取 $v\in e(X)\cap S_{e(\tau)}^B$ 为 $e\restriction B$ 的极限闭合点，则 $e(v)>v$，否则 $e(e(\tau))=e(\tau)$，与严格递增及 $e(\tau)>\tau$ 矛盾。对任一闭无界 $D\subseteq v$，$e\,''D\subseteq e(D)$ 在 $v$ 内共尾，故 $v\in e(D)$。于是 $e(X)\cap e(D)\ne\varnothing$，由纯公式初等性知 $X\cap D\ne\varnothing$。这些 $v$ 组成 $e(H)$ 的大集。此证明所需的是 $e\,''D$，没有断言整个 $e\,''v$ 都属于 $e(D)$。

## 2　移秩在全部低的不可数共尾度上与迹交换

设 $B>\delta$ 正则，$G$ 为 $B$ 完备超滤子，$\Xi=\Lambda_B(G)$，$P_G(r)=f_*G$ 当 $q_G(f)=r$，$X^\sharp_G=\{r<\Xi:X\in P_G(r)\}$。则对每个 $t<\Xi$ 且 $\omega<\operatorname{cf}(t)=\nu<\delta$，
$$
 \boxed{\quad
 t\in\operatorname{Tr}_\Xi(X^\sharp_G)
    \quad\Longleftrightarrow\quad t\in(\operatorname{Tr}_B(X))^\sharp_G .
 \quad}\tag{3}
$$
不要求 $G$ 含闭无界集，也不要求 $X$ 允许。

只在这个 $t$ 处取一张 $q_G(g)=t$ 的函数及一条到 $t$ 的连续严格递增共尾列 $(r_i:i<\nu)$。用[短行合并](RowQuotient49.md)取一张表 $f_i$ 同时实现各秩。$G$ 几乎处处 $(f_i(x):i<\nu)$ 连续严格递增并共尾于 $g(x)$。严格比较可一起取交。共尾性若失败，则逐点上确界给一个小于 $t$ 而不小于所有 $r_i$ 的秩，矛盾。对非零极限 $i$，若在大集上 $\sup_{h<i} f_h(x)<f_i(x)$，同样违反 $r_i=\sup_{h<i}r_h$。交全部 $i$ 的合格集即得连续性。所有这些交的长度小于 $B$。

对这一个给定 $X$，再取交，使大集上每个 $i$ 都有
$$
              f_i(x)\in X\quad\Longleftrightarrow\quad r_i\in X^\sharp_G .
$$
于是 $X\cap g(x)$ 在 $g(x)$ 平稳，恰当 $\{i:r_i\in X^\sharp_G\}$ 在 $\nu$ 平稳。按 (1) 后一条件等价于 $t$ 属于左侧的迹，而前一条件在 $G$ 大集上成立等价于右侧。这证明 (3)。同一论证给出
$$
             \operatorname{cf}(t)=\nu<\delta,\ \nu\ge\omega
       \quad\Longrightarrow\quad S_\nu^B\in P_G(t).\tag{4}
$$
不把 (4) 反向使用。$t$ 的共尾度高时也可能集中于低层。

## 3　一般的下标判据

在端点 $Q=j(C)$ 下记 $D_0$ 的递增枚举为 $(y_i:i\le\kappa_1)$，$U_i=E_{y_i}$，$U_{\kappa_1}=F$。对任一 $C$ 上含所有闭无界集的 $\delta$ 完备超滤子 $H$，用第59轮修正版选定一份允许的共同原子划分，记其块为 $A_H$。$A_H$ 是允许测试，$H$ 是唯一含 $A_H$ 及所有闭无界集的超滤子。

当 $d\le\kappa_1$、$\operatorname{cf}(d)>\omega$ 时，
$$
 \boxed{\quad \operatorname{Tr}_C(A_H)\in U_d
       \quad\Longleftrightarrow\quad
       \{i<d:U_i=H\}\text{ 在 }d\text{ 平稳}.\quad}\tag{5}
$$
确实，左侧由允许测试等价于 $A_H\cap y_d$ 在 $y_d$ 平稳。$i\mapsto y_i$ 在 $d$ 下连续共尾，$y_i\in A_H$ 恰当 $U_i=H$。式 (1) 也适用于一般不可数共尾度的极限域 $d$，证明相同。无需假设 $a(F)$ 低共尾。

还有源宽度版本。设 $G$ 为任一 P 见证，底集为 $B=r_a,\ a<\kappa$。写
$$
                V_i^G=R_G(U_i),\qquad i\le\kappa_1 .
$$
它们为 $B$ 完备且含全部闭无界集的超滤子，因闭无界集的 $\sharp$ 是闭无界集。对 $B$ 上的任一相应原子 $A_H$ 有
$$
 \boxed{\quad \operatorname{Tr}_B(A_H)\in V_d^G
       \quad\Longleftrightarrow\quad
       \{i<d:V_i^G=H\}\text{ 在 }d\text{ 平稳}.\quad}\tag{6}
$$
这里 $G$ 有序数输入，故 $(A_H)^\sharp_G$ 及 $(\operatorname{Tr}_B(A_H))^\sharp_G$ 均允许。由点判据在 $y_d$ 读取，再用 (3)，因 $\operatorname{cf}(y_d)=\operatorname{cf}(d)<\delta$，最后用 (1) 和各 $y_i$ 处的点判据即可。任一非零极限 $i$ 有 $S_{\operatorname{cf}(i)}^B\in V_i^G$，用 (4) 和同样的允许测试。这里只对各个给定的 $H$ 立论，并未假设 $G$ 的原子本身具有序数输入。

## 4　有效源行必须在平稳多处原样返回

设 $G$ 是有效源行，具体需要 $j(G)=R_G(F)$，这由[末点移秩第5节](ClubTransfer49.md)成立。因 $S_\kappa^B\in G$，对 $e=J$ 用 (2) 得 $\operatorname{Tr}_B(A_G)\in j(G)=V_{\kappa_1}^G$。故
$$
 \boxed{\quad S(G)=\{i<\kappa_1:R_G(U_i)=G\}
                     \text{ 在 }\kappa_1\text{ 平稳}.\quad}\tag{7}
$$
与非零极限下标的闭无界集相交后，全部位置有共尾度 $\kappa$。特别得到平稳多个 $i$ 和相应的 $C$ 完备 $H=U_i$，
$$
            S_\kappa^C\in H,\quad \Lambda_C(H)<j(M),\quad R_G(H)=G.
$$
此处平稳性针对下标，未断言这些 $H$ 彼此不同。商长界来自[全部非末点界](GlobalGap54.md)。证明没有假定 $a(G)=M$，故高、低两支皆适用。

另从 (5) 取 $k$ 像。由 $k(\vec U)(\kappa_1)=F$ 和 $k(\vec U)(\kappa_2)=k(F)$，在 $C$ 上对 $e=k$ 及 $F$ 用 (2)，得
$$
      \{i<\kappa_2:k(\vec U)(i)=F\}
                       \text{ 在 }\kappa_2\text{ 平稳}.\tag{8}
$$
严格地说，转移 (5) 时可先将其写成“对每个相应 $H$ 及其任一原子 $A$”的纯公式。同一 $H$ 的原子模非平稳集相同，迹也相同，故结论不再需要原子的允许性作转移条件。$k$ 像的公式可在 $H=F$ 代入。对大集 $U'=j(U_\kappa)=\{X\subseteq\kappa_1:\kappa_1\in k(X)\}$ 在临界位置检验 (8)，可得 $U'$ 几乎所有 $h<\kappa_1$ 满足
$$
                     \{i<\kappa_1:U_i=U_h\}\text{ 平稳}.
$$

## 5　低共尾行上的第二种返回

若 $a(G)=M$，不要求有效分解，设 $(t_i:i\le\kappa)$ 枚举 $\mathcal B_G$，$H_i=P_G(t_i)$。由[第50轮](RegressiveBound50.md)末项为 $M$，且连续。第2节对 $t=M$ 的证明给
$$
 \operatorname{Tr}_B(A_H)\in G
       \quad\Longleftrightarrow\quad
          \{i<\kappa:H_i=H\}\text{ 平稳}.
$$
这条对任意原子都成立，取普通像，再用 (2)，得到
$$
  \{i<\kappa_1:j(\vec H)(i)=G\}\text{ 平稳}.
$$
由[完整初段第4节](InitialSegment51.md)，$j(\vec H)(\kappa)=G$，故对 $U_\kappa$ 几乎所有 $h<\kappa$，$H_h$ 在原列中平稳重复，且同时满足该节的完整初段等式。只在首次出现处要求 $a(H_h)=t_h$。若 $i>h$ 且 $H_i=H_h$，显然不可能同时有 $a(H_i)=t_i$。

## 6　当前边界

(7) 在两支都给出了一批与 $G$ 的移秩精确相等的测度。第5节的投影重复与 (7) 的移秩重复各有定义，尚未据此称两列逐项相同。不同共尾度层的平稳集可以不交，同一分量可以由不同秩推前。故上述重复本身没有判定 P，也未证明低共尾行的严格界。
