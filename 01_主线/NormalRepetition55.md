# 第55轮　端点等价于正规首分量在末点前共尾重复且序型达到临界下标

2026-12-29　[理论](../04_审计/ConsistencyCalibrationTheory.md) · [共同求值集](CommonHull53.md) · [同构类的二次输入](GlobalGap54.md) · [原移秩公式](ClubTransfer49.md)

## 1　命题

在原指定层定义
$$
  I_N=\{x<C:E_x=N\},\qquad N=E_s,\quad F=E_z .
$$
由正规性 $I_N\subseteq D_0$。以下条件等价。
$$
 \boxed{\quad (P)\ \Longleftrightarrow\ Q=j(C)
     \ \Longleftrightarrow\ \operatorname{otp}(I_N)=\kappa_1
     \ \Longleftrightarrow\ |I_N|\ge\kappa_1 .\quad}\tag{1}
$$
端点时 $I_N\subset z$ 且 $\sup I_N=z$。若只给 $\sup I_N=z$，不带序型下界，本篇不据此判端点。内部例如 $z=s$ 时首分量可以位于末点。

原有 $I_N$ 在 $C$ 中有界及 $I_N\notin N$ 均保持。这里的共尾指 $z$，严格小于 $C$。本篇用 $T_{\rm set}^j$、指定层、短支撑与点判据、商良序、复合变换、同构类短编号和第53轮共同求值集。不用 AC、DC、可数选择、商截面或一般超幂初等性。所有转移只对集合参数的纯公式使用。

## 2　把第49轮的移秩论证推广到任意尾段分量

以下假设端点。对 $y\ge z$ 置 $U=E_y$，$\Lambda_C(U)=j(C)$。虽然 $U$ 自身未必有二次序数输入，**整张 $P_U$ 仍有二次序数输入**。确实，[第54轮第2节](GlobalGap54.md)给出全部商长 $\le Q$ 的测度同构类各有二次序数输入。同构使整个投影表不变，所以由类纯定义得到 $P_U$。同样适用于全体后接函数的运算图。

记 $\bar E_t=j(\vec E)(t)$，$t<j(C)$。对每个 $t\in j(D_0)$ 有
$$
 \boxed{\quad L_y(t)\in k(D_0),\qquad
 E_{L_y(t)}^{(2)}=R_U(\bar E_t).\quad}\tag{2}
$$
$t$ 为像枚举在低于 $\kappa_2+1$ 下标处的值，故是原允许秩。$\bar E_t$ 在 $j(C)$ 上含所有闭无界集且 $j(C)$ 完备。任意二次允许 $X\subseteq C$，其
$$
             X^\sharp_U=\{r<j(C):X\in P_U(r)\}
$$
也二次允许，因此是 $k$ 的低输入测试。由[第49轮移秩第3节](ClubTransfer49.md)中把点判据取普通像所得的测试规则，对一张 $q_U(g)=t$ 的允许代表，
$$
 X\in R_U(\bar E_t)\iff t\in X^\sharp_U
        \iff g^{-1}[X]\in U\iff L_y(t)\in X .
$$
适用 $k$ 低输入规则的理由仍是 $j^2(T)=k(j(T))$，并有 $j(C)<k(j(M))$。这里把 $P_U$ 代入定义即可，不必将 $U$ 代入。$R_U(\bar E_t)$ 含所有闭无界集，因为任一闭无界集的 $\sharp$ 都闭无界，此性质不要求 $U$ 含全部闭无界集。该测度于是有二次序数输入。二次允许分离给等式，再用 $\vec E^{(2)}=k(\vec E)$ 及闭无界分量判据得 (2)。

特别地，$j(D_0)$ 和 $k(D_0)$ 均有序型 $\kappa_2+1$，严格递增的 $L_y$ 将前者送入后者，只能把末项送到末项。因此对**每个** $y\ge z$，
$$
 L_y(j(z))=k(z),\qquad R_{E_y}(j(F))=k(F),\qquad
 T^{E_y}_{k\restriction C}(t(y))=j(z).\tag{3}
$$
末式用 $L_y(t(y))=z$ 和 $k\restriction C$ 允许。它只在 $t(y)$ 处求后接运算，不能直接写成 $q_{E_y}(k\restriction C)=j(z)$。

## 3　新出现的正规点

由[第53轮第5节](CommonHull53.md)选一只尾段分量 $U=E_w$ 使
$$
                         R_U(j(N))=N .
$$
对 $t=j(s)$ 用 (2)。因为 $\bar E_{j(s)}=j(N)$，令 $x_1=L_w(j(s))$，便有
$$
             E^{(2)}_{x_1}=N,\qquad x_1\in k(D_0).
$$
$k(N)=N$，故 $x_1\in k(I_N)$。又根据[首次保长秩](FirstFullRank54.md)，$t(w)\le j(M)<j(s)<j(z)$。所以
$$
                       z=L_w(t(w))<x_1<k(z).\tag{4}
$$
真正使用的是一只**共同同构类的代表**，不是先假设 $R_F(j(N))=N$。即使 $U$ 和 $F$ 不同构，(4) 仍成立。

端点时 $\operatorname{cf}(s)=\theta\ge\delta$，$\operatorname{cf}(z)=\kappa_1$，两层不同，故 $F\ne N$，$I_N\subset z$。若 $I_N$ 在 $z$ 内有界，取 $d\in D_0\cap z$ 界住它。这样的 $d$ 存在，因为 $z$ 是极限下标。非末点固定给 $k(d)=d$，于是 $k(I_N)\subseteq d+1$，违反 (4)。因此 $I_N$ 共尾于 $z$，有序型正是 $\kappa_1$，因为 $D_0\cap z$ 的序型为 $\kappa_1$，且 $\operatorname{cf}(z)=\kappa_1$。

## 4　第二种计数核对和反向

另取 $I_N$ 的递增枚举 $e:\gamma\to I_N$。若 $\gamma<\kappa_1$，则 $k(\gamma)=\gamma$，所有下标和每个值都固定，后者用 $I_N\subset D_0\cap z$。于是 $k(e)=e$，$k(I_N)=I_N$。这同样与 (4) 冲突。因此 $\gamma=\kappa_1$。此证只在已知短域时使用逐点固定。

还可将 (2) 对整个 $j(I_N)$ 使用。对其中每个 $t$ 都有 $\bar E_t=j(N)$，故
$$
              L_w\,''j(I_N)\ \subseteq\
              k(I_N)\cap(z,k(z)).
$$
右端的严格上界用 $j(I_N)\subset j(z)$，下界用 $j(s)=\min j(I_N)$。端点时这一像的序型为 $\kappa_2$。没有断言其包含 $k(I_N)$ 中的每个新点。

反过来，内部下 $I_N\subseteq D_0$，$\operatorname{otp}(D_0)=\alpha+1<\kappa_1$。所以只要 $I_N$ 的基数达到 $\kappa_1$ 就必须是端点。与[既有 P 等价](../04_审计/第48与49轮独立复核/04_下游逐篇复核.md)合并得 (1)。

## 5　新的检验对象

端点给从零起的递增列 $(x_i:i<\kappa_1)$ 枚举 $I_N$，对每个 $i$ 有 $\operatorname{cf}(x_i)=\theta$，每个 $x_i$ 是 $k$ 固定点。由[第49轮有限联合分量](TerminalProjection49.md)，任一给定长度 $m\ge1$ 的递增子元组，其联合测度就是从左到右的 $m$ 次正规有序积 $N^{\otimes m}$。这是同时对全部允许有限元关系的不可分辨性。其有限元编码点均小于 $z$，由第54轮有完整商长 $<j(M)$。不把无限子列编码到一个序数里。

因此现在可直接以排除长度 $\kappa_1$ 的同一正规分量重复列为目标。有限正规积严格增长本身没有越过 $j(M)$。反方向若能在不假设端点时构造如此多的首分量点，也将排除内部。
