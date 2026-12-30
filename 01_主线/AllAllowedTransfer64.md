# 第64轮续　移秩公式扩展到全部允许秩

2026-12-29　[整张分量表](CompositeTable49.md) · [短支撑合并](ShortSupportLift.md) · [尾段](NormalRepetition55.md) · [第一处分歧](FirstDisagreement64.md) · [移秩嵌入](TransferRanks61.md)

## 1　对允许下标取像后，分量有二次序数输入

在完整 $T_{\rm set}^j$ 指定层用 $J=j\restriction V_L$、$k=j(J)$，$L$ 为固定极限段并留出全部相关表和检验余量。设 $\vec E$ 为 $C$ 上的分量表，$\bar E_t=j(\vec E)(t)$ 为 $j(C)$ 上的对应表。则
$$
        t\in\mathcal O\cap j(C)\quad\Longrightarrow\quad
               \bar E_t\text{ 有二次序数输入}.\tag{1}
$$
并不要求 $t$ 属于 $j(D_0)$。

取 $M$ 上 $\delta$ 完备超滤子良序 $W$，以 $j(W)$ 和延长到底集 $j(M)$ 的办法无重复枚举 $C$ 上全体 $C$ 完备超滤子为 $e$，不要求这张表长度小。令 $X(x)$ 为 $E_x$ 在其中的位置，每个 $X(x)$ 都有原序数输入。$j(e)$ 由 $j^2(W),j(C),j^2(M)$ 等给定，因此有二次序数输入。这里 $j(C)=r_{j(\beta)}$，$j(\beta)<\kappa_2<\eta$，而 $\delta$ 固定。

给定 $t\in\mathcal O\cap j(C)$，可取 $A\subseteq C$、$|A|<\eta$ 使 $t\in j(A)$。$X\,''A$ 中每个序数有短支撑，用一次合并取得序数集 $H$、$|H|\le\eta$ 使 $X\,''A\subseteq j(H)$。可先以足够大序数限制全部支撑，在源端改零越界值。故
$$
                j(X)(t)\in j(X\,''A)\subseteq j^2(H).
$$
给定一个从 $\eta$ 到 $H$ 的满射，在一次使用的位置截到某个固定的 $\eta_n$，得 $j(X)(t)$ 有二次序数输入。于是 $\bar E_t=j(e)(j(X)(t))$ 给出 (1)。没有对 $\vec E$ 整表赋予允许性。

## 2　不要求推前包含闭无界集

设为端点，$z\le y<C$，$U=E_y$，$\Lambda_C(U)=j(C)$。对全部 $t\in\mathcal O\cap j(C)$ 有
$$
 \boxed{\quad
       E_{L_y(t)}=P_U(t),\qquad
       E^{(2)}_{L_y(t)}=R_U(\bar E_t).
       \quad}\tag{2}
$$
第一式为单秩推前。第二式中 $P_U$ 整张表有二次序数输入，见[第54轮](GlobalGap54.md)。因此由 (1)，$R_U(\bar E_t)$ 有二次序数输入，虽未预设它含全部闭无界集。对任一二次允许 $X\subseteq C$，$X^\sharp_U$ 仍二次允许，从而是 $k$ 的低输入测试。用[第49轮](ClubTransfer49.md)的像分量点判据，以及一张实现 $t$ 的原允许 $g$，得到
$$
 X\in R_U(\bar E_t)
 \iff t\in X^\sharp_U
 \iff g^{-1}[X]\in U
 \iff L_y(t)\in X.
$$
二次允许区分即证 (2)。此处只用了 $j^2(A)=k(j(A))$，没有将普通复合嵌入与 $k$ 等同。

## 3　移秩在何处第一次改变点分量

设 $w=\min(k(D_0)\setminus(z+1))$。用[第一处分歧](FirstDisagreement64.md)，$L_y(j(s))\ge w$。对 $t<j(s)$，$\bar E_t$ 主，故 (2) 的两个测度相同。对 $j(s)\le t$，$L_y(t)\ge w$，两个测度不同。因此
$$
 \boxed{\quad L_y(t)<w\quad\Longleftrightarrow\quad
             P_U(t)=R_U(\bar E_t)\quad\Longleftrightarrow\quad
             t<j(s)
              \qquad (t\in\mathcal O\cap j(C)).\quad}\tag{3}
$$
特别地，
$$
           J_y\cap w=L_y\,''(\mathcal O\cap j(s)),\qquad
           \operatorname{otp}(J_y\cap w)=h(s)\qquad(y\ge z).
$$
对于 $y\ge w$，此结论不需要 $J_y^{(2)}=J_y\cap w$。因为 $J_y^{(2)}$ 包含 $y$，该等式在此范围实际不成立。

## 4　面向源行的另一公式

对任何 P 见证 $G$，$D=j(G)$，$t\in\mathcal O\cap j(C)$，均有
$$
            \boxed{\quad P_D(t)=R_G(E_{I(t)}).\quad}\tag{4}
$$
若 $I(t)<s$，按主测度解释。给定允许 $X\subseteq B$，以允许 $g$ 实现 $q_D(g)=t$，由拉回计算，
$$
 X\in P_D(t)
  \iff (g\circ J_B)^{-1}[X]\in G
  \iff I(t)\in X^\sharp_G
  \iff X^\sharp_G\in E_{I(t)}.
$$
等号两端的测度都有序数输入，按允许区别见证推出 (4)。当 $I(t)\ge s$ 时，$I(t)$ 自身没有序数输入，但 $E_{I(t)}$ 有。此时 $P_G(I(t))$ 的恒等秩为 $I(t)$，因 $I(t)>a(G)$ 且 $G$ 含闭无界集。它不能等于有序数输入的 $P_D(t)$，所以
$$
    P_D(t)=P_G(I(t))\quad\Longleftrightarrow\quad I(t)<s.
$$
低共尾行右侧等价于 $t<C$，因为 $I\restriction s$ 恒等且下一允许秩为 $C$。高共尾行右侧等价于 $t<A$，因为 $I\restriction A$ 恒等而 $I(A)=u\ge z$。没有据此把 $I(C)$ 断为 $s$。

全篇使用纯公式取像及含 $j$ 的分离替代，未用 AC、DC、可数选择、商截面或一般超幂初等性。
