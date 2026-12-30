# 第56轮　普通函数在末点以下的求值必有界

2026-12-29　[理论](../04_审计/ConsistencyCalibrationTheory.md) · [普通求值](RowQuotient49.md) · [闭点短和](ClosedSeed49.md) · [共同分解](UniformRows53.md) · [首保长秩](FirstFullRank54.md)

## 1　结论及两种求值的差别

在完整 $T_{\rm set}^j$ 的指定层假设端点 $Q=j(C)$，不指定 $a(F)$ 的共尾度。用
$$
 U^y=\{X\subseteq M:y\in j(X)\},\qquad
 L_y^0=\{j(f)(y):f:M\to M\}\cap C .
$$
则存在 $\sigma<z$ 使
$$
 \boxed{\quad L_z^0\cap z\subseteq\sigma,\qquad
       \{y>z:L_y^0\cap z\subseteq\sigma\}\in N .\quad}\tag{1}
$$
而低共尾端点下，所有 $y\ge z$ 的 $J_y\cap z$ 在 $z$ 共尾。此时在 $z$ 以下，普通函数加额外低输入可以超越全部普通函数读数。式 (1) 自身不能排除低共尾端点。

只用含 $j$ 的分离和替代、带集合参数的纯公式初等性、指定层的已有结论。无 AC、DC、可数选择、商截面或一般超幂初等性。以下计数参考 Adkisson、Ben Neria [预印本第3节](https://arxiv.org/abs/2511.07622) 中按函数给出的弱等价类思路。直接证明所需版本，不调用文中的强迫假设或一致性结论。

## 2　逐类固定

取充分高的固定极限段，$J=j\restriction V_L$、$k=j(J)$，$\operatorname{crit}(k)=\kappa_1$，$k(M)=M$。假设 $U$ 是 $M$ 上的超滤子，满足
$$
 k(U)=U,\qquad Z=\{x<M:k(x)=x\}\in U,\qquad
 \left({}^M M\right)/U\text{ 良序}.
$$
在 $({}^M M)$ 上令 $f\sim g$ 当且仅当存在 $h,l:M\to M$ 使得
$$
               g=_U h\circ f,\qquad f=_U l\circ g.
$$
这是等价关系。每一类按所含的最小商秩编号即可良序，因模 $U$ 相等蕴含等价。类族由 $M,U$ 纯定义，故整体被 $k$ 固定。对 $x\in Z$，
$$
             k(f)(x)=k(f(x)).
$$
取 $h=k\restriction M$ 和在其值域上为逆、余处为零的 $l$，可见 $k(f)\sim f$。故 $k([f]_\sim)=[k(f)]_\sim=[f]_\sim$。若类数达到 $\kappa_1$，有从整个类族到 $\kappa_1$ 的满射，取像后同一域中每个值仍小于 $\kappa_1$，却要满射到 $\kappa_2$，矛盾。故
$$
                      |\{[f]_\sim:f:M\to M\}|<\kappa_1 .\tag{2}
$$
先有纯定义下的集合固定，后验逐类固定。没有从逐个存在的代表取得代表列。

## 3　普通求值涉及的公共点

对 $U=U^y$，全函数商由 $[f]\mapsto j(f)(y)$ 序嵌入 $j(M)$，故良序。假设另两项条件也成立。给定 $x\in L_y^0$，实现它的函数自动模 $U^y$ 相等，有唯一的弱等价类。若 $x<x'$ 是 $L_y^0\cap D_0$ 中两点，类相同即给出某个 $h:M\to M$ 使 $x'=j(h)(x)$。将 $j(h)$ 限于 $C$ 并将越界值改零，是允许的 $C\to C$ 函数，违反 $x'$ 对允许函数闭合。由 (2) 得
$$
                      |L_y^0\cap D_0|<\kappa_1 .\tag{3}
$$
同理，两个点的类相同当且仅当其普通求值集相同。一个方向用两向复合，另一个方向用两个点各自属于本身的普通求值集。于是 $L_y^0$ 内的不同普通子求值集也少于 $\kappa_1$ 个。

若 $L_y^0\cap z$ 共尾，对任意 $d\in D_0\cap z$ 取 $x\in L_y^0\cap z$、$x\ge d$。由[普通求值第4节](RowQuotient49.md)，
$$
 d\le v(x)=\max(D_0\cap(x+1))\le x<z,\qquad
 v(x)\in L_x^0\subseteq L_y^0 .
$$
所以 $L_y^0\cap D_0\cap z$ 在 $z$ 共尾。端点有 $\operatorname{cf}(z)=\kappa_1$，与 (3) 矛盾。此处每次使用一个 $x$，没有为共尾列选代表。

## 4　检验末点和共同大集

**取 $y=z$。** [闭点短和第2至4节](ClosedSeed49.md)给 $k(U^z)=U^z$，且有效行在 $B_i$ 上含所有闭无界集并集中于 $S_\kappa^{B_i}$。因 $k(B_i)=B_i$、$k(\kappa)=\kappa$，$k\restriction B_i$ 的非零极限闭合点中凡共尾度为 $\kappa$ 者都被 $k$ 固定。故 $Z\in U^z$。这里没有使用固定点集闭。

**取共同大集上的 $y$。** 按[共同分解第2、4节](UniformRows53.md)，在同一 $Y\in N$ 上，$y>z$、$k(y)=y$ 且 $L_y^0$ 相同。取给定的 $I'\in W$ 及行表。对 $i\in I'$，
$$
 \Lambda_{B_i}(G_i)=C,\qquad G_{i,y}=P_{G_i}(y)\simeq G_i,\qquad
 a(G_{i,y})=y,\qquad \operatorname{Fix}_j(B_i)\in G_{i,y}.
$$
[第54轮第2节](FirstFullRank54.md)给每个同构类被 $k$ 固定。由 $k(y)=y$ 及同类内恒等秩唯一性，$k(G_{i,y})=G_{i,y}$。又 $k(j(x))=j(j(x))$，故 $j(x)=x$ 蕴含 $k(x)=x$。求和即得 $Z\in U^y$。

为证明和测度被固定，不能直接假定原外域 $\mu<\kappa_1$。考虑所有宽度 $r_a$、$a<\kappa$ 及该宽度上商长为 $C$ 的高完备测度同构类的有序对族，这里高完备指宽度完备。它由 $k$ 固定的参数纯定义，且每个有序对被 $k$ 固定。将各测度延长到 $M$ 后用给定的高完备测度良序，按每一类的最早成员即可良序有序对族。用第2节的满射论证，族的大小 $<\kappa_1$。同宽度的不同 $G_i$ 集中于不同纤维，恒等秩同为 $y_0$，所以不同构。于是
$$
                    i\longmapsto (B_i,[G_i]_\simeq)
$$
在 $I'$ 上单射，$\nu=\operatorname{otp}(I')<\kappa_1$。按递增双射将 $W$ 限制并重编到 $\nu$ 上，所得测度属于 $V_{\kappa_1}$。按此重编的行表在已知固定且逐个固定的域 $\nu$ 上逐项被固定，故整表固定。由和的纯定义即有 $k(U^y)=U^y$。这一步不要求原 $W$ 被固定。

第3节可用于上述两类 $y$。由共同的普通求值集与 $z$ 是极限序数，可取同一个严格界 $\sigma<z$，得 (1)。

## 5　限制

第2节固定一个弱等价类需要在一个给定的域上用 $k$ 的偏逆。$J_y$ 中的项允许附带低输入，尚未把所有这类输入压入同一个被 $k$ 固定、集中于固定点的底测度。特别地，$k(\kappa_1)>\kappa_1$，不能把 $\kappa_1$ 当作一个逐点固定且集合固定的域。把 (3) 用在 $J_y$ 上会直接产生未经证明的低共尾反证。
