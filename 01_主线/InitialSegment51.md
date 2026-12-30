# 第51轮　低共尾等号强制完整商成为下一商的初段

2026-12-29　[理论](../04_审计/ConsistencyCalibrationTheory.md) · [第50轮逐秩恒等](ProjectionIdentity50.md) · [投影秩的下一点](ProjectionOrder49.md)

## 1　结论

设 $B=r_a$、$a<\kappa$，$G$ 为任意 P 见证，$A=a(G)$，$D=j(G)$。在第50轮的理论与指定层假设下，下列条件等价。

1. $A=M$，即 $\rho_G=\kappa$。
2. 存在从 $D$ 到 $G$ 的函数投影，在完整的序数函数商上给出恒等初段嵌入。
3. $P_D\restriction C=P_G$。

任一条件成立，均有
$$
\boxed{
 T_f^D\restriction C=T_f^G\quad(f:B\to B),\qquad
 \min(\mathcal B_D\setminus(M+1))=C .}\tag{1}
$$
后继位置在 $\mathcal B_D$ 内，因 $C<j(M)=a(D)$。这里 $j(M)$ 表示序数像，$D$ 的底集仍是 $B$。不用 AC、DC、可数选择、商截面或一般超幂初等性。

## 2　严格保序映射为何在整个 $C$ 以下恒等

设 $A=M$。第50轮给出允许的 $d:B\to B$ 满足
$$
d(j(x))=x\quad(G\text{ 几乎处处}),\quad q_D(d)=M,\quad d_*D=G.
$$
对任一 $f:B\to B$ 定义
$$
i(q_G(f))=q_D(f\circ d).
$$
这是严格保序映射 $C\to j(C)$。给定 $D,B,M$ 后，图由存在一份相应 $d,f$ 的纯公式唯一定义，因模 $D$ 秩 $M$ 的代表模 $D$ 相等。故 $i$ 有序数输入，尽管没有给一张 $C$ 长的代表表。

若 $t<s$，取 $q_G(f)=t$ 的允许代表。令 $v=q_D(f\circ d)$，则 $v$ 允许，且第50轮的拉回 $I$ 给
$$
I(v)=q_G(f\circ d\circ (j\restriction B))=t=I(t).
$$
因此 $i(t)=v=t$。若 $i$ 在 $C$ 以下有不动性失败，从 $i,C$ 唯一给出最小失败点 $\xi$。则 $\xi\in\mathcal O\cap C=s$，矛盾。于是
$$
i(t)=t\qquad(t<C).
$$
此论证只把纯定义的最小例外当作允许序数，没有把 $s$、$I$ 或 $\mathcal O$ 本身作为允许参数。

## 3　全运算与下一点

对任意 $t<C$，取一个秩为 $t$ 的 $g$（模 $G$）。$g\circ d$ 的模 $D$ 秩为 $t$，故由复合推前
$$
P_D(t)=(g\circ d)_*D=g_*G=P_G(t),\qquad
T_f^D(t)=i(q_G(f\circ g))=T_f^G(t).
$$
$g,f$ 均可不允许。这也证明条件2推出3，因为任一恒等初段投影可替代 $d$。条件3在 $t=A$ 处给 $P_D(A)=G$，由第50轮的判据推出1。

取 $t=M$，所有 $T_f^D(M)=q_G(f)$ 的值恰为 $C$ 中全部序数。[投影下一点公式](ProjectionOrder49.md)给出 (1)。另一核验是 $P_D\restriction C=P_G$，在 $M$ 与 $C$ 之间没有投影闭点。对任一 $B$ 上的闭无界集 $X$，$X_G^\sharp$ 在 $C$ 中无界且等于 $X_D^\sharp\cap C$，后者的闭性给 $C\in X_D^\sharp$。对全体 $X$ 成立即有 $C\in\mathcal B_D$。

## 4　逐次取像和源端回读

把 $G,D,C,B$ 间的纯集合结论逐次取普通像，得 $G_n=j^n(G)$，$\Lambda_n=j^n(C)$，并有
$$
P_{G_{n+1}}\restriction\Lambda_n=P_{G_n},\qquad
T_f^{G_{n+1}}\restriction\Lambda_n=T_f^{G_n}\quad(f:B\to B).
$$
后一条的全称量词在像端仍遍历全部函数，因为 $B$ 固定，源句已量化整个函数空间。这里只得到一列真初段，未把其并当作某个函数商。

再将 $\mathcal B_G$ 由小到大列作 $\langle t_i:i\le\kappa\rangle$，$t_\kappa=M$。由 $t_i$ 在 $i<\kappa$ 时均被 $j$ 固定，以及取像枚举在 $\kappa$ 连续，得 $j(\vec t)(\kappa)=M$，由 (1) 得 $j(\vec t)(\kappa+1)=C$。对 $i<\kappa$ 写 $H_i=P_G(t_i)$。第 $\kappa$ 处的 $j(\vec H)$ 为 $G$。因此在 $U_\kappa$ 大集上同时有
$$
\begin{gathered}
t_{i+1}=\Lambda_B(H_i)=r_{b(i)},\qquad
P_G\restriction t_{i+1}=P_{H_i},\qquad
a(H_i)=t_i=\sup_{h<i}r_h,\\
\forall f:B\to B\qquad T_f^G\restriction t_{i+1}=T_f^{H_i}.
\end{gathered}\tag{2}
$$
其中 $b(i)<\kappa$，$j(b)(\kappa)=\beta$，$U_\kappa$ 几乎处处 $b(i)>i$。未定义位置补零。逐条理由如下。转移被检验的行集，在临界位置的前两个等式分别为 $C=\Lambda_B(G)$、$P_D\restriction C=P_G$。恒等秩的值在该处为 $M=\sup_{h<\kappa}r_h$，函数全称式在该处为 (1)。下标不等式由 $\beta>\kappa$ 给出。$U_\kappa$ 的定义只用 $j$ 对这一给定行集的值。

在低共尾端点的有效分解上，将第1至3节的全称定理对行条件在相同输入处转移，亦得
$$
P_{k(F)}\restriction j(C)=P_F,\qquad
\min(\mathcal B_{k(F)}\setminus(j(M)+1))=j(C).
$$
$F=E_z$，$k=j(J)$，$J=j\restriction V_L$ 在源公式中作集合参数。$k(F)$ 与 $j(F)$ 的底集不同。

## 5　贡献与边界

等号情形要求一个完备超滤子的全部投影和所有函数运算都能逐次延长，包括不允许的秩和函数。高共尾时投影序列在 $A$ 处分开，因为 $P_D(A)=D\ne G$。第4节给出的初段链向上增长，尚未形成下降。不能只因两商长不同就否认其中一个是另一个的真初段。
