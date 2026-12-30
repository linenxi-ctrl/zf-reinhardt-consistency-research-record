# 第61轮　有效行的移秩嵌入和两列的闭无界对齐

2026-12-29　[理论](../04_审计/ConsistencyCalibrationTheory.md) · [移秩基本式](ClubTransfer49.md) · [拉回](ProjectionIdentity50.md) · [完整初段](InitialSegment51.md) · [反射](Reflection60.md)

## 1　全秩复合与一向连续性

令 $G$ 为正则 $B>\delta$ 上的 $B$ 完备超滤子，$\Lambda_B(G)=C$ 是正则基数，$H$ 为 $C$ 上的 $C$ 完备超滤子，$D=R_G(H)$。采用前文的 $\sharp$ 和后接运算。按[第49轮](ClubTransfer49.md)有严格保序映射
$$
  m=m_{G,H}:\Lambda_B(D)\longrightarrow\Lambda_C(H),\qquad
                  m(q_D(f))=q_H(T_f^G).
$$
恒等秩送至恒等秩。对整个序数域都有
$$
 \boxed{\quad P_D(r)=R_G(P_H(m(r))),\qquad
                  m(r)<C\ \Longrightarrow\ P_D(r)=P_G(m(r)).\quad}\tag{1}
$$
只取一个 $q_D(f)=r$。任给 $X\subseteq B$，$X\in P_D(r)$ 等价于 $(f^{-1}[X])^\sharp_G\in H$。而此秩集恰为 $(T_f^G)^{-1}[X^\sharp_G]$。当 $m(r)<C$ 时，$P_H(m(r))$ 是 $m(r)$ 上的主测度，因为 $H$ 为 $C$ 完备。得 (1)。

若 $\nu=\operatorname{cf}(r)<\delta$ 且 $r$ 为非零极限，则
$$
             \operatorname{cf}(m(r))=\nu,\qquad m(r)=\sup m\,''r .\tag{2}
$$
取一份代表 $f$ 并用[短行合并](RowQuotient49.md)取得代表表 $f_i$，列秩严格递增共尾于 $r$。由[第60轮第2节](Reflection60.md)，在 $D$ 大集 $X$ 上，各列值严格递增共尾于 $f(x)$。当 $t\in X^\sharp_G$ 时，取任一 $q_G(g)=t$，在 $G$ 上将 $g$ 代入原表，得 $T_{f_i}^G(t)$ 严格递增共尾于 $T_f^G(t)$。共尾性对每一张较小代表逐点取最小越过下标，由完备性取大常值纤维。因 $X^\sharp_G\in H$，在 $H$ 上再做同一论证得 (2)。未断言反向。这里 $m$ 一般不由两个底集间的一张推前函数定义，不能直接使用[第57轮双向定理](FibreCofinality57.md)。

## 2　原行、目标与实际求值

用完整 $T_{\rm set}^j$ 的指定层，$J=j\restriction V_L,\ k=j(J)$。所有嵌入计算用有足够余量的固定极限高度，在初等性中只用带集合参数的纯公式。无 AC、DC、可数选择或长商截面。

设 $G$ 为 P 见证，$B=r_a,\ a<\kappa$，$A=a(G)$，$F=E_z$。此节先只加一个有效行条件
$$
                            j(G)=R_G(F).
$$
于是 $D=j(G)$，$m=m_{G,F}:j(C)\to j(C)$。该图由 $G,F,B$ 纯定义，有序数输入。令 $u=q_G(J\restriction B)$。有
$$
 \boxed{\quad u=z,\qquad m(j(z))=j(z),\qquad
                         L_z(m(t))=I(t)\quad(t\in\mathcal O\cap j(C)).\quad}\tag{3}
$$

**只用移秩等式推出移动秩等式。** 第50轮对所有 P 见证给 $u\ge z$，且 $k(G)=G$，$G$ 含 $k\restriction B$ 的固定点集。故对任意 $q_G(g)=v$，
$$
     T^G_{k\restriction B}(v)=q_G(k\circ g)=q_G(k(g))=k(v).
$$
中间的相等在 $G$ 大集上逐点验证。把 $q_G(J\restriction B)=u$ 取普通像，$q_{j(G)}(k\restriction B)=j(u)$。于是
$$
               m(j(u))=q_F(k\restriction C)=j(z)
$$
由第49轮的末点移秩。严格保序函数不减小序数，故 $j(u)\le j(z)$，得 $u=z$ 和固定性。反向若 $u=z$，由[第50轮源行等式](SourceTrace50.md)直接得 $j(G)=R_G(F)$。所以有效行上的两个附加等式对任意 P 见证其实等价。

**实际求值。** 对允许 $t<j(C)$，取允许 $f$ 使 $q_D(f)=t$。$T_f^G$ 允许，以其在 $F$ 的秩计算 $L_z$，得
$$
 L_z(m(t))=T_f^G(z)=T_f^G(u)=q_G(f\circ(J\restriction B))=I(t).
$$
此处没有把 $J$ 的限制图本身当作允许测试。

## 3　最早越过 $C$ 的位置

使用[第50轮](RegressiveBound50.md)和[第51轮](InitialSegment51.md)。设
$$
            b=\begin{cases}C,&A=M,\\ A,&A<M.\end{cases}
$$
则
$$
 \boxed{\quad m\restriction b=\mathrm{id}_b,\qquad m(b)\ge C,\qquad
                         m(j(A))=a(F).\quad}\tag{4}
$$

若 $t<A$，则 $I(t)=t$，且 $L_z(t)=t$，后者由允许常值函数和 $t<s$ 得到。式 (3) 及单射性给 $m(t)=t$。若 $A<M$，则 $j(A)=A$，所以 $m(A)=a(F)\ge C$。若 $A=M$，$I\restriction s$ 恒等，故 $m\restriction s$ 恒等。$m,C$ 都有序数输入，若在 $C$ 以下有最小不动性失败点，它必在 $\mathcal O\cap C=s$，矛盾。又 $m(C)\ge C$。最后一式只用恒等后接运算。

因此在高支，$m$ 在 $A$ 处把 $A<C$ 送到 $a(F)\ge C$。低支则 $m(j(M))=j(M)$，不得由 (4) 另推 $m(C)=C$。

## 4　低支的两种返回在一个闭无界集上一致

现在另假设 $a(G)=M$，由 (4) 或原分解对齐可得 $a(F)=j(M)$。具体地，(4) 给 $a(F)=m(j(M))\ge j(M)$，结合第50轮的一般端点界。反向若 $a(F)=j(M)$，在 $A<M$ 时 $j(A)=A<a(F)$，单凭这个不等式尚不矛盾。下节单独说明如何处理。

令 $(t_i:i\le\kappa)$ 枚举 $\mathcal B_G$，$H_i=P_G(t_i)$。$(w_i:i\le\kappa_1)$ 枚举 $\mathcal B_F$。由 (2) 和 (4)，$(m(j(\vec t)(i)):i\le\kappa_1)$ 严格递增、连续且末项 $j(M)$。连续性只需极限处的低共尾度。$(w_i)$ 也是同样的列。两个到同一序数的严格递增连续共尾列，域为相同的正则不可数基数，按相同下标取值相等的集合包含闭无界集。可取两个“在另一列首次严格越过”的下标函数的共同极限闭合点。因此在一个闭无界集上，
$$
                         m(j(\vec t)(i))=w_i .
$$
由[闭点列的实际求值对齐](LadderRanks49.md)，在一个闭无界集上 $L_z(w_i)=y_i$，$P_F(w_i)=E_{y_i}=U_i$。两者相交，得
$$
 \boxed{\quad j(\vec H)(i)=R_G(U_i),\qquad
                 I(j(\vec t)(i))=y_i\qquad\text{在一个闭无界集上}.\quad}\tag{5}
$$
前式用 (1)，后式用 (3) 及 $j(\vec t)(i)$ 为允许秩。第60轮低支的投影返回和移秩返回由此模非平稳集相同。没有断言在每个位置逐项相等。

## 5　两种有效性条件与高低同步

对任意 P 见证，$u=z\iff j(G)=R_G(F)$ 已在第2节证明。若再有 $a(F)=j(M)$ 且 $u=z$，取一份在 $F$ 大集上终止于输入的 $\kappa_1$ 长表。由此仅知 $a(F)$ 低，不能直接从 (2) 反向。要核实一个特定 $G$ 是否低，仍可用[第50轮左逆判据](ProjectionIdentity50.md)。对于 $z$ 的原始分解，已在外测度大集上由原判据同步。这里不声称上述两个附加等式单独已蕴含这一同步。

## 6　一般尾段的对齐

现在只假设端点。对每个 $y\ge z$ 令 $U=E_y$。由[第55轮](NormalRepetition55.md)，$L_y$ 将 $j(D_0)$ 严格保序地送入 $k(D_0)$，末项送到末项。因此存在严格递增 $\sigma_y:\kappa_2+1\to\kappa_2+1$ 满足
$$
                   L_y(j(\vec y)(i))=k(\vec y)(\sigma_y(i)).
$$
在每个非零极限下标，左边由[低共尾连续性](LadderRanks49.md)连续，因为该处 $j(\vec y)(i)$ 的共尾度为 $\operatorname{cf}(i)<\delta$。右边的原枚举也连续，故 $\sigma_y$ 连续。在 $\kappa_2$ 的一个闭无界集上 $\sigma_y(i)=i$。于是对同一组下标，
$$
          \boxed{\qquad R_{E_y}(j(\vec U)(i))=k(\vec U)(i).\qquad}\tag{6}
$$
$\vec U=(E_{y_i}:i\le\kappa_1)$。这里 $y$ 任取，上式的闭无界集可以依赖 $y$。对给定少于 $\kappa_2$ 个 $y$ 的表可同时要求，因为共同极限闭合点可用 $\sigma_y$ 本身给出。没有从全体 $y$ 的逐点结论取 $C$ 项交。
