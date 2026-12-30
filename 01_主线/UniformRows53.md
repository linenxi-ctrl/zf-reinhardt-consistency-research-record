# 第53轮　端点的共同分解及逐行正规极限

2026-12-29　[完整求值集](CommonHull53.md) · [原始行商](RowQuotient49.md) · [极限失去短支撑](LiftLimit49.md) · [小族分离](CanonicalLift48.md)

## 1　结果

设 $Q=j(C)$。沿用完整 $T_{\rm set}^j$ 指定层，不使用 AC、DC、可数选择、长商截面或含嵌入符号的初等性。**源行的测度可以在一个 $N$ 大集上统一指定。** 在下文构造的一份固定数据
$$
   \mu<\eta,\quad v<j(\mu),\quad W=\{A\subseteq\mu:v\in j(A)\},
   \quad (B_i,G_i)_{i<\mu}
$$
上，$W$ 几乎处处有 $B_i=r_{a_i}$、$a_i<\kappa$，$G_i$ 在 $B_i$ 上均匀且 $B_i$ 完备，$\Lambda_{B_i}(G_i)=C$。存在 $Y\in N$，对每个 $y\in Y$ 同时有
$$
\begin{aligned}
 G_{i,y}&=P_{G_i}(y),\\
 E_y&=j(\langle G_{i,y}:i<\mu\rangle)(v),\\
 U^y&=\sum_W \widetilde G_{i,y},\qquad
 \widehat U^y=(i\mapsto\widetilde G_{i,y})_*W . \tag{1}
\end{aligned}
$$
波浪号表示向 $M$ 延长，$U^y=\{X\subseteq M:y\in j(X)\}$。不合格行统一用零点主测度补齐，不在这些行使用 $P_{G_i}(y)$。还有
$$
\boxed{\qquad H_i=R_{G_i}(N)\ \text{为 } B_i\text{ 上正规非主测度}
                  \quad(W\text{ 几乎处处}),\qquad
           j(\vec H)(v)=N.\qquad}\tag{2}
$$
第49轮只在 $N$ 大集上固定了外种子和若干行秩等价类。这里固定的是实际的整张 $(i,y)\mapsto G_{i,y}$ 测度表。没有取得整张实现这些秩的函数表。

## 2　用同一个点给全部行定型

由[前篇](CommonHull53.md)取 $N$ 大集，其上 $J_y$、$L_y$、$P_{E_y}$ 与所有 $T_f^{E_y}$ 分别相同，$a(E_y)=j(y)$。可以再要求 $y>z$、$k(y)=y$、$\operatorname{cf}(y)=\theta$ 及 $q_y^0(\mathrm{id})=y$，后者来自[普通求值](RowQuotient49.md)。在此集合中**只取一个** $y_0$，再限制到 $y>y_0$，记大集为 $Y$。置 $U=E_{y_0}$。选择 $y_0$ 的一份原始分解，取其 $\mu,v,W$ 及有效行 $B_i,G_i$。故
$$
        j(\vec B)(v)=C,\quad j(\vec G)(v)=U,\quad
        j(\vec \Lambda)(v)=j(C),\quad j(\vec A)(v)=j(y_0).
$$
最后两个等式在同一 $W$ 大集上给 $\Lambda_{B_i}(G_i)=C$、$a(G_i)=y_0$。注意 $y_0$ 是此处外部选定的集合参数，不需要是允许参数。有效行还可要求 $\operatorname{Fix}_j(B_i)\in G_i$，且 $G_i$ 集中在 $S^{B_i}_{r_{h(i)}}$、$h(i)<a_i$，见[固定宽度读回](NormalTrace49.md)。同一有限交可保留原来的互斥纤维、宽度层和投向含全部闭无界集的 P 见证的性质。最后一项由 $E_{y_0}$ 对 $F=E_z$ 的投影读回。此处未假定 $G_i$ 自身含全部闭无界集。

对 $y\in Y$，按前篇同构类公式，
$$
                P_U(j(y))=E_y .
$$
直接对 $P_{G_i}(y)$ 的定义用普通 $j$ 取像，在 $v$ 检验得到 (1) 第二式。于是对任意 $X\subseteq M$，
$$
 \begin{aligned}
 \{i:X\in\widetilde G_{i,y}\}\in W
 &\iff j(X)\cap C\in E_y\\
 &\iff y\in j(X).
 \end{aligned}
$$
第二步用允许测试。由[唯一的短支撑提升](CanonicalLift48.md)得 (1) 的最后一项。没有对 $C$ 个 $y$ 分别选取一张分解。

**一个共同的有效行集。** 固定上段合格行集 $I\in W$。对每个 $i\in I$，$G_i=P_{G_i}(y_0)$。当 $y>y_0$ 时，$P_{G_i}(y)\simeq G_i$ 确实需要说明。这里 $G_i$ 不含全部闭无界集，不能直接套用其上方每个秩都给同构的定理。由 $P_U(j(y))\simeq U$ 对每个 $y\in Y$ 读回，
$$
       I_y=\{i\in I:P_{G_i}(y)\simeq G_i\}\in W.
$$
因为 $\mu<C$，按每个 $i$ 在 $N$ 中的唯一大真值取交，有一个 $N$ 大集 $Y'$，所有 $I_y$ 在其上相同，记为 $I'\in W$。可并入同一检验的还有 $a(G_{i,y})=y$、均匀性、宽度层、集中在 $\operatorname{Fix}_j(B_i)$ 及上段固定的高共尾度层。缩到 $I'$ 和 $Y'$ 以后各条同时成立。两个宽度相同且下标不同的 $G_i$ 因原有互斥纤维而不同，又因恒等秩都是 $y_0$，在同一宽度上必不同构。因此对应的 $G_{i,y}$ 也不同。宽度不同时由宽度层区分。必要时可对单个 $y$ 用小族分离得到互斥大块，未统一选择分离块。

## 3　正规极限的计算

定义 $H_i=R_{G_i}(N)$ 只用原来合格的 $\Lambda_{B_i}(G_i)=C$，并在余处补齐。按纯定义取像有
$$
      j(\vec H)(v)=R_U(j(N))=N
$$
后一项正是[前篇式 (5)](CommonHull53.md)。转移“是相应宽度上的正规非主完备测度”的行集定义，得 (2)。直接地，$H_i$ 也是 $N$ 按 $y$ 对 $G_{i,y}$ 的极限。于是对 $W$ 几乎所有 $i$，这个正规极限集中在 $S^{B_i}_{r_{h(i)}}$，故 $j(H_i)=H_i$。取像后 $\Lambda_C(N)<j(M)$，从而还可要求 $\Lambda_{B_i}(H_i)<M$。

由 $\{X\subseteq M:j(X)\cap C\in N\}=U^s$ 和 (2)，
$$
                   U^s=\sum_W\widetilde H_i,\qquad
                   \widehat U^s=(i\mapsto\widetilde H_i)_*W .\tag{3}
$$
这两项等式也可由 $N$ 的 $C$ 完备性逐个 $X$ 先固定 $\{i:X\in\widetilde G_{i,y}\}$ 再给 $W$ 判断。不能交换“先把测度取极限”和“先投到测度族再取极限”两种操作。[第49轮](LiftLimit49.md)证明后者的支撑至少为 $C$，这与 (3) 的短支撑无矛盾。

## 4　共同的普通求值集

在上面的共同大集上，每个 $U^y$ 的普通求值集也相同。给定一个 $y$，可对 $\widetilde G_{i,y}$ 单独使用短族分离，得到行号函数 $\pi_y$。在 $I'$ 上每一行的纤维集中性由构造得到，故 $j(\pi_y)(y)=v$，因为 $j(\vec G_y)(v)=E_y$ 且 $j(\pi_y)^{-1}\{v\}\cap C$ 是允许测试。限制无效行时要求 $\pi_y$ 在余处取 $\mu$ 内一个值。由短行合并及[行商公式](RowQuotient49.md)得
$$
 \Xi_y=C=\operatorname{otp}({}^{\mu}C/W),\qquad
 \ell_y^0=L_y\circ e_W,\qquad
 e_W(q_W(b))=j(b)(v)\quad(b:\mu\to C).
$$
两边映射定义域都是 $C$。因 $L_y=L_{y_0}$ 且 $W,v$ 相同，有 $\ell_y^0=\ell_{y_0}^0$，故 $L_y^0=L_{y_0}^0\in N$。这里 $e_W$ 只使用给定的一张 $b$，也未将 $W$ 的商截面当作数据。

## 5　实际贡献与余项

任取一个充分高的有效宽度，现可同时要求一只 $B$ 完备测度 $G$ 的类在 $N$ 大集的 $y$ 处重现，$a(P_G(y))=y$，$P_G(y)$ 都投向同一只 P 见证，并有 $R_G(N)$ 正规。投影秩不变由 $P_{P_G(y)}=P_G$ 给出。式 (2) 对两种端点子情形都成立。若要从正规性得到冲突，还需找到单个 $f:B\to B$ 使 $T_f^G(y)$ 在 $N$ 大集上退缩却不在某个 $<B$ 的常值上集中。已知的是每个 $y$ 处分别有这种退缩投影。这正是接下来的检验，不声称完成端点排除。
