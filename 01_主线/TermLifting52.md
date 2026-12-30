# 第52轮　短项良序与同时实现的精确判据

2026-12-29　[低秩层间映射](LayerMaps48.md) · [允许拉回](RegressiveBound50.md) · [完整初段](InitialSegment51.md) · [首个新投影](FirstProjection51.md)

## 1　为何考虑两个次序的函数商

本篇使用 $T_{\rm set}^j$ 和指定层，假设 $B=r_a$、$a<\kappa$，$G$ 为 P 的见证。记 $D=j(G),A=a(G),u=q_G(J_B)$。除最后的低共尾应用外不要求 $A=M$。由 P 有 $Q=j(C)$ 及 $p(j(C))=C$。只用带集合参数的纯初等性，$J_B=j\restriction B$。全篇不使用 AC、DC、可数选择、长商截面或一般超幂初等性。

对允许秩有严格递增的映射
$$
 I:\mathcal O\cap j(C)\longrightarrow C,\qquad I(q_D(g))=q_G(g\circ J_B)
$$
其中 $g$ 允许。现考察 $I$ 的值域是否覆盖 $u$ 以下的指定点。一个点模 $G$ 的代表在每个坐标都有短项表示。这不能直接给一张代表表。以下把缺的选择精确地改写为若干单射之间的关系。

## 2　单层的项和过渡

取 $Z_n=V_{\eta_n}$，$j(Z_n)=Z_n$。对序数 $X=B,C$，令
$$
 H_n(X)=\{j(f)(v): f:Z_n\to X,\ v\in Z_n\}.
$$
这里保留所有输出，$H_n(C)\subseteq j(C)$，不截到 $C$。与先前只取序数域的分层记号不同。两种分层在取并后得到相同的允许序数。$H_n(B)$ 包含 $j\,''B$，而 $j(B)=B$，故其序型为 $B$。$H_n(C)$ 包含 $j\,''C$，又在 $\mathcal O\cap j(C)$ 中，故序型为 $C$。记其递增枚举为 $e_n^X:X\to H_n(X)$，并令
$$
 \operatorname{rk}_n^X(f,v)=(e_n^X)^{-1}(j(f)(v)),\quad
 p_{nm}^X=(e_m^X)^{-1}\circ e_n^X\quad(n\le m),\quad
 h_n^X(x)=(e_n^X)^{-1}(j(x)).
$$

每个固定层的 $\operatorname{rk}_n^X,p_{nm}^X,h_n^X$ 均允许。比较 $(f,v),(g,w)$ 只用
$$
 (v,w)\in j(\{(a,b)\in Z_n\times Z_m:f(a)<g(b)\}),
$$
所需图 $j\restriction V_{\eta_m+\omega}$ 是一个 $V_\eta$ 参数。常值项算 $h_n^X$，等值项算过渡图，不必已知实际枚举 $e_n^X$。$H_n(X)$ 可按在 $Z_m$ 外补零的方式嵌入后层，这里精确地是将域由 $Z_n$ 扩大到 $Z_m$ 而在 $Z_m\setminus Z_n$ 补零。没有假设各实际枚举允许，亦未把全部低阶限制图的序列作为一个低参数。

## 3　把两个次序排成交换图

对 $r<C$，取 $\operatorname{rk}_n^C(b,v)=r$，其中 $b:Z_n\to C$。可以取得一张表 $(f_a:B\to B)_{a\in Z_n}$，使每个 $q_G(f_a)=b(a)$。事实上 $\operatorname{ran}b$ 为序数集，序型 $<\eta$，只须按该值域用一次[短行合并](RowQuotient49.md)，再按 $b$ 复用。令 $c_x(a)=f_a(x)$，并定义
$$
 i_n(r)=q_G(x\mapsto\operatorname{rk}_n^B(c_x,v)),\qquad
 \Psi_n(t)=T^G_{e_n^B}(t)\quad(t<C).
$$
$\Psi_n$ 严格递增。对上述给定见证，由纯求值和秩定义，
$$
\begin{aligned}
 \Psi_n(i_n(r))
 &= q_G(x\mapsto j(c_x)(v))\\
 &= q_G(j(\vec f)(v)\circ J_B)
 = I(j(b)(v))=I(e_n^C(r)).
\end{aligned}\tag{1}
$$
因为 $q_D(j(\vec f)(v))=j(b)(v)$。$\Psi_n$ 和右端严格递增，故 $i_n$ 单值、严格递增。由其仅用秩比较的原始定义，$i_n$ 本身允许。这里证明的是各次只需一张短表，不是 $r\mapsto\vec f$ 的选择。

进一步由 (1) 和实际枚举的过渡关系得
$$
 \Psi_m\circ T_{p_{nm}^B}^G=\Psi_n,\qquad
 T_{p_{nm}^B}^G\circ i_n=i_m\circ p_{nm}^C,\qquad
 i_n(h_n^C(t))=T_{h_n^B}^G(t)\quad(t<C).\tag{2}
$$
最后一式也可用一张秩为 $t$ 的函数构成常值表。$i_n$ 的输入用 $C$ 上的短项秩，输出为取 $B$ 上短项秩后再作 $G$ 商的秩。$i_n$ 的满性没有包含在 (1)、(2) 中。

## 4　哪些实际序数具有一致的短项表示

先有
$$
 \bigcup_{n<\omega}\operatorname{ran}\Psi_n=C .\tag{3}
$$
对单个 $t<C$，取 $q_G(f)=t$。因 $B<s$，各 $f(x)$ 在某个 $H_n(B)$ 中。按最小层号将 $B$ 分块，用 $G$ 完备性得一个共同层 $n$。在大集上取唯一的序数 $b(x)=(e_n^B)^{-1}(f(x))$，余处补零，故 $\Psi_n(q_G(b))=t$。这里可取的是一个**序数位置**，并未取实现该位置的一项。

设 $\Psi_n(w)=t$，则下列三条等价。

1. $t\in\operatorname{ran}I$。
2. 存在 $m\ge n$ 满足 $T_{p_{nm}^B}^G(w)\in\operatorname{ran}i_m$。
3. 对一张给定的 $q_G(f)=t$ 的代表，存在 $m\ge n$、$v\in Z_m$ 和一张 $c:B\to{}^{Z_m}B$，使
   $$
      f(x)=j(c(x))(v)\qquad(G\text{ 几乎处处的 }x).
   $$

由 (1) 的交换图和 $\bigcup_m H_m(C)=\mathcal O\cap j(C)$，取到原像的一层并升到至少 $n$ 即得 1 推 2，此处用 $\Psi_m$ 单射。反向同理。用 $i_m$ 的定义和 (1) 得 2 推 3。由 3 将 $c$ 转置成 $Z_m$ 张函数，取其各自模 $G$ 秩构成 $b$，再用 (1) 得 1。对模 $G$ 相等的另一张代表，3 中的表不变。

## 5　低共尾等号时第一个待判定点

对于任意 $t<u$，若 $\Psi_n(w)=t$，则
$$
 w<T_{h_n^B}^G(A)<s.\tag{4}
$$
第一式用 $\Psi_n(T_{h_n^B}^G(A))=q_G(J_B)=u$。第二式用 $A,B,G,h_n^B$ 允许，右端是小于 $C$ 的允许序数。于是 $w$ 有一张模 $G$ 的允许代表。由此，$u$ 下任何实际代表都可改成某个 $e_n^B\circ b$，其中 $b$ 允许。最后这个复合通常不能再当作允许函数。

另设 $A=M$。由 $I\restriction s=\mathrm{id}$ 及 $C$ 是 $\mathcal O$ 中首个不小于 $s$ 的点，
$$
 I(C)=s\quad\Longleftrightarrow\quad s\in\operatorname{ran} I.\tag{5}
$$
此处 $s<z\le u$。对 (3) 提供的任意 $\Psi_n(w)=s$，由 (4) 有 $w<s$，且 (5) 等价于第4节的 2、3。特别，若 $I(C)>s$，则存在 $n$ 和 $w<s$，使对所有 $m\ge n$ 都有
$$
             T_{p_{nm}^B}^G(w)\notin\operatorname{ran} i_m.\tag{6}
$$
而对每个 $w'<w$，因 $\Psi_n(w')<s$，总有某个 $m\ge n$ 使相应位置入像。对 $w$ 自身不能由各个 $w'$ 的结论直接推出。若 $I(C)=s$ 则[上一轮](FirstProjection51.md)的 $K=H$。尚未证明这个等号。

更一般地，对 $A=M$，$I$ 的值域覆盖 $u$ 以下的全段当且仅当每一层所有小于 $T_{h_n^B}^G(M)$ 的序数位置均在某一后层入像。此时 $I$ 在 $\mathcal O\cap j(M)$ 上必为 $p$，且 $u=p(j(M))$。只凭后一个序数等式不能倒推满性。以上判据将同时实现准确地定位在 (6)，没有从逐个坐标的存在得到所求表。
