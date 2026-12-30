# 第51轮　下一投影与正规极限的严格二分

2026-12-29　[完整初段](InitialSegment51.md) · [投影顺序](ProjectionOrder49.md) · [源行移秩](SourceTrace50.md)

## 1　两只待比较的测度

沿用 $T_{\rm set}^j$ 的指定层，设 $B=r_a$、$a<\kappa$，$G$ 为 P 见证，**本篇假设 $a(G)=M$**。写 $D=j(G)$、$N=E_s$。用
$$
 K=P_D(C),\qquad H=R_G(N),\qquad v=I(C),\qquad u=q_G(J_B).
$$
$I(q_D(g))=q_G(g\circ J_B)$ 用允许的 $g$ 定义。因 $I\restriction s=\mathrm{id}$，$I(j(M))=u$，且 $C<j(M)$，有 $s\le v<u$。$K,H$ 均含 $B$ 的全部闭无界集，分别由[初段定理](InitialSegment51.md)及[闭无界集移秩](ClubTransfer49.md)得到。两者均有序数输入。$K$ 用 $D,C$ 即可定义，$H$ 用 $G,N$ 定义。

对任意允许 $X\subseteq B$，取一张允许 $g$ 使 $q_D(g)=C$。允许测试的拉回和点判据给出
$$
 X\in K\iff v\in X^\sharp_G,\qquad X\in H\iff s\in X^\sharp_G .
$$
因此允许分离给
$$
\boxed{\quad K=R_G(E_v),\qquad v=s\ \Longrightarrow\ K=H.\quad}\tag{1}
$$
$E_v$ 自身有序数输入。未据此把 $v$ 断为 $D_0$ 的成员，也未使用 (1) 的逆向。若 $u=z$，则 $v<z$，$K$ 的移秩上界为 $\Lambda(E_v)<Q$。另一界是 $\Lambda_B(K)\le j(M)$，因 $C<a(D)$。事实上 $k(K)=K$，因为 $k(D)=j^2(G)$，且 $P_{j^2(G)}\restriction j(C)=P_D$、$k(C)=C$。故 $\Lambda_B(K)<j(M)$，等号会与 $k(j(M))>j(M)$ 冲突。$k(H)=H$ 由 $k(G)=G$ 和 $k(N)=N$ 得知。端点中 $s<z$ 且 $\Lambda(N)<j(M)$，于是 $\Lambda_B(H)<j(M)$。

## 2　对相同底集上两个实例的统一比较

对 $U=K,H$ 分别有
$$
\boxed{\qquad a(U)<M\quad\text{或}\quad a(U)=C,\qquad
              \operatorname{cf}(a(U))\ge\delta .\qquad}\tag{2}
$$
后者 $a(U)=C$ 等价于 $U$ 有函数投影到 $G$，也等价于 $P_U\restriction C=P_G$。这时还有 $T_f^U\restriction C=T_f^G$ 对每个 $f:B\to B$ 成立。

**构造比较映射。** 对 $r<a(U)$ 只取一张函数 $f$ 使 $q_U(f)=r$。它模 $U$ 退缩。构造严格保序映射 $\pi_U:a(U)\to C$，分以下两种。

* $U=K$ 时置 $\pi_K(r)=T_f^D(C)$，这是由 $P_D(C)=K$ 得到的投影嵌入在退缩秩上的限制。其值严格小于 $C$。
* $U=H$ 时，$T_f^G(t)<t$ 在 $N$ 大集成立。用正规性取唯一的 $N$ 大常值 $\pi_H(r)$。同秩或较小秩的判定按移秩比较集完成。

这两个定义均不依赖代表。由初段定理和复合推前，或由正规极限的大集计算，对两个 $U$ 均有
$$
   P_U(r)=P_G(\pi_U(r)).\tag{3}
$$
并且一旦 $\pi_U(r)=w$，任取 $h:B\to B$，都有
$$
 q_U(h\circ f)<a(U),\qquad
 \pi_U(q_U(h\circ f))=T_h^G(w).\tag{4}
$$
对 $K$，这是 $T_h^D(w)=T_h^G(w)<C$。对 $H$，$N$ 几乎处处的 $t$ 满足 $T^G_{h\circ f}(t)=T_h^G(w)<t$，由尾段与原有大集相交即可。式 (4) 的第一项不能仅从 $f$ 退缩逐点推得。

**是否覆盖整个 $C$。** 若某个 $w\in\operatorname{ran}\pi_U$ 满足 $w\ge M$，则 $\{T_h^G(w):h:B\to B\}=C$。理由是 $G$ 含闭无界集，秩至少 $a(G)$ 的任一代表在一个大集上单射，有偏逆。由 (4)，$\pi_U$ 满射到 $C$，故为恒等序同构。得 $a(U)=C$ 及所述全部初段等式。否则 $a(U)\le M$。反过来，若 $U$ 有函数投影到 $G$，其秩必须 $<a(U)$，否则[投影顺序第3节](ProjectionOrder49.md)给 $\Lambda_B(U)=C$，且为含闭无界集的推前时秩只能是 $a(U)$，即 $U=G$。下面证明 $\operatorname{cf}(a(U))\ge\delta$，故 $U=G$ 不可能。设该秩为 $r<a(U)$，由 (3)，$P_G(\pi_U(r))=G$，故 $\pi_U(r)=M$。这给出满射。若 $P_U\restriction C=P_G$，则直接在 $M$ 处得到投影。

**排除低共尾。** 因 $U$ 含全部闭无界集，$a(U)$ 为非零极限。反设其共尾度 $\nu<\delta$，按[短行判据](../04_审计/第48与49轮独立复核/04_下游逐篇复核.md)取一张长 $\nu$ 的函数表 $(f_i)$，在 $U$ 大集上的每个 $x$ 处严格递增共尾于 $x$。此处用至多 $\eta$ 行合并，未从每个 $x$ 的共尾列逐点选择。

对 $K$，只取 $q_D(g)=C$ 的一份代表。$\langle f_i(g(x)):i<\nu\rangle$ 在 $D$ 大集共尾于 $g(x)$。同一判据给 $\operatorname{cf}(C)=\nu$，矛盾。对 $H$，设 $X$ 为上表在 $x$ 处合格的集合。$X^\sharp_G\in N$，取其中一个同时满足 $\operatorname{cf}(t)=\theta\ge\delta$ 的 $t$，因 $N=E_s$ 集中在此层。对一份 $q_G(g)=t$ 的代表，代入 $f_i\circ g$ 给 $\operatorname{cf}(t)=\nu$，仍矛盾。于是 $a(U)$ 不能等于共尾度为 $\kappa$ 的 $M$。这完成 (2) 和等价刻画。小侧另有 $j(a(U))=a(U)$，由[退缩上界](RegressiveBound50.md)和固定共尾度在 $M$ 下的判别。

## 3　两个实际序数的检验

对 $K$ 用 $w=v$，对 $H$ 用 $w=s$。有
$$
 a(U)=C\quad\Longleftrightarrow\quad
 \exists f:B\to B\ \text{允许}\quad T_f^G(w)=M .\tag{5}
$$
在大侧取一份 $q_U(f)=M$ 的允许代表。对 $K$，$T_f^D(C)=M$，用 $I$ 的复合性质与 $I(M)=M$ 即得目标。对 $H$，在 $N$ 大集上 $T_f^G(t)=M$，该测试允许，故可在 $s$ 判断。反过来，$K$ 情形的 $T_f^D(C)$ 允许，$I$ 在此值上取 $M$，由单射得该值为 $M$。$H$ 情形把允许等式按 $N$ 点判据转回。两种情形均得 $\pi_U$ 的值域含 $M$。

因此下一点是否保留整段前商可通过一张允许函数判断。第49轮正规极限的 $a(H)\le a(G)$ 一侧在此严格改进为 $a(H)<M$。这仍是条件二分，未排除任一侧。全篇未用 AC、DC、可数选择、商截面、任意集合函数商的初等性，也未把 $I$ 作为允许参数。
