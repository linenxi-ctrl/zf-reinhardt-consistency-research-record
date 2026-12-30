# 任意底集上的相容局部表

第四十三轮　2026-12-28　[初段版](QuotientReflection.md) · [种子超滤子的分解](SeedDisintegration.md) · [本轮总结](Round43Summary.md)

## 1　一个纯 ZF 的推广

沿用[等价类拼合](QuotientReflection.md)关于不可数 almost supercompact 基数 $\eta$、无限封闭序数 $\mu<\eta$ 和超滤子 $W$ 的假设，$\mu^\mu/W$ 良序。此处不需要 $\eta^+$ 正则。对集合 $Z$ 令
$$
\mathcal I_\eta(Z)=\{Y\subseteq Z:\exists a<\eta\quad Y\hookrightarrow V_a\}.
$$
对 $Y\in\mathcal I_\eta(Z)$ 给出 $\mathcal P(Y)^\mu$ 中的一个模 $W$ 等价类 $x_Y$。限制 $Q|Y$ 意味着将每个 $Q(i)$ 与 $Y$ 相交。假设
$$
Y\subseteq Y'\quad\Longrightarrow\quad
\forall Q\in x_{Y'}\quad Q|Y\in x_Y
\tag{1}
$$
对所有可用的 $Y,Y'$ 成立。

**定理。** 有 $S:\mu\to\mathcal P(Z)$ 满足 $S|Y\in x_Y$ 对每个 $Y\in\mathcal I_\eta(Z)$ 成立。没有要求 $Z$ 可良序或有预定的秩上界。

## 2　让 $\eta$ 可以在目标段中读出

反设有某个 $Z,x$ 违反定理。取无限初始序数 $B>\eta$ 足够大，使 $Z,x$ 及有关的幂集、函数图、等价类、所有可能的全局表和检验 $\mathcal I_\eta(Z)$ 所需的图都属于 $V_B$。令 $\nu=B+\eta$。

在 $V_\nu$ 中，$B$ 是最大的无限初始序数，因为 $B\le\alpha<B+\eta$ 都有基数 $B$，且 $\nu$ 是极限高度。$\eta$ 是最小的序数 $t$，使得不存在本段内的序数 $s\ge B$ 满足 $\operatorname{otp}([B,s))=t$。事实上每个 $t<\eta$ 可取 $s=B+t$，任何本段内的 $s\ge B$ 又都有这种形式，且同构只增加有限秩。因而 $\eta$ 由纯集合公式无参数定义。这个定义只量化段内的序数，没有把 $\nu$ 当成段内元素。

按[初段版第 2–3 节](QuotientReflection.md)用同一低序数参数取
$$
e:V_{\bar\nu}\to V_\nu,\qquad \bar\nu<\eta,\qquad
e(\mu)=\mu,\quad e(W)=W,\quad F=\{i<\mu:e(i)=i\}\in W.
\tag{2}
$$
那两节关于比较秩的证明仅要求两端高度为极限并超过指定的低秩资料。这里仍全满足。令 $\bar\eta$ 为源段由上段公式读出的序数，故 $e(\bar\eta)=\eta$。

在源段取满足反例断言的 $\bar Z,\bar x$，其指标范围按 $\bar\eta$ 计算。令 $Z'=e(\bar Z), x'=e(\bar x)$，则在目标段 $x'$ 是以 $\mathcal I_\eta(Z')$ 编号的相容族。两段均为极限高度，对各自参数所需的全部子集、表格、图和等价类都只增加有限秩，故计算与外部相同。这里没有要求 $\bar\eta$ 在外部是 almost supercompact，也不要求 $Z'=Z$。

## 3　只取一张表就能拉回

令 $Y_*=e\,''\bar Z$。逆映射把 $Y_*$ 单射到 $\bar Z\subseteq V_{\bar\nu}$，而 $\bar\nu<\eta$，故 $Y_*\in\mathcal I_\eta(Z')$。这个集合和单射都在目标秩段内。取一张 $T\in x'_{Y_*}$，令
$$
S(i)=\{z\in\bar Z:e(z)\in T(i)\}\qquad(i<\mu).
\tag{3}
$$
因 $S$ 的秩只涉及 $\mu,\bar Z$ 加有限步，$S\in V_{\bar\nu}$。

固定 $Y\in\mathcal I_{\bar\eta}(\bar Z)$，在这一项取 $Q\in\bar x_Y$。有
$$
K=Y_*\cap e(Y)=e\,''Y\in\mathcal I_\eta(Z').
$$
等式来自 $e(z)\in e(Y)\iff z\in Y$。$e(Y)$ 本身也属指标范围，由初等性得到。由相容性，$T|K$ 与 $e(Q)|K$ 属于同一个类 $x'_K$。所以在一个 $W$ 成员上两张表在 $K$ 内相等。再与 $F$ 相交，对其中每个 $i$ 和所有 $z\in Y$ 同时有
$$
z\in S(i)\iff e(z)\in T(i)\iff e(z)\in e(Q)(i)
\iff e(z)\in e(Q(i))\iff z\in Q(i).
$$
于是 $S|Y\in\bar x_Y$。这个 $S$ 独立于 $Y$，与源段的无解判断矛盾。$\square$

论证的两个不同大小条件是 $\bar\nu<\eta$ 和 $Y\in\mathcal I_{\bar\eta}(\bar Z)$。前者足以把整个点像放入目标端的指标范围，后者只负责保证 $e(Y)$ 也可检验。没有使用 $e\,''Y=e(Y)$。

## 4　唯一性及其所用的额外输入

回到[指定层](SmallProjection.md)，其中 $\eta_n$ 共尾于 $\eta$。若 $S,T$ 是两张全局表但不同的行集 $A$ 属于 $W$，对每个 $i\in A$ 考虑非空对称差 $S(i)\triangle T(i)$。取 $\eta_n>\mu$，用 [Goldberg 推论 2.22](https://arxiv.org/pdf/2106.05916#page=11) 获得一张按 $V_{\eta_n}$ 子集编号且命中所有对称差的表，删去不在 $Z$ 内的输出。其值域 $Y$ 通过把每个输出送到其非空原像，单射进 $\mathcal P(V_{\eta_n})=V_{\eta_n+1}$，故属于 $\mathcal I_\eta(Z)$。于是 $S|Y,T|Y$ 在 $A$ 上无一相等，与同属 $x_Y$ 矛盾。

因此全局表模 $W$ 唯一。此处才用命中集。不能把部分满射直接倒转为单射，本段用的是不同输出有不同的整条纤维。
