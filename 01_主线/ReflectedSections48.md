# 第 48 轮　不能同时选代表的商已经出现在低秩

2026-12-29　[方向 AB](../work/48_directions.md) · [指定后继的可测性](SuccessorMeasure.md) · [比较秩反射](QuotientReflection.md) · [良序码下界](CardinalFloor48.md)

## 1　结论的强度

**已证的必要条件。** 在完整 $T_{\rm set}^j$ 上使用 ZF、含 $j$ 的分离替代、纯初等性与临界点。外部依赖为指定层存在所用的无界 almost supercompact 基数、[奇异 almost supercompact 后继的可测性](SuccessorMeasure.md)、纯集合论的[局部比较秩引理](../../large-cardinal-research/berkeley/No-Berkeley.md)及指定层反射。小域反射不使用该局部引理所在文章的反证假设。全篇不用 AC、DC、可数选择、商截面。截面只在假设其存在时导出矛盾。

给定 $\kappa\le b<\kappa_1$ 和 $D=U_b$。则存在一个 **$t<\eta$**，使 $t^\kappa/D$ 是良序，且不存在一张函数表与其每一个商类都相交并且由序数作索引。更准确地，可以要求
$$
\begin{gathered}
 t\text{ 为奇异初始序数},\quad \operatorname{cf}(t)=\kappa,\quad
 t^+\text{ 可测},\\
 t^+\le \operatorname{otp}(t^\kappa/D)<\eta,\qquad
 \text{不存在整个商的截面。} \tag{1}
\end{gathered}
$$
一张序数编号的表命中每个商类时，按首次命中取值就给出截面。禁止这一点不排除按不可良序的集合编号的命中表。也没有从 (1) 推出任意真初段或共尾子族都不能选代表。

下面给出两种反射。第一种实际上能把同一个 $t$ 同时用于所有 $D$，并避免使用比较秩。第二种适合含有某个具体 $D$ 的局部失败条件。

## 2　构造一个无选择的失败实例

从高于 $\kappa$ 和最小 rank Berkeley 基数的位置出发，沿 $\kappa$ 递归：在每一步取严格超过前面各项上确界及起始界的最小 almost supercompact 基数 $\lambda_i$。这是纯定义的最小序数递归，不选择任何见证嵌入。令 $\Lambda=\sup_{i<\kappa}\lambda_i$。临界点 $\kappa$ 正则（若有更短共尾列，取像后同一列须共尾于 $\kappa_1$），所以 $\operatorname{cf}(\Lambda)=\kappa<\Lambda$。任给 $a<\Lambda$ 和 $\nu>\Lambda$，用某个 $\lambda_i>a$ 的反射即得 $\Lambda$ 的反射。故 $\Lambda$ 是奇异的 almost supercompact 基数。由[指定后继 §1–5](SuccessorMeasure.md)对这个 $\Lambda$ 的一般证明，$\Lambda^+$ 可测。

只把下面的句子作为纯集合论断言使用：
$$
\exists t>\kappa\ \big(t\text{ 为初始序数},\ 
 \operatorname{cf}(t)=\kappa,\ t^+\text{ 可测}\big). \tag{2}
$$
不需要把“$\Lambda$ 是 almost supercompact”本身反射回低段。

## 3　只固定临界点序数就可反射

由 (2)，取充分高的极限高度 $\nu$ 使该句在 $V_\nu$ 成立，所需基数、共尾列、测度、全部子集与检验交列均在其中。用 $\eta$ 的 almost supercompact 性取 $e:V_{\bar\nu}\to V_\nu$，$\bar\nu<\eta$，$e(\kappa)=\kappa$。源段亦为极限高度。由纯初等性，$V_{\bar\nu}$ 也满足 (2)。在源段取单个见证 $t$。关于该 $t$ 的双射、共尾函数、后继基数、一个给定超滤子为 $t^+$ 完备且非主的检验都只需在 $t^+$ 以上有限秩的余量。源段声明的 $t^+$ 是真实后继基数，因为 $t$ 至声称的后继之间所有可能双射都在源段。于是
$$
\kappa<t<t^+<\eta,\qquad \operatorname{cf}(t)=\kappa,\qquad t^+\text{ 可测}.
$$
同理，对每个给定的 $a<\eta$，可以要求 $t>a$。只须在低于 $\eta$ 的一个序数中同时编码 $a,\kappa$，用[比较秩反射 §2](QuotientReflection.md)的配对和有限秩余量。也可对任一 $\eta_n>\kappa$ 用同一证明。

这一步仅固定 $\kappa$ **这个序数**。不需要 $e$ 逐点固定 $\kappa$，不必把 $j$ 或 $U_b$ 放进反射目标。

## 4　同一宽度在每个非主种子上的失败

给定上一节的 $t$，取一条严格递增共尾列 $\langle a_i:i<\kappa\rangle$ 到 $t$。为避免假设 $t$ 是极限基数，需要对任意 $a_i<t$ 都有 $|a_i|^+\le t$，这只用 $t$ 为初始序数。对任一 $\xi<t^+$，固定一份序型为 $\xi$ 的良序 $(A,\prec)$，$A\subseteq t$。对每个 $x\in A$ 令
$$
f_x(i)=\operatorname{otp}(\{z\in A\cap a_i:z\prec x\},\prec)<t.
$$
若 $x\prec y$，在 $x<a_i$ 的尾段上，$f_x(i)<f_y(i)$。因此对每个包含尾段、使 $t^\kappa/D$ 良序的超滤子 $D$ 都有
$$
t^+\le \operatorname{otp}(t^\kappa/D). \tag{3}
$$
对 $U_b$，商序经 $[f]\mapsto j(f)(b)$ 序嵌入 $j(t)<j(\eta)=\eta$。商良序的方式没有取一个截面。

若存在截面，由 (3) 得单射 $t^+\to t^\kappa\hookrightarrow\mathcal P(t)$，后一步用良序基数配对编码函数图。但给出 $t^+$ 上的非主 $t^+$ 完备超滤子后，逐一判定这列子集在每个 $\alpha<t$ 处的比特，取 $t$ 个测度大集之交，得该单射在一个大集上常值，矛盾。这就证明 (1)。这里既不需要知道 $D$ 的比较秩，也不要求 $t^+$ 是原列中的某个 $r_i$。

因为 $t<\eta<r_i$ 对所有 $i<\kappa$ 成立，$t^\kappa$ 是 $P=\prod_{i<\kappa}r_i$ 的子集，且映到 $P/D$ 的一个真初段。该初段是常值 $t$ 的秩以下的全部秩：某一函数只在 $D$ 大集内取值低于 $t$ 时，可把其余位置改成零。整个商的一张截面限制到相应初段后作此修改，就会给出被排除的截面。故
$$
\boxed{\ \text{对每个 }\kappa\le b<\kappa_1,\quad P/U_b\text{ 没有整个商的截面。}\ }
$$

同样的论证还可嵌入到**任一尾部**。给定单个 $f\in P$，$h\in t^\kappa$ 时逐点取 $f(i)+1+h(i)$。这些序数小于 $r_i$，因为都是基数小于 $r_i$ 的两个良序的和。逐坐标严格保序并保等，所得商像在 $q_b(f)$ 之后。若该尾部有截面，对相应秩取得的函数，逐坐标在编码区间内唯一反解 $h(i)$，区间外填零，就会得到 $t^\kappa/D$ 的截面。故没有任何整段尾部能取截面。这里只取一次 $f$，不存在按所有起点选择的需求。

## 5　补充的局部反射原理

若一个纯集合命题还要固定给定的 $U_b$，可按[比较秩反射 §§2–3](QuotientReflection.md)加一个低序数标记。$\kappa$ 是该文所需的封闭序数。$\kappa^\kappa/U_b$ 良序，比较秩小于 $\eta$，因 $\Theta(V_{\kappa+4})<\eta$。由该文的论证对充分高的任意极限目标高度取
$$
e:V_{\bar\nu}\to V_\nu,\qquad
\bar\nu<\eta,\quad e(\kappa)=\kappa,\quad e(U_b)=U_b,\quad
\{i<\kappa:e(i)=i\}\in U_b .
$$
例如给定一族商类 $\langle Q_x:x\in X\rangle$ 在源段中，若在目标段已经有一张对 $e\,''X$ 上对应像商类的代表表 $g$，则能从它拉回源表。对 $x\in X$，在固定坐标 $i$ 上把 $g(e(x))(i)$ 用 $e$ 的唯一逆像还原，不能还原的地方和未固定坐标填零，假定原函数取值为某个非零序数。在验证单个 $x$ 时，只为这一个 $Q_x$ 取一个 $f$。因 $g(e(x))$ 和 $e(f)$ 在 $U_b$ 大集上一致，而 $e(f)(i)=e(f(i))$ 在固定坐标上成立，反解函数就在 $Q_x$ 内。构造和验证分开，故没有选择 $x\mapsto f_x$。给定数据的反解图留在源段的有限秩余量内。

**边界。** 上述拉回从真实的小族代表表出发。目标段的命中表只保证每个商类与表的值域相交，不保证在该表中存在一个可良序的命中子族。第 4 节给出直接反例。即使任一尾部都不能整段取代表，也不等于任一共尾子序都不能取代表，不能把本篇结论误用于第 45 轮的共尾性反证。
