# 反例会在满足选择公理的内模型中分开两种超滤子乘积

第三十八轮　2026-12-28　[矩形判据](ClubRectangles.md) · [内模型宽度](InternalWidths.md) · [本轮总结](Round38Summary.md)

> **第四十二轮更新。** [整表定理](GlobalProjection.md)已证明原表外部全局成功，因而下述分离的前提不发生。对外部 $U_\xi$ 与 $\delta$ 上任一 $\delta$ 完备超滤子，笛卡尔积是超滤子。

## 1　精确命题

沿用[矩形判据](ClubRectangles.md)的 $\delta,\gamma,\xi,U,\vec C,C',R$。对任一 $T\subseteq\gamma\times\delta$，写 $T_a=\{z:(a,z)\in T\}$，$T^z=\{a:(a,z)\in T\}$。对超滤子 $U,W$ 称两种迭代次序**交换**，若

$$
\{a:T_a\in W\}\in U
\quad\Longleftrightarrow\quad
\{z:T^z\in U\}\in W
\tag{1}
$$

对所有 $T$ 成立。笛卡尔积滤子 $U\times W$ 则由所有 $A\times H$（$A\in U,H\in W$）生成。两种迭代乘积各自都是扩张它的超滤子。定义及问题见 [Goldberg，On products of ultrafilters，第 1–2 页](https://arxiv.org/pdf/2102.04677#page=2)。

**定理。** 若 $C'\notin\mathcal F_j$，则存在一个满足 ZFC 的内模型 $M$。在 $M$ 中有 $\gamma$ 上的可数完备非主超滤子 $U_0$ 和 $\delta$ 上的正规非主测度 $N_0$，它们满足 (1)，但其笛卡尔积不是超滤子。具体的分离关系就是原表的 $R$。此外，$U_0$ 的超幂在序数上固定 $\delta$。

因此该反例会在一个满足选择公理的模型内给出 [Goldberg 问题 1.6](https://arxiv.org/pdf/2102.04677#page=2) 的否定实例，而且一侧可以取正规测度。这里是**条件推论**。没有假设该问题在 ZFC 中已经得到肯定回答，也没有构造出反例。该文定理 1.7 的 GCH 假设不能在这里自动添加。

## 2　先在 $V$ 得到一侧的超滤子

令 $S=\{z<\delta:\operatorname{cf}(z)=\omega\}$，取滤子

$$
F=\{X\subseteq\delta:\exists E\subseteq\delta\text{ 闭无界}\quad E\cap S\subseteq X\}.
$$

由[上轮指定后继补证第 3–5 节](SuccessorMeasure.md)，在 $\mu=\eta$ 时有 $F$ 的一个原子 $P$，故

$$
W=\{X\subseteq\delta:\exists E\subseteq\delta\text{ 闭无界}\quad
P\cap S\cap E\subseteq X\}
$$

为包含所有尾段的 $\delta$ 完备超滤子。此处确实要用原子给出的具体表示，仅有一个任意的完备超滤子不够。

**固定性。** 取 $L$ 为 $j\restriction\delta$ 的非零极限闭合点集。它闭无界。在 $L\cap S$ 上，沿可数共尾列得到 $j(z)=z$，因而

$$
P\cap S\cap L=j(P)\cap S\cap L.
$$

$F$ 由固定的 $\delta,\omega$ 纯定义，$j(F)=F$。按上式，把任一见证闭无界集再交上 $L$ 即知 $j(W)=W$。而且 $W$ 包含 $\operatorname{Fix}_j(\delta)=\{z<\delta:j(z)=z\}$。不要求原子 $P$ 自身逐点固定。

## 3　交换对每个原序数索引都成立

固定任意 $T\subseteq\gamma\times\delta$。用 $j(W)=W$ 得

$$
\{a:T_a\in W\}\in U
\quad\Longleftrightarrow\quad
j(T)_\xi\in W.
$$

另一方面 $T^z\in U$ 当且仅当 $j(z)\in j(T)_\xi$。这和 $z\in j(T)_\xi$ 在 $W$ 的一个成员上等价，故 (1) 成立。只对纯集合公式取像，目标索引 $\xi$ 无须是像序数。$\square$

**推前仍交换。** 对给定 $p:\delta\to\delta$，把待检验的关系改成 $(a,z)\mapsto T(a,p(z))$，立即得 $U$ 与 $p_*W$ 交换。本篇以下只需在内模型里做这一操作。[局部矩形第 3 节](LocalRectangles.md)另证外部正规化。原来的 $W$ 未被预设为正规测度。

## 4　把反例放入内模型

取 $M=\operatorname{HOD}[U,W,R]$，三个参数按标签作为谓词使用。采用[相对 HOD 的谓词约定](https://arxiv.org/pdf/1106.1951#page=22)。也可加任意固定的集合参数作为额外谓词。这个内模型满足 ZFC，包含全部序数和 $R$，因为 $R$ 是序数对的集合。

这里的“作为谓词”只表示把该集合用于定义公式，不表示其每个成员都属于 $M$。实际可用的是相应的内模型限制，例如 $U_0=U\cap M$。若要把一个外部见证关系的逐项成员用于内部选择，还需证明在所需端点有内部非空截面，并在模型中将其统一收集。仅有谓词的可及性不足以保证内部非空。

$$
U_0=U\cap M\in M,\qquad W_0=W\cap M\in M .
$$

例如 $\mathcal P(\gamma)^M$ 是 $M$ 的集合，按谓词 $U$ 分离即可。也可从外面看，$U\cap M$ 由同一组谓词和序数定义，且其每个元素已经遗传可定义。这里没有要求 $U,W$ 的所有成员都进内模型。

$M$ 中 $U_0,W_0$ 是超滤子。给定 $M$ 中的短序列，取交的结果仍在 $M$，故 $U_0$ 至少 $\kappa$ 完备，$W_0$ 仍 $\delta$ 完备并含全部尾段。每个 $M$ 中的 $T$ 的行列都在 $M$，先按 $U_0$ 或 $W_0$ 求出的那一侧指标集也在 $M$，且恰为外部求出的集合。因此 (1) 对内模型的两个超滤子成立。若 $U_0$ 主，则 $U$ 含同一单点，取那一行立即给出矩形，故反例下 $U_0$ 非主。

**关于 $\delta$ 的超幂计算。** 令 $i_{U_0}$ 为 $M$ 内的超幂映射。在 $M$ 中，$i_{U_0}(\delta)$ 以下的所有序数恰由 $M$ 中的 $f:\gamma\to\delta$ 模 $U_0$ 表示。在 $V$ 中把每个这样的等价类送至 $j(f)(\xi)<\delta$，得到良定义的严格保序映射。故该良序的序型至多 $\delta$，常值函数又给出反向不等式。于是

$$
i_{U_0}(\delta)=\delta.
\tag{2}
$$

只比较两个良序。此处不要求整个外部 $j$ 限制到 $M$ 后映回 $M$，也未使用 $V$ 中任意无选择超积的初等性。

## 5　在 $M$ 中正规化并排除矩形

以下在 $M$ 中推理。$W_0$ 是 $\delta$ 上包含尾段的 $\delta$ 完备超滤子。在 $\delta\to\delta$ 的函数中取模 $W_0$ 严格超过所有常值函数的最小等价类，并取其一个代表 $p$。恒等函数保证候选非空，可数完备性及 $M$ 中的选择公理保证约化序良基。令 $N_0=p_*W_0$。它仍 $\delta$ 完备且包含所有尾段。

若 $q$ 在 $N_0$ 的一个成员上满足 $q(z)<z$，则 $q\circ p$ 模 $W_0$ 严格小于 $p$。按最小性它模 $W_0$ 有一个小于 $\delta$ 的常值上界。由完备性，其中一个值的纤维属于 $W_0$，所以 $q$ 模 $N_0$ 为常值。这证明正规性。特别地 $N_0$ 包含每个闭无界集。否则在某闭无界集的补集上取其前方的最后一个闭无界点，去掉有界初段后这个退缩函数的每条纤维都有界，矛盾。

由第 3 节的推前论证，$U_0,N_0$ 仍交换。$R$ 每行是闭无界集，这在两个宇宙中绝对。所以 $R$ 在两种迭代乘积中。若 $R$ 含一个 $A\times H$，$A\in U_0,H\in N_0$，则在 $V$ 中也有 $A\in U$ 且 $H$ 无界。由[矩形判据](ClubRectangles.md)会得到 $C'\in\mathcal F_j$。反过来，补关系也不能含矩形，因为每一行都与 $H$ 相交。因此笛卡尔积不决定 $R$。$\square$

**正规化的次序。** $N_0$ 是 $M$ 中的测度，本篇不需要 $N_0$ 测量 $V$ 中所有 $\delta$ 的子集。若反过来先在 $V$ 任取正规测度再取内模型限制，尚须另证它与 $U$ 交换。这里先用第 2 节的原子，再在 $M$ 内正规化，避免了这个假设。
