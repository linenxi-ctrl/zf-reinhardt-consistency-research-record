# 局部矩形的第二边候选族与选择宽度

第三十九轮　2026-12-28　[局部矩形](LocalRectangles.md) · [矩形判据](ClubRectangles.md) · [内部行数](InternalWidths.md)

## 1　先消去第一边的选择

沿用第三十八轮的关系
\[
R(a,z)\quad\Longleftrightarrow\quad z\in C_a,
\]
以及 $\gamma$ 上的超滤子 $U$。对每个非零极限序数 $\alpha$ 和 $H\subseteq\alpha$，定义
\[
A(H)=\{a<\gamma:H\subseteq C_a\cap\alpha\}.
\]
称 $H$ 在 $\alpha$ 处合格，记作 $\operatorname{Good}_\alpha(H)$，若 $H$ 在 $\alpha$ 中闭无界且 $A(H)\in U$。

若 $A\in U$、$A\times H\subseteq R$ 且 $H$ 在 $\alpha$ 中闭无界，则 $A\subseteq A(H)$，所以 $A(H)\in U$。反过来，$A(H)\times H\subseteq R$ 由定义立即成立。因此
\[
G(\alpha)\quad\Longleftrightarrow\quad
\exists H\subseteq\alpha\ \operatorname{Good}_\alpha(H).
\tag{1}
\]

这一步没有选取第一边。局部见证的真正选择自由度只剩下第二边 $H$。

## 2　候选规则的定义

令 $\delta$ 为正则不可数基数，$N$ 是 $\delta$ 上含全部尾段的正规 $\delta$-完备超滤子，且 $U,N$ 对[两种迭代次序](CommutingMeasures.md)交换，$S\in N$，且 $S$ 由非零极限序数组成。一个长度 $\theta$ 的第二边候选规则是一个序列
\[
\vec H=\langle H_i:i<\theta\rangle,
\qquad H_i(\alpha)\subseteq\alpha\quad(\alpha\in S).
\]
这里每个 $H_i$ 是已经给出的函数，不要求从局部存在性另行选择。令
\[
S_i=\{\alpha\in S:\operatorname{Good}_\alpha(H_i(\alpha))\}.
\]

若 $\bigcup_{i<\theta}S_i$ 包含 $S$，且 $\theta<\delta$，则存在一个 $i_*<\theta$ 使 $S_{i_*}\in N$。否则每个 $\delta\setminus S_i$ 都在 $N$ 中。由 $\delta$-完备性，
\[
S\cap\bigcap_{i<\theta}(\delta\setminus S_i)\in N,
\]
但该集合为空，矛盾。注意这里没有使用选择，只使用了已经良序的候选规则序列和超滤子的判定性。

## 3　任意序数长度都能拼合

**勘误。** 设各行 $C_a$ 在 $\delta$ 中闭。只要 $S'=\bigcup_{i<\theta}S_i\in N$，就存在 $A\in U$ 和闭无界 $E\subseteq\delta$ 使 $A\times E\subseteq R$。这里 $\theta$ 是任意序数。

对 $\alpha\in S'$ 取 $i(\alpha)=\min\{i:\alpha\in S_i\}$，令 $E_\alpha=H_{i(\alpha)}(\alpha)$，$A_\alpha=A(E_\alpha)$。这样得到一整列见证。[局部矩形第 1 节](LocalRectangles.md)中给定整列后的证明在 ZF 即成立。交换性保留第一边，正规性和尾段保证第二边无界，再由各行闭对第二边取闭包。原表情形由[矩形判据](ClubRectangles.md)得 $C'\in\mathcal F_j$。

所以若全局矩形失败，对任意预先给出的序数长规则库都有 $S\setminus S'\in N$。可变的最小下标产生一条规则，反过来一条规则本身就是一份库。这里的覆盖存在性与相应的同时选择等价。第 2 节的长度限制用于从原库中指定同一条成功规则。例子是每个端点只让编号等于自己的规则有效，单点都不属于 $N$。

## 4　允许一项低秩参数

若现有规则由 $\theta\times Y$ 编号，且 $\delta\not\hookrightarrow\mathcal P(Y)$，则第 3 节仍成立。给每个成功端点先取最小的有效序数下标，再记录这个下标下所有有效的 $y\in Y$ 组成的非空集合。按第一次出现的次序，这些集合少于 $\delta$ 种。由 $N$ 的完备性和超滤子判定性，有一个非空集合在某个 $N$ 成员上恒定。只从该集合取一次 $y$ 即得见证列。由[小投影第 1 节](SmallProjection.md)可取 $Y=V_\eta$。不能把各端点分别存在的编号当成已给出的规则函数。

[第四十一轮](ClubLocalReflection.md)排除了原表在外部几乎处处局部失败的分支。[第四十二轮](GlobalProjection.md)直接得到原表的全局矩形，反过来截短全局第二边就在其极限点集上给出一条规则。这里的条件论证和[第一边族的部分满射判据](FamilyWidth.md)仍可用于一般的闭行关系。
