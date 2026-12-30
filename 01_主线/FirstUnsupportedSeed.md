# 取首个无短支撑的索引，两种情形都得到正规测度

第四十三轮补充　2026-12-28　[底集长度二分](SupportThreshold.md) · [纤维分解](SeedDisintegration.md) · [本轮总结](Round43Summary.md)

> **第 44 轮更新。** [正则候选已排除](ShortSupportLift.md)。本文关于最小索引的结论应用于 $M$。它小于 $j(M)$，有别于排除证明中严格大于 $j(M)$ 的 $\sup j\,''r_\kappa$。

## 1　两个不同的最小值

沿用[短支撑二分](SupportThreshold.md)。先取最小底集长度 $\Gamma$，**再在该底集上取最小的无短支撑索引**
$$
s=\min(j(\Gamma)\setminus H),\qquad
H=\bigcup\{j(A):A\subseteq\Gamma,\ |A|<\eta\}.
$$
这里 $H$ 是集合，只用 $j$ 在 $\mathcal P(\Gamma)$ 上的限制。取 $U=U_s$，固定它的 $\pi:\Gamma\to\mu$、$W=\pi_*U$ 及分解 $D_i$。$W$ 几乎处处 $D_i$ 非主，集中于相应纤维，其允许非恒定投影的最小序数为 $c_i$。这是一个严格超过 $\delta$ 的可测基数，$D_i$ 为 $c_i$ 完备。例外位置统一填 $c_i=\Gamma$，记
$$
u=j(\pi)(s),\qquad C=j(\vec c)(u)\le j(\Gamma).
$$

**结论。** $s<C$，$\operatorname{cf}(s)\ge\delta$，且
$$
H\cap C=s.
\tag{1}
$$
$W$ 几乎所有 $D_i$ 均集中于初段 $c_i$，限制到该基数后是正规非主测度。特别地，奇异分支 $\Gamma=M$ 需要一列定义在不同可测基数上的正规测度，这些基数模 $W$ 共尾于 $M$。$C$ 是严格超过 $s$ 的首个正则基数，且可测。

## 2　先把每个因子限制到自己的基数

由 $\Gamma$ 的最小性，任意 $A\in U$ 都有 $|A|=\Gamma$。否则取较短的枚举 $g:\theta\to A$，在 $j(g)$ 中取 $s$ 的原像。它在 $\theta$ 上有短支撑，沿 $g$ 送回就与 $s$ 的定义矛盾。因此 $U$ 包含全部尾段，$s\ge\sup j\,''\Gamma\ge\Gamma$。

对 $W$ 大集上的每个 $i$，考虑所有 $f:\Gamma\to c_i$ 把 $D_i$ 推到含全部尾段的超滤子的见证。由[二分证明第 2 节](SupportThreshold.md)各集合非空。如该文第 5 节，用一次低秩命中表在每个纤维对**本纤维合格的输出**逐点取上确界，得 $p:\Gamma\to\Gamma$。在 $i=\pi(a)$ 有效时 $p(a)<c_i$，无效时填零。对每个有效 $i$，$p$ 模 $D_i$ 无界于 $c_i$。这里 $c_i\le\Gamma$，不要求有共同的严格上界。

于是 $j(p)(s)<C$，且 $j(p)(s)\notin H$。后一句因为任意 $|A|<\eta$ 的 $A\subseteq\Gamma$ 在每个 $c_i$ 内有界，$p^{-1}(A)$ 不属于有效的 $D_i$，故不属于 $U$。由 $s$ 最小，
$$
s\le j(p)(s)<C .
$$
把 $s<j(\vec c)(j(\pi)(s))$ 在种子处读回，得 $\{a:a<c_{\pi(a)}\}\in U$。由分解及纤维集中性，$\{i:c_i\in D_i\}\in W$，这里 $c_i$ 指所有小于它的序数组成的初段。以后均在这批有效位置上讨论。限制后的测度在 $c_i$ 上仍 $c_i$ 完备、非主，故包含全部尾段。

## 3　整段空隙及其左端共尾度

给定任一 $B\subseteq\Gamma$，$|B|\le\eta$。在有效位置令
$$
t_i=\sup\{z+1:z\in B\cap c_i\}<c_i
$$
并在例外处填零。由各因子在 $c_i$ 上含尾段，$\{a:t_{\pi(a)}<a\}\in U$。将界的定义取像，在 $u$ 处读出
$$
\sup\{y+1:y\in j(B)\cap C\}=j(\vec t)(u)<s .
\tag{2}
$$
用 $W$ 大集保证 $u$ 落在有效位置集的像内。取所有大小 $<\eta$ 的 $B$，推出 $H\cap C\subseteq s$。反向由 $s$ 的最小性。式 (1) 得证。

若 $\operatorname{cf}(s)<\delta$，取一条到 $s$ 的共尾列，长度可重排至 $\eta$。这里 $s$ 是极限序数，因为 $H$ 在 $j(\Gamma)$ 中对后继封闭，给一个短支撑中的所有元素取后继即可。对每个列值 $y<s$，所有满足 $y\in j(A)$ 且 $|A|<\eta$ 的 $A\subseteq\Gamma$ 组成非空集合。由[长度 $\eta$ 的两次命中引理](SmallProjection.md)取一张按 $V_\eta$ 子集编号的表命中各集合，删掉多余输出。

令 $B$ 为保留的全部 $A$ 的并。它有基数至多 $\eta$。确实给定一次表输入，再给一个小于 $\eta$ 的位置，按该输出 $A$ 的递增枚举读该位置即可。$|A|<\eta$ 保证 $\operatorname{otp}(A)<\eta$，配对输入仍在 $V_\eta$ 中。因此 $B$ 是 $V_\eta$ 的部分满射像，由 $\Theta(V_\eta)=\delta$，其序型小于 $\delta$。现在每个列值都在 $j(B)\cap C$ 中，与 (2) 矛盾。这里没有把 $j(B)$ 写成逐项像的并。

## 4　两支都得到正规性

由 $\operatorname{cf}(s)\ge\delta>\eta$ 和 $j(\eta)=\eta$，有 $\{a:\operatorname{cf}(a)>\eta\}\in U$，故对 $W$ 几乎所有 $i$，该集合也属 $D_i$。如果在一个 $I\in W$ 上限制后的测度不正规，则对每个 $i\in I$，存在函数 $f:c_i\to c_i$ 在非零点退缩且模 $D_i$ 无界。因为一个有界的退缩函数会由 $c_i$ 完备性在一个值上集中。可在原来非退缩的例外处补零。

如第 2 节取 $\eta_n>\mu$ 并用 $V_{\eta_n}$ 子集编号的表命中每个 $i\in I$ 的见证集。在 $i=\pi(a)\in I$、$a<c_i$ 且 $\operatorname{cf}(a)>\eta$ 处，令 $q(a)$ 是所有对该 $i$ 合格的保留函数在 $a$ 处的上确界，其他地方填零。因为 $\Theta(V_{\eta_n})<\eta$，该上确界小于 $a$。故 $j(q)(s)<s$。然而 $q$ 在 $I$ 上的每个 $D_i$ 下仍无界于 $c_i$，如第 2 节知 $j(q)(s)\notin H$，矛盾。正规性得证。

## 5　确定右端点

$C$ 可测，因为 $c_i$ 在 $W$ 几乎处处可测，且 $W=\{P\subseteq\mu:u\in j(P)\}$。这里用的是对给定序列的纯集合初等性。

若 $\Gamma=M$，由 (3) 的共尾性（见[二分第 5 节](SupportThreshold.md)）和奇异性，$c_i<M$ 几乎处处，故 $C<j(M)=\sup_{\alpha<j(\kappa)}r_\alpha$。区间 $(s,C)$ 中任何正则基数都将是某个 $r_\alpha$，$\alpha<j(\kappa)$。取短表 $\langle r_\alpha:\alpha<\kappa\rangle$，值域是 $\Gamma$ 的大小小于 $\eta$ 的子集。该像表包含上述正则基数，与 (1) 矛盾。

若 $\Gamma=r_\kappa$，每个 $s'<\sup j\,''\Gamma$ 都落在某个 $j(\theta)$ 内，$\theta<\Gamma$，故有短支撑。另一方面每个短支撑在正则的 $\Gamma$ 内有界，故 $s=\sup j\,''\Gamma$。此时 $C=j(\Gamma)$。对 $r_\alpha$（$\alpha<\kappa$）再用同一张短表，仍排除 $(s,C)$ 内的正则基数。两支中 $C$ 均为 $s$ 以上首个正则基数。

[相对 HOD 中的首个缺口](SeedHOD.md)进一步说明，这个索引在外部的共尾度严格小于自身，在指定相对 HOD 中却强不可达。

以上得到对**最小**索引的附加约束。没有从 $H\cap C=s$ 推出 $s$ 本身是正则基数，也没有得到在所有索引处同时选取分解的函数。
