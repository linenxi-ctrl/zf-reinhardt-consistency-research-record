# 一套时点能否同时用于整张表

> **第三十七轮更新。** [长交定理](LongIntersections.md)排除了独立给定的可数列在取交后遗漏实际记录的情形。下文关于覆盖的条件推论不再用作寻找这种反例的路线。

第三十四轮　2026-12-28　[单个成员](ClubSampling.md) · [由闭无界像生成的滤子](ImageClubFilter.md) · [本轮摘要](Round34Summary.md)

> **第三十五轮更新。** [全记录定理](AllRecords.md)证明第 1 节的 $\mathcal A$ 就是全部实际出现的记录，故其大小有界的分支已排除。以下第 3 节仍可用于独立给定的索引列。它的可数交若遗漏一份实际记录，就不可能有该种覆盖。第 2 节仍要求次数有界。

## 1　把任意长度的问题压到一列可数索引

沿用 $\mathsf{ZF}(j)$、指定的 $\delta=\eta^+$、$\vec\beta$ 及 $P(x)$。取任意序数 $\gamma>0$ 和一张 $\delta$ 上闭无界集表 $\vec C=\langle C_\xi:\xi<\gamma\rangle$，写 $C'_i=j(\vec C)(i)$。令

$$
\mathcal A=\{p\subseteq\omega\setminus\{0\}:p\text{ 有限，且对每个 }i<j(\gamma),
\ T_p\cap C'_i\text{ 共尾于 }\delta\},
$$

其中 $T_p=\{x<\delta:\operatorname{cf}(x)=\omega,\ P(x)=p\}$。

**若 $\mathcal A$ 的成员大小无界，** [有限集引理](ClubSampling.md)给出同一条从首项开始的子列，使每个 $C'_i$ 的每个尾段都有可数共尾度点实现每一种精确次数。对每个正整数 $n$，甚至可以预先指定一份原始记录 $p_n\in\mathcal A$，它在新分段下恰好命中 $n$ 个区间。零次由 $J\,''\delta$ 的闭包处理。给源表添加所有有限交后，若新表仍满足该条件，结论还可同时用于每个有限交。

**若 $\mathcal A$ 的成员大小有界，** 取自然数 $m$ 为界。对每个 $|p|>m$ 的有限 $p$，取使 $T_p\cap C'_i$ 有界的最小 $i$。按有限集的二进制编码依次列出这些 $i$，得 $s:\omega\to j(\gamma)$。所有例外初段的界可同时用一个 $\tau<\delta$ 压住。于是

$$
D_s=\bigcap_{k<\omega} C'_{s(k)},\qquad
x\in D_s\setminus(\tau+1),\ \operatorname{cf}(x)=\omega
\quad\Longrightarrow\quad N_{\vec\beta}(x)\leq m.
\tag{1}
$$

$D_s$ 闭无界，因为给定一列闭无界集后，每次可取所有下一点的上确界再加一，迭代可数次。这一步从有序的目标表中取最小索引，不用可数选择。

这是一个充分条件及其失败后果。仅凭 $\mathcal A$ 大小有界，还不能断言所有公共子列都失败。若连一条适用于全表的子列都不存在，则 (1) 必定发生。

## 2　失败时能从序列读出的信息

**结论甲。** (1) 给出一个由序列 $s$、序数和 $j$ 值域参数定义的函数，逐点严格超过 $J\restriction\delta$。

取 $D_s\setminus(\tau+1)$ 的连续递增枚举 $h$，令 $g(i)=h(\omega\cdot(i+1))$。令 $\Phi$ 为[有限次数的序型界](FiniteDepthBound.md)第 3 节的固定函数。则对每个 $\alpha<\delta$ 有

$$
J(\alpha)<g(\Phi(\alpha)).
\tag{2}
$$

否则 $g\,''(\Phi(\alpha)+1)$ 的序型是 $\Phi(\alpha)+1$，全部点均在 $J(\alpha)+1$ 内且次数至多为 $m$，违反该文 (4)。右边只用 $j(\vec C),s,\tau,\eta,\delta$ 即可定义，未将 $J$ 或采样序列作为计算输入。由[参数下界](WellorderedBounds.md)亦知，$s$ 本身不能由有限个序数、有限个像参数与一个 $V_\eta$ 参数定义。

$s$ 的各项都是序数，这并不保证整列只需有限个序数参数。也没有证明 (2) 右方等于某一列像成员的逐点上确界。

## 3　即使只要求覆盖索引也会受阻

**结论乙。** 若 (1) 成立，设 $\rho$ 为任意序数，$Y$ 的任何子集都不能满射到 $\delta$，并且给定源表

$$
e:\rho\times\delta\times Y\longrightarrow\gamma.
$$

则对任一 $v<j(\rho)$ 都有

$$
\operatorname{ran}(s)\nsubseteq
\{j(e)(v,\xi,u):\xi<\delta,\ u\in j(Y)\}.
\tag{3}
$$

**证明。** 对每个 $l<\rho$ 在源端作对角交

$$
E_l=\{\alpha<\delta:\forall\xi<\alpha\ \forall y\in Y\
                 \alpha\in C_{e(l,\xi,y)}\}.
$$

[对角交证明](ClubSampling.md)给出每个 $E_l$ 都闭无界，整张表由 $e$ 唯一确定。若 (3) 失败，对每个 $k$ 取最小可行列号 $\xi_k<\delta$，不用选 $u$。由正则性这些列号有共同上界。于是 $j(\vec E)(v)$ 的一个尾段包含在 $D_s$ 内。表 $\vec E$ 仍可良序，[任意长度的次数定理](FiniteDepthBound.md)给出 $j(\vec E)(v)$ 的每个尾段在可数共尾度点上次数无界，与 (1) 矛盾。$\square$

以 $Y=V_\eta$ 代入。即使只要求一张 $\delta$ 长的序数表覆盖 $\operatorname{ran}(s)$，这张表也不能由有限个序数、有限个像参数和一个 $u\in V_\eta$ 唯一定义。否则把像参数合成 $j(p)$，选足够长的序数 $\sigma$，用源端的 $p$、所有同长度的 $\sigma$ 内序数组和所有 $y\in V_\eta$ 按相同公式造表。无唯一合法输出时补零，序数组按字典序编号。取像后就违反 (3)。此推论限制的是覆盖表，不能从某个内模型含有一个集合直接推断它在内部有 $\delta$ 长的枚举。

## 4　哪些条件已经足够

* 如果每个 $s:\omega\to j(\gamma)$ 都能被 (3) 中某张表的某一行覆盖，则 $\mathcal A$ 的成员大小无界。这里允许每列 $s$ 使用不同的 $e,\rho,Y,v$。因此只需处理序数覆盖，甚至不必把可数序列本身编码出来。
* 如果每个 $C'_i$ 都属于 $\mathcal F_j$，则所有实际出现的可数共尾度记录都属于 $\mathcal A$，原采样本身就够用。[像滤子定理](ImageClubFilter.md)已把这个结论推到 $\gamma<\Lambda=\aleph_{\zeta+\operatorname{crit}(j)}$，其中 $\delta=\aleph_\zeta$。
* 若 (1) 发生，至少有一个 $C'_{s(k)}$ 不在 $\mathcal F_j$，否则由滤子的可数交封闭性得到矛盾。但单独这个成员仍有无界次数。不能将交集的界套在该成员上。

## 5　首个未覆盖长度上须有无限多个新索引

若 (1) 成立，可从序列中删掉所有满足 $C'_{s(k)}\in\mathcal F_j$ 的项。确切地说，这部分的交属于 $\mathcal F_j$，所以包含某个 $j(B)$ 的尾段。若余下只有有限多个不同索引，把它们对应的成员与 $j(B)$ 相交。这个交集属于一张可良序源表的像，源表列出 $B$ 与所有有限个 $C_i$ 的交。其尾段包含在 $D_s$ 内，违反任意长度的次数定理。

所以余下必有无限多个不同索引。用首次出现次序重新列出，并把源表逐项改为 $B\cap C_i$，新交集仍满足 (1)，必要时增大 $\tau$。这些新成员依然不属于 $\mathcal F_j$，因为它们分别包含在原来不属于该滤子的成员内。因此第 3 节的覆盖障碍也适用于删减后的序列。

特别地，若 $\gamma=\Lambda$，所有留下的索引都至少为 $\Lambda$，否则用低于 $\Lambda$ 的固定基数截短即可。还存在同一个 $\nu$ 满足

$$
\kappa<\nu<j(\kappa),\qquad
\operatorname{ran}(s_{\rm new})\subseteq[\Lambda,\aleph_{\zeta+\nu}).
$$

这是因为 $\kappa$ 正则不可数，故 $j(\kappa)$ 也正则不可数。前者可由临界点定义直接验证，若有长度小于 $\kappa$ 的共尾列，取像会使同一组低于 $\kappa$ 的值共尾于 $j(\kappa)$。对各索引取最小可行层号再取一个严格更大的共同层号即可。

下一项检验可从首个未覆盖的长度 $\Lambda$ 开始，核查第 4 节第一条的覆盖是否成立。要留意新索引本身可能高于所有像索引。对 $\Lambda$ 有 $\sup j\,''\Lambda=\Lambda<j(\Lambda)$，纯粹截短源表不再处理那段索引。
