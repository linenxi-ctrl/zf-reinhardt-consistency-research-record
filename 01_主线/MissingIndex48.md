# 第 48 轮　首个不能回读的下标与正则商子情形

2026-12-29　[方向 AD1](../work/48_directions.md) · [回读定理](SeedRecovery48.md) · [共尾度公式](CofinalitySpectrum48.md)

## 1　输入、选择和待检验分界

**已证的必要条件，未排除两个子情形。** 在完整 $T_{\rm set}^j$ 的指定层上，用含 $j$ 的分离替代、纯初等性、临界点及前文的首降和回读。ZF 中不加入 AC、DC、可数选择、商截面。第 4 节使用相对 HOD 的内部规范良序，只对相对 HOD 的判断有效。下文 $\Theta(X)$ 表示没有从 $X$ 的某个子集到它的满射的首个序数。

记 $\kappa_1=j(\kappa)$，$K_b=\{j(f)(b):f:\kappa\to\kappa\}$。有
$$
R<\chi_\beta<s<C=r_\beta,\qquad
\theta=\operatorname{cf}(\chi_\beta)=r_\gamma,\qquad \kappa\le\gamma<\beta .
$$
令 $l=\operatorname{otp}(K_\beta\cap\beta)$。由回读，$K_\beta\cap\beta=l$ 正好是一个初段。于是
$$
\chi_\beta=\theta\iff l=\gamma
\iff \gamma\notin K_\beta .
$$
若 $\theta<\chi_\beta$ 则 $\gamma<l$。以下对任意 $l<\beta$ 论证，特别适用于 $\chi_\beta=\theta$。若 $l=\beta$，则 $\theta<\chi_\beta$ 已经成立。

## 2　两个选择无关的大小限制

**结论。** 始终有
$$
\beta\le\Theta(\mathcal P(\kappa))<\kappa_1 .
\tag{1}
$$
若 $l<\beta$，则
$$
\kappa^+< l<\beta,\qquad
l<\Theta(\mathcal P(\kappa)),\qquad
\beta\text{ 与 }l\text{ 均为极限序数}. \tag{2}
$$
特别地，$\beta\le\kappa^++1$ 时不可能 $\chi_\beta=\theta$。更一般地，只要 $\beta$ 是后继，必有 $\gamma\in K_\beta$。

**证明。** 任取 $c<\beta$，回读给 $c\subseteq K_c$。因此 $\kappa^\kappa$ 的一个子集满射到 $c$，只需在 $j(f)(c)<c$ 时输出该值。实际函数可用 $\mathcal P(\kappa)$ 的元素编码，故 $c<\Theta(\mathcal P(\kappa))$。这里固定一次 $j$ 的限制图即可。对所有 $c<\beta$ 得 (1) 第一项，严格上界来自 $\kappa_1$ 的低秩界。同样对 $\beta$ 求值可满射到 $l$，得 $l<\Theta(\mathcal P(\kappa))$。不能把第一项擅自改为严格不等式。

回读给 $\kappa\in K_\beta$。每张 $\kappa$ 上或其子集上的良序码都可在同一个位置恢复。具体地，取 $a:\kappa\to\kappa$，$j(a)(\beta)=\kappa$，对单个码 $(A,\prec)$ 令
$$
f(i)=\operatorname{otp}(A\cap a(i),\prec).
$$
因 $a(i)<\kappa$ 且 $\kappa$ 为初始序数，该值 $<\kappa$。取像并在 $\beta$ 处求值，域和关系都限制到 $\kappa$，由 $\kappa$ 以下逐点固定，正好读回原序型。故 $\kappa^+\subseteq K_\beta$。另一方面 $\kappa^+<\kappa_1$，从 $\kappa$ 的纯定义可回读 $\kappa^+$ 本身，详见下节。由后继操作封闭，$l$ 不可能是后继。若 $\beta$ 是后继，其前驱在 $K_\beta$，初段性质迫使 $l=\beta$。$\square$

此外，对 $\kappa\le b<\kappa^+$ 有 $K_b=K_\kappa$。同一份码的证明给出 $b\in K_\kappa$，反过来取[统一投影](SeedRecovery48.md)式 (14) 得 $\kappa\in K_b$。也可将 (14) 中的上界改为 $i\mapsto |i|^+$，在 $\kappa$ 处取值为 $\kappa^+$，首次超过给定界的下标仍为 $\kappa$。两次复合给出相等。对 $\beta\le\kappa^+$ 的子情形，若含右端点，使用 $\kappa^+\in K_\kappa$ 即可。相互投影还可在大集上互逆，因为两次合成在种子处取回自身。

## 3　允许的序数定义和初段闭合

称一个给定集合在 $\beta$ 处可求值，是指它等于 $j(F)(\beta)$，其中 $F$ 是某张域为 $\kappa$ 的集合函数。此谓词只用于单次推导，不把含 $j$ 的它当作可转移公式。任何 $j(A)$ 可用常值函数；$\beta$ 用恒等函数；$K_\beta$ 的元素按定义可求值。若一个可求值对象是小于 $\kappa_1$ 的序数，源表可在非序数或超界位置补零，故它属于 $K_\beta$。

每个 $X\in V_{\kappa+1}$ 亦可求值，用
$$
F(i)=X\cap V_{a(i)}.
$$
在 $\beta$ 处得到 $j(X)\cap V_\kappa=X$。最后一步只用 $j$ 逐点固定 $V_\kappa$。后者由 $\kappa$ 以下按秩归纳得到，不能因此说 $j$ 也逐点固定 $V_{\kappa+1}$。

对有限多个可求值参数，任何由给定纯公式唯一决定的集合仍可求值。把给定的源表逐坐标代入公式，不唯一或不存在时补空集，按替代形成函数，再转移定义式即可。由此 $\kappa^+\in K_\beta$。任一 $t<l$ 与任一从 $t$ 到 $\beta$ 的可求值函数 $h$ 都满足
$$
h\,''t\subseteq l. \tag{3}
$$
更一般地，用 $V_{\kappa+1}$ 中任意元素作输入，输出若小于 $\beta$，也必小于 $l$。这说明当 $l<\beta$ 时，不能有用上述参数定义的、从 $V_{\kappa+1}$ 的子集到 $\beta$ 的满射。不能把各个 $j(A)$ 当作含有全部这些值的一张可求值的限制图。

**序数结构的检验。** 给定有限个可求值的 $\beta$ 上关系 $P_1,\ldots,P_n$。若 $l<\beta$，则
$$
(l,\in,P_1\restriction l,\ldots,P_n\restriction l)
\prec(\beta,\in,P_1,\ldots,P_n).
$$
多元关系限制到相应笛卡尔幂。任意有限个小于 $l$ 的参数可求值。若右侧存在见证，在集合结构中取序数最小的见证，即由闭合性得到它小于 $l$。这是逐公式的 Tarski–Vaught 检验。特别地，若 $X\subseteq\kappa$ 且 $l\in j(X)$，则 $j(X)\cap l$ 无界于 $l$。从每个 $t<l$ 起取 $j(X)\cap\beta$ 中严格较大的最小点即可。不能因不同 $X$ 各自如此就找出一个同时适用于所有 $X$ 的下标。

## 4　内部正则性与一个充分条件

设 $l<\beta$，固定任意有限个可求值的集合参数合成 $P$。则
$$
\operatorname{HOD}[P]\models\text{“}\beta\text{ 是正则基数”}. \tag{4}
$$
采用[相对 HOD 的谓词约定](SeedHOD.md)。若 $\beta$ 在该内模型中不是正则基数，则里面有一张从某个 $\alpha<\beta$ 到 $\beta$ 的共尾函数。取最小这样的 $\alpha$ 及规范良序下的首张函数。二者由 $P,\beta$ 在 $V$ 中唯一确定，因而可求值。于是 $\alpha<l$。由 (3)，整张函数的像在 $l$ 中，与共尾性冲突。这里也覆盖内部非初始序数的情形，因为内部的一张较短满射就是共尾函数。

反过来，若有任一允许的 $P$ 使该相对 HOD 计算 $\beta$ 不是正则基数，则 $l=\beta$，从而 $\theta<\chi_\beta$。若在 $V$ 中 $\beta$ 奇异，且能从单个 $V_{\kappa+1}$ 参数、像参数及 $\beta$ 定义其一条较短共尾函数，也有同一结论。单凭外部奇异性不能得出所需定义性。特别是不能把第 2 节的 $\Theta$ 不等式解读成一个已经给出的、可求值的满射。
