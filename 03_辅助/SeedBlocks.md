# 从可数测试扩展到整段种子

[返回二分定理](../01_主线/TestChain.md) · 纸面推导 · 2026-12-27

沿用单图部分的 $\kappa,L,U_\eta,\beta_n,D_n,T_m$，本篇始终**附加 $T_0\ne\varnothing$**。本篇不用于两图结论。目标是刻画 $r=j(t)$ 在哪些位置固定由 $j$ 导出的超滤子。外部参数 $j$ 不在 $r$ 的初等性语言中。

记 $\mathscr U$ 为 $\kappa$ 上所有 $\kappa$ 完备超滤子，含主超滤子。定义
$$
K=\sup_{D\in\mathscr U}(\rho_\kappa(D)+1),\qquad
f(\eta)=\rho_\kappa(U_\eta),\qquad I_n=[\beta_n,\beta_{n+1}).
$$
$\kappa$ 完备指对长度小于 $\kappa$ 的序列取交封闭。不要把 $f$ 与函数商的序型混同。

**结论。** $\beta_n$ 严增共尾于 $K$。$f$ 在 $[\kappa,K)$ 严增，且 $f[I_n]\subseteq I_{n+1}$。对每个 $\eta\in I_n$，每个 $t\in T_0$，有
$$
\boxed{r(f(\eta))=f(\eta)\quad\Longleftrightarrow\quad
r(U_\eta)=U_\eta\quad\Longleftrightarrow\quad
r(\eta)=\eta\ \land\ r(\beta_{n+1})=\beta_{n+1}.}
$$
特别地，若 $m$ 是 $t$ 首次失败的位置，则对所有 $\beta_m\le\eta<K$ 都有 $r(U_\eta)\ne U_\eta$。更精确地，$m\ge1$ 时从 $\beta_{m-1}$ 起已经如此。因此对任意共尾 $C\subseteq[\kappa,K)$，测试族 $\{U_{f(\eta)}:\eta\in C\}$ 的每个有限子族都有候选通过，每个候选却都失败于 $C$ 的一整个尾段。这里用的是**秩作为新种子**，不声称 $r$ 移动 $K$ 以下所有充分大的序数。

## 1. 所需的秩事实和参数范围

前半部分取自[反证 24 §§2–3](../../large-cardinal-research/research-notes/obstructions/24-first-gap.zh-CN.md)和[反证 25 §§1–3](../../large-cardinal-research/research-notes/obstructions/25-canonical-regular-ladder.zh-CN.md)。原文设有很高的低临界点自图，这里说明为什么仅 $T_0\ne\varnothing$ 足够。后面不需要其正则性定理。

* 在 $\xi<\kappa$ 上，[主线 63](../../large-cardinal-research/research-notes/main/63-countable-test.zh-CN.md) 的 $\kappa$ 值函数商良序与第一轮用的所有小于 $\kappa$ 值域的商良序等价。由正则性每个函数有界，任何一个等价类以下的类均有同一有界值域中的代表（越界处改成零）。因此每个初段良序，整个线序良序。顶层定义相同，秩也相同。
* 每个 $U_\eta$ 都 $\kappa$ 完备。反过来每个 $D\in\mathscr U$ 都等于某个 $U_\eta$。把 $L$ 的点按 $U_\eta$ 分块，各块按最小点排序，块数小于 $L$，因为各型属 $V_{\kappa+2}$，$L$ 封闭。$j(D)$ 为 $L$ 完备超滤子，故选中一个块。对每个 $A\subseteq\kappa$，$j(A)$ 是块的并，且 $j(A)\in j(D)\iff A\in D$。因此该块的型就是 $D$。故 $\mathscr U$ 可良序，各函数商可由求值嵌入 $L$。$K$ 不超过整个比较秩的值域序型，小于 $\kappa$ 以上首个封闭序数。
* 写 $o(D)=\operatorname{otp}(\kappa^\kappa/D)$。有 $\rho_\kappa(D)\le o(D)$。理由是 [No-Berkeley 引理 2](../../large-cardinal-research/berkeley/No-Berkeley.md) 的临时秩 $r_D$ 在 $D$ 的全部前驱上严格保序，值落在 $o(D)$ 内，对前驱归纳即得。
* 固定 $t_*\in T_0$，取[尾列](../01_主线/TestChain.md) $s_i=t_*^i\cdot t_*$。因为 $\forall\alpha<\kappa$ 最终 $s_i(\alpha)=\alpha$ 是关于整个集合列的纯断言，沿 $j$ 搬运后，$r_i=j(s_i)$ 最终固定每个给定的 $\alpha<L$，临界点仍小于 $\kappa$。特别地，每个固定秩层 $\mathscr U_\xi$ 可取一个 $r_i$ 固定 $\kappa,\xi$。由移动引理它逐点固定此层且保持此层为集合。该层上的任一良序也被固定，因为它的底集没有新点。其序型至多为 $\operatorname{crit}(r_i)$，否则沿枚举搬运临界点位置会矛盾。故每层大小小于 $\kappa$。
* 对同一层中给定的 $D$，有一个 $A\in D$ 不属于同层其他任何超滤子。把非空差集 $D\setminus E$ 按长度小于 $\kappa$ 的序列排列。沿 $j$ 搬运后，$j$ 对 $D$ 各成员的逐点像组成的族同时命中所有像差集，可由 $D\subseteq V_{\kappa+1}$ 编号，$\kappa+1<L$。将“存在由某个 $V_\xi$ 的子集编号的命中族，$\xi$ 小于给定基数”拉回，即得 $\mathcal T\subseteq D$，由某个 $\xi<\kappa$ 的 $V_\xi$ 的子集编号。按每点属于哪些族成员把 $\kappa$ 分块，各型可编码在 $V_{\xi+1}$，按最小点排序后少于 $\kappa$ 块。$D$ 选中的块包含在每个族成员内，故 $A=\bigcap\mathcal T\in D$，且任何其他 $E$ 漏掉 $A$。空交取 $\kappa$。这沿用[主线 53 §2](../../large-cardinal-research/research-notes/main/53-down-to-p2.zh-CN.md)，避免了对差集逐个选择。

## 2. 从一个超滤子读取较低种子

对 $\kappa\le\eta<K$ 定义
$$
B_\eta=\{j(g)(\eta):g:\kappa\to V_\kappa\}.
$$
它对 $V_L$ 中用有限个内部参数作的唯一定义封闭。对每个固定公式在 $V_\kappa$ 逐点取唯一值，无唯一值时填空，再沿 $j$ 搬运。恒等函数给出 $\eta\in B_\eta$，其下不超过它的最大封闭序数为 $\kappa$，故 $\kappa\in B_\eta$。对 $x\subseteq V_\kappa$ 用 $\alpha\mapsto x\cap V_\alpha$，在 $\eta$ 处求像后与 $V_\kappa$ 相交，得 $V_{\kappa+1}\subseteq B_\eta$。

**初段性质。** 若 $\gamma\in B_\eta\cap K$，取不小于 $\gamma$ 的首个已实现的 $\mathscr U$ 秩。这个层在 $B_\eta$ 内，其每个成员均由一个隔离集唯一识别，故也都在 $B_\eta$ 内。任取其中一员 $D$。由于 $o(D)\ge\gamma$，对任一 $\zeta<\gamma$ 都有一个代表函数，其图属于 $V_{\kappa+1}$，由该函数和 $D$ 可以读出 $\zeta$。故 $B_\eta\cap K$ 向下封闭，特别是包含所有 $\zeta\le\eta$。

**对角排除。** $U_\eta\notin B_\eta$。否则取 $j(w)(\eta)=U_\eta$ 和 $j(g)(\eta)=\kappa$，其中 $g:\kappa\to\kappa$（非序数值改为零）。递归定义
$$
\alpha\in A\iff (A\cap\min(\alpha,g(\alpha)))\notin w(\alpha).
$$
沿 $j$ 搬运并在 $\eta$ 处求值，因 $j(A)\cap\kappa=A$，得 $\eta\in j(A)\iff A\notin U_\eta$，矛盾。隔离集论证于是给出 $f(\eta)\notin B_\eta$，故 $f(\eta)>\eta$。

**读取公式。** 函数商到 $B_\eta\cap\mathrm{Ord}$ 的求值映射是保序双射，满性由非序数值改零得到。在 $B_\eta$ 包含的序数初段上，该映射按序号恒等。特别地，对 $\zeta\le\eta$，取在 $U_\eta$ 商中序号为 $\zeta$ 的任意代表 $g$，则
$$
j(g)(\eta)=\zeta,\qquad g_* U_\eta=U_\zeta.
$$
这里 $g_*D=\{A\subseteq\kappa:g^{-1}[A]\in D\}$，只依赖等价类。将由 $D,\zeta$ 这样定义的超滤子写作 $\operatorname{push}(D,\zeta)$。该运算在 $V_L$ 中不提 $j$。恒等函数的商序号正是 $\eta$，所以从 $U_\eta$ 本身可以恢复 $\eta$。

## 3. 严增、共尾与反向读取

若 $\kappa\le\eta<\zeta<K$，第 2 节给出 $g_*U_\zeta=U_\eta$，且 $g(i)<i$ 在 $U_\zeta$ 几乎处处成立，因为其商序号严格小于恒等函数的序号。在这些 $i$ 上用集中于 $g(i)$ 的主超滤子作为求和项，故 $U_\eta\lhd U_\zeta$，从而 $f(\eta)<f(\zeta)$。已有 $\eta<f(\eta)<K$，所以 $\beta_n$ 严增且 $f[I_n]\subseteq I_{n+1}$。

若 $\theta=\sup_n\beta_n<K$，取第 1 节的一张 $r_i$ 固定 $\kappa,f(\theta)$，于是它固定 $U_\theta$。从 $\beta_0=\kappa$ 起交替施行
$$
D_n=\operatorname{push}(U_\theta,\beta_n),\qquad
\beta_{n+1}=\rho_\kappa(D_n).
$$
遂逐项固定所有 $\beta_n$，违反 $s_i$ 必有首次失败位置。因此 $\theta=K$。这个论证没有把整条外部序列自动当作任何一张图的固定参数。

还需验证 $\eta\in I_n$ 时 $\operatorname{push}(D_n,\eta)=U_\eta$，此处 $\eta$ 可以大于 $\beta_n$。为此重述[反证 25 §4](../../large-cardinal-research/research-notes/obstructions/25-canonical-regular-ladder.zh-CN.md)中首个遗漏的论证。令 $\sigma$ 为 $B_{\beta_n}$ 缺失的最小序数。第 2 节给出 $\beta_n<\sigma\le\beta_{n+1}$。以下对 $n$ 归纳证明等号。

写 $B=B_{\beta_n}$。每个 $W\in B$ 若在比较秩定义域中，则其全部前驱均在 $B$，因为规范化的求和见证列可编码为 $V_\kappa$ 的子集，求和由它与 $W$ 唯一定义。按比较关系归纳，$\rho_\kappa(W)\le\sigma$，而秩也在 $B$，故严格小于 $\sigma$。所以只需证明 $D_n$ 的全部前驱在 $B$。

当 $n=0$，$A\mapsto j(A)\cap\beta_0$ 就是 $\mathcal P(\kappa)$ 上的恒等函数，在 $B$ 内。当 $n>0$，已知上一层的首个遗漏是 $\beta_n$，而 $\rho_\kappa(D_{n-1})=\beta_n\in B$，故由隔离集得 $D_{n-1}\in B$。由上层已证的读取范围，在 $B$ 内可定义同一张表
$$
H(A)=j(A)\cap\beta_n
=\{\zeta<\beta_n:A\in\operatorname{push}(D_{n-1},\zeta)\}.
$$
两种情形都有 $H\in B$。任取由 $w$ 见证的前驱 $E\lhd D_n$。$w:\kappa\to V_\kappa$ 可在无效处填空，故 $j(w)(\beta_n)\in B$，且
$$
A\in E\iff H(A)\in j(w)(\beta_n).
$$
从而 $E\in B$。这给出 $\beta_{n+1}=\rho_\kappa(D_n)\le\sigma$，归纳完成。于是所需的反向读取成立。

## 4. 精确的不动条件

给定 $\eta\in I_n$。若 $r$ 固定 $f(\eta)$，则如[二分定理 §3](../01_主线/TestChain.md)所示，它固定 $\kappa$，由秩引理固定 $U_\eta$。反之，固定 $U_\eta$ 即固定其底集与秩。若固定 $U_\eta$，还可由恒等函数的商序号读出 $\eta$，并沿第 3 节的交替递归读至 $\beta_{n+1}$，因为对 $i\le n$ 有 $\beta_i\le\eta$。因此 $r$ 固定两者。

反过来，若固定 $\eta,\beta_{n+1}$，则固定 $D_n$，由刚证的反向读取
$U_\eta=\operatorname{push}(D_n,\eta)$，故固定 $U_\eta$。这证明了开头的等价式。由 $F_t\in U_{f(\eta)}\iff r(f(\eta))=f(\eta)$ 和有限初段结论，得到共尾测试族的断言。

**尚缺的条件。** 若能在 $T_0$ 中构造一张 $t$ 使 $j(t)$ 固定共尾多个 $f(\eta)$，就有矛盾。仅仅固定 $K$ 不够。事实上任何通过首关的 $t$ 都使 $r$ 固定 $\kappa$，从而固定由它定义的 $K$，但刚才证明了它不能固定 $f$ 值域的共尾部分。

## 5. 不要求高图来自 $j(t)$ 的版本

实际还可消去对高图来源的限制。令 $p:V_L\to V_L$ 初等且 $\operatorname{crit}(p)<\kappa$。则
$$
\{\eta\in[\kappa,K):p(f(\eta))=f(\eta)\}\text{ 在 }K\text{ 内有界。}
$$
若此集合无界，固定任一这样的值已经迫使 $p(\kappa)=\kappa$。第 4 节从固定 $f(\eta)$ 到固定 $U_\eta$ 再到固定 $\beta_{n+1}$ 的读取只用纯初等性。由于所涉 $n$ 无界，交替递归实际上给出 $p(D_i)=D_i$ 对所有 $i$ 成立。固定超滤子的对角论证便令 $p\restriction V_\kappa$ 通过全部测试，矛盾。这里没有把 $p$ 与 $j(p\restriction V_\kappa)$ 认同。

由此得到一个关于值域的限制。对任意 $t_*\in T_0$，令 $\lambda_*=\sup_i t_*^i(\operatorname{crit}(t_*))$。若 $B\subseteq K$ 在 $V_L$ 中由有限个序数和一个 $V_{\lambda_*}$ 参数唯一定义，且序型小于 $\lambda_*$，则
$$
B\cap f[[\kappa,K)]\text{ 在 }K\text{ 内有界。}
$$
取第 1 节充分晚的 $r_i$，使之固定序数参数，且临界点超过低参数的秩和 $B$ 的序型。于是 $r_i$ 逐点固定 $B$，由刚证结论 $f$ 落入 $B$ 的输入有界，再用 $f$ 严增即可。这里的定义范围限于 $V_L$，没有上推到全宇宙。
