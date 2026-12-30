# Reinhardt 下的有限测试与首个失败位置

第二轮工作稿 · 2026-12-27 · [第一轮问题](../README.md) · [秩区间分析](../03_辅助/SeedBlocks.md) · [Lean 抽象检查](../05_Lean形式化/TestChain.lean)

工作于 $\mathsf{ZF}(j)$，允许带 $j$ 的分离和替代。非平凡 $j:V\to V$ 的初等性只用于纯集合语言。不用 AC 或 DC。以下是纸面推论，**没有证明这个理论矛盾**，未作优先权判断。

## 1. 回答第一轮第 5 节

设 $\kappa=\operatorname{crit}(j)$，$L=j(\kappa)$。保留第一轮的原始递归

$$
U_\eta=\{A\subseteq\kappa:\eta\in j(A)\},\quad
\beta_0=\kappa,\quad D_n=U_{\beta_n},\quad \beta_{n+1}=\rho_\kappa(D_n).
$$

$\rho$ 用 [No-Berkeley §3](../../large-cardinal-research/berkeley/No-Berkeley.md) 的比较秩。$T_0$ 为 $V_\kappa$ 上有临界点的初等自嵌入集。写 $F_t=\{\xi<\kappa:t(\xi)=\xi\}$，$P_n(t)$ 表示 $F_t\in D_n$，$T_m$ 要求 $P_i$ 对 $i<m$ 成立。编号从 0 开始。

**二分定理。** 要么 $T_0$ 为空，要么以下结论同时成立。

1. 每个 $T_m$ 非空，且 $T_{m+1}=\{t\in T_0:P_m(t)\}$。每张图通过的指标集恰是有限初段。任取无穷多项已能排除全部候选。
2. 每个 $m<\omega$ 都是某张图的首个失败位置。$c_m=\min\{\operatorname{crit}(t):t\in T_m\}$ 严格递增，所有达到 $c_m$ 的图都恰好通过前 $m$ 项。
3. 对每个 $t\in T_0$，$\sup_m c_m\le\lambda_t=\sup_i t^i(\operatorname{crit}(t))<\kappa$。任给有限多个 $\kappa$ 上的可数完备超滤子，即便不在原列表里，也有同一张图的不动点集属于它们全部。

因此 $T_1=\varnothing$ 等价于 $T_0=\varnothing$。这里未断定 Reinhardt 强制哪一支。第 5 节换到有实际见证的高度，给出无须另设 $T_0\ne\varnothing$ 的版本。

## 2. 从一张候选得到所有有限阶段

$\kappa$ 正则，因为若 $f:\mu\to\kappa$ 共尾且 $\mu<\kappa$，则 $j(f)$ 的所有值都不变，却需在 $L$ 共尾。第一轮已说明 $\kappa,L$ 均封闭。这里封闭指无限极限序数 $a$，没有任何 $\xi<a$ 的 $V_\xi$ 的子集可满射到 $a$。

固定任一 $t\in T_0$。令 $t^i$ 表示普通复合，构造另一列图

$$
s_i=t^i\cdot t=\bigcup_{\xi<\kappa}t^i(t\restriction V_\xi).
$$

每个限制图在 $V_\kappa$ 内，取像后相容，定义域共尾。对每个固定的纯公式 $\varphi$，其在 $V_\kappa$ 为真的 $V_\xi$ 参数元组集合在 $V_\kappa$ 中由 $\xi$ 定义。将 $t\restriction V_\xi$ 在该集合和 $t(\xi)$ 处相应集合之间保真、反映真的断言沿 $t^i$ 搬运，再取并，得 $s_i$ 初等。搬运首次移动点得 $\operatorname{crit}(s_i)=t^i(\operatorname{crit}(t))$。可对照[主线 83 §1](../../large-cardinal-research/research-notes/main/83-synchronous-tails.zh-CN.md)。

对任何 $\alpha<\kappa$，取 $\alpha<\gamma<\kappa$ 使 $\gamma$ 为 $t$ 固定的极限序数。可从 $\alpha+1$ 反复取像再加一，取可数上确界，用正则性和 $t$ 对可数递增列的连续性。于是
$s_i\restriction V_\gamma=t^i(t\restriction V_\gamma)$。这一整列属于 $V_\kappa$，沿 $t$ 取像变成删去首项的尾列。若 $\gamma$ 以下有被无穷多项移动的序数，最小者由此列定义，删去首项不改变它，故被 $t$ 固定。由第零项固定它，再沿 $t$ 搬运可知每项均固定它，矛盾。这样只用了 $t$ 在其定义域内的取像。

于是 $\kappa=\bigcup_N\bigcap_{i\ge N}F_{s_i}$。每个可数完备超滤子必含一个这样的尾交，否则可数个补集的交为空。给定有限批，取各自最小 $N$ 的最大值即可。每个 $U_\eta$ 都可数完备，因为 $j$ 固定 $\omega$。所以每个有限阶段都有见证，而且可从同一条明确的尾列得到。$c_m$ 不大于该见证的临界点，得第 1 节第 3 项。

## 3. 为什么只检查最后一项就够了

令 $a$ 为 $\kappa$ 以上第一个封闭序数，允许 $a=L$。有
$$
\kappa\le\beta_n<a \quad(n<\omega).
$$
秩的值域是一个序数，由 $\mathcal P(\mathcal P(\kappa))$ 的子集满射得到，故小于 $a$。对下界，$\eta\ge\kappa$ 时 $U_\eta$ 包含每个尾段。对 $\xi<\kappa$，在 $i>\xi$ 处取 $i$ 上集中于 $\xi$ 的主超滤子，求和得到 $\kappa$ 上集中于 $\xi$ 的主超滤子。它既是 $U_\eta$ 的前驱，也是集中在任何更大点的主超滤子的前驱。故这些主超滤子的秩依次至少为 $\xi$，$\rho_\kappa(U_\eta)\ge\kappa$。各 $U_\eta$ 的函数商由 $[f]\mapsto j(f)(\eta)$ 保序嵌入 $L$，所用秩均有定义。

令 $r=j(t):V_L\to V_L$。有 $r\restriction V_\kappa=t$ 和 $P_i(t)\iff r(\beta_i)=\beta_i$。若 $r$ 固定任一 $\beta_i$，则 $\kappa\le r(\kappa)\le\beta_i<a$，且 $r(\kappa)$ 封闭，故 $r(\kappa)=\kappa$。封闭性在 $V_L$ 对小于 $L$ 的这些序数绝对。

由[比较秩移动引理](../../large-cardinal-research/berkeley/No-Berkeley.md)及秩的可定义性，有
$$
P_{n+1}(t)\iff r(D_n)=D_n\quad\Longrightarrow\quad P_n(t).
$$
等价式向左时，由超滤子的底集也能读出 $\kappa$。最后一箭是固定超滤子的对角论证。按 $\xi<\kappa$ 递归令 $\xi\in A$ 当且仅当 $\xi\notin r(A\cap\xi)$。在所有移动点 $A,r(A)$ 恰好相反，固定的 $D_n$ 却给二者相同真值，故 $F_t\in D_n$。此处关键是 $r$ 在低处就是 $t$。

## 4. 首次失败与最小临界点

若 $t\in T_{m+1}$，则 $r$ 固定 $\kappa,D_0,\ldots,D_{m-1}$，因而固定 $T_m$ 和 $c_m$。这些定义在 $V_L$ 绝对，因为 $V_\kappa$ 的自图、满足关系及有限测试都有充分秩余量。若 $\operatorname{crit}(t)=c_m$，则 $r(c_m)=t(c_m)>c_m$，矛盾。故 $c_{m+1}>c_m$，且每个达到 $c_m$ 的图均失败于第 $m$ 项。

若有通过全部测试的图，在全通过者中另取临界点最小者。此时 $r$ 固定整列 $D_n$，同样矛盾。这是[主线 63 §4](../../large-cardinal-research/research-notes/main/63-countable-test.zh-CN.md)已有的可数障碍。结合第 3 节，失败以后再也不能通过。只靠 $c_m$ 严增无法推出这一步。有限阶段最小化沿用[反证 27 §3](../../large-cardinal-research/research-notes/obstructions/27-rank-berkeley-finite-obstructions.zh-CN.md)的思路。

## 5. 用同一个 Reinhardt 嵌入得到非空的两图版本

写 $\kappa_i=j^i(\kappa)$，$\delta=\sup_i\kappa_i$。有 $j(\delta)=\delta$。以下 $h,k,L'$ 是新的高度。可以要求 $h$ 超过任意预先给定的序数。

**取得分歧。** 先取大于给定界和 $\delta$ 的 $j$ 不动序数 $\theta$，用可数迭代取上确界即可。照 [No-Berkeley §2 引理 1](../../large-cardinal-research/berkeley/No-Berkeley.md)，若每个 $\theta$ 以上的封闭 $h$ 都有失败高度，即某极限 $\nu>h+\omega$ 没有固定 $\delta$ 且把 $h$ 送到至少 $\nu$ 的秩段间初等嵌入 $V_\nu\to V_{\nu'}$（$\nu'$ 极限），则失败在更高极限处持续。用最小封闭失败高度递归出严格递增的 $\delta$ 长序列 $H$，从 $\theta$ 以上首个封闭序数开始，极限处取上确界。它由 $\theta,\delta$ 纯一阶唯一定义，故 $j(H)=H$。于是
$$
j(H_\kappa)=H_{j(\kappa)}\ge H_{\kappa+1}.
$$
限制 $j$ 到 $V_{H_{\kappa+1}}$ 就违反失败定义。这里用集合满足关系和公式码被固定来验证限制初等。

故某个 $h$ 的成功高度无界。由替代，在从 $\delta$ 到自身的函数集合中有一种限制在无界多个高度出现。先取此类 $d$，再取源高度大于 $d(h)+\omega$ 的同类 $e$。于是
$$
\delta<h< k=d(h)<L'=e(h),\qquad
d(\delta)=e(\delta)=\delta,\quad d\restriction\delta=e\restriction\delta .
$$
$k,L'$ 均封闭。此处没有要求 $d,e$ 是 $j$ 的复合。

**改动测试。** 用 $\pi$ 表示一个无参数可定义的序数配对，按最大坐标再按字典序取序号。它在封闭高度 $L'$ 以下封闭，配对和逆读取在 $V_{L'}$ 内正确。确实，每一对的前驱由有界秩的集合给出，序型小于 $L'$。令
$$
b_0=k,\qquad E_n=\{A\subseteq h:b_n\in e(A)\},\qquad
b_{n+1}=\pi(b_n,\rho_k(d(E_n))).
$$
这里**增加了前一序数的编码**。一般不能假定 $e(t)\restriction V_k=d(t)$，第 3 节最后一箭不能照抄。由函数商在 $e$ 下的求值和向 $d$ 的搬运，$d(E_n)$ 在秩定义域内，详见原稿 §4。$E_n$ 均可数完备。

候选为固定 $\delta$、临界点小于 $\delta$ 的 $V_h$ 初等自嵌入 $t$。令 $P'_n(t)$ 表示 $F_t\in E_n$，此处 $F_t$ 取 $h$ 以下。它等价于 $e(t)$ 固定 $b_n$。配对逆读给出 $P'_{n+1}\Rightarrow P'_n$，并使 $e(t)$ 固定 $k$ 和 $\rho_k(d(E_n))$，故固定 $d(E_n)$。

**见证确实存在。** 取 $j$ 固定的极限高度 $\Gamma>h+\omega$，令 $Q_i=j^i(j\restriction V_\Gamma)$。沿 $j$ 搬运整列得到尾列，最小反例论证同第 2 节，故充分晚的 $Q_i$ 固定 $h$。它们全固定 $\delta$，临界点为 $\kappa_i$。截到 $V_h$ 得到实际候选，且每个 $h$ 以下的序数最终都被固定。用第 2 节尾交论证，每个有限阶段均非空。

记通过前 $m$ 项的集合为 $Z_m$，最小临界点为 $a_m$。对 $t\in Z_{m+1}$，$e(t)$ 固定 $\delta,k$ 和每个 $d(E_i)$（$i<m$），所以固定 $d(Z_m)$ 及 $d(a_m)$。这里 $d(Z_m)$ 在 $V_{L'}$ 由这些参数绝对地算出，见原稿 §5。若 $t$ 达到 $a_m$，则
$$
e(t)(d(a_m))=e(t)(e(a_m))=e(t(a_m))>d(a_m).
$$
矛盾。全通过者的最小化也相同，整列 $\langle E_n\rangle$ 的秩小于 $h+\omega$，可由 $d$ 取像。因此在任意高处都能得到一列测试，**每张候选恰通过一个有限初段，每个有限初段都被实现**。不需要任何形式的 Berkeley 假设。

## 6. 高处的一个限制及尚缺的一步

令 $u_n=\rho_h(E_n)$，秩存在仍由 $e$ 的求值得到。若 $B\subseteq\mathrm{Ord}$ 由有限个序数参数与一个 $V_\delta$ 参数在全宇宙中唯一定义，且 $\operatorname{otp}(B)<\delta$，则
$$
\exists N\ \forall n\ge N\quad u_n\notin B.
$$
取足够高的 $j$ 不动极限 $\Gamma$，包含 $B$、秩图及定义所需参数。若定义用到整个宇宙，先由纯 ZF 反射取正确的 $V_\tau$，将 $\tau$ 当作额外序数参数，并取 $\Gamma>\tau+\omega$。充分晚的 $Q_i$ 固定所有参数和 $h$，临界点超过该低参数的秩及 $\operatorname{otp}(B)$，因而逐点固定 $B$。固定 $u_n$ 蕴涵固定 $E_n$，由对角论证 $Q_i\restriction V_h$ 通过第 $n$ 项。若出现无穷多次，就有同一张图通过无界多项，与第 5 节矛盾。这里也可将 $B$ 换成用同样参数定义的部分函数 $V_\alpha\rightharpoonup\mathrm{Ord}$ 的值域，$\alpha<\delta$，因为充分晚的一张图逐点固定全部输入。

**可以直接反证的附加条件**是存在这样的一个 $B$ 覆盖无穷多项。仅知 $\langle u_n\rangle$ 本身是集合、可数，或可用整张 $e$ 定义，都没有给出这样的覆盖。甚至 $\langle\kappa_i\rangle$ 自己也会最终避开上述短集，因为充分晚的 $Q_i$ 移动每个 $\kappa_m$（$m\ge i$）。后者由 $j(\kappa_{m-i})=\kappa_{m-i+1}$ 沿 $j^i$ 搬运即得。因此下一步必须利用 $u_n$ 的超滤子来源。单靠可数性和有限段的实现，不能完成反证。

## 固定性审计注记（第十四轮已撤回，保留历史）\n
本节中“充分晚的 $Q_i$ 固定 $h$”需要额外条件。若
$$
Q_i=j^i(j\restriction V_\Gamma),
$$
则 $Q_i(\alpha)=j^{i+1}(\alpha)$。因此高次限制最终固定所有 $\alpha<\delta$，但第三轮的 $h>\delta$ 只有在另证 $j(h)=h$ 时才会被固定。第十三轮的[高度审计](../04_审计/FixedHeightAudit.md)记录了这一缺口。以下关于有限测试见证非空的结论在补上该条件前只能作为条件推导。

## 第十四轮固定性勘误

末尾原“固定性审计注记”已被撤回。正确读法是令 $F=j\restriction V_\Gamma$、$Q_i=j^i(F)$，而非把 $Q_i$ 识别为 $j^{i+1}\restriction V_\Gamma$。因此
$$Q_i(j^i(x))=j^{i+1}(x),$$
而一般不成立 $Q_i(\alpha)=j^{i+1}(\alpha)$。令 $s=\langle Q_i:i<\omega\rangle$，则 $j(s)$ 是尾序列。最小反例论证给出
$$\\forall\alpha<\Gamma\ \exists N\ \\forall i\ge N\quad Q_i(\alpha)=\alpha.$$
所以第 5 节中“每个 $h$ 以下序数最终固定”的结论在取 $\Gamma>h$ 时成立。该结论仍不等于项目已经证明 $\mathsf{ZF}(j)$ 不一致。


