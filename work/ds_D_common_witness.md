# D　逐截段匹配与共同见证审计

日期：2026-12-27　作者：ds-d-witness（D 子任务）
唯一写文件：`work/ds_D_common_witness.md`　（未修改任何其它文件）

审读对象：`02_覆盖与正规理想分支/MatchedSuccessors.md` §5（L74–88）、`BoundedProfiles.md` §4（L65–81）与 §7、`UniversalTrace.md` §3「量词」（L82）、`ParentTrace.md` 定理 BF（L47–55）；并核对 `CofinalityMerge.md` §1/§4、`FixedRanks.md` §6、`AtomOracle.md` 引理 AT、`AdaptiveCover.md` §2/§4、`SeparatorLimits.md` §2（引理 BM）。

工作背景：第 14 轮勘误后（定理 T 已接受，`work/08_briefing_for_gpt.md`）。**项目仍未证明 $\mathsf{ZF}(j)$ 不一致**；本报告不含任何不一致性结论。

---

## 1　结论

### 1.1 一句话

「每个 $\xi<h$ 有一份见证」到「同一对图同时处理所有 $\xi$」**不是**逻辑推论；但它有一个**精确的、在 ZF 中可证的充分条件**：把该参数格下所有见证的 $h$-轮廓组成的集合 $S_\beta$ 的 Hartogs 数 $\Theta(S_\beta)$ 与 $\operatorname{cf}^V(h)$ 比较（引理 D1 / 定理 D3）。这个条件在本项目里**没有任何已知来源**：现有 $\Theta$ 界只覆盖固定秩超滤子族与迭代幂集（`FixedRanks` §6、`AtomOracle` AT），不覆盖见证图或其轮廓。因此共同见证**未解决**，它是当前主线的阻塞项之一，而不是文本错误。

### 1.2 分条（标签：已证 / 条件成立 / 未解决）

| # | 内容 | 状态 |
|---|---|---|
| C1 | **递减族交非空判据（引理 D1，纯 ZF）**：$W$ 是集合，$\langle A_\xi:\xi<\theta\rangle$ 递减、各 $A_\xi\ne\varnothing$、$\nu=\operatorname{cf}(\theta)$。则 $\Theta(W)\le\nu\Rightarrow\bigcap_{\xi<\theta}A_\xi\ne\varnothing$。 | **已证** |
| C2 | **该判据锐（引理 D2）**：若 $\nu<\Theta(W)$，则对任何满足 $\operatorname{cf}(\theta)=\nu$ 的 $\theta$ 都可造出长度 $\theta$ 的递减非空族、交为空。 | **已证** |
| C3 | **显式反例（D2′）**：$S=\{f\in{}^h2:\operatorname{supp}f\ne\varnothing\text{ 有限}\}$，$s_0\equiv0$。每层截断都实现，$s_0\notin S$；且 $\Theta(S)=\Theta(h)\ge h^+>\operatorname{cf}(h)$。这是纯 ZF 反例，在 ZFC 中也成立（故「不可证」不是 $\mathsf{ZF}$ 缺选择的假象）。 | **已证** |
| C4 | **量词换位的充分条件（定理 D3）**：令 $S_\beta$ 为格 $\mathfrak W(\beta)$ 里见证的 $h$-轮廓之集。若 $\Theta(S_\beta)\le\operatorname{cf}^V(h)$，则「逐截段有见证」推出「$s_0\in S_\beta$」（即共同见证）。 | **已证（条件成立型命题）** |
| C5 | **另一条充分条件（命题 D4）**：若某个 $\xi_0<h$ 使 $h$-轮廓由 $V_{\xi_0}$-截断**唯一决定**（$S_\beta\to\{s\restriction V_{\xi_0}\}$ 单射），则共同见证成立。这正是 `BoundedProfiles` §6 的「整张低限制有代码」型假设的抽象形式。 | **已证（条件成立型命题）** |
| C6 | **现有工具的 $\Theta$ 界到不了 $S_\beta$**：$\Theta(X_\alpha)<\delta$（固定秩超滤子族）、$\Theta(V_\xi)<h$（$h$ 封闭，$\xi<h$）、迭代幂集界——类型全不对；见 §4.1。$\operatorname{cf}^V h$ 只能由 (BA) 二择一（$<\kappa$ 或 $\ge\delta$），两者都未定。 | **已证（否定性核对）** |
| C7 | **$\forall\beta\ \exists\mathfrak w'\ \forall\xi$ 的适定形式只能是「$\mathfrak w'$ 随 $\beta$ 变」**：因为 $A(v_{\mathfrak w'})=\beta$ 是条件的一部分，一个 $\mathfrak w'$ 不可能服务两个不同 $\beta$（§2.2）。 | **已证（形式核对）** |
| C8 | 原文三处（`MatchedSuccessors` L88、`BoundedProfiles` L81、`UniversalTrace` L82）都**明说**不能交换；后续用到 BC 的地方（BC §4、BK 证明、§3 量词段）只用到逐截段版本，未隐含偷用加强版。 | **已证（文本核对）** |
| C9 | **共同见证本身在 $\mathsf{ZF}(j)$ 中是否真，未知**；也没有造出真正的 $\mathsf{ZF}(j)$ 模型反例（见 §6.4 列出的精确目标）。 | **未解决** |
| C10 | **可迁移的正面技术**：`SeparatorLimits` §2 引理 BM 是项目里唯一真实的「逐截段 $\Rightarrow$ 整体」引理，其机制是「固定超滤子 $D$ 取极限 + 有界参数一律 $\exists$」；对照它可精确说出为什么本处的 $D$-极限粘合没有输入函数可用（§2.6）。 | **已证（对照性观察）** |

---

## 2　精确命题

### 2.1 量词审计（逐字对照）

**（a）`MatchedSuccessors.md` §5（L76–86）。** 原文写：令 $t$ 指定原图 $d,e$ 在 $V_\xi$ 上的两张限制，$\xi<h$；对 (BC) 所给的 $W'$ 有

$$
\forall\beta\in K_{s,z}\ \forall\xi<h\ \exists\mathfrak w'\quad
\begin{cases}
v_{\mathfrak w'}\in\mathcal E,\quad A(v_{\mathfrak w'})=\beta,\\
E'_{n+1}=W',\quad E_n'=D,\quad w_n'=z,\\
d'\restriction V_\xi=d\restriction V_\xi,\quad e'\restriction V_\xi=e\restriction V_\xi .
\end{cases}
\tag{M}
$$

自由（在该式之外已固定）的参数：状态 $s$、实际右秩 $y$、候选右秩 $z\in L_s(y)$、实际极限 $\alpha$、父项 $D$、由 (BC) 选定的同一 $W'$、以及**原实际见证**的两张图 $d,e$（右端项）。
量词次序是 $\forall\beta\,\forall\xi\,\exists\mathfrak w'$。
要"交换"成的目标（原文 L88 的表述）是

$$
\forall\beta\in K_{s,z}\ \exists\mathfrak w'\ \forall\xi<h\quad[\text{(M) 的前三行非限制部分、末行}].
\tag{M$'$}
$$

**（b）`BoundedProfiles.md` §4（L69–77）。** 那里的量词是 $\forall\nu<\alpha\ \forall\xi<h\ \exists\mathfrak w'$，目标被明写成 $\forall\nu<\alpha\ \exists\mathfrak w'\ \forall\xi<h$（L81 逐字）；此处 $\alpha=A(v)$ 已固定，**不出现** $\beta$ 这种「测度一多个极限」的参数化。

**（c）`UniversalTrace.md` §3「量词」（L82）。** 只声称"对每个截段存在见证，未把它们合并为一对图"。

**（d）`ParentTrace.md` 定理 BF（L55）** 用「$W'$ 在同一实际极限 $\alpha$ 处可以**逐个**匹配原两图所有有界截段」，即仍指逐截段。

**审计结论。** 三处均未把 $\forall\xi\exists$ 当作 $\exists\forall$ 使用；这是**已登记的缺口**（`work/04_dependency.md` L426、`work/12_BK_BC_BP_audit.md` §3.3 已同样记录），不是误用。本报告接下来说明：这个缺口**等价于一条可写清楚的小性/闭性假设**，而不是"再标一次未证"就完了。

### 2.2 为什么 (M′) 的 $\mathfrak w'$ 必须随 $\beta$ 变（形式核对）

(M) 中 $A(v_{\mathfrak w'})=\beta$ 与 $v_{\mathfrak w'}\in\mathcal E$ 同时出现；$A$ 是每份见证生成序列的**唯一**极限下标。若 $\beta\ne\beta'$ 同在 $K_{s,z}$，同一 $\mathfrak w'$ 不能同时满足 $A(v_{\mathfrak w'})=\beta$ 与 $=\beta'$。因此：

- "同一对图同时处理所有 $\xi$"的**唯一适定读法**是：对**每个固定的 $\beta$**，存在一份 $\mathfrak w'$（从而一对图 $d',e'$ 与首种子），它对**所有** $\xi<h$ 同时匹配。
- 反向的"对所有 $\beta$ 用同一 $\mathfrak w'$"是不可满足的，不应作为目标。
- 下游真正要用的那一格是 $\beta=\alpha$（实际极限；原文 L86「特别是前 $\alpha$ 个候选可取 $\beta=\alpha$」）。我们把它单列为最小目标 (CW$_\alpha$)，见 §6.3。

### 2.3 集合论框架（把问题写成集合、去掉一切歧义）

固定 (M) 中除 $\beta,\xi,\mathfrak w'$ 之外的全部参数（含原见证，从而含 $s_0$）。以下都只用纯集合语言。

**轮廓。** 一份见证 $\mathfrak w$ 是 $(d,e,b_0,\text{生成序列})$ 的编码，其中 $d,e$ 是合格图且 $d\restriction V_h=e\restriction V_h$（第三轮 §2）。定义

$$
s_{\mathfrak w}:=d_{\mathfrak w}\restriction V_h=e_{\mathfrak w}\restriction V_h\ \in\ F_h:={}^{V_h}V_h .
$$

（$d_{\mathfrak w}(a)<h$ 对一切 $a<h$ 成立：对任意合格图 $q$ 与 $a<h$，若 $q(a)\ge h$ 则 $(q\circ q)(a)\ge q(h)$ 随 $q$ 无界，与 $h$ 的最小性冲突——`work/02_repair_direction1.md` §1.3 第 3 点。故 $d_{\mathfrak w}\restriction V_h$ 是 $V_h\to V_h$ 的**函数**，是 $F_h$ 的元素；$F_h$ 是集合。$h$ 是极限序数（`work/02_repair_direction1.md` §1.2），故 $V_h=\bigcup_{\xi<h}V_\xi$。）

**格。** 对 $\beta$ 令

$$
\mathfrak W(\beta):=\{\mathfrak w:\ v_{\mathfrak w}\in\mathcal E,\ A(v_{\mathfrak w})=\beta,\ E_n(\mathfrak w)=D,\ w_n(\mathfrak w)=z,\ E_{n+1}(\mathfrak w)=W'\},
\qquad
S_\beta:=\{s_{\mathfrak w}:\mathfrak w\in\mathfrak W(\beta)\}\subseteq F_h .
$$

（$S_\beta$ 是**集合**：由分离从 $F_h$ 分出，公式里"$\exists\mathfrak w\in\mathfrak W(\beta)$ 且 $s_{\mathfrak w}=s$"允许无界量词。）另记 $s_0:=d\restriction V_h$（实际见证的轮廓），$\nu:=\operatorname{cf}^V(h)$。

**假设 (H) 与结论 (C)。**
$$
(H)\quad \forall\xi<h\ \exists s\in S_\beta\ \bigl(s\restriction V_\xi=s_0\restriction V_\xi\bigr);
\qquad
(C)\quad s_0\in S_\beta .
$$

**等价性核对（已证）。**
1. (H) $\iff$ (M) 对固定 $\beta$ 的那一半。因为 $s\restriction V_\xi=s_0\restriction V_\xi$ 恰等价于 $d'\restriction V_\xi=d\restriction V_\xi$ 且 $e'\restriction V_\xi=e\restriction V_\xi$（两边都等于共同限制的截断），而 $\mathfrak w\in\mathfrak W(\beta)$ 恰是 (M) 的其余条件。
2. (C) $\iff$ 固定 $\beta$ 时 (M′) 的那个实例成立（即 $\exists\mathfrak w'\ \forall\xi<h$）。因为 $s_{\mathfrak w}=s_0\iff\forall\xi<h\ s_{\mathfrak w}\restriction V_\xi=s_0\restriction V_\xi$（$V_h=\bigcup_{\xi<h}V_\xi$）。
3. **关键恒等式（(H) 与 (C) 之间真的没有别的缝隙）**：令 $A_\xi:=\{\mathfrak w\in\mathfrak W(\beta):d_{\mathfrak w}\restriction V_\xi=d\restriction V_\xi,\ e_{\mathfrak w}\restriction V_\xi=e\restriction V_\xi\}$（类），则 $\langle A_\xi\rangle$ 递减、$A_\xi\ne\varnothing$（即 (H)），且（类等式）
$$
\bigcap_{\xi<h}A_\xi=\{\mathfrak w\in\mathfrak W(\beta):s_{\mathfrak w}=s_0\},
$$
所以 $\bigcap\neq\varnothing\iff(C)$。**问题从来不是"逆极限是否存在"**：极限对象（把各层截断粘成一个 $V_h\to V$ 函数）是唯一确定且存在的——它就是 $s_0$ 本身。问题是这个极限对象**是否落在 $S_\beta$ 里**。
4. **上确界不被达到的表述**：令 $\ell(\mathfrak w):=\sup\{\xi<h:s_{\mathfrak w}\restriction V_\xi=s_0\restriction V_\xi\}$（取值 $<h$ 或 $=h$）。(H) 说 $\{\ell(\mathfrak w):\mathfrak w\in\mathfrak W(\beta)\}$ 在 $h$ 中**无界**；(C) 说 $h$ 在指标集里**被达到**。缺口 = 「上确界无界 $\not\Rightarrow$ 被达到」。
5. **共尾多个截段与全部截段等价**（已证）：若某一份 $\mathfrak w$ 的匹配层级在 $h$ 中共尾，则由 $V_h=\bigcup_{\xi<h}V_\xi$ 它匹配全部 $V_h$。故任何"对共尾多个 $\xi$ 给出同一见证"的结论已足够；反之 (H) 只给"每层各有一个见证"。

### 2.4 引理 D1（递减族交非空判据）

> **引理 D1（ZF）。** 设 $W$ 是集合，$\theta$ 是极限序数，$\langle A_\xi:\xi<\theta\rangle$ 是 $W$ 的子集族，
> $A_\eta\subseteq A_\xi$（$\xi\le\eta<\theta$），且 $A_\xi\ne\varnothing$ 对一切 $\xi<\theta$。记 $\nu=\operatorname{cf}(\theta)$。则
> $$
> \Theta(W)\le\nu\ \Longrightarrow\ \bigcap_{\xi<\theta}A_\xi\ne\varnothing .
> $$

这里 $\Theta(W)$ 是「不能从 $W$ 的子集满射到的最小序数」（与 `FixedRanks` §6、`AtomOracle` AT、`BoundedProfiles` §7 用法一致）。

**证明（反证 + 退出函数）。** 设 $\bigcap_{\xi<\theta}A_\xi=\varnothing$。对 $w\in W$ 令

$$
f(w):=\min\{\xi<\theta:w\notin A_\xi\}
$$

（存在且唯一：交集空给出存在；$\theta$ 的序性给出最小）。$f:W\to\theta$ 是由分离得到的函数，其像是集合（对 $\theta$ 用分离即可，因为 $f$ 的值集是 $\theta$ 的子集）。**$f$ 无界**：对 $\eta<\theta$，取 $w\in A_\eta$；由递减性 $w\in A_\xi$ 对所有 $\xi\le\eta$ 成立（$A_\eta\subseteq A_\xi$），故 $f(w)\ge\eta$。

记 $R:=\operatorname{ran}f\subseteq\theta$，$\lambda:=\operatorname{otp}(R)$（$R$ 是集合上的良序，序型在 ZF 中存在）。因 $R$ 在 $\theta$ 中共尾，$\lambda\ge\operatorname{cf}(\theta)=\nu$。

映射 $w\mapsto\operatorname{otp}(R\cap f(w))$ 是**满射** $W\to\lambda$：对每一 $\alpha<\lambda$，取 $R$ 的第 $\alpha$ 个元 $r$（$R$ 按序数排），由 $r\in R$ 取 $w$ 使 $f(w)=r$，则 $R\cap f(w)=\{r'\in R:r'<r\}$ 的序型是 $\alpha$。

因 $\lambda\ge\nu$，复合上满射 $\lambda\to\nu$（$\alpha\mapsto\alpha$ 对 $\alpha<\nu$，其余 $\mapsto0$）得 $W\to\nu$ 的满射。于是 $\nu$ 是从 $W$ 的子集满射到的序数。由 $\Theta$ 的定义（$\Theta(W)$ 是最小的"不能满射到"的序数，且满射可达的序数类向下封闭），这迫使 $\nu<\Theta(W)$，与 $\Theta(W)\le\nu$ 矛盾。$\square$

**是否用选择：否。** 全程只用：分离、替代、良序集序型的存在（Mostowski 塌缩）、序数的基本算术、$\operatorname{cf}$ 的存在。**没有**选择函数、没有从非空族里挑代表、没有"可数选择"。

**与项目内既有论证的关系。** `CofinalityMerge` §4「大共尾度」段正是 D1 的特例：那里 $W=W_{z'}$、$\theta=h$、$\Theta(W_{z'})<\delta$、$\nu=\operatorname{cf}^V h\ge\delta$，故 $\Theta(W_{z'})<\delta\le\nu$，交点非空由此得 $(D,T)\in\mathcal R_{z'}$。`BoundedProfiles` §7 的假设「$\Theta(W)\le\operatorname{cf}^Vh$」也是 D1 的字面形式。**D1 只是把该判据写成一般式并证明其锐性**；本报告的新增内容是把它的**锐性**与**在见证格上的可满足性障碍**说清。

### 2.5 引理 D2（锐性）与反例 D2′

> **引理 D2（ZF）。** 设 $W$ 是集合、$\nu<\Theta(W)$；设 $\theta$ 是极限序数且 $\operatorname{cf}(\theta)=\nu$。则存在递减族 $\langle B_\xi:\xi<\theta\rangle$ 使 $B_\xi\subseteq W$、$B_\xi\ne\varnothing$，且 $\bigcap_{\xi<\theta}B_\xi=\varnothing$。

（$\nu<\Theta(W)$ 等价于存在 $W_0\subseteq W$ 与满射 $g:W_0\twoheadrightarrow\nu$：满射可达的序数类由 $\Theta$ 的定义向下封闭。）

**证明。** 取递增共尾 $c:\nu\to\theta$。对 $\alpha<\nu$ 令 $E_\alpha:=g^{-1}([\alpha,\nu))$（非空：$g$ 满，取 $g(w)=\alpha$）；对 $\xi<\theta$ 令 $j(\xi):=\min\{\alpha<\nu:\xi\le c(\alpha)\}$（非空：$c$ 共尾），置 $B_\xi:=E_{j(\xi)}$。$j$ 不减，故 $\langle B_\xi\rangle$ 递减；每个 $B_\xi$ 是某个 $E_\alpha$，非空。$j$ 在 $\nu$ 中无界（$\xi=c(\alpha)+1<\theta$ 时 $j(\xi)>\alpha$），故 $\operatorname{ran}j$ 在 $\nu$ 中共尾；因 $\langle E_\alpha\rangle$ 递减，
$\bigcap_{\xi<\theta}B_\xi=\bigcap_{\alpha\in\operatorname{ran}j}E_\alpha=\bigcap_{\alpha<\nu}E_\alpha=\varnothing$（任何 $w\in W_0$ 有 $g(w)<\nu$，取 $\alpha=g(w)+1$ 得 $w\notin E_\alpha$）。$\square$

于是「$\Theta(W)\le\operatorname{cf}(\theta)$」在**同类论证里不可再改进**：只要 $\Theta(W)>\nu$，抽象地就能造出反例族。

> **反例 D2′（显式、ZF 可证）。** 取任意无限序数 $h$，$S:=\{f\in{}^h2:\operatorname{supp}(f):=\{\xi:h:f(\xi)=1\}\text{ 非空且有限}\}$，$s_0\equiv0$。则：
> 1. 对每个 $\xi<h$，$f_\xi:=\chi_{\{\xi\}}\in S$ 满足 $f_\xi\restriction\xi=s_0\restriction\xi$，故 (H) 成立；
> 2. $s_0\notin S$，故 (C) 失败；
> 3. $S\cong[h]^{<\omega}\setminus\{\varnothing\}$；在 ZF 中对良序集用基数算术得 $|[h]^{<\omega}|=|h|$，于是 $S$ 与 $h$ 双射、$\Theta(S)=\Theta(h)$。对每个 $\alpha<h^+$ 有单射 $\alpha\to h$，从而有满射 $h\twoheadrightarrow\alpha$，故 $\Theta(S)=\Theta(h)\ge h^+$；又 $\operatorname{cf}(h)\le h<h^+$，所以 $\Theta(S)\le\operatorname{cf}(h)$ **失败**。（此处只用 $\Theta$ 的原定义，没有假设"$\Theta(h)=h^+$"这一在无选择下更强的等式；只需下界 $\ge h^+$ 就够。）

D2′ 说明（H）$\Rightarrow$（C）在**同类结构**（截断一致的 $0/1$ 函数族）中就不成立，且不是选择的假象（它在 ZFC 里照样成立）。它**不是** $\mathsf{ZF}(j)$ 内的反例：它的 $S$ 不是由见证递推产生的（见 §6.4）。

### 2.6 充分条件：定理 D3、命题 D4；以及项目内唯一真实「逐截段 $\Rightarrow$ 整体」引理的对照

> **定理 D3（把 §5 的 $\exists$ 前移的充分条件）。** 在 §2.3 的记号下，固定 $\beta$，设 (H) 成立。若
> $$
> \Theta(S_\beta)\le\nu=\operatorname{cf}^V(h),
> $$
> 则 (C) 成立；即对 $\xi<h$ 一律存在**同一份** $\mathfrak w'\in\mathfrak W(\beta)$ 同时匹配所有截段（$s_{\mathfrak w'}=s_0$）。

**证明。** 令 $B_\xi:=\{s\in S_\beta:s\restriction V_\xi=s_0\restriction V_\xi\}$；由 (H)，$B_\xi\ne\varnothing$，递减。对 $W:=S_\beta,\theta:=h$ 用引理 D1：$\bigcap_{\xi<h}B_\xi\ne\varnothing$；而 $\bigcap_\xi B_\xi\subset\{s_0\}$（交非空且每个元素与 $s_0$ 在全部 $\xi<h$ 上一致，故相等）。于是 $s_0\in S_\beta$，即 (C)。$\square$

> **推论 D3a（用 (BA) 的推论写法）。** 在 `CofinalityMerge` §1 的 (BA)（$\nu<\kappa$ 或 $\nu\ge\delta$；由第 14 轮接受的 $j(h)=h$ 得到）下：
> - 若 $\nu\ge\delta$ 且 $\Theta(S_\beta)<\delta$，则共同见证成立；
> - 若 $\nu<\kappa$，则需 $\Theta(S_\beta)\le\nu<\kappa$（更强，且 $\kappa<\delta$）。
>
> 即：**已知的那种"$\Theta<\delta$"型估计只有在 (BA) 的第二种情形、且 $\Theta(S_\beta)<\delta$ 时才够用**。

> **命题 D4（单层决定 $\Rightarrow$ 共同见证，ZF）。** 若存在 $\xi_0<h$ 使映射
> $S_\beta\to\{s\restriction V_{\xi_0}:s\in S_\beta\}$ 是**单射**（$h$-轮廓由 $V_{\xi_0}$-截断唯一决定），且 (H) 成立，则 (C) 成立。

**证明。** 对每个 $\xi$ 取 $s_\xi\in S_\beta$ 使 $s_\xi\restriction V_\xi=s_0\restriction V_\xi$。取 $\xi>\xi_0$（$h$ 是极限）。则 $s_\xi\restriction V_{\xi_0}=s_0\restriction V_{\xi_0}$ 对所有 $\xi>\xi_0$ 相同，由单射知所有 $s_\xi$ 相同，记为 $s$。于是 $s\restriction V_\xi=s_\xi\restriction V_\xi=s_0\restriction V_\xi$ 对全部 $\xi>\xi_0$，故 $s=s_0$，$s_0\in S_\beta$。$\square$

命题 D4 正是 `BoundedProfiles` §6 所提「若能用某个 $t\in V_h$ 唯一编码整张低限制」的抽象形式；它说明**不需要**"$\Theta$ 小"，只需"轮廓的编码有界"。

> **对照：`SeparatorLimits` §2 引理 BM 是项目内唯一的真实「逐截段 $\Rightarrow$ 整体」引理。** BM 说：若对每个 $\xi<h$ 有 $A\cap\xi\in\mathcal B(t)$（$t$ 固定，$t\in V_\eta$），则 $A\in\mathcal B(t)$。其证明要两样东西：(i) **有界参数的规范代表**——对每个 $\xi$ 取"首个标记组 $b_\xi$"（最小序数代码，**无需选择**），于是 $x:\xi\mapsto x(\xi)\in V_h$ 是一个**可定义函数**；(ii) 固定超滤子 $D$ 的**极限** $R^*:=\{(v,\zeta):\{\xi:(v,\zeta)\in x(\xi)\}\in D\}$，再对 $R^*$ 用 BH 得 $\operatorname{FixPar}$。
>
> **本处的失效点**：(i) 没有对应物。$\xi\mapsto$（该层的见证）不是可定义函数：`AdaptiveCover` §4 的见证源高度无界（"即使见证域没有统一高度界"），$A_\xi\ne\varnothing$ 也不给可定义的挑选；无选择公理时无法从 $\langle A_\xi\rangle_{\xi<h}$ 取一列代表。这正是 BM 的方法搬不过来的确切位置。若哪天有了**可定义的** $\xi\mapsto$ 层见证函数，则还需要第二样东西（保 $\operatorname{FixPar}$），那是另一处独立缺口。

---

## 3　依赖清单

| 依赖 | 用途 | 用选择？ |
|---|---|---|
| `AdaptiveCover.md` §2（$h$ 定义、$h>\delta$、$h$ 极限、$h$ 封闭、$\Theta(V_\xi)<h$、共同限制 $s$ 与 $s(a)<h$） | $F_h={}^{V_h}V_h$ 是集合；$V_h=\bigcup_{\xi<h}V_\xi$；轮廓落进 $F_h$ | 否（替代+反射+最小性；`work/02_repair_direction1.md` §1.1–1.4 已复核） |
| `AdaptiveCover.md` §4（类 $\mathcal C$：$d,e$ 合格、在 $V_h$ 相等、源高度无界、$b_0=\pi(k,\zeta)$） | 见证格 $\mathfrak W(\beta)$ 是**类**；其轮廓集 $S_\beta\subseteq F_h$ 是**集合** | 否 |
| `CofinalityMerge.md` §1 (BA) | $\nu<\kappa$ 或 $\nu\ge\delta$（+ $j(h)=h$，第 14 轮） | 否 |
| `CofinalityMerge.md` §4「大共尾度」递减族论证 | D1 的项目内先例（$\Theta(W_{z'})<\delta\le\nu$） | 否 |
| `CofinalityMerge.md` §4「小共尾度」共尾列编码 | 用 $\nu=\operatorname{cf}^V h$ 的共尾列证明序型界（不把该列加入 HOD 定义） | 否（共尾列存在是 $\operatorname{cf}$ 的定义） |
| `BoundedProfiles.md` §4（L65–81）、§6、§7 | 待审量词；§7 的 $\Theta(W)\le\operatorname{cf}^V h$ 充分条件原型；§6「唯一编码」的原始提议 | 否 |
| `FixedRanks.md` §6 | $\Theta(X_\alpha)<\delta$（固定秩超滤子族）——**类型对照** | 否 |
| `AtomOracle.md` 引理 AT | $\Theta$ 对 $X_u$ 的迭代幂集也 $<\delta$（固定秩）——**类型对照** | 否 |
| `MatchedSuccessors.md` §5 (M) | 待审命题 | 否 |
| `UniversalTrace.md` §3「量词」 | 待审表述 | 否 |
| `ParentTrace.md` BF（L55） | 「逐个匹配」= 逐截段 | 否 |
| `SeparatorLimits.md` §2 引理 BM | 对照技术（$D$-极限粘合） | 否（用固定超滤子 $D$，取"首个标记组"是规范选择） |
| `work/02_repair_direction1.md` §1.3、§1.4、§4.2 | 轮廓确实映入 $V_h$；$h$ 封闭；$S_{h'}$ 对 $h'>h$ 是固有类（解释为何只能用 $h$ 层轮廓） | 否 |
| `work/08_briefing_for_gpt.md` §3.2（定理 T） | 第 14 轮接受的固定性背景（本报告不用其细节，只用 (BA) 的当前地位） | 否 |

---

## 4　缺口

### 4.1 唯一实质缺口：$\Theta(S_\beta)\le\nu$ 没有来源（也没有反面依据）

1. **现有 $\Theta$ 界的三类，全部不覆盖 $S_\beta$。**
   - $\Theta(X_\alpha)<\delta$（`FixedRanks` §6）：$X_\alpha$ 是**固定秩超滤子族**，其界来自"取一张 $Q_i$ 固定 $\alpha,h$ 并按比较秩保护逐点固定 $X_\alpha$"。对 $S_\beta$ 这条路没有入口：$S_\beta$ 的定义量化**全部**合格图（源高度无界），不在任何单个 $V_\Gamma$ 内绝对；而且该技术要的是"族被逐点固定"，$S_\beta$ 的元素是任意合格图的限制，没有理由被任何一张可得到的 $Q_i$ 固定。这是障碍，不是对 $\Theta(S_\beta)$ 的反驳——见 §4.1(3)。
   - $\Theta$ 对 $X_u$ 的迭代幂集（`AtomOracle` AT）：同样只对固定秩超滤子的可数/有限构造封闭。
   - $\Theta(V_\xi)<h$（$\xi<h$，`AdaptiveCover` §2）：只给**层**，不给 $V_h$ 层；而 $\Theta(V_h)\ge h^+>h\ge\nu$（$h\subseteq V_h$ 给出满射 $h\to h$）。$F_h$ 更在 $V_h$ 之上。
2. **$\nu=\operatorname{cf}^V h$ 的两种情形都没有着落。** (BA) 只给 $\nu<\kappa$ 或 $\nu\ge\delta$；前者要求在 $\kappa$ 以下，后者要求 $<\delta$ 的 $\Theta$ 界；两条都没有。
3. **$\Theta(S_\beta)$ 的两个方向都不可知。** 上界只能到 $\Theta(F_h)$（远大于 $h$）；下界连"$\Theta(S_\beta)>h$"都没有（$S_h$ 是否"大"取决于合格图的限制有多丰富，项目没有结论；`work/02_repair_direction1.md` §4.2 只给了 $h'>h$ 时限制**类**是固有类，未给 $h$ 层的 $\Theta$ 界）。既然连 $\Theta(S_\beta)>h$ 都没证，也**不能**断言 $\Theta(S_\beta)\le\nu$ 假——所以这是真缺口，不是"已排除"。
4. **"可定义挑选"缺失（无选择的实质位置）**。$\langle A_\xi\rangle_{\xi<h}$ 是一列非空**类**；要仿 BM 做 $D$-极限粘合必须先有可定义的函数 $\xi\mapsto$ 层见证（或有界参数的代表）。这不是"技术细节"：`BoundedProfiles` §6 已把它列为独立缺口（"若能对固定 $s$ 用某个 $t\in V_h$ 唯一编码每个可能的整张低限制"）。命题 D4 是它的干净抽象形式。
5. **$W'$ 固定而 $\mathfrak w'$ 不许固定**（(M) 的"同一个 $W'$ 跨越…"）：即使得到 (C)，得到的是"每个 $\beta$ 一份 $\mathfrak w'$"；若下游要求"同一份 $\mathfrak w'$ 同时服务前 $\alpha$ 个 $z$"，那是另外一步（(M) 的 $W'$ 随 $z$ 变，而 $w_n'=z$ 本身也随 $z$ 变，故**连形式上都只能逐 $z$**）。这一点原文没有明说，需要在下一轮正文里写清：**"共同"是逐 $(\beta,z,\text{参数})$ 格的，跨 $z$ 不共用**。

### 4.2 不是缺口的东西（避免重复劳动）

- **不需要**任何"逆极限/紧致性存在"引理：§2.3(3) 证明交集与 $h$-层**同一个集合**，极限对象 $s_0$ 已存在。
- **不需要** $\operatorname{cf}^Vh$ 正则/基数的额外假设：D1 只用 $\operatorname{cf}$。
- **不需要** $\mathsf{DC}$、HOD 良序、外部选择：本报告所有证明都在 ZF 内。
- **不是**"$\forall\xi\exists$ 被当成 $\exists\forall$"的笔误：见 C8。

### 4.3 缺口的最小陈述（建议登记为阻塞项）

> **（共同见证，CW）** 固定 `MatchedSuccessors` §5 的格（$s,z,D,W',\beta$）。是否存在 $\mathfrak w\in\mathfrak W(\beta)$ 使 $s_{\mathfrak w}=s_0$？
> 已知：$\forall\xi<h\ \exists\mathfrak w\in\mathfrak W(\beta)$ 与 $s_0$ 在 $V_\xi$ 上一致。
> 充分条件（已证）：$\Theta(S_\beta)\le\operatorname{cf}^Vh$（D3）；或某层截断唯一决定 $h$-轮廓（D4）。
> 成立性：**未解决**。

---

## 5　下一步（≤3 条）

1. **登记 (CW) 为阻塞项，并只攻 $\beta=\alpha$、$z=L_s(y)[\xi]$（$\xi<\alpha$）这一子系统。** 那是原文 L86 已点名、下游唯一用得上的格；请正文把 §4.1(5) 的"共同是逐格"写成明文，避免后续误用"跨 $z$ 共用一份 $\mathfrak w'$"。
2. **（便宜、可立刻做）把 D3/D4 作为"条件接口"写进正文**：以后任何"逐截段 $\Rightarrow$ 共同见证"的声称，要么给出 $\Theta(S_\beta)\le\operatorname{cf}^Vh$ 的证明（或 $<\delta$ 且 $\nu\ge\delta$），要么给出某层的唯一决定（单射）。这一步不推进数学，但能阻止再叠加同类条件推导。
3. **（真推进）试证"轮廓由有界数据决定"**（命题 D4 的实例）：从两张见证图的递推等式出发，尝试证明 $S_\beta$ 的每个元素被 $s\restriction V_{\xi_0}$（某固定 $\xi_0<h$）或某个 $t\in V_\eta$（$\eta<h$）唯一决定；若失败，就直接给出一族截断一致但 $h$-轮廓分叉的见证（D2′ 型的实证版），把 D4 否掉并回到 $\Theta$ 路线。

---

## 6　反例优先

### 6.1 最小反例（对抽象命题）

见 **D2′**（§2.5）：$S=\{f\in{}^h2:\varnothing\ne\operatorname{supp}f\text{ 有限}\}$，$s_0\equiv0$。它满足"每层有见证"、不满足"有共同见证"，且 $\Theta(S)=\Theta(h)\ge h^+>h\ge\operatorname{cf}h$。**结论：仅凭 (H) 不能得 (C)，这不是技术细节问题，而是判据（D1）被违反时的必然现象。**

### 6.2 判据不能改弱的口径

由 D2：判据里 $\Theta(W)\le\nu$ 这一条不能放宽——只要 $\nu<\Theta(W)$ 就立刻有反例族。另一种常见想法是改成"每层都小"。本报告**没有**证明层数够用，也**不建议**把方向放在层上：§2.3(3) 已说明本处要的不是分支存在（thread 已给定），而是 thread 是否被实现；一般树上的"各层小 + 各层非空"本来也不够（Aronszajn 树）。正确的方向是 D3 的小性，或 D4 那种"有界决定/闭性"假设。

### 6.3 下游真正要用的最小命题 (CW$_\alpha$)

$$
\exists\mathfrak w'\ \Bigl[\ v_{\mathfrak w'}\in\mathcal E,\ A(v_{\mathfrak w'})=\alpha,\ E_n'=D,\ w_n'=z,\ E_{n+1}'=W',\ d'\restriction V_h=d\restriction V_h,\ e'\restriction V_h=e\restriction V_h\ \Bigr],
$$
其中 $\alpha=A(v)$ 是实际极限、$z=L_s(y)[\xi]$（$\xi<\alpha$）、其余参数同 BC §5。**关键观察（已证）**：$E_{n+1}'=W'$ 与 $w_n'=z$ 均随 $z$ 变，所以对不同的 $z$ 只能用**不同**的 $\mathfrak w'$；并且 $A(v_{\mathfrak w'})=\alpha$ 使 $\mathfrak w'$ 不能跨 $\beta$ 复用。故 (CW$_\alpha$) 是 (M′) 的最小实例，也是"共同见证"可否闭合的唯一闸口。

### 6.4 若要真反例（$\mathsf{ZF}(j)$ 模型内），需要什么

我们**没有**造出这种反例，也**不声称**共同见证假。真反例必须同时给出：
1. 一对合格图 $d,e$ 与 $h,d(h)=k,e(h)=L$（照第三轮），使 $d\restriction V_h=e\restriction V_h=s_0$；
2. 一个 $\beta\in K_{s,z}$（或 $\alpha$ 的实例），使该格的 $\mathfrak W(\beta)$ 满足 (H)；
3. **没有** $\mathfrak w\in\mathfrak W(\beta)$ 以 $s_0$ 为轮廓。
其中 (3) 必须与"见证由 $d,e,b_0$ 递推生成"相容——D2′ 的 $S$ 并不满足这条相容性，所以 D2′ 只是等距的抽象反例，不是 $\mathsf{ZF}(j)$ 反例。反过来说：任何真的反例都必须把"见证轮廓族 $S_\beta$"做成一个"支撑像并向 $h$ 上无界集中、但永不达到 $h$"的族；这与 `AdaptiveCover` §2 的"限制族是集合、且存在一个限制延长无界"**不**直接冲突（后者只说 $s$ 的延长 $q(h)$ 无界，不是说任何截断一致族都实现），所以真反例目前不排除、也未构造。

### 6.5 奥卡姆式警告（避免伪闭合）

- 若把 $A\subseteq h$ 定义成"由 $\mathfrak w'$ 的轮廓 $s_0$ 读出的集合"，则这一步**必须先有 (C)**；不能先按"存在 $\xi$-级见证"定义 $A\cap\xi$ 再声称 $A$ 有共同定义（那正是 §4.1(4) 的 $D$-极限缺输入）。
- 若先做"每层取一个见证"再拼接，那是在用选择公理，且即使允许选择也不足以保证 $\bigcap A_\xi\ne\varnothing$（D2 给出 $\Theta>\nu$ 时的抽象反例）。
- 若把"$\Theta(S_\beta)\le\nu$"直接假定或当成"显然"（例如因为"每层才那么点东西"），则依据不足：`BoundedProfiles` §7 的同类假设在那里是**额外条件**，这里同样只能是额外条件。

---

## 附：本报告没有做的事

- 未改任何其它文件；未对 `01_主线/`、`02_覆盖与正规理想分支/`、`STATUS.md`、`HANDOFF.md`、`README.md` 作任何编辑或建议性改写（只在正文里引用它们）。
- 未声称 $\mathsf{ZF}(j)$ 不一致；未声称共同见证已证或已否。
- 未重复 A（求和表示）、B（秩退缩）、C（弱正规）、E（机器审计）子任务的结论；本报告的下一步 1–3 与它们有交集的部分只用本报告 §2 的判据表述。
