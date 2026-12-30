# NS5 方向 E 一轮死胡同初筛：无选择超滤子代数、Ketonen/Mitchell 序与全局良基性

**日期** 2026-12-28 ｜ **执行** ns5-ultrafilter ｜ **任务书** `work/27_deepseek_new_directions_screening.md` §二 NS5 ｜ **任务板** task-34
**性质** 一轮可行性初筛（只筛不推）。本文件**只写** `work/ds_NS5_ultrafilter_algebra_ketonen.md`：未修改任何既有主线/评估文件，未新建 Lean 文件，未读 `work/gpt_log/` 或 `D:\CodexData\`，未对 $\mathsf{ZF}(j)$ 作「已证伪 / 已证相容」的断言。
**skill 检查**：本会话 skill 目录（office/minimax/nms/hoi4/godot 系）中**无集合论/文献调研匹配项**，故本任务无匹配 skill，直接用 `web_search`/`web_fetch` 与只读 `read` 完成。

---

## 0 摘要表（变体 ｜ 裁决 ｜ 死亡红线或新性质 ｜ 优先级）

| # | 变体 | 裁决 | 死亡机制（红线） | 推荐优先级 |
|---|---|---|---|---|
| **E1a** | 直接用 Goldberg 的 Ketonen 序良基性在 $\mathsf{ZF}(j)$ 中收尾 | **DEAD END** | D1 无 DC：该良基性被作者明确标注**不能不用 DC**；$\mathsf{ZF}$ 可证版本（Thm 4.2）只针对 **wellfounded filters** 且只以**显式秩**形式给出。D2 更硬：$j$ 的自然轨道被 Goldberg Thm 4.7 证明首段直接反证——迭代 $j$ 最终固定每个 $F(\delta)$ 元的 Ketonen 秩，故 $j^n(U)=U$，**根本没有下降链可造** | 弃 |
| **E1b** | 反打「almost linearity」的界 $\lambda=\kappa_\omega(j)$：造 $\lambda^+$ 大的 Ketonen-不可比可良序族 | **DEAD END** | 红线 1（强度校准）：Thm 4.7 / Prop 4.8 **只从 rank Berkeley 推得**（$j:V\to V$ 仅经 Prop 2.1 被用一次），不含 $j$ 的全局独立性；且红线 2：$j$ 能造的可良序族规模全 $<\lambda$，无法触界 | 弃 |
| **E2** | Mitchell 序 / 自包含测度 $U\lhd j(U)$（ZFC 中 Kunen 的 Mitchell 版收尾） | **DEAD END** | 红线 2 两处：$U\in\mathrm{Ult}(V,U)$ 需要正规测度超幂的 $\kappa$-闭包（$\mathsf{AC}_\kappa$ 级）；Mitchell 良基性本身是 ZFC 定理。ZF(j) 只给出因式 $k:M\to V$，**不给出 $U\in M$** | 弃 |
| **E3**（自拟） | 用 Goldberg Lemma 4.6 的「$j$ 固定 $\delta$ 与秩 $\Rightarrow$ 固定 $U$」判据的逆否造反例 | **DEAD END** | 机制：判据假设（$j(\delta)=\delta$）与「$U$ 由该 $j$ 导出」**永不相容**（导出需 $\delta<j(\delta)$）；Thm 4.7 已覆盖所有 $F(\delta)$ 元，造不出 $j(U)\ne U$ 且秩固定的 $U$ | 弃 |
| **E4**（自拟） | Ketonen 秩层 + Hartogs：$\aleph(\text{level}_\xi)\le\lambda$ 与临界序列 | **DEAD END** | 结构性：$j$ 给出的可良序族体量停在 $\sup_n\kappa_n$ 之下；要「达到 $\lambda$」必须对临界序列做 $\omega$-选择——**正是 $\mathsf{ZF}(j)$ 缺的那条 DC** | 弃 |

**存活候选：0 个。** 本方向 0 存活并非「没想到」：见 §3 的诚实说明（Goldberg 2023 APAL §4 已经把该方向的正面产出做满）。

---

## 1 前提校准：本方向要用的 7 条文献事实（标出是否 ZFC 专属）

> 记 $\lambda:=\kappa_\omega(j)=\sup_{n<\omega}\kappa_n(j)$，$\kappa_0=\mathrm{crit}(j)$，$\kappa_{n+1}=j(\kappa_n)$。$F(\delta)$ = $\delta$ 上 wellfounded filters 的集合。$|U|_k$ = $U$ 的 Ketonen 秩。

**F1（第一杀手的源文本）.** Goldberg, *Measurable cardinals and choiceless axioms*（APAL 175 (2024) 103323；arXiv:2106.05916），§4.1 原文：
> “The wellfoundedness of the Ketonen order cannot be proved without appeal to the Axiom of Dependent Choice (DC), and so to avoid using DC in our applications below, we work instead with the Ketonen order on **wellfounded filters**, whose wellfoundedness can be proved in ZF alone.”

即：**(i) 对 countably complete 超滤子的 Ketonen 良基性是 DC-依赖的；(ii) $\mathsf{ZF}$ 可证的替代物是「wellfounded filters 上的 Ketonen 序」。** 来源：[arXiv:2106.05916v3](https://arxiv.org/html/2106.05916v3)。

**F2（wellfounded filter 的定义，不是随口一说的「良基」）.** 同文 §3（正确排版见 [NSF 全文 XML](https://par.nsf.gov/biblio/10472499/media/xml)）：
> “A filter $F$ on a set $X$ is $\gamma$-wellfounded if the reduced product ${}^\gamma X/F$ is wellfounded. We say that $F$ is wellfounded if it is $\gamma$-wellfounded for all ordinals $\gamma$.”

因而是**很强**的完备性式条件，不是「$\in$ 上无下降列」那种弱读法。

**F3（导出测度落在 wellfounded 一侧）.** 同文 Lemma 3.7：
> “Suppose $\nu$ is an ordinal such that $V_\nu\prec_{\Sigma_1}V$ and $\pi:V_\nu\to V_\nu$ is an elementary embedding. If $D$ is an ultrafilter derived from $\pi$, then $\pi(D)$ is wellfounded.”

（注意是 $\pi(D)$，不是 $D$ 本身。）这条给了「导出测度可用 $\mathsf{ZF}$ 版 Ketonen 序」的入口。

**F4（$j$-迭代最终固定：本方向最锋利的一枚钉子）.** 同文 Lemma 4.6：
> “Suppose $U\in F(\delta)$ is an ultrafilter, $V_\alpha\prec_{\Sigma_1}V$, and $j:V_\alpha\to V_\alpha$ is an elementary embedding fixing $\delta$ and $|U|_k$. Then $j(U)=U$.”

同文 Thm 4.7 的证明首段（转述）：对 $U\in F(\delta)$ 的超滤子，取使 $j^n(|U|_k)=|U|_k$ 的 $n<\omega$，再用 Lemma 4.6 得 **$j^n(U)=U$**；其背景是文中「Interlude: the theory of $j$-of-$j$-of-$j$」的 folklore 观察：对极限 $\alpha$ 与 $j:V_\alpha\to V_\alpha$，逐个序数最终被 $j$ 的迭代像固定。

**F5（almost linearity）.** 同文 Thm 4.7（v3，对 $j:V\to V$）：充分大的 $\kappa$ 上，任意 **Ketonen-不可比** 的 $\kappa$-complete 超滤子集，若可良序，则基数 $\le\kappa_\omega(j)$。已发表版对 **rank Berkeley** $\lambda$ 陈述：(1) $\mathrm{scott}(A)<\kappa$（$\kappa$ 几乎超紧且 $\mathrm{cf}(\kappa)>\lambda$）；(2) 若 $A$ 可良序则 $|A|\le\lambda$。

**F6（秩层的良序上限）.** 同文 Prop 4.8：$\lambda$ rank Berkeley、$U$ 为 $F(\delta)$ 中秩恰为 $\xi$ 的超滤子全体，则「任意可良序子集 $U$ 的基数 $<\lambda$」（等价地 $\aleph(U)\le\lambda$：$\lambda$ 不注入 $U$）。

**F7（强度校准）.** 同文 Prop 2.1：$j:V\to V$ $\Rightarrow$ $\kappa_\omega(j)$ 是 rank Berkeley 基数（rank Berkeley：$\forall\alpha<\lambda<\zeta$ 存在非平凡初等 $j:V_\zeta\to V_\zeta$，$\alpha<\mathrm{crit}(j)<\lambda$，$j(\lambda)=\lambda$）。**关键**：F1–F6 的一切结论都是在 $\mathsf{ZF}+$「存在 rank Berkeley」这一**一阶、严格弱于 $\mathsf{ZF}(j)$** 的理论里证出的；$j:V\to V$ 在整条链上只经 Prop 2.1 被用过一次。已知 rank Berkeley 的弱形式（exacting/ultraexacting）相对 $I_0$ 与 ZFC 相容（[Aguilera–Bagaria–Lücke](https://ar5iv.labs.arxiv.org/html/2411.11568)），这使「只到 rank Berkeley」的论证**不能被当作 $\mathsf{ZF}(j)$ 的反驳**。

**补充（$\mathsf{ZFC}$ 一侧的经典桩子，供 E2 对照）**：
- $j:V\to V$（ZFC）$\Rightarrow$ 取 $U$ 为 $\kappa$ 上导出正规测度，$\mathrm{Ult}(V,U)$ 对 $\kappa$-序列封闭 $\Rightarrow P(\kappa)\subseteq M_U\Rightarrow U\in M_U\Rightarrow U\lhd U$，与 Mitchell 序良基性冲突。
- Goldberg 明言：「a countably complete ultrafilter $U$ is never an element of the inner model $\mathrm{Ult}(V,U)$」（[Rank-to-rank embeddings and Steel's conjecture](https://math.berkeley.edu/~goldberg/Papers/RankIntoRankEmbeddingsAndSteel'sConjecture.pdf)），是 ZFC 框架下的 basic result。
- Ketonen 序扩张 seed 序；seed 序有 $U<_S W\Rightarrow \mathrm{sp}(U)\le\mathrm{sp}(W)$（[The seed order](https://ar5iv.labs.arxiv.org/html/1810.04284) Lemma 4.3、Cor 4.11）。

---

### 1.1 把「第一杀手」说准确：无 DC 良基性的真正内容

在 $\mathsf{ZF}$ 里必须把两件事分开：

1. **(L)「不存在集合大小的 $\omega$-下降列」**：$\neg\exists f:\omega\to X\ \forall n\,(f(n+1)\,R\,f(n))$。这是一个 $\forall\exists$ 的一阶句子，**$\mathsf{ZF}$ 可写**。
2. **(W)「$R$ 良基」**：每个非空子集有 $R$-最小元。

$\mathsf{ZF}$ 中 $(W)\Rightarrow(L)$ 恒真；$(L)\Rightarrow(W)$ 需要 $\mathsf{DC}$。**于是「无 DC」这道杀手只在一种情形下真正生效：你想从「造出一个没有最小元的族/类」跳到矛盾。** 反过来，如果你手上有**显式的一条 $\omega$-链**（作为集合函数给出，或由 $j$ 定义），或者有**显式的秩函数 $r:X\to\mathrm{Ord}$**，那么 $\mathsf{ZF}$ 就够——DC 根本没被用。

**这条辨别给出了本方向的生死判据**：不是「有没有用 DC」，而是「交到手上的是一条集合大小的 $\omega$-链 / 一个秩，还是一个只有『无最小元』的抽象断言」。所以 E1a 的第一道检验变成：**能不能真由 $j$ 造出满足 $U_{n+1}<_k U_n$ 的集合函数 $\langle U_n:n<\omega\rangle$？** §2.1 的回答是：不能，而且拒绝来自 Goldberg 的定理本身（F4）。

---

## 2 逐变体

### 2.1 E1a：直接在 $\mathsf{ZF}(j)$ 中对 Ketonen 序收尾

**目标.** 取 $j$ 导出的正规测度 $U=\{X\subseteq\kappa:\kappa\in j(X)\}$，作 $\langle j^n(U):n<\omega\rangle$，证严格 Ketonen 下降，配 F1 的良基性收尾 $\to\bot$。

**尝试 1（$j$-轨道）.**
$U$ 的 $j$-像满足 $j(U)=\{Y\subseteq j(\kappa):j(\kappa)\in j^2(Y)\}$：**space 从 $\kappa$ 升到 $\kappa_1$**，再迭代沿 $\kappa_n$ 严格上升。要作 Ketonen-下降，先看方向：
- 由「Ketonen 序扩张 seed 序」与 seed 序的 space 单调性（补充条），任何 **seed-下降** 的 space 不增；而本轨道的 space 严格增。
- 更直接：**F4 说该轨道最终常值**——对 $j$-固定的 $\delta$（最自然的就是 $\lambda=\kappa_\omega(j)$，因 $j(\lambda)=\lambda$）与任意 $U\in F(\delta)$，存在 $n$ 使 $j^n(U)=U$。故 **$j$-轨道上不存在任何严格 Ketonen 下降**（连"无穷次严格"都没有：轨道是有限周期）。

**尝试 2（改用 ZF 版良基性，Thm 4.2）.**
若链 $\langle U_n\rangle$ 全在 $F(\delta)$（wellfounded filters，见 F2/F3 的入口），则 $\mathsf{ZF}$ 可证的 Thm 4.2 确实给出：对给定 $G\in F(\delta)$，$G$ 的（Ketonen-）前驱集上有**显式秩** $\xi(F)$（原文：*"the map $F\mapsto \xi(F)$ ranks the Ketonen order restricted to the predecessors of $G$"*）。此时一条真链会给出序数的严格降链 $\to$ 矛盾。
**但这一步完全正确、只是没用**：它的前提是「有一条真的链」，而由尝试 1，链造不出来。请注意这里**不是 DC 的锅**：Thm 4.2 的秩是显式的，$\mathsf{ZF}$ 就够。这验证了 §1.1 的判据。

**尝试 3（把「可能 illfounded」直接当结论）.**
"Goldberg 说 Ketonen 良基性要 DC；$\mathsf{ZF}(j)$ 无 DC；所以 Ketonen 序可能 illfounded；所以有矛盾"——**不成立**，三重问题：
(a) 类关系不支配正理：类上「illfounded」的抽象断言解不出任何集合大小的对象；
(b) 无 DC 时「illfounded」本来就 $\ne$「有下降列」（§1.1 的 (1)(2)）；
(c) 即便真有下降列，还须逐项是 wellfounded filter 才能接 Thm 4.2；而 $F(\delta)$ 是 $\delta$ 上 **wellfounded** filters，这个「wellfounded」是 F2 的强条件，不是「链不存在」。

**裁决：DEAD END。** 死因（按锋利度排序）：
- **D-E1a-1**：$j$ 造不出严格 Ketonen 下降列；$j$-轨道被 F4 钉死为最终常值。
- **D-E1a-2**：$\mathsf{ZF}$ 可得的良基性（Thm 4.2）只以**秩**形式、且只对 wellfounded filters 给出；它只与一条**真链**冲突，不与「抽象可能 illfounded」冲突。
- **D-E1a-3（红线 2）**：把 countably complete 超滤子上的 Ketonen 良基性当 $\mathsf{ZF}$ 定理用，正是 F1 明文否认的方向。

**四道红线过检（E1a）**：红线 1＝**触及**（整段论证只到 rank Berkeley 级，F7；不含 $j$ 的全局独立性）；红线 2＝**触及**（D-E1a-3，且 §1.1 已说明「无 DC」只在 (1)(2) 混淆处生效）；红线 3＝**触及**（本质是重走 Goldberg/Ketonen 的既有路）；红线 4＝遵守。

---

### 2.2 E1b：反打 almost linearity 的界 $\lambda=\kappa_\omega(j)$

**目标.** 造一个**可良序**、两两 **Ketonen-不可比**的 $\kappa$-complete 超滤子族 $A$，基数 $>\lambda$ $\Rightarrow$ 与 F5 冲突。

**尝试 1（$j$-导出的种子族）.** 对 $\alpha<j(\alpha)$，$U_\alpha:=\{X\subseteq\alpha:\alpha\in j(X)\}$ 是 $\alpha$ 上的 countably complete 超滤子（$j(\alpha)>\alpha$ 保证真性；可数完备性由 $j(\bigcap_n X_n)=\bigcap_n j(X_n)\ni\alpha$ 直接得到，**无选择**）。这些都是「同一次嵌入的导出自测度」，在 seed 序里按 seed $\alpha$ 线性排列（种子越大序越高），**因此它们两两可比，不是不可比族**。
其可良序族的规模上界：$\alpha\in[\kappa,\kappa_1)$ 给出 $|A|\le\kappa_1=j(\kappa)$。而 $\kappa_1<\lambda$。

**尝试 2（用 Thm 3.13 的可测点族）.** Thm 3.13：俱乐部多 $\kappa$ 使 $\kappa$ 或 $\kappa^+$ 可测；由此有真类多个可测基数与测度。但这是「真类多个」，拿不到**可良序**的反例族；且测度之间是否不可比完全未知（ZFC 下 UA 使 Ketonen 序线性，故「不可比」不是可指望的常态）。

**尝试 3（直接从 rank 层取）.** 由 F6，秩 $\xi$ 层内任何可良序子集 $<\lambda$；所以「层内造大反例」这条路本身就被 F6 封死 ⇒ 想 $>\lambda$ 必须在**不同秩**之间造不可比，而这正是 F5 的 (2)。

**为什么这条路上不可能找到任何现成的构造**：F5 的证明本身正是靠 F4——它用 $j$-迭代把每个秩层压到可固定的一侧，再把「可良序」与「$\mathrm{scott}$ 有界」对照出 $\lambda$ 这个界。**界 $\lambda$ 之所以恰好取 $\kappa_\omega(j)$，就是因为 $j$ 能提供的可良序体量恰好停在 $\sup_n\kappa_n$。** 你要造出 $\lambda^+$ 长的不可比族，必须动用某种「沿临界序列的 $\omega$-选择」把 $\bigcup_n(\text{层}_n)$ 良序化——而这正是 $\mathsf{ZF}(j)$ 缺的那条 DC（请看 E4 的同一障碍）。

**裁决：DEAD END。** 死因：
- **D-E1b-1（红线 1，强度校准）**：F5/F6 的全部内容属于「$\mathsf{ZF}+$ rank Berkeley」理论（F7），$j:V\to V$ 只被用了一次（Prop 2.1）。即使反例造出来，得到的也是「rank Berkeley 不存在」，而不是任何用到 $j$ 全局性的结论；而 rank Berkeley 是 $j$ 的**推论**这一点恰恰说明：任何真正的 $\mathsf{ZF}(j)$ 反驳都必须**超出** rank Berkeley 级——本变体没有。
- **D-E1b-2（红线 2）**：可良序化的「$\lambda^+$ 大族」需要凑 $\omega$ 个临界层的并，仍需 $\omega$-选择。
- **D-E1b-3**：边界 $\lambda$ 是 $\sup_{n<\omega}\kappa_n$，而 $j$ 的自造良序族全部 $<\kappa_n$；这不是巧合，而是同一个机制（F4）的账面反映。

**四道红线过检（E1b）**：红线 1＝**触及**（D-E1b-1，强度只到 rank Berkeley）；红线 2＝**触及**（D-E1b-2）；红线 3＝**触及**（即使成功也只是 knowing 的「almost UA」的否命题）；红线 4＝遵守。

---

### 2.3 E2：Mitchell 序 / 自包含测度（$U\lhd j(U)$、$U\lhd U$）

**目标.** 用 $\mathsf{ZFC}$ 中 Kunen 的 Mitchell 版论证：$j:V\to V\Rightarrow$ 导出自测度 $U$，$U\in\mathrm{Ult}(V,U)$（$\Rightarrow U\lhd U$），与 Mitchell 序良基性冲突。搬到 $\mathsf{ZF}(j)$。

**ZFC 链的三环（逐环找 AC）：**
1. $U=\{X\subseteq\kappa:\kappa\in j(X)\}$ 是 $\kappa$ 上正规（countably complete）测度 —— **无选择，$\mathsf{ZF}$ 可做**（$\kappa\in j(\bigcap X_n)$ 论证）。
2. $\mathrm{Ult}(V,U)$ 对于 $\kappa$-序列封闭，从而 $P(\kappa)\subseteq M_U$、$U\in M_U$ —— **$\mathsf{AC}_\kappa$ 级**：要让 $\langle[f_\alpha]:\alpha<\kappa\rangle$ 由单个函数表示，须为每个 $\alpha$ 选代表 $f_\alpha$。$\mathsf{ZF}(j)$ 没有这个。
3. Mitchell 序良基性 / 「$U\notin\mathrm{Ult}(V,U)$」 —— **$\mathsf{ZFC}$ 的 Scott–Mitchell 式论证**。

**$\mathsf{ZF}(j)$ 里实际有什么**：$\mathsf{ZF}$ 可做 Łoś 定理，得因式分解 $j=k\circ j_U$，$k:\mathrm{Ult}(V,U)\to V$，$k([\mathrm{id}])=\kappa$。**这个 $k$ 恰好证明 $\mathrm{Ult}(V,U)$ 在「无 $\omega$-下降 $\in$-列」意义下是良基的**（若有 $\langle [f_n]\rangle$ 满足 $[f_{n+1}]\in[f_n]$，则 $\langle k([f_n])\rangle$ 是 $V$ 中的 $\in$-下降 $\omega$-列，与基础公理矛盾），但**不给出 $U\in M_U$**。恰恰缺「$U$ 是 $M$ 的元素」这一步——而它正是第 2 环。

**变体 2b（用 ZF 基本引理做否证）.** 把「$U\notin\mathrm{Ult}(V,U)$」当 $\mathsf{ZF}$ 定理用，再在 $\mathsf{ZF}(j)$ 中证 $U\in\mathrm{Ult}(V,U)$。两头都不成立：(i) 该引理在 Goldberg 的表述中是**$\mathsf{ZFC}$ 的 basic result**，其证明是 Scott 型；$\mathsf{ZF}$ 下的对应物未见于文献（见 §3 Q-E）；(ii) $\mathsf{ZF}(j)$ 证不出 $U\in M_U$（上面的第 2 环）。

**裁决：DEAD END。** 死因：
- **D-E2-1（红线 2）**：$U\in\mathrm{Ult}(V,U)$ 与 $U\lhd j(U)$ 都需要正规超幂的 $\kappa$-（$\kappa_n$-）闭包，$\mathsf{AC}_\kappa$ 级。
- **D-E2-2（红线 2/3）**：收尾所需的 Mitchell 良基性是 $\mathsf{ZFC}$ 定理（Scott–Mitchell），且这一整条正是 Kunen 的 $\mathsf{ZFC}$ 证明换皮，红线 3 命中。
- **D-E2-3（正面障碍）**：$\mathsf{ZF}(j)$ 能做的只有因式 $k:\mathrm{Ult}(V,U)\to V$（它让超幂良基，反而是「单个超幂不会非良基」这一「第二杀手」被**证否**的方向）。

**四道红线过检（E2）**：红线 1＝**触及**（Mitchell 良基性是 $\mathsf{ZFC}$ 的；论证在 $V_\kappa$ 上就跑）；红线 2＝**触及**（D-E2-1/2）；红线 3＝**触及**；红线 4＝遵守。

---

### 2.4 E3（自拟）：Goldberg Lemma 4.6 判据的逆否造反例

**目标.** 用 F4 的判据找矛盾：需要一组 $(U,\delta)$ 满足
$$j(\delta)=\delta,\qquad j(|U|_k)=|U|_k,\qquad U\in F(\delta)\ \text{超滤子},\qquad j(U)\ne U.$$
（前两条 + F4 强制 $j(U)=U$，故若能凑出后一条即得 $\bot$。）

**为什么凑不出（三条，且都很短）：**
1. **「$U$ 由 $j$ 在 $\delta$ 导出」与 $j(\delta)=\delta$ 互斥。** 导出自测度 $U_\delta=\{X\subseteq\delta:\delta\in j(X)\}$ 成立的前提是 $\delta<j(\delta)$（要有 $\delta\in j(\delta)$）。若 $j(\delta)=\delta$ 则 $\delta\notin\delta$，导出自测度不存在。**所以唯一系统性的构造源（导出自测度）与判据的假设永不同时成立。**
2. **剩下的 $U$**（非 $j$-导出的 $F(\delta)$ 元）：Thm 4.7 的证明已说明每个 $U\in F(\delta)$ 被某个 $j^n$ 固定（F4）。要 $j(U)\ne U$ 只能指望 $j$ 在 $F(\delta)$ 上有**周期 $>1$ 的有限循环**（$j^n(U)=U$ 而 $j(U)\ne U$）。造出一个这样的循环需要新想法；$j$ 在序数上单增（$j(\alpha)\ge\alpha$），看不出能给 $F(\delta)$ 造循环的机制。
3. **若真有这样的循环**：$U,j(U),\dots,j^{n-1}(U)$ 同属 $F(\delta)$ 且秩满足 $|j^m(U)|_k=j^m(|U|_k)$。由第 2 条循环中秩也成有限循环；再叠 F6 的「秩层内可良序子集 $<\lambda$」……**唯一能接上的只是这类小体量约束，接不出矛盾**。

**裁决：DEAD END**（无机制；且其「零假设」被 F4/Thm 4.7 逐项覆盖）。死因：**D-E3-1**：判据的可用前提与唯一构造源互斥（第 1 条）；**D-E3-2**：非导出情形已由 Thm 4.7 覆盖，反例要造周期循环，无已知来源。

**四道红线过检（E3）**：红线 1＝**触及**（全部工具止于 $F(\delta)$/rank Berkeley 层面）；红线 2＝**未触**（思路本身不引 AC/DC；只是走不通）；红线 3＝**未触**；红线 4＝遵守。

---

### 2.5 E4（自拟）：Ketonen 秩层、Hartogs 数与「凑到 $\lambda$」

**目标.** 用 F6 的 $\aleph(U_\xi)\le\lambda$ 这一「层内不可良序化到 $\lambda$ 以上」的约束，配合 $j$ 的临界序列，造一个可良序的同秩族。

**观察（本变体留下的、我认为是本报告最有价值的一条结构性观察）.**
$j$ 自造的可良序族，体量全部停在 $\kappa_n$ 这一档：
- 种子自测族 $\{U_\alpha:\alpha<j(\alpha)\}$ 的规模 $\le j(\kappa)=\kappa_1<\lambda$；
- 第 $n$ 层的同族 $\{U_{j^n(\alpha)}\}$ 规模 $\le\kappa_{n+1}<\lambda$；
- 而界是 $\lambda=\sup_n\kappa_n$，**是一个 $\omega$-上确界**。

**要「摸到 $\lambda$」必须把可数多个层并成一条良序**：$\bigcup_{n<\omega}A_n$，$|A_n|\le\kappa_n$。把 $\bigcup_n$ 良序化需要对每层的良序做**逐 $\omega$ 选择**——这恰好是 $\mathsf{DC}$（至少 $\mathsf{AC}_\omega$）。**$\mathsf{ZF}(j)$ 里这条正是缺的。**（注：$\mathsf{ZF}(j)$ 另有 Goldberg 的 wellordered collection lemma（Thm 2.24）提供的弱选择，但它只给「命中集」，不给可数层的**相容良序搭接**。）

**这一观察同时把 E1b 的失败机理说清了**：界 $\lambda$ 不是巧合，它就是「$j$ 的可良序产能」的 $\omega$-上确界；越想超过它，就越需要一条 $\mathsf{ZF}(j)$ 恰恰没有的 $\omega$-选择。

**裁决：DEAD END**。死因：**D-E4-1（红线 2）**：需要 $\omega$-选择搭接层序；**D-E4-2**：无独立构造，止于对 F5/F6 的解读。

**四道红线过检（E4）**：红线 1＝**触及**；红线 2＝**触及**；红线 3＝**未触**；红线 4＝遵守。

---

## 3 存活候选：0 个（如实汇报）

**为什么不是 0 个「因为没想」：**

1. **该方向的正面产出已被文献做满，而且是一个顶级作者做的。** Goldberg 2023 APAL §4 几乎就是这个方向的完整答案：almost linearity (Thm 4.7)、filter extension (Thm 4.14)、club 滤子的 atomicity (Thm 4.12)、反射序的几乎线性 (Thm 4.13)、几乎维数的几乎分划 (Thm 4.11)。**一个方向的「工具箱」被做到这种密集程度，说明其中的障碍不是遗漏，而是其结构本身。**
2. **这些结论是「正面结构」，不是「要矛盾」。** 它们说的是 $\mathsf{ZF}(j)$ **蕴含** 很强的选择型原理与滤子结构（Thm 2.24 的 wellordered collection、Thm 3.13 的可测后继基数、Thm 4.14 的滤子扩张），不是「蕴含矛盾」。这条方向越成功，越说明路已经走到「把 $\mathsf{ZF}(j)$ 变成结构丰富」的一侧。
3. **强度层级的硬伤（红线 1）**。F1–F6 全部止于 rank Berkeley（$j$ 的一个推论）。也就是说这一整套续述一支都碰不到「$j$ 是全 $V$ 上的类嵌入」这条**真正的全局性**；它们只用到 $\kappa_\omega$ 层。**任何在这里造出的矛盾都会被读成「rank Berkeley 不存在」，而不是「$\mathsf{ZF}(j)$ 不一致」。** 这已经是本方向能给的最强诊断。
4. **第一杀手（无 DC）的升级版**。本方向真正的墙不是 DC 本身，而是**「没有链要 DC 才差」**：只要给一条集合大小的 $\omega$-链或一个显式秩，$\mathsf{ZF}$ 就够（Thm 4.2）；而 $j$ 造不出这样的链（F4），因为它会把自己的轨道按在有限周期上。

**登记为「技术性待查、不得计入存活」的两个问题：**

- **Q-E1（ZFC→ZF 的 Mitchell 良基性）.** Mitchell 序（在 countably complete 正规测度上）是否可在 $\mathsf{ZF}$ 中证明良基（不需 DC/AC）？
  - 若能：E2 的最外层少一个 AC 缺口。
  - 即使能：E2 仍卡在 $U\in\mathrm{Ult}(V,U)$（$\kappa$-闭包）。
  - ⇒ **不是路线，只是记账**；且其证明是 Scott–Mitchell 式，随时可能再暴露一处 AC。
- **Q-E2（自包含测度的无闭包版本）.** $\mathsf{ZF}(j)$ 是否能不用 $\kappa$-闭包证 $U\lhd j(U)$（或 $U\in\mathrm{Ult}(V,U)$）？
  - 若同时 Q-E1 为「能」，则 $\mathsf{ZF}(j)$ 直接矛盾——即当代问提级。
  - 但我方**没有任何理由**认为它可证：$\mathsf{ZF}(j)$ 唯一拿得到的是因式 $k:M_U\to V$，它恰好把 $U\propto M_U$ 的方向遮住。

**结论：本方向 0 个 SURVIVED。** 若汇总表需要一个「本方向最有信息量的一句」，我建议：**方向 E 是「已被高强度开采」的方向，其全部可用工具都止于 rank Berkeley 级，且其核心良基性障碍在与 $j$-轨道相遇时被两端封死；不建议在本方向继续投入。**

---

## 4 高价值死胡同墓碑（可复用红线，7 条）

1. **「wellfounded」两义律**：$\mathsf{ZF}$ 中「无 $\omega$-下降列 (L)」与「良基 (W)」只差 DC，(W)⇒(L) 但反之不然。**要收尾必须交出一条集合大小的 $\omega$-链或显式秩**；只交「无最小元的族」不算。本方向一切「无 DC」论证的精准形态都在这里。
2. **$j$-轨道的最终常值律**（F4）：$j$ 把 $F(\delta)$ 的每个元（$\delta$ 为 $j$-固定）在某个 $j^n$ 下固定（因 Ketonen 秩被固定 + Lemma 4.6）。**故「$j$-迭代产生下降链」的结构性阻断不是缺少想法，而是定理反证。**
3. **space 单调律**：seed 序（Ketonen 序扩张它）的 space 单调（$U<_S W\Rightarrow\mathrm{sp}(U)\le\mathrm{sp}(W)$）；$j$-轨道 space 严格增（$\kappa_n$）。**方向永远不对。**
4. **自包含测度的两处 AC**：$U\lhd U$（或 $U\lhd j(U)$）在 ZFC 要走「超幂 $\kappa$-闭包 ⇒ $U\in M$」；$\mathsf{ZF}(j)$ 只给因式 $k:M\to V$，**不给 $U\in M$**。不要以为因式 $k$ 能替代封闭性。
5. **强度层级的悬崖**：任何止于 $F(\delta)$/rank Berkeley 的工具，都只对「$j$ 的推论」说话；**它们造出的矛盾只能是 $\neg$rank Berkeley，不是 $\neg\mathsf{ZF}(j)$**。凡是没有超出 $\kappa_\omega$ 层的论证，先过这条。
6. **「界 $\lambda$ 的取法就是提醒」**：$\lambda=\sup_n\kappa_n$ 是 $\omega$-上确界；$j$ 自造的可良序族全部 $<\kappa_n$。要触界必须做沿临界序列的 $\omega$-选择——**一个 $\mathsf{ZF}(j)$ 已知缺的 DC**。这条可以当作对 E1b/E4 一句话判死的模板。
7. **别把 ZFC 基本引理当 ZF 定理用**：「$U\notin\mathrm{Ult}(V,U)$」是 $\mathsf{ZFC}$ 的 basic result；在 $\mathsf{ZF}(j)$ 中把它当前提（无论正向还是逆否）都是红线 2/3。
8. **别把「由 $j$ 导出」和「$j$ 固定 space」放在同一条**：$\delta$ 上导出自测度需 $\delta<j(\delta)$；而判据要 $j(\delta)=\delta$。**这是本方向最便宜的一记防呆。**

---

## 5 自检声明

### 5.1 四道红线逐变体过检汇总

| 子变体 | 红线 1：$I_0/I_1$ 强度校准 | 红线 2：无 AC/DC 底线 | 红线 3：已知文献边界 | 红线 4：只读纪律 |
|---|---|---|---|---|
| E1a | **触及**（全程止于 rank Berkeley 级，F7） | **触及**（D-E1a-3；§1.1 的 (1)(2) 混淆） | **触及**（重走 Goldberg） | 遵守 |
| E1b | **触及**（Thm 4.7/Prop 4.8 只从 rank Berkeley 得） | **触及**（D-E1b-2：$\omega$-选择搭层） | **触及**（否命题仍是 almost UA 编队内） | 遵守 |
| E2 | **触及**（Mitchell 良基性是 ZFC） | **触及**（D-E2-1/2） | **触及**（Kunen 的 Mitchell 版重述） | 遵守 |
| E3 | **触及** | 未触 | 未触 | 遵守 |
| E4 | **触及** | **触及**（D-E4-1） | 未触 | 遵守 |

> 说明：「触及」= 该子变体一旦把论证写全，会碰到这条红线 ⇒ 按任务书 §一.3 判死；「未触」= 该变体自身不涉及该红线（但仍有其他死因）。所有五个子变体均已判 DEAD END（见 §2）。

### 5.2 四大绝对禁区核对

- **禁区 1（共同见证 / 相干超幂 / 种子级共同见证 / 可数测试同步 / 可数辅助行打包为 $j$-相容种子系统）**：**未触碰**。本报告只用「导出自测度 / Ketonen 序 / Mitchell 序 / rank Berkeley」这一套文献对象，未引入任何「共同见证」「相干超幂」「种子系统」概念，也未引用 `work/ds_D_common_witness.md` 一线。
- **禁区 2（第 19–27 轮读数与外壳线：$R(t)$、$H_B$、`LagCancellation`）**：**未触碰**。全文不含这些对象，也不含「两图 / 读数 / 外壳」的语言。
- **禁区 3（最小失败秩 $\rho^*\ge\kappa\implies j(\rho^*)>\rho^*$）**：**未触碰**。未提 $\rho^*$，未给任何「压缩进无不动点区间」的构造。
- **禁区 4（J 扩成弱正规理想保 $S_c$ 为正；$j$-不变理想中造 $S\in I^+\wedge j(S)\in I$；用局部 $Q_i$ 尾列证 $j\upharpoonright\mathrm{HOD}$ 的 $\omega$-可和性）**：**未触碰**。本报告不用弱正规理想、不用 $Q_i$ 尾列、不涉及 HOD。

### 5.3 只读纪律 / 范围 / 工具

- **只写** `work/ds_NS5_ultrafilter_algebra_ketonen.md`。未修改 `STATUS.md`、未触碰 `01_主线/`、`02_…`、`03_辅助/`、`04_审计/`、`05_Lean形式化/`，未新建或修改 Lean 文件。
- **未读** `work/gpt_log/`、未读 `D:\CodexData\`。
- 检索过程中**没有**出现 `gpt_log` 路径（本次 web 搜索返回的是公开文献；系统 `grep` 只作用于本会话的临时抓取文件与 `STATUS.md`）。
- **skill 检查**：目录中无集合论匹配项，已在文首写明。
- 未对 $\mathsf{ZF}(j)$ 作越界断言：全文只说「本轮判死 / 未发现可行机制」，**未声称已证伪或已证相容**。对「$\mathsf{ZF}(j)$ 是否不一致」我没有立场；本报告只报告「本方向 0 存活」。
- 所有文献引述均**逐段对照原文**（arXiv 2106.05916 v3 全文 HTML + NSF 全文本 + arXiv 1810.04284 全文）；凡属我自己的「转述/推断」已在该条标「转述」或「本报告观察」。

### 5.4 自检：本报告有没有「自行往下展开完整证明」？

没有。五个子变体全部在「一轮内判死」的层级停止：给出死因（引用 + 一句机制），不给证明展开。§3 的两个 Q-E 只是记账，明确标注「不得计入存活」。

---

## 附录 A　定义速查（自含，便于复核时不查原文）

- **导出自测度**：$j:M\to N$ 初等、$X\in M$、$a\in j(X)$。$M$-超滤子 $U=\{Y\in M:Y\subseteq X,\ a\in j(Y)\}$，称 $U$ 由 $j$ **用** $a$ 从 $X$ 导出。取 $M=V$、$X=\delta$、$a=\delta$（需 $\delta<X$ 情形下的 $\delta\in j(\delta)$）得「$\delta$ 上的导出自测度 $U_\delta$」。**成立的必要前提是 $\delta<j(\delta)$**；此条是 §2.4 的死因 D-E3-1。
- **Ketonen 序（超滤子版）**：countably complete、uniform 超滤子 $U,W$（在序数上），
  $U<_{k}W$ 如果存在一列 $W$-almost all $\alpha$ 上定义的 countably complete 超滤子 $\langle U_\alpha\rangle$（$U_\alpha$ 在 $\alpha$ 上），使得对一切 $X\subseteq\mathrm{sp}(U)$：
  $$X\in U\iff X\cap\alpha\in U_\alpha\quad(W\text{-almost all }\alpha).$$
  它**扩张 seed 序**；且在 $\mathsf{AC}$ 下「Ketonen 序线性 $\iff$ Ultrapower Axiom（UA）」。
- **Ketonen 序（滤子版）**：把上式中的 Ultrafilter 换成 filter，并且只在 **wellfounded filters $\mathcal F(\delta)$** 上定义；这个版本的良基性是 $\mathsf{ZF}$ 定理（Thm 4.2），且带**显式秩** $F\mapsto\xi(F)$。
- **seed 序**：$U<_S W$ 如果有一对**比较** $(i_0,i_1):(M_{U},M_{W})\to N$（$i_0\circ j_U=i_1\circ j_W$）使得 $i_0([\mathrm{id}]_U)<i_1([\mathrm{id}]_W)$。$U<_S W\Rightarrow \mathrm{sp}(U)\le\mathrm{sp}(W)$（Lemma 4.3）。
- **Mitchell 序**：$U\lhd W$ 如果 $U\in\mathrm{Ult}(V,W)$（即 $U$ 属于 $W$-超幂的论域）。限制到正规测度上是严格偏序，$\mathsf{ZFC}$ 下良基（Mitchell 1974；Steel 证明其刻划）。
- **内部关系 $\sqsubset$**：$E\sqsubset F$ 如果对一切 $x\in M_F$ 有 $j_E\restriction x\in M_F$。它是 Mitchell 序的推广（用于 extender、rank-to-rank 情形）。
- **wellfounded filter**：滤子 $F$ 在集合 $X$ 上，$\gamma$-wellfounded 指缩积 ${}^{\gamma}X/F$ 良基；**wellfounded** 指对所有序数 $\gamma$ 成立。（$^{\gamma}X$ = 从 $\gamma$ 到 $X$ 的函数全体。）注意：**这强到蕴含「$F$ 对所有 $\gamma$ 都有良基缩积」**，不是「$F$ 上没有 $\omega$-链」这种弱读法。
- **$\kappa_n(j)$、$\kappa_\omega(j)$**：$\kappa_0=\mathrm{crit}(j)$，$\kappa_{n+1}=j(\kappa_n)$，$\lambda:=\kappa_\omega(j)=\sup_{n<\omega}\kappa_n$。$j(\lambda)=\lambda$（连续性），$j(\kappa_\omega)=\kappa_\omega$ 但 $\kappa_\omega$ 不在 $j$ 的像里（unbounded 上确界）。
- **rank Berkeley**：$\lambda$ 是 rank Berkeley 如果对一切 $\alpha<\lambda\le\zeta$ 存在非平凡初等 $j:V_\zeta\to V_\zeta$ 使 $\alpha<\mathrm{crit}(j)<\lambda$ 且 $j(\lambda)=\lambda$。（$j:V\to V$ $\Rightarrow$ $\kappa_\omega(j)$ 是 rank Berkeley，Prop 2.1。）
- **scott 秩 / scott 基数**：$\mathrm{scott}(X)$ 是使 $|X|\le|V_\alpha|$ 的最小 $\alpha$；scott 基数 $|X|$ 是秩 $\mathrm{scott}(X)$ 中与 $X$ 等势的那些集合组成的族。「$|A|\le\lambda$」在 Choiceless 语境下按 scott 基数读。
- **Hartogs 数 $\aleph(X)$**：不能注入 $X$ 的最小序数。在本报告里只用在「$\aleph$ 与可良序子集体量」的对照（F6）。

---

## 附录 B　逐条引文原文（verbatim，供复核）

1. **F1（APAL 版，§4.1 开头）**
   > “The Ketonen order is a wellfounded partial order of countably complete filters introduced in the author's thesis [4]. The wellfoundedness of the Ketonen order cannot be proved without appeal to the Axiom of Dependent Choice (DC), and so to avoid using DC in our applications below, we work instead with the Ketonen order on wellfounded filters, whose wellfoundedness can be proved in ZF alone.”

2. **F2（§3「Filters」前的定义）**
   > “A filter $F$ on a set $X$ is $\gamma$-wellfounded if the reduced product ${}^\gamma X/F$ is wellfounded. We say that $F$ is wellfounded if it is $\gamma$-wellfounded for all ordinals $\gamma$.”

3. **F3（Lemma 3.7）**
   > “Suppose $\nu$ is an ordinal such that $V_\nu\prec_{\Sigma_1}V$ and $\pi:V_\nu\to V_\nu$ is an elementary embedding. If $D$ is an ultrafilter derived from $\pi$, then $\pi(D)$ is wellfounded.”

4. **F4（Lemma 4.6）**
   > “Suppose $U\in F(\delta)$ is an ultrafilter, $V_\alpha\prec_{\Sigma_1}V$, and $j:V_\alpha\to V_\alpha$ is an elementary embedding fixing $\delta$ and $|U|_k$. Then $j(U)=U$.”

5. **Thm 4.2 的秩句**
   > “We claim that the map $F\mapsto \xi(F)$ ranks the Ketonen order restricted to the predecessors of $G$, which will complete the proof.”

6. **F7（Prop 2.1）**
   > “Proposition 2.1 (NBG). If $j:V\to V$ is a nontrivial elementary embedding, then $\kappa_\omega(j)$ is rank Berkeley.”

7. **seed 序的 space 单调（The seed order, Lemma 4.3）**
   > “Suppose $U,W\in\mathrm{Un}$ and $U<_S W$. Then $\mathrm{sp}(U)\le\mathrm{sp}(W)$.”

8. **「Ketonen 序线性 $\iff$ UA」（The seed order, Theorem 1.3 / Thm 5.15 的推论）**
   > “The following are equivalent: (1) The Ketonen order is linear. (2) The Ultrapower Axiom holds.”

9. **$U\notin\mathrm{Ult}(V,U)$ 的 $\mathsf{ZFC}$ 身份（Goldberg, Rank-to-rank…，引言）**
   > “A basic result in the theory of large cardinals states that a countably complete ultrafilter $U$ is never an element of the inner model $\mathrm{Ult}(V,U)$, the ultrapower of the universe of sets $V$ by $U$.”

10. **同时保留一句反面提醒（Goldberg 2023 APAL Thm 4.14 的结论方向）**
    > “Assume there is an elementary embedding from the universe of sets to itself. Then for a closed unbounded class of cardinals $\kappa$, every $\kappa$-complete filter on an ordinal extends to a $\kappa$-complete ultrafilter.”

    这一句是本方向的**正面输出**：$\mathsf{ZF}(j)$ 蕴含一个很强的滤子扩张原则，**不是**矛盾。它是我判「本方向已被做满」的直接依据之一（§3 第 2 条）。

---

## 附录 C　本轮未采纳、但建议复核时留档的观察（不构成新变体）

- **C1（$j$-轨道的 space 上升是显式可算的）**：$U=\mathrm{meas}(j)$ 在 $\kappa=\mathrm{crit}(j)$ 上，则 $\mathrm{sp}(j^n(U))=\kappa_n$ 严格增；而 Ketonen-下降要求 space 不增。**这是「方向永远不对」的算式版**（§4 墓碑 3）。
- **C2（$F(\delta)$ 的「$j$-固定」不是因为 $\delta$ 大）**：Lemma 4.6 的假设只要 $V_\alpha\prec_{\Sigma_1}V$（即 $j:V_\alpha\to V_\alpha$ 的存在所在的那一层），并不要求 $\alpha$ 超过 $\delta$ 多少；所以「取更大的高度来绕过固定性」这条路在本方向**无效**。这条与禁区 2 的「加高绕不开」是同一个形状，但对象完全不同，不是重复禁区 2 的论证。
- **C3（$\lambda$ 与 $\omega$-选择的绑定）**：F5 的界恰为 $\lambda=\sup_n\kappa_n$，而 $j$ 自造的每个可良序族都 $<\kappa_n$；把 $\omega$ 个这样的族并起来良序化就是一次 $\omega$-选择。**这说明「$\lambda$ 这个界」本身就是 $\mathsf{ZF}(j)$ 缺 $\omega$-选择这一事实的账面投影**，而不是一个可以优化的技术常数。
- **C4（若 Q-E1、Q-E2 双双为「能」会怎样）**：那时 $\mathsf{ZF}(j)\vdash U\lhd U$，与最好的 $\mathsf{ZF}$-级 Mitchell 良基性直接矛盾——**这是本方向唯一的真实「逃生口」形状**，理论上足以构成反证。但我方对 Q-E1 无任何证据，对 Q-E2 反而有明确的反向直觉（因式 $k:M\to V$ 把方向遮住），故**不得记入存活**。此条仅供 Gemini 用于将来排雷时的红旗：若有人声称在 $\mathsf{ZF}$ 中证了 Mitchell 良基，应立即去查其是否偷用了 $\kappa$-闭包。

---

## 6 文献 URL 清单

1. G. Goldberg, *Measurable cardinals and choiceless axioms*, APAL 175 (2024) 103323；arXiv:2106.05916 —— [HTML v3](https://arxiv.org/html/2106.05916v3)、[NSF 全文 XML](https://par.nsf.gov/biblio/10472499/media/xml)（§3 的定义与 Lemma 3.7、§4.1 的 F1 原文、Theorem 4.2/4.7/4.14、Lemma 4.6、Prop 4.8、Prop 2.1）
2. G. Goldberg, *The seed order*, arXiv:1810.04284 —— [ar5iv 全文](https://ar5iv.labs.arxiv.org/html/1810.04284)（Ketonen 序的定义、扩张 seed 序、Lemma 4.3 的 space 单调、Thm 4.14 的良基性证明使用的是「fix a sequence witnessing illfoundedness」）
3. G. Goldberg, *The Ketonen order*, JSL (2020) —— [Cambridge 摘要页](http://core-prod.cambridgecore.org/core/journals/journal-of-symbolic-logic/article/abs/ketonen-order/CE9B0DA4730F24071B3D3A0FD6FCD42E)
4. G. Goldberg, *Rank-to-rank embeddings and Steel's conjecture* —— [PDF](https://math.berkeley.edu/~goldberg/Papers/RankIntoRankEmbeddingsAndSteel'sConjecture.pdf)（「$U\notin\mathrm{Ult}(V,U)$ 是 basic result」）
5. J. R. Steel, *The well-foundedness of the Mitchell order*, JSL —— [Cambridge 摘要页](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/wellfoundedness-of-the-mitchell-order/9A5E7EAD1DB707B6DE7BE8BF6371C4DC)
6. G. Goldberg–F. Schlutzenberg, *Periodicity in the cumulative hierarchy*, arXiv:2006.01103 —— [ar5iv 全文](https://ar5iv.labs.arxiv.org/html/2006.01103)
7. J. P. Aguilera–J. Bagaria–P. Lücke, *Large cardinals, structural reflection, and the HOD Conjecture*, arXiv:2411.11568 —— [ar5iv 全文](https://ar5iv.labs.arxiv.org/html/2411.11568)（ultraexacting 相对 $I_0$ 与 ZFC 相容；用于 F7 的强度校准）
8. 本项目：`work/27_deepseek_new_directions_screening.md`（任务书）、`work/05_literature.md`（本项目既有文献边界，未改）

---

**收尾一句**：本方向（NS5 / E）五个子变体全部 DEAD END，0 个存活。最有复用价值的是 §4 的墓碑 1、2、5、6（「wellfounded 两义」「$j$-轨道最终常值」「强度悬崖」「界 $\lambda$ 的 $\omega$-上确界性」）。
