# S1 精读：Goldberg《A canonical model of set theory》（2026-12-27，20 页）

- 输入：`work/papers_202612/CanonicalModel.txt`（792 行，含 `<<<PAGE n>>>` 分页标记）；PDF 为 `work/papers_202612/CanonicalModel.pdf`。
- 本文件行号一律指 txt 行号，页码一律指 PDF 页码。引文均照 txt 复制（PDF 抽取造成的换行合并为空格）；**txt 丢失上标/下标处**在括号内还原（如 `N M` 实为 $N^M$，`Cη` 实为 $C_\eta$，`N V [G]` 实为 $N^{V[G]}$），不改变原句内容。
- Skill 检查：已看 `<available_skills>`，**没有**匹配「集合论/数学预印本精读」的 skill（office 系列只做 Office/PDF 渲染，不适用）。本任务用 `read`/`grep`/`web_search` 完成。
- 工具限制（影响第 6 节）：`web_fetch` 走 DeepSeek fetch 端点报 HTTP 404；shell 出网失败（curl 报 `Failed to connect ... over proxy 127.0.0.1`，检查 65532 等端口无监听）。**在线核实只能依赖 web_search 返回的摘要快照（检索日 2026-12-28）**，均按「二手来源」标注，未逐页核对原文（本地已有的 txt 除外）。
- 阅读范围：全文 792 行（含参考文献至第 20 页）。

---

## 0. 论文身份、结构与全局假设

- 标题页（p. 1，L3–5）：`A canonical model of set theory` / `Berkeley Inner Model Theory Group` / `December 27, 2026`。
  - 注意：web_search 快照里 Goldberg 主页上的同名 PDF 显示 `December 26, 2026`（见 §6）。本地 txt 是 Dec 27。**版本/日期有 1 天出入**，未解决。
- 摘要（p. 1，L7–10）逐字：
  > Building on breakthroughs of Blue–Larson–Sargsyan [1] and Poveda [14], we construct a model of the Axiom of Determinacy that is both canonical and universal in the sense of Woodin’s Ultimate L program [25]. As an application, we refute the HOD conjecture from the assumption of ZFC plus a proper class of extendible cardinals.
- 作者自述（p. 1，L11–16，小标题 `An invitation`）：见 §5。
- 全局假设（p. 2，L52，逐字）：
  > We work throughout in ZFC assuming a proper class of supercompact cardinals.
- 章节定位（行号）：
  - §1 Introduction：L17–65
  - §2.1 Canonical sets of ordinals：L66–110
  - §2.2 Consequences of invariance：L111–171
  - §2.3 The invariance of canonicity：L172–247
  - §2.4 Poveda’s forcing and canonical functions：L248–414
  - §2.5 The absoluteness of canonical sets：L415–481
  - §2.6 A sealing theorem：L482–525
  - §2.7 Stationary towers and Lévy collapses：L526–587
  - §3.1 Universality and transference：L588–706
  - §3.2 The HOD conjecture：L707–730
  - AI Statement：L731–737；References：L738–792
- 文中「主定理」预告（p. 2，L53–58、L64–65）：
  > Theorem (Canonicity). The inner model N satisfies the Axiom of Determinacy. The cardinal ω1 is supercompact in N. The theory of N is invariant under set forcing. See Theorem 2.5 and Corollaries 2.9 and 2.11.
  >
  > Theorem (Universality). All large cardinals above the first extendible cardinal are absolute to N. Moreover, if λ is a singular limit of extendible cardinals then (λ+)N = λ+. See Theorem 3.10 and Proposition 3.13.
  >
  > Theorem 3.11. If there is a proper class of extendible cardinals, the HOD conjecture is false.

---

## 1. 定义清单（逐字原文）

### 1.1 Galvin–Hajnal 序与秩（§2.1，p. 2，L73–77）

> Let G denote the class of functions f : Pω1(X) → Ord. We refer to X as the support of f, denoted Xf. The Galvin–Hajnal order is defined on f, g ∈ G by
> f <GH g ⇐⇒ f(a ∩ Xf) < g(a ∩ Xg) for a club of a ∈ Pω1(Xf ∪ Xg).
> We define ≤GH similarly. The class G<κ consists of all f ∈ G with |Xf| < κ. The Galvin–Hajnal rank of f in (G<κ, <GH) is denoted by ||f||κ.

**关于「rank 的精确公式」**：原文**没有**给出 $||f||_\kappa$ 的显式公式；它只是 $(G_{<\kappa},<_{GH})$ 中的序数秩记号（作者也没有在文中另证 $<_{GH}$ 良基，只在使用中把它当作秩）。原文给出的「精确关系式」是 <_GH 的定义，以及 p. 5 L187 的等价刻画：
> There is a basic connection between stationary tower forcing and the Galvin–Hajnal order: if f, g ∈ G<κ,
> f <GH g ⇐⇒ ⊩Q<κ j(f)(j[Xf]) < j(g)(j[Xg]). (GH)

### 1.2 Definition 2.1（p. 2–3，L78–85）——κ-canonical function / set

> Definition 2.1. • A function f ∈ G<κ is κ-canonical if it is the ≤GH-least function in G<κ of Galvin–Hajnal rank ||f||κ.
> • A set of ordinals S is κ-canonical if its preimage under any κ-canonical function either contains or is disjoint from a club.
> • A function or set is canonical if it is κ-canonical for some supercompact cardinal κ.
> • The canonical subsets of η are denoted by Cη.

要点：
- 「preimage」指 $f^{-1}[S]\subseteq P_{\omega_1}(X_f)$；「contains or is disjoint from a club」是在 $P_{\omega_1}(X_f)$ 上谈 club。
- 「any κ-canonical function」没有把 $X_f$ 与 $S$ 的支撑挂钩，量词范围是全部 $\kappa$-canonical $f$。
- 紧随其后的作者自注（L86–89）：此定义由 Cor 2.14 动机（一个 supercompact 处 canonical ⇒ 所有 supercompact 处 canonical）；「At this point, it is not obvious that constant functions and singleton sets are canonical. (This follows from Theorem 2.13 and Theorem 2.3 (1).)」

### 1.3 Definition 2.2（p. 3，L90–99）——内模型 N

> Definition 2.2. Let N be the smallest inner model containing all canonical sets of ordinals and closed under a predicate for the club filters on Pω1(X) for all X ∈ N.
> Equivalently,
> N = ⋃_{η∈Ord} L(Cη)[Fη]
> where Fη denotes the club filter on Pω1(Cη). Let F⃗ denote the predicate {(η, A) : A ∈ Fη} and let
> N = (N, F⃗ ∩ N)

要点/存疑：
- 原文用「最小的内模型」+「对所有 $X\in N$ 封闭于 club filter 谓词」，这是**蕴含式（impredicative）**的刻画；「Equivalently」后的并式 $N=\bigcup_{\eta}L(C_\eta)[F_\eta]$ 是作者给出的构造性写法，但两者的等价性在文中没有证明。
- 最后一句 `N = (N, F⃗ ∩ N)`（txt 如此；语义应是带谓词的结构 $(N,\in,\vec F\cap N)$），有排版/记号压缩；阅读时要小心。
- 文中没有定义「inner model」的标准含义（默认：含所有序数的传递类模型）。

### 1.4 Definition 2.12（p. 5，L175–184）——Q<κ-canonical 的 stationary tower 版

> Definition 2.12. • A function f ∈ G<κ is Q<κ-canonical if there is an ordinal ξ such that for any Q<κ-generic ultrapower j : V → M,
> j(f)(j[Xf]) = ξ
> In this case, we say f represents ξ at κ.
> • A function f : Pω1(X) → Ord is hereditarily Q<κ-canonical if f ↾ Pω1(Y ) is Q<κ-canonical for every Y ⊆ X.
> • A set of ordinals S is Q<κ-canonical if there is a set T such that for any Q<κ-generic ultrapower j : V → M,
> j(S) = T
> We refer to T as the canonical image of S at κ.

### 1.5 其余定义（§2、§3）

- **Definition 2.17**（p. 8，L298–300）：
  > • If P is a transitive model and α ∈ P is an ordinal, Pα = P ∩ Vα.
  > • If P ⊆ Q are inner models, we say P is stationary correct in Q below δ if for all X ∈ Pδ, every P -stationary subset of (Pω1(X))P remains stationary in Q.
- **Definition 2.25**（p. 11，L422–425）：
  > A total master condition for M is a condition q ∈ P such that for every dense D ⊆ P in M, there is some r ∈ D ∩ M with q ≤ r.
  > We say P is totally proper if for all sufficiently large θ, all countable M ⪯ Vθ with P ∈ M, and all p ∈ P ∩ M, there is a total master condition for M extending p.
  （继引 Eisworth–Roitman [3, Proposition 3.3]：totally proper ⇔ proper + countably distributive。）
- **Definition 3.4**（p. 16，L647–651，引 Hamkins [5]、Usuba [21]）：δ-cover property、δ-approximated、δ-approximation property，逐字：
  > • W has the δ-cover property if every σ ∈ Pδ(W ) is covered by some τ ∈ (Pδ(W ))W .
  > • A set A ⊆ W is δ-approximated by W if A ∩ σ ∈ W for all σ ∈ (Pδ(W ))W .
  > • W has the δ-approximation property if every set δ-approximated by W belongs to W .
- **Definition 3.5**（p. 17，L654–658）：weak extender model of「δ is supercompact」（$W$ 内模型；对每个序数 $\alpha$ 有 normal fine δ-complete $U$ on $P_\delta(W_\alpha)$ 满足三项）。逐字：
  > Definition 3.5. An inner model W is a weak extender model of δ is supercompact if for all ordinals α, there is a normal fine δ-complete ultrafilter U on Pδ(Wα) such that:
  > (1) (Pδ(Wα))W ∈ U.
  > (2) U ∩ W ∈ W .
  > (3) For U-almost all σ ∈ Pδ(Wα), the transitive collapse of σ has the form W¯α.

**记号**（用于读后面的定理）：$Q_{<\kappa}$ = countable stationary tower（引 [8]）；$\mathrm{Col}(\omega,<\kappa)$；$P_{\omega_1}(X)$；$\mathcal G$ / $\mathcal G_{<\kappa}$ 如上；$P_\lambda$ = Poveda forcing（p. 7，L249–257：$M_\lambda=(V_{\lambda+\omega},\kappa,\prec,U_n)_{n<\omega}$，条件 = $M_\lambda$ 的可数初等子结构，$X\le Y\iff Y\subseteq X$ 且 $X\cap\kappa$ end-extends $Y\cap\kappa$）；$H^{Pov}$（L296–297 命名）；$X\langle\sigma\rangle=\mathrm{Hull}_{M_\lambda}(X\cup\{\sigma\cap V_{\lambda+n}:n<\omega\})$（L307–310）；$\beta_N(\eta)$（L591：$\beta_N(\eta)$=「the set of measures on η that belong to N」）；$\|Y\|$ 与 $P_\delta(X)$（p. 16，L644–646，引 Usuba 的 choiceless set theory 术语）。

---

## 2. 定理清单（§2 与 §3，逐条：原文 + 假设 + 位置）

> 除单条另注外，所有定理都在全局假设 **ZFC + proper class of supercompact cardinals**（L52）之下。

### 2.1 §2 的定理

**Theorem 2.3 (Invariance theorem)** — p. 3，L101–110
- 假设：κ supercompact，$G\subseteq Q_{<\kappa}$ V-generic，$j:V\to M$ 是对应的 generic ultrapower。
- 原文：
  > Theorem 2.3 (Invariance theorem). Suppose κ is a supercompact cardinal, G ⊆ Q<κ is V -generic, and
  > j : V → M
  > is the associated generic ultrapower embedding.
  > (1) j ↾ Ord is independent of the choice of the generic G.
  > (2) A set of ordinals S is canonical if and only if j(S) is independent of the choice of the generic G.
  > (3) N M = N V [G].
  > (4) In a forcing extension of V [G], there is a V -generic filter H ⊆ Col(ω, <κ) such that
  > N V [G] = N V [H]
  （上标在 txt 丢失：应为 $N^M=N^{V[G]}$；$N^{V[G]}=N^{V[H]}$。）
- 四个分句的证明位置：**(1)** p. 9–10，L349–364（经 Poveda forcing；并称「A corollary of this is the answer to Larson’s question [9, p. 11]」L349）；**(2)** p. 7，L238–247（「Proof of Theorems 2.13 (2) and 2.3 (2)」）；**(3)** p. 14，L523–525（Thm 2.29 + Cor 2.18）；**(4)** p. 15，L583–587（Thm 2.31 + Thm 2.24）。
- 依赖：Thm 2.13（2）、Thm 2.15、Thm 2.24、Thm 2.29、Thm 2.31、Cor 2.18、Larson [9]。

**Proposition 2.4** — p. 3，L114–115：`Every set in N is the surjective image of some Cη.` / `N is closed under countable sequences.`（证明用 Thm 2.3(1)(2)。）

**Theorem 2.5** — p. 4，L122–124
> If κ is supercompact and H is Col(ω, <κ)-generic, then after further forcing, there is an elementary embedding from N into N V [H]. As a consequence, the theory of N is invariant under set forcing.
（$N\to N^{V[H]}$，txt 上标丢失。）
- 证明 L125–131：由 Thm 2.3(3)(4) 取一个使之成立的 $H$，homogeneity 给一般情形；第二个结论「standard consequence of the first, tracing back to Solovay [15] and Woodin [23]」。

**Lemma 2.6** — p. 4，L133–134：若 κ supercompact、$j:V\to M$ 为 $Q_{<\kappa}$-generic ultrapower，则对任意 $A\in N$，$j(A)\cap V$ 与 generic 选择无关。

**Theorem 2.7** — p. 4，L140：`For all η, Cη = P (η) ∩ N.`（证明：Lemma 2.6 + Thm 2.3(2)。）
**Theorem 2.8** — p. 4，L142–143：`For any set X ∈ N, the club filter on Pω1(X) restricts to a normal fine ultrafilter in N.`（证明 L144–151：用 Prop 2.4 归约到 $C_\eta$，再用 Thm 2.3(2)+Lemma 2.6。）
**Corollary 2.9** — p. 4，L152：`In N, ω1 is a supercompact cardinal.`
**Theorem 2.10** — p. 4，L153：`Every set of reals in N is universally Baire.`（证明用 Tree Production Lemma [16, Theorem 4.2]，L156–158、L163–167。）
**Corollary 2.11** — p. 5，L168：`The inner model N satisfies ADR.`（即 $N\models\mathrm{AD}_{\mathbb R}$；证明 L169–171：由 Thm 2.10 得 $N\models\mathrm{AD}^+$，再由 ω1 在 N 中 supercompact 与 Ikegami–Trang [6, Theorem 4] 得 $\mathrm{AD}_{\mathbb R}$。）

**Theorem 2.13** — p. 5，L189–191
> Theorem 2.13. Suppose κ ≤ δ are supercompact.
> (1) A function in G<κ is κ-canonical if and only if it is Q<δ-canonical.
> (2) A set of ordinals is κ-canonical if and only if it is Q<δ-canonical.
- 证明：p. 6–7，L203–247（(1) 在 L203–236；(2) 同 L238–247）；核心工具是 Thm 2.15 和「simultaneous stationary reflection」。
- 依赖方向：本定理（(1)）用 Thm 2.15；反过来，本定理的 (2) 被用来证明 Thm 2.3(2)（L238–247）。
**Corollary 2.14** — p. 5，L193–196：函数「canonical at one supercompact above its support ⇒ at all」；集合「canonical at one supercompact ⇒ at every supercompact」。这条被 L87 用来解释 Def 2.1 的「some supercompact」无歧义。

**Theorem 2.15 (Canonical function theorem)** — p. 6，L200–201
> Suppose κ is supercompact. Then every ordinal is represented by a hereditarily Q<κ-canonical function.
- 证明：p. 10–11，L384–414（题注 `Proof of the canonical function theorem`）；用 Poveda 的 Thm 2.16、Cor 2.22、Lemma 2.23、[8, Lemma 3.1.5 and proof of Theorem 3.1.6]、homogeneity。
- 证明末句（L414）：$j(f)(j[X])=\xi$，即 $f$ 在 $\kappa$ 处表示 $\xi$。

**Theorem 2.16 (Poveda)** — p. 7，L260–261
> If j : V → M is a Q<κ-generic ultrapower, there is an M-generic filter H ⊆ j(Pλ) such that ⋃ H = j[Vλ+ω].
- 论文给了证明（L262–295），并用 $H^{Pov}$ 命名该滤子（L296–297）。注：$P_\lambda$ 是 Poveda 的 forcing（L249–257）；这里 $j(P_\lambda)$ 在 M 里解释。

**Corollary 2.18** — p. 8，L301–303：`Suppose G ⊆ Q<κ is V -generic and j : V → M is its generic ultrapower. Then every set in V [G] belongs to a countably closed forcing extension of M. In particular, M is stationary correct in V [G].`

**Theorem 2.24** — p. 11，L417–419
> Theorem 2.24. Every countably distributive proper forcing in Vκ preserves the class of canonical sets of ordinals and their canonical images at κ.
> In particular, in any such extension V [g], (Cη)V [g] = Cη for all ordinals η.
- 本节固定 κ supercompact（L416）；证明 L456–474；依赖：Thm 2.15、Thm 2.27、Lemma 2.26、[3, Proposition 3.3]、[7, Theorem 31.7]、[8, Fact 2.7.3]。
- 相关：**Theorem 2.27**（p. 12，L442–443）：`If f : Pω1(X) → Ord is canonical and represents ξ at κ, then this remains true in V [g] whenever g is generic for a <κ-sized countably distributive proper forcing.`（证明 L444–455，按 ξ 归纳）。
- **Lemma 2.26**（p. 11–12，L430–439）：对 countably distributive proper forcing，给出「$p$ forces $\dot A$ contains a club」的三个等价形式（第三个用 $Q_{<\kappa}$-generic ultrapower 与 total master condition）。**Definition 2.25** 和 **Lemma 2.32** 等为 properness 技术。

**Proposition 2.28** — p. 13，L479–481
> Suppose M0 ⊆ M1 are inner models in which δ is supercompact. Suppose every set in Vδ∩M1 belongs to a <δ-sized countably distributive proper forcing extension M0[H] that is stationary correct in M1 below δ. Then for all η < δ, CM0 η = CM1 η.
（$C^{M_0}_\eta=C^{M_1}_\eta$。）

**Theorem 2.29** — p. 13，L485–487
> Theorem 2.29. Suppose κ is a supercompact cardinal, G ⊆ Q<κ is V -generic, and M = Ult(V, G). Then for any η,
> CM η = CV [G] η
（$C^M_\eta=C^{V[G]}_\eta$。）
- 证明 L520–522：$j(\delta)=\delta$ ⇒ $\delta$ 在 M 中 supercompact；Lévy–Solovay [11] ⇒ $\delta$ 在 $V[G]$ 中 supercompact；再用 Prop 2.28（$M\subseteq V[G]$）。辅助 Lemma 2.30（p. 13，L491–492）。

**Theorem 2.31** — p. 14，L529–530
> There is a V -generic filter H ⊆ Col(ω, <κ) such that V [G][H] is a countably distributive proper forcing extension of both V [G] and V [H].
- 假设（L527–528）：κ 是 Woodin limit of Woodin cardinals，G ⊆ Q<κ 是 V-generic。
- 证明：p. 14–15，L536–582（先证 over $V[G]$ 的 P 是 totally proper，再证 over $V[H]$ 的 quotient proper）；辅助 Lemma 2.32（p. 14，L553–556：generic over 少数 $M\preceq V_\theta$ 的 master condition）。
- 用途：Thm 2.3(4)（L583–587）。

### 2.2 §3 的定理

**Proposition 3.1** — p. 15，L590：`Every countably complete N-ultrafilter on an ordinal belongs to N.`（证明 L591–599，用 Martin–Woodin [12] + Fodor。）

**Proposition 3.2** — p. 15，L600–601：`For any ordinal η, there is a well-ordering of βN(η) that is uniformly definable without parameters in the structure (N , η).`（证明 L604–614。）

**Theorem 3.3** — p. 16，L616–618
> Theorem 3.3. Suppose κ is supercompact and i : V → P is an elementary embedding with critical point greater than κ such that P is closed under <κ-sequences. Then for all ordinals η, i ↾ Cη ∈ N. If in addition Vi(η)+ω ⊆ P , then i ↾ Cη ∈ N P .
（末句：若另有 $V_{i(\eta)+\omega}\subseteq P$，则 $i\upharpoonright C_\eta\in N^P$；txt 上标丢失。）
- 证明 L619–642：取 Prop 3.2 的 uniform injection $\pi:\beta_N(\eta)\to\gamma$，令 $E_\alpha=\{S\in C_\eta:\alpha\in i(S)\}$、$e(\alpha)=\pi(E_\alpha)$，证 $e$ 是 canonical；用 commuting ultrapowers [16, Lemma 4.5(3)]、Thm 2.31 的 H 与 Thm 2.3(4)、Col 的 homogeneity；末段（L640–642）用「$e\in P$ 且 $\kappa$-canonical in $P$」与 Prop 3.2 的 well-order 的绝对于 $V,P$。
- 依赖：Prop 3.2、Thm 2.31/2.3(4)、[16, Lemma 4.5(3)]、[8, Lemma 3.1.5]、homogeneity。

**Theorem 3.6 (Usuba [20], Woodin [26, Theorem 8.30])** — p. 17，L659–660：weak extender model of「δ is supercompact」⇒ δ-approximation 与 δ-cover。（证明 L661–667。）

**Theorem 3.7** — p. 17，L668–669
> Suppose δ is extendible. Then N is a weak extender model of δ is supercompact. As a consequence, N has the δ-cover and δ-approximation properties.
- 证明 L670–683：取 $\lambda>\max\{\alpha,\delta\}$ 使 $V_\lambda\preceq_{\Sigma_2}V$，取 $j:V\to M$ 初等、$\mathrm{crit}(j)=\delta$、$j(\delta)>\lambda$、$V_{j(\lambda)}\subseteq M$；用「N 从任意 supercompact $\kappa<\delta$ $\Sigma_2$-definable」（Cor 2.14）得 $(N^M)_\lambda=N^{V_\lambda}=N_\lambda$；用 Thm 3.3 的末段/首段分别得 $j[N_\alpha]\in N^M$ 与 $j\upharpoonright N_{\alpha+\omega}\in N$；转捩得到 Def 3.5 的三条。
- 依赖：Thm 3.3（两段都用）、Cor 2.14、Def 3.5；随后 L684–687 说「universality of N now follows by generalizing the Hamkins–Woodin results [5], [26, Theorems 8.23, 8.26 and 8.40] ... to the ZF context」。

**Theorem 3.8 (Hamkins)** — p. 17，L688–690：若 δ<γ inaccessible、$W_0,W_1$ 是 $V_\gamma$ 的内模型且都有 δ-cover 与 δ-approximation，且 $W_0\cap H(\delta^+)=W_1\cap H(\delta^+)$，则 $W_0=W_1$。（作者注：直接改编 [26, Theorem 8.15] 到 ZF 内模型语境；[21, Lemma 8] 也够用。）

**Theorem 3.9 (Hamkins)** — p. 17，L691–692：若 δ inaccessible、W 有 δ-cover 与 δ-approximation，则任何 δ 以上的 extendible 在 W 中都 extendible。（证明 L695–701。）

**Theorem 3.10** — p. 18，L705–706
> Theorem 3.10. Above the first extendible cardinal, all large cardinal properties in V are downwards absolute to N.
- **重要：前后文自白（L702–704）**：
  > We state the next theorem somewhat vaguely. Adapting other arguments of Hamkins [5] and Woodin [26], and using the closure of N under ω-sequences, it can be verified for all traditational large cardinal hypotheses.
  （「traditational」是原文拼写，应为 traditional。）也就是说：**这条「universality」是模糊陈述，证明只给了方向没有细节**，而 Thm 3.11 第一步就引用它。

**Theorem 3.11** — p. 18，L708–709
> Theorem 3.11. Assume there is a proper class of extendible cardinals. Then the HOD conjecture is false.
- 证明：L719–729（详见 §3）。该证明没有在本篇内**定义** HOD conjecture / HOD hypothesis（文中仅 L726、L728 出现「HOD hypothesis」，定义只能去 [25] / [24]；见 §6 引的 MO 陈述）。

**Proposition 3.12** — p. 18，L711–712
> Every regular uncountable cardinal is measurable in N via the ω-club filter.
- 证明 L713：`This is immediate from Theorem 2.8 by pushing forward under the sup function.`

**Proposition 3.13** — p. 18，L714–715
> If λ is a singular limit of extendible cardinals, then λ is singular in N and (λ+)N = λ+.
（$(λ^+)^N=\lambda^+$。）
- 证明 L716–718：Thm 3.7 给 N 的 λ-cover ⇒ λ 在 N 中奇异；Woodin [24, Theorem 227] ⇒ $(λ^+)^N$ 在 N 中正则；λ-cover ⇒ $\mathrm{cf}((λ^+)^N)\ge\lambda$；λ 奇异 ⇒ $(λ^+)^N=\lambda^+$。

**关于 Proposition 3.14**：**文中不存在**。全文最大编号是 3.13（grep `3.14` 无命中），不存在 Prop 3.14 或 Thm 3.14；任务表里的「3.14 等」疑为误记。

---

## 3. Theorem 3.11 的完整证明链（逐字引用 + 引用关系）

证明原文（p. 18，L719–729）：
> Proof of Theorem 3.11. In this context N contains a proper class of extendible cardinals by the universality theorem (Theorem 3.10). Using Woodin’s class iteration of collapse forcings [24, proof of Theorem 226], we can force over N to obtain a model W of ZFC with a proper class of extendible cardinals; see [24, Definition 223, Remark 224(2) and Theorem 226(3)]. This forcing is weakly homogeneous, so HODW ⊆ N. By Proposition 3.12 and Proposition 3.13, N satisfies that for a proper class of singular cardinals λ, λ+ is measurable. It follows that there is no injection from λ+ into P (λ) in N, and hence (λ+)HODW < (λ+)N. By the HOD dichotomy theorem [25, Theorem 3.39], the HOD hypothesis fails in W . By cutting W at a supercompact cardinal above its first extendible cardinal, one obtains a set model of ZFC in which there is an extendible cardinal and the HOD hypothesis fails. This refutes the HOD conjecture.

（txt 把上标写平：`HODW` = $\mathrm{HOD}^W$，`(λ+)HODW` = $(λ^+)^{\mathrm{HOD}^W}$。）

分步（→ 表示「依据」）：

| 步 | 内容 | 依据/引用（行号） |
|---|---|---|
| 1 | N 中有 proper class of extendible cardinals | **Thm 3.10**（Universality；L719–720，L705–706，但该定理自称 somewhat vague，见 L702–704） |
| 2 | 在 N 上力迫（Woodin 的 class iteration of collapse forcings）得 W ⊨ ZFC 且 W 有 proper class of extendibles | [24, proof of Theorem 226]；[24, Definition 223, Remark 224(2), Theorem 226(3)]（L720–723） |
| 3 | 该力迫 weakly homogeneous ⇒ HOD^W ⊆ N | L723 |
| 4 | N 满足：对 proper class 的奇异 λ，λ+ 在 N 中可测 | **Prop 3.12 + Prop 3.13**（L724）；Prop 3.12 ← **Thm 2.8**（L713）；Prop 3.13 ← **Thm 3.7**（λ-cover）＋ Woodin [24, Theorem 227]（L716–718） |
| 5 | 因此在 N 中不存在 λ+ → P(λ) 的单射，故 $(λ^+)^{\mathrm{HOD}^W} < (λ^+)^N$ | L725（「It follows」——**原文未展开**） |
| 6 | 由 HOD dichotomy theorem ⇒ HOD hypothesis 在 W 失败 | **[25, Theorem 3.39]**（L726） |
| 7 | 在 W 的第一个 extendible 之上的 supercompact 处截断，得 ZFC 集合模型：有 extendible 且 HOD hypothesis 失败；Thus HOD conjecture 被推翻 | L727–729（原文未展开「为什么 W 中有这样的 supercompact、截断为何保持失败」） |

**底层依赖（从 Step 4 向下展开）**：
- Prop 3.12 的证明只说「immediate from Theorem 2.8 by pushing forward under the sup function」（L713）。Thm 2.8（L142–143）本身依赖 Prop 2.4、Thm 2.3(2)、Lemma 2.6。
- Prop 3.13 依赖 **Thm 3.7**（L668–669）。Thm 3.7 的证明（L670–683）依赖：
  - **Thm 3.3**（L616–618：$i\upharpoonright C_\eta\in N$，以及若 $V_{i(\eta)+\omega}\subseteq P$ 则 $i\upharpoonright C_\eta\in N^P$）；
  - **Cor 2.14**（L193–196：「N 从任意 supercompact κ<δ 是 Σ2-definable」见 L672，原文如此）；
  - **Thm 3.6**（Usuba/Woodin，L659–660：weak extender model ⇒ cover + approximation）；
  - Def 3.5（weak extender model 定义）。
- **Thm 3.3** 的证明（L619–642）依赖：Prop 3.2（uniform well-ordering of $\beta_N(\eta)$）、Thm 2.31 + Thm 2.3(4)、[16, Lemma 4.5(3)]（commuting ultrapowers）、[8, Lemma 3.1.5]、Col 的 homogeneity。
- **Thm 3.10** 依赖：Hamkins [5] 与 Woodin [26, Theorems 8.23, 8.26, 8.40] 的 transference 论证 + N 对 ω-sequences 封闭（Cor 2.14/Prop 2.4 一脉）+ Thm 3.8/3.9（Hamkins）。
- **Thm 2.8**（在 Prop 3.12 处用到）反过来依赖 Thm 2.3(2)（canonicity iff generic-independence），而 Thm 2.3(2) 的证明又用 Thm 2.15（Canonical function theorem），后者用 Thm 2.16（Poveda）——**所以「HOD conjecture false」的根在 Poveda 的 arXiv 预印本 [14]**。

**依赖边（仅列原文明确写出或证明中用到的）**：
- `[14] Thm 2.16 → Thm 2.15 → Thm 2.13 → Thm 2.3(2)`（Thm 2.15 用于 2.13(1) 的证明，L210；2.13(1) 用于 2.13(2)，L245）
- `Thm 2.3(2) → Lemma 2.6 → Thm 2.7 / Thm 2.8`（Thm 2.7 证明 L141；Thm 2.8 证明 L149–151）
- `Thm 2.8 → Prop 3.12`（L713）
- `Thm 2.31 → Thm 2.3(4) → Thm 2.5 / Thm 3.3`（2.5 证明 L125–126；3.3 证明 L630–631）
- `Thm 2.24 → Thm 2.3(4)`（L583–587）；`Thm 2.24 → Prop 2.28 → Thm 2.29 → Thm 2.3(3)`（L475、L520–522、L523–525）
- `Thm 3.3 + Cor 2.14 + Thm 3.6 + Def 3.5 → Thm 3.7 → Prop 3.13`（L670–683、L716–718）
- `[24] Thm 227 → Prop 3.13`（L717）；`[5],[26] + Thm 3.8/3.9 → Thm 3.10 → Step 1 of proof 3.11`（L684–706、L719–720）
- `[24] class forcing → W ⊨ ZFC（proper class extendibles）+ HOD^W ⊆ N`；`[25] Thm 3.39 → HOD hypothesis fails in W`；`cut at supercompact → ¬HOD conjecture`（L720–729）
（备注：Cor 2.9 原文没有给出证明段落；Cor 2.11 的证明只有 L169–171 三行，依赖 Thm 2.10、ω1 在 N 中 supercompact 与 [6, Theorem 4]，没有更多展开。）

**读这段时的存疑点**（详见 §8）：
- Step 5 的「measurable in N ⇒ no injection $\lambda^+\to P(\lambda)$ in N」未给推导；在 ZF（N ⊨ AD）中「可测」是经由 ω-club filter 的弱意义，需要额外论证。
- Step 7 的截断（cut）与 supercompact 的存在未展开。
- Step 1 的 Thm 3.10 在原文自称「somewhat vaguely」并只给了证明提示。

---

## 4. 参考文献与我们用到的「外部定理」依赖

- 核心外部依赖：**[14] A. Poveda, *The failure of the Ultimate-L conjecture*, arXiv:2612.36019 (2026)**。文内多处以其 Theorem 2.16 为基石（L260–261 甚至给了重证），并在 L318 引 [14, Lemma 2.12]、L504 引 [14, Lemma 2.6]；这两条在本地 `work/papers_202612/Poveda_2612.36019.txt` 中确实存在（L270 的 Lemma 2.12、L151 的 Lemma 2.6；Poveda 文本抬头 `arXiv:2612.36019v1 [math.LO] 21 Dec 2026`，L34）。**Poveda 是预印本（未审稿）；arXiv abs 页面梗概见 §6。**
- **[1] D. Blue, P. B. Larson, G. Sargsyan, *Nairian models*, arXiv:2501.18958 (2025)**：研究动机来源（L33–35、L44–46），非证明前提。
- **[8] P. B. Larson, *The Stationary Tower***：stationary tower forcing 背景，多处技术引理（[8, Lemma 1.1.21] L319、Lemma 2.5.4/Thm 2.5.20 L320、Fact 2.7.3 L429、Lemma 3.1.5 与 Thm 3.1.6 L405–406、L533–534、L546）。
- **[25] Woodin, *In search of Ultimate-L* (BSL 2017)**：HOD dichotomy [25, Theorem 3.39]（L726）。
- **[24] Woodin, *Suitable extender models I* (JML 2010)**：class iteration of collapse forcings（Thm 226、Def 223、Remark 224(2)、Thm 227，L717、L720–722）。
- **[26] Woodin, *The AD+ duality program, the HOD conjecture, and the Ultimate-L conjecture* (JJM 21 (2026) 165–254)**：weak extender model 结果 Thm 8.30（L659）、8.15（L686）、8.23/8.26/8.40（L685）；引文出现在 L685–686、L698、L790–791。
- **[5] Hamkins 2003**（近似/覆盖）：Thm 3.8、3.9、3.10 的论证基础。
- **[21] Usuba 2021**（choiceless Löwenheim–Skolem）：L686–687 的替代依据、L643–646 的术语。
- **[16] Steel, *The derived model theorem***：Thm 2.10 的 Tree Production Lemma [16, Theorem 4.2]（L156）；Thm 3.3 用 [16, Lemma 4.5(3)]（L626）。
- 其他：[6] Ikegami–Trang（Cor 2.11 用 [6, Theorem 4]）、[11] Lévy–Solovay（Thm 2.29）、[12] Martin–Woodin（Prop 3.1）、[3] Eisworth–Roitman（totally proper 刻画）、[15]/[23]（Thm 2.5 证明中提）、[9] Larson notes（Thm 2.3(1)「answers Larson’s question」）、[17] Steel unpublished notes、[18] Taranovsky FOM mailing list（动机）、[19]/[22] Usuba、[2] Cummings（quotient forcing）、[10] Larson AD+ intro。
- **文中没有出现字面为 “External theorem” 的字样**（grep 无命中）；「外部定理」在本文件里指所有编号引用的既有结果。

---

## 5. 作者自述与 AI Statement（逐字）

### 5.1 「An invitation」（p. 1，L11–16）逐字：

> An invitation
> This is the first joint publication of the Berkeley Inner Model Theory Group. The paper in its current form was written by Gabriel Goldberg. More authors may be added as the paper is improved. The research involved significant use of AI; see the AI statement below. AI was also used for proofreading and editing the paper. The Berkeley inner model theory seminar will begin online next month. Anyone who wishes to participate is welcome to join.

要点：**首次联合发表**；当前版本由 **Gabriel Goldberg** 执笔；**可能再加作者**；**AI 被用于研究本身与校对/编辑**；**下月开线上 Berkeley 内模型研讨会**。文头署名仍为组名 `Berkeley Inner Model Theory Group`（L4），所以「作者」身份在版本间不稳定。

### 5.2 AI Statement（p. 19，L732–737）逐字：

> AI Statement
> This research involved significant use of AI. The main contribution, the definition of the model N, was discovered in a long series of conversations with GPT-6.3 Astra. The central stationary tower constructions are due to Astra, but the key ideas come from Poveda’s breakthrough [14]. We are grateful to Elliot Glazer for running an extensive AI audit of this material.

要点（直译）：本研究**大量使用 AI**；**主要贡献——模型 N 的定义——是在与 GPT-6.3 Astra 的长期对话中发现的**；**核心的 stationary tower 构造归 Astra**，但关键思想来自 Poveda 的突破 [14]；感谢 **Elliot Glazer** 对材料做了**大量 AI 审计（extensive AI audit）**。

---

## 6. 已知疑点/讨论检索（web_search；检索日 2026-12-28）

**方法与限制**：多轮 `web_search`（关键词包括 `"A canonical model of set theory" Goldberg`、`"HOD conjecture" false 2026`、`Berkeley Inner Model Theory Group`、`canonical sets of ordinals`、`site:mathoverflow.net ...` 等）。`web_fetch` 失败（DeepSeek fetch 端点 HTTP 404）；shell 出网失败（代理 127.0.0.1:65532 等未监听）。**下列全部为搜索引擎摘要（二手），未打开原页面核对**。

### 6.1 搜到的（带 URL / 日期 / 性质）

1. **论文本身（作者主页）** — https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf 。搜索快照显示标题页 `Berkeley Inner Model Theory Group / December 26, 2026`；与本地 txt 的 **December 27, 2026** 不一致。性质：一手（作者自托管）。
2. **同组姊妹预印本** — https://math.berkeley.edu/~goldberg/Papers/DetCon.pdf ，*Determinacy beyond the continuum*，同为 `Berkeley Inner Model Theory Group`、`December 26, 2026`，同样有「An invitation」套语（含「AI」提示）。性质：一手。
3. **Poveda, *The failure of the Ultimate-L conjecture*** — https://arxiv.org/abs/2612.36019 ，`[Submitted on 21 Dec 2026]`，v1。摘要（快照）：「We prove Tower Sealing from a supercompact cardinal and a proper class of Woodin cardinals. This implies that under Woodin's V=Ultimate-L there are no supercompact cardinals. In particular, Woodin's Ultimate-L conjecture fails.」性质：**未审稿的 arXiv 预印本**；是 [14]。
4. **Lean 形式化仓库** — https://github.com/vltanh/lean4-ultimate-l （快照日期 2026-12-24）：README 称「A Lean 4 formalization of A. Poveda, *The failure of the Ultimate-L conjecture*, arXiv:2612.36019v1 (21 December 2026), **a preprint that has not been refereed**」。性质：第三方二手；说明社区已有人在动，但**只是 Poveda 文的 Lean 化，不是 Goldberg 本文的**（照快照）。
5. **MathOverflow #519970, “Choiceless large cardinals and Woodin's Ultimate L”** — https://mathoverflow.net/questions/519970/choiceless-large-cardinals-and-woodins-ultimate-l 。2026-12 下旬（快照 2026-12-24 修改）；0 answers；问题本身谈 Reinhardt/Berkeley 等 choiceless large cardinals 与 Ultimate L，并**提及 Poveda 的论文**（称 `Alejandro Proveda`，拼写如此）。**未提 Goldberg 本文**（至少摘要中未见）。性质：二手、最接近的 2026-12 论坛背景。
6. **MathOverflow #449825, “What is the evidence for and against the HOD conjecture?”** — https://mathoverflow.net/questions/449825/what-is-the-evidence-for-and-against-the-hod-conjecture （2023-06-29）。其回答 #482756 的修订（2024-11-19，https://mathoverflow.net/revisions/482756/1 ）称「I believe it is fair to say that the HOD Conjecture has been refuted...」——语境是 **ZF + Berkeley cardinals** 等（问题正文提到），**是 2023–2024 年的旧讨论，不是关于本文**。同页 timeline 快照有 2024-11-20 的 Gabe Goldberg 评论：「But it is not a refutation of the HOD conjecture, in my opinion, just as my result that j:HOD→HOD plus strongly compact refutes HOD conjecture was not a refutation.」性质：二手；旧事。
7. **GitHub `jaredec/todayinai` issues** — #144（2026-12-12，https://github.com/jaredec/todayinai/issues/144）：称 Elliot Glazer X 帖称 GPT-6.3 找到「V=HOD forceable 但非 V=HOD 模型的力迫扩张」的反例，**explicitly labeled "Not independently verified yet"**；#139（2026-12-12）：称 Glazer 报告 GPT-6.3 Astra 在 ZF^- 上分离 Zorn 引理与选择公理（同样标 unverified）。性质：二手，仅说明 Glazer 与 GPT-6.3 的 AI-set-theory 背景；**与本文无直接引用关系**。
8. **Goldberg 的早期讲义** — *Consistency beyond the Kunen inconsistency*（https://math.berkeley.edu/~goldberg/Slides/CoverExact.pdf ，2026-07-01，joint work with Doug Blue；讲 HOD conjecture 与 choiceless large cardinals）；*The Ultrapower Axiom and the HOD conjecture*（https://math.berkeley.edu/~goldberg/Slides/HODandUA.pdf ，2026-06-22）；*The HOD conjecture and the structure of elementary embeddings*（https://math.berkeley.edu/~goldberg/Slides/HODConjectureAndTheStructureOfElementaryEmbeddings.pdf ）。性质：作者自述的一手材料，**均早于本文**，不是对本文的检验。
9. **arXiv 作者检索**（快照 https://pdf.arxiv.org/search/?searchtype=author&query=Goldberg%2C+G ，显示「Showing 1–29 of 29 results」）与 `site:arxiv.org "canonical model of set theory" Goldberg` 检索：只见到旧文（如 Goldberg 2020 学位论文 *The Ultrapower Axiom*, arXiv:2006.03293），**未见本文的 arXiv 条目**。性质：检索证据，非证明；只能说「按检索结果，本文不在 arXiv」。

### 6.2 没搜到的

- **没有**搜到任何 MathOverflow 问题/回答、博客、论坛、邮件列表或社交媒体讨论**专门针对这篇 Goldberg 文**；
- **没有**搜到对其定理清单的质疑、勘误（errata）、或 error report；
- **没有**搜到 Elliot Glazer 的「AI audit」公开文档或对本篇的独立验证；
- **没有**搜到期刊/DOI/同行评审记录；
- **没有**搜到「A canonical model of set theory」的 arXiv 摘要页（见上）。

**结论（检索层面）**：截至 2026-12-28，这篇文章的**公开讨论/独立检验为零（在可检索范围内）**；能搜到的都是**相关背景**（Poveda 预印本、姊妹预印本、作者讲义、旧 MO 帖、AI 相关二手）。此结论受工具限制（仅摘要、非全文配对）约束。

---

## 7. Reinhardt / Berkeley / I0 / choiceless cardinals / AC-dropping 的出现情况

**逐条（行号 + 原文）**：

| 关键词 | 出现 | 位置/原文 | 说明 |
|---|---|---|---|
| **AC 的放弃** | 有 | L31–32：「our model does not satisfy the Axiom of Choice. Instead, N is a model of the Axiom of Determinacy.」 | 明确：N 满足 AD，**不满足 AC**；但这是「N 内部」，不是 V 掉了 AC |
| **工作背景是 ZFC** | 有 | L52：「We work throughout in ZFC assuming a proper class of supercompact cardinals.」 | V 仍是 ZFC + proper class supercompacts |
| **N ⊨ AD** | 有 | L8（摘要）、L32、L53 | |
| **N ⊨ AD_R** | 有 | L168（`Corollary 2.11. The inner model N satisfies ADR.`），L169–171 提到 AD+ | txt 的 `ADR` = $\mathrm{AD}_{\mathbb R}$ |
| **AD+** | 有 | L169–170、L755（[10] 标题）、L790（[26] 标题） | |
| **ZF / ZF 语境** | 有 | L685：「... to the ZF context.」；L687：「... the context of inner models of ZF.」；L779（[21]：`Choiceless Löwenheim–Skolem...`） | 讨论把 ZFC 背景的 Hamkins–Woodin 论证转到 ZF 内模型 |
| **向 ZFC 归约** | 有 | L721：「we can force over N to obtain a model W of ZFC...」；L728：「a set model of ZFC in which there is an extendible cardinal ...」 | 证明是「N(AD) 上力迫得 ZFC 的 W」 |
| **choiceless** | 1 处正文 + 1 处文献题名 | L643–644：「We now introduce some terminology from Usuba’s theory of choiceless set-theoretic ge-ology [21].」；L779 [21] 题名 | 仅作术语来源；**不**是「choiceless cardinals」 |
| **Berkeley** | 3 处（机构/研讨会） | L4「Berkeley Inner Model Theory Group」；L12「the first joint publication of the Berkeley Inner Model Theory Group」；L15–16「The Berkeley inner model theory seminar...」 | **没有** Berkeley cardinal |
| **Reinhardt** | **0 次** | — | 全文无 |
| **I0 / I_0** | **0 次** | — | 全文无（grep 无命中） |
| **Kunen** | **0 次** | — | 无（grep 无命中） |
| **rank-into-rank / j:V→V** | **0 次** | — | 无 |

**明确写出**（任务要求）：**论文在 V 中工作于 ZFC + proper class of supercompact cardinals（L52）；内模型 N 满足 AD（L31–32、L53），且 N 满足 $\mathrm{AD}_{\mathbb R}$（Cor 2.11，L168–171）、ω1 在 N 中 supercompact（Cor 2.9，L152）；N 内部没有 AC，但 V 有 AC。** 论文**没有**把 N 与 Reinhardt/Berkeley cardinal 联系起来——它只在动机里引 Nairian models [1]、Poveda [14]，并在机构名里出现 Berkeley。

---

## 8. 风险评估（以下全部标【推断】）

1. **【推断】对 Poveda 预印本的单点依赖是最大风险。** Thm 2.16（p. 7，L260–261）是 Poveda 的定理，论文自己重给了证明（L262–295），但整个 §2.3–§2.4 的机器（Thm 2.15 ⇒ Thm 2.13 ⇒ Thm 2.3(2) ⇒ Thm 2.8 ⇒ Prop 3.12，以及 Thm 3.3 使用的 2.3(4)）都建立在这条上；而 [14] 是 2026-12-21 才上传、未审稿的 arXiv 预印本（本地 Poveda txt L34 显示 v1, 21 Dec 2026）。任何对 [14] 的修正都会直接波及本文。**检验重点**：Thm 2.16 及其「Poveda forcing」定义的细节。
2. **【推断】「universality」（Thm 3.10）在原文里自称“somewhat vaguely”**（L702–704），只说“Adapting other arguments of Hamkins [5] and Woodin [26], and using the closure of N under ω-sequences, it can be verified for all traditational large cardinal hypotheses”（原文 `traditational` 应为 `traditional`），**没有证明**；而 Thm 3.11 的证明第一句就靠它（L719–720）。这是独立专家最可能要求补全的一环：需要给出「large cardinal property」的精确定义（对 all properties 一致地），并处理 N ⊨ ¬AC 下 Hamkins–Woodin 转移定理的 ZF 版本（Thm 3.8 自称是 [26, Theorem 8.15] 的 “direct adaptation”，L686；Thm 3.9 在 L695–701 给了三行证明，但其 ZF / cover–approximation 语境仍需检查）。
3. **【推断】Thm 3.11 证明中有几处一步跳**，在原文没有展开：
   - L724–725：「N satisfies that for a proper class of singular cardinals λ, λ+ is measurable. **It follows that there is no injection from λ+ into P(λ) in N**」——在 N ⊨ AD 的 ZF 语境里，「measurable in N via the ω-club filter」是弱意义的可测（Prop 3.12 连 ω1 都“可测”）；要得到「无单射 λ+ → P(λ)」需要额外算术/测度论论证，文中未给。
   - L725：「and hence $(λ^+)^{\mathrm{HOD}^W} < (λ^+)^N$」——从 HOD^W ⊆ N 到严格不等式的过渡未展开。
   - L727–729：「By cutting W at a supercompact cardinal above its first extendible cardinal ...」——W 里这类 supercompact 的存在（来自 N 的 universality/Thm 3.10？）、以及截断后集合模型仍满足「HOD hypothesis fails」都未展开；此外「HOD conjecture」的 metamathematical 形式（ZFC + extendible 证明 HOD hypothesis）在本文内没有正式陈述（定义只在 [25]/[24]）。
4. **【推断】定义层的循环/存在性问题**：Def 2.1 定义 κ-canonical 用「(G<κ,<GH) 中秩为 ||f||κ 的 ≤GH-最小函数」——$<_{GH}$ 的良基性与「每个秩有最小元」需要先证；原文先把「Q<δ-canonical 函数被 ≤GH 预序」留到 Thm 2.13 的证明里（L203–204）。Def 2.2 用「smallest inner model ... closed under a predicate for the club filters ... for all X ∈ N」的蕴含式刻画并说「Equivalently」给出并式 $L(C_\eta)[F_\eta]$，但两者等价未证；文末 `N = (N, F⃗ ∩ N)` 的记号也有自我指涉/排版压缩。**如果我是审稿人，会先要这两条的形式化定义**。
5. **【推断】§2.4–§2.5 高密度技术段最“脆弱”**：Thm 2.15 的证明（L384–414）中用了「quantifier reversal」（L391–393）、[8, Lemma 3.1.5 and proof of Theorem 3.1.6]（L405–406）、`P̃_λ is correctly computed in V[g]` 等一步断言；Thm 2.24 的证明（L456–474）依赖 Lemma 2.26 的三个等价形式；Thm 2.31 的证明（L536–582）是两步 properness 论证（先 $V[G]$ 再 $V[H]$）。这些地方若出错，修复可能局部而不影响主线，但「独立专家复读」成本最高。
6. **【推断】AI 参与程度会是公开争议点（而非数学错误）**：AI Statement 自己说「the main contribution, the definition of the model N, was discovered in a long series of conversations with GPT-6.3 Astra」且「the central stationary tower constructions are due to Astra」；Glazer 的 AI audit 被描述为「extensive」但**没有公开文档、没有形式化**（搜索未找到；Lean 仓库只对 Poveda 文，见 §6.1(4)）。对依赖 AI 生成构造的论文，社区通常会要求：(a) 逐条验证而非信任；(b) 明确的 AI 贡献清单；(c) 可复现记录。当前只满足 (b) 的一段文字。
7. **【推断】状态/版本风险**：作者自述「The paper in its current form was written by Gabriel Goldberg. **More authors may be added** as the paper is improved.」（L13–14）——署名人会变；本地 txt 日期 Dec 27 与主页快照 Dec 26 不一致；不是 arXiv（检索未见）、无 DOI、无同行评审；引用时只能作「preprint, author’s webpage」。如果之后有 v2 修改，应以新版为准。
8. **【推断】依赖链中的“二手转述”风险**：本文多次用 [8] 的引理编号（如 Lemma 3.1.5、Thm 3.1.6 的 proof）、[16, Lemma 4.5(3)]、[26, Thm 8.30/8.40] 等；我们没有核对原文（本地无这些书），只能信任作者引用。复核时应优先核对这些编号与 [14] 的 Lemma 2.6/2.12（后者我们核对过，确实存在——Poveda txt L151、L270）。
9. **【推断】相对“可信”的一面**：论文把主结论拆成明确定理的链（Thm 2.3/2.5/2.7/2.8/2.13/2.15/2.24/2.29/2.31，Prop 3.12/3.13，Thm 3.3/3.7/3.10/3.11），证明结构清晰、依赖可查；且有一名具名集合论学者（Elliot Glazer）做 AI audit。这些都是加分项，但不等于独立验证。

---

## 9. 引用状态（截至 2026-12-28 的检索）

- **不是 arXiv 预印本**：按 web_search（`site:arxiv.org ...` 与 arXiv 作者检索快照）未见本标题条目；只见到作者的旧文（如 arXiv:2006.03293）。不能 100% 排除「刚上传未被索引」，但按当前证据写「non-arXiv」。
- **无期刊/会议/DOI**：没有检索到。
- **是作者主页上的自托管预印本**（20 页），署名「Berkeley Inner Model Theory Group」，正文说明当前版本由 Gabriel Goldberg 执笔、可能加作者、有 AI 参与（§5）。
- **版本日期**：本地 txt `December 27, 2026`；主页 PDF 搜索快照 `December 26, 2026`。
- 建议引用形式（推断）：Goldberg, G. / Berkeley Inner Model Theory Group, *A canonical model of set theory*, preprint (Dec 2026), 20 pp., https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf（引用时注明未审稿、日期以所用版本为准）。

---

## 10. 后续复核清单（建议）

1. 直接读 `work/papers_202612/Poveda_2612.36019.txt` 的 Lemma 2.6、Lemma 2.12、Tower Sealing（证 [14] 的对应编号，已确认存在：L151、L270）。
2. 核对 [8] 的 Lemma 3.1.5 与 Thm 3.1.6 的 proof（Thm 2.15、Thm 3.3 用到）。
3. 核对 [24] Def 223 / Remark 224(2) / Thm 226 / Thm 227，[25] Thm 3.39，[26] Thm 8.15/8.30/8.40 的原文表述（本文所有「HOD conjecture / HOD hypothesis」定义均不在本文内）。
4. 等待/查找本文是否更新（网页 PDF 日期前后差 1 天、可能加入作者、可能在 Berkeley seminar 上被讨论）。
5. 关注 MathOverflow #449825 线程的各回答/评论、#519970 的新回答，以及 arXiv 上 Poveda 的 v2——任何变动都可能影响本文的评估。
6. 若需核查 [2]/[3]/[7]/[11]/[12]/[21] 等次要引用，可按同样方式逐条对照。

---

### 附：快速索引（定理 → 行号）

| 编号 | 行号（页） | 一句话 |
|---|---|---|
| Def 2.1 | L78–85 (p. 2–3) | κ-canonical function/set；Cη |
| Def 2.2 | L90–99 (p. 3) | N 的两种定义 |
| Thm 2.3 | L101–110 (p. 3) | Invariance theorem（4 条） |
| Prop 2.4 | L114–115 (p. 3) | N 的满射像与闭 ω-序列 |
| Thm 2.5 | L122–124 (p. 4) | N 理论对 set forcing 不变 |
| Thm 2.7 | L140 (p. 4) | Cη = P(η) ∩ N |
| Thm 2.8 | L142–143 (p. 4) | club filter 在 N 中是 normal fine ultrafilter |
| Cor 2.9 | L152 (p. 4) | ω1 在 N 中 supercompact |
| Thm 2.10 | L153 (p. 4) | N 中每集合 reals 都 universally Baire |
| Cor 2.11 | L168 (p. 5) | N ⊨ AD_R |
| Def 2.12 | L175–184 (p. 5) | Q<κ-canonical |
| Thm 2.13 | L189–191 (p. 5) | κ-canonical ⇔ Q<δ-canonical |
| Cor 2.14 | L193–196 (p. 5) | 从一处 supercompact 到所有 |
| Thm 2.15 | L200–201 (p. 6) | Canonical function theorem |
| Thm 2.16 | L260–261 (p. 7) | Poveda 的 M-generic H |
| Cor 2.18 | L301–303 (p. 8) | M 在 V[G] 中 stationary correct |
| Thm 2.24 | L417–419 (p. 11) | <κ 的 countably distributive proper forcing 保持 canonical |
| Thm 2.27 | L442–443 (p. 12) | canonical function 的绝对性（<κ 力迫） |
| Prop 2.28 | L479–481 (p. 13) | 从 M0 到 M1 的 Cη 相等 |
| Thm 2.29 | L485–487 (p. 13) | sealing：C^M_η = C^{V[G]}_η |
| Thm 2.31 | L529–530 (p. 14) | 存在 H 使 V[G][H] 是双侧 countably dist. proper 扩张 |
| Prop 3.1 | L590 (p. 15) | 可数完备 N-ultrafilter ∈ N |
| Prop 3.2 | L600–601 (p. 15) | βN(η) 的 uniform well-order |
| Thm 3.3 | L616–618 (p. 16) | i↾Cη ∈ N（及 ∈ N^P 的附加条件） |
| Def 3.4 | L647–651 (p. 16) | δ-cover/approximation |
| Def 3.5 | L654–658 (p. 17) | weak extender model |
| Thm 3.6 | L659–660 (p. 17) | weak extender model ⇒ cover+approx, Usuba–Woodin |
| Thm 3.7 | L668–669 (p. 17) | δ extendible ⇒ N 是 weak extender model |
| Thm 3.8 | L688–690 (p. 17) | Hamkins 唯一性 |
| Thm 3.9 | L691–692 (p. 17) | Hamkins extendible 向下绝对 |
| Thm 3.10 | L705–706 (p. 18) | universality（vague） |
| Thm 3.11 | L708–709 (p. 18) | proper class extendible ⇒ HOD conjecture false |
| Prop 3.12 | L711–712 (p. 18) | 正则不可数基数在 N 中可测 |
| Prop 3.13 | L714–715 (p. 18) | λ singular limit of extendibles ⇒ (λ+)^N = λ+ |
| **Prop 3.14** | **不存在** | 全文最大编号 3.13 |

---

*本文件仅覆盖 work/papers_202612/CanonicalModel.txt 与 Poveda_2612.36019.txt（仅用于核对引用编号），未修改任何其他文件。所有 web 信息均为 2026-12-28 的 web_search 摘要，二手性质已在 §6 标注。*
