# C1：第 37 轮补证与核心定理审计 —— `SuccessorMeasure.md` §2–§5 与 `LongIntersections.md` §2–§4

任务 task-40　执行 c1-successor-audit　2026-12-28　工作目录 `D:\SHU\ReinhardtStudy`

> 范围：只核查 `01_主线/SuccessorMeasure.md` 第 2–5 节与 `01_主线/LongIntersections.md` 第 2–4 节，以及由此得到的
> 「(H) 是否被严密补上」这一总问题。为核对而读了 `work/ds_B5_small_projection.md`、`01_主线/SmallProjection.md`、
> `01_主线/ReflectedBounds.md`、`01_主线/SimultaneousTraces.md`、`01_主线/LimitReflection.md`、`01_主线/AllRecords.md`、
> `01_主线/Round37Summary.md`，以及 arXiv:2106.05916v3 的 HTML 全文（定理 3.12、定理 3.13、定理 3.3、引理 2.7、
> 推论 2.18、推论 2.22、命题 2.14、rank Berkeley 定义、第 3.2 节、引理 3.5–3.11 的原文）。
> **未修改任何 canonical 文件；未写 Lean；未读 `D:\CodexData`；未读 `work/gpt_log/`。**
> 已检查本会话可用 skill 目录：均为 DSH/Office/HOI4 等环境与格式类，与本任务（集合论证明审计）无匹配，未加载 skill。
> 行号写法：`SM:n` = SuccessorMeasure.md 第 n 行，`LI:n` = LongIntersections.md 第 n 行，`B5:n` = ds_B5 第 n 行。

---

## 0　总裁决 + 摘要表

### 总裁决：**【有黄牌待补】**

**一句话**：`SuccessorMeasure.md` 的骨架是正确的——§2 用 $V_{\theta+\omega}$ 中「最大与次大无限基数」的无参数定义
把 rank Berkeley 自嵌入 $k$ 钉住 $\mu,\theta$ 这一步**成立且严密**，确实给出了 B5 的 (H)，并没有把它换成另一个
未证假设；§2 的 $U$、§3 的 $F$、§5 的原子与完备度提升也逐条成立。§4 构造 $W$ 的「种子–外部保序映射」思路成立，
但**「低秩 Hartogs 界」那一段的反射论证缺一句可核对的公式设计**（Y1，给了精确补丁）、
**$\bar\nu$ 极限性与「源段良基判定在 $V_{\bar\nu}$ 内一阶化」缺过渡**（Y2）、
**保序映射的良定/值域条件缺一句**（Y3）、**SM:64 有一处 $b<\bar\mu$ 笔误（应为 $b<\mu$）**（Y4）、
**SM:11/29 没把 $\mu=\eta$ 这一步写出来**（Y5）。这些都可补成严格证明，故不是红牌。
`LongIntersections.md` §2–§4 **逐条成立，未发现隐藏 AC/DC 与量词错位**，只有一处措辞要改（Y6：「任一出现处」→「首次出现处」）。

| 对象 | 位置 | 判定 | 依据（一句话） |
|---|---|---|---|
| rank Berkeley 自嵌入 $k:V_{\theta+\omega}\to V_{\theta+\omega}$ 的存在 | SM:15–20 | **通过** | 定义对 $\alpha<\lambda_0\le\beta$ 给 $\alpha<\mathrm{crit}<\lambda_0$；取 $\alpha=\omega$、$\beta=\theta+\omega$（$\mu>\lambda_0\Rightarrow\theta+\omega>\lambda_0$）。已核对定义量词、记法、$\omega<\lambda_0$ 三处最易错点。 |
| 「$\theta$ 最大、$\mu$ 次大无限基数」在 $V_{\theta+\omega}$ 中一阶可定义 | SM:22–27 | **通过** | 段内序数恰为 $<\theta$ 与 $\theta+n$；$\theta+n$ 与 $\theta$ 等势故非基数；全部双射图 rank $\le\max(\beta,\alpha)+2<\theta+\omega$。已核对「基数」的段内绝对性与「无其它基数干扰」。 |
| $k(\mu)=\mu,\ k(\theta)=\theta$ | SM:24–27 | **通过** | 两对象由无参数公式定义且唯一，初等性即得。 |
| $s=k''\theta$、$U=\{A\subseteq\mathcal P(\theta):s\in k(A)\}$ 细、正规 | SM:31 | **通过** | 已核对细性（$k(i)\in s$）、对角交（$s$ 的元素都是 $k(i)$，只需查 $k(i)$）、$s$ 的定义域三处。 |
| $U$ 为 $c$ 完备、$\kappa_U=c$、非主 | SM:33 | **通过** | 已核对 $<c$ 长交（$k$ 逐点固定 $<c$）、反例族 $\{x:i\in x\}$ 的像、$c\notin s$ 与 $c<k(c)$ 推出 $k(c)\nsubseteq s$。 |
| $F$ 为 $\mu$ 完备真滤子、含尾段、$k(F)=F$、$F\in U$ | SM:40–45 | **通过** | 已核对 $S$ 平稳（$\theta$ 正则）、$\mu$ 完备性「不用选闭无界见证」、$s\in F$ 的闭包论证三处。 |
| Hartogs 界 $\mathrm{hartogs}(\mathcal P(V_b))<\mu$ | SM:51 | **黄牌 Y1** | 论证骨架对，但「源段见证向外绝对」缺公式化的秩余量；给出 Lemma 2.6(2) 版补丁。 |
| 良基性的高度余量（替代取界） | SM:53 | **通过**（附 Y2/Y3 小补） | 已核对「所有超滤子是一个集合」「最小失败序数由公式唯一」「sup 由替代」「$V_\nu$ 内判定与 $V$ 一致」四处；未预设 $W$。 |
| 种子 $\pi$、$\bar W$、$W=\pi(\bar W)$ | SM:55–64 | **通过**（Y2、Y3、Y4） | 已核对引理 2.7 条件（$c<\lambda_0$、取 $\nu=c$）、$\bar W$ 细、$c^+$ 完备、$\bar W$ 集中性三处；补两处过渡，并改一处 $b<\bar\mu$ 笔误。 |
| 定理 3.12 的使用（取原子） | SM:68 | **通过** | 已核对 $U$ 正规细非主、$F\in U$ 为 $\epsilon=\mu$ 完备、$W$ 良基 $c^+$ 完备细且集中、$\epsilon=\mu$ 四处匹配；核对了 Goldberg 完备度约定（见 1.A.4 的约定核对）。 |
| 「$F$ 限制到原子仍 $\mu$ 完备」 | SM:68 | **通过** | 已核对 $X\in F\restriction A\iff X\cup(\theta\setminus A)\in F$ 与 $\mu$ 完备传递。 |
| 由 $\mu$ 完备经 $\mathrm{cf}(\mu)<\mu$ 升到 $\mu^+$ 完备 | SM:68 | **通过** | 已核对奇异情形的两段取交、$\omega<\mathrm{cf}$ 无 DC、序数重排无边。 |
| (H) 是否被补上 | SM:15–27、SM:29 | **通过**（附 Y5 一句） | 取 $\mu=\eta$ 后 $k$ 满足 B5:199–200 的 (H) 逐字条件（$\alpha=\delta+\omega>\eta$，$k(\eta)=\eta$，$\mathrm{crit}(k)<\lambda_0$）；$\eta$ 的三项性质来自 `SmallProjection.md:14` 与命题 2.1。 |
| 「不需要 $\lambda_0=\sup_n j^n(\mathrm{crit}(j))$」 | SM:9 | **通过** | 只用 $\lambda_0\le\kappa_\omega(j)$（命题 2.1）与 $c<\lambda_0<\mu$，不假设等式。 |
| LI §2 指标换 $V_\eta$ | LI:46–60 | **通过** | 已核对「首次出现」良序、单射重排、身份补位的 $p$、$D=\cap_{v\in V_\eta}C_{p(v)}$ 两侧包含。 |
| LI §3 端点取可数交引理 | LI:62–76 | **通过** | 已核对 Cor 2.22 在 $\eta_0$（$\beta=\omega$）的参数、$T\cap\bigcup W_n$ 取交的闭无界性（用 AllRecords §3）、$j(E)\subseteq D_n$ 的「只回推一项」。 |
| LI §4 着色压色 | LI:78–134 | **通过**（Y6） | 已核对秩界 $(n_\alpha,\mathcal W_\alpha)\in V_\eta$、颜色数 $<\delta$、删非平稳后 $<\lambda$、(6) 的传递，以及 $D\subseteq D_*$ 的注记。 |

---

## 1　逐节逐条核查

### 1.A　`SuccessorMeasure.md` §2：$V_{\theta+\omega}$ 上的 $k$，与 $k(\mu)=\mu,\,k(\theta)=\theta$

**1.A.1　$k$ 的存在（SM:15–20）——通过**

> SM:15–20：「由 [rank Berkeley 的定义](…)，可取」
> $$k:V_{\theta+\omega}\to V_{\theta+\omega},\qquad \omega<c=\operatorname{crit}(k)<\lambda_0 .$$

核对（三处最易错）：
1. **定义量词**。Goldberg 原文（HTML v3，§2.2）逐字：
   “A cardinal $\lambda$ is **rank Berkeley** if for all $\alpha<\lambda\leq\beta$, there is an elementary embedding
   $j:V_\beta\to V_\beta$ with $\alpha<\mathrm{crit}(j)<\lambda$.”
   取 $\lambda=\lambda_0$（最小 rank Berkeley，B5:117 已核其存在：命题 2.1 给 $\kappa_\omega(j)$ 是 rank Berkeley，故 $\lambda_0\le\kappa_\omega(j)=\lambda$）、
   $\beta=\theta+\omega$、$\alpha=\omega$。条件 $\omega<\lambda_0\le\beta$ 成立：$\lambda_0$ 是无限基数（$>\omega$），
   $\beta=\mu^++\omega>\mu>\lambda_0$。得 $\omega<\mathrm{crit}(k)<\lambda_0$。**量词对得上，没有把 $\alpha$ 取在 $\lambda_0$ 之上。**
2. **$\beta$ 的下界要求**：定义要求 $\beta\ge\lambda_0$，而 $\theta+\omega=\mu^++\omega$，$\mu>\lambda_0$（SM:11）。成立。
3. **$c$ 的命名**：SM:19 令 $c=\mathrm{crit}(k)$，后文 $c<\lambda_0<\mu$（SM:55）用的正是这一条。无混用。

**1.A.2　「最大无限初始序数」与「次大」的段内可定义性（SM:22–27）——通过**

> SM:22：「在 $V_{\theta+\omega}$ 中，$\theta$ 是最大的无限初始序数，$\mu$ 是它的直接前驱基数。确实，所有涉及该秩段内两个序数的双射图都只比相应序数高有限秩，仍在该段内。$\theta$ 以上的序数只有 $\theta+n$，$0<n<\omega$，其基数仍为 $\theta$。故这两个参数均由纯集合公式在这个结构中无参数定义，于是」
> $$\tag{1} k(\mu)=\mu,\qquad k(\theta)=\theta.$$

逐项核对：
- **$V_{\theta+\omega}$ 内的序数**恰是 $\theta+n$（$n<\omega$）与所有 $<\theta$ 的序数。因为 $V_\alpha$ 的序数恰是 $<\alpha$，而
  $\theta+\omega=\sup_n(\theta+n)$ 是极限序数，$\{\alpha:\alpha<\theta+\omega\}=\bigcup_n(\theta+n+1)$——**没有 $\theta-\!n$ 型的「前驱」干扰，因为 $\theta$ 是初始序数、极限序数**。
- **$\theta+n$（$0<n<\omega$）不是基数**：$\theta$ 是无限序数，有 ZF 内的显式双射 $\theta\times n\cong\theta$（序数层面，不用选择）；
  故 $|\theta+n|=|\theta|$，$\theta+n$ 与其更小序数 $\theta$ 等势，不是初始序数。**这一条是 SM:22 那句「其基数仍为 $\theta$」的依据，成立。**
- **$\theta$ 在段内确实是基数**：若段内有双射 $f:\beta\to\theta$、$\beta<\theta$，则 $f$ 作为 $\beta\times\theta$ 的子集，
  $\operatorname{rank}(f)\le\max(\beta,\theta)+2=\theta+2<\theta+\omega$，所以 $f$ 在段内——段内「$\theta$ 是基数」与真值一致。
- **「最大」「次大」的一阶性**：公式
  $\forall z\,[\,\text{“}z\text{ 是无限基数”}\Rightarrow z\le x\,]$ 与「$x$ 是 $\theta$ 的直接前驱基数」=「$x<\theta$ 是基数且无基数 $y$ 使 $x<y<\theta$」
  都是只含量词和 $\in$ 的公式；「双射 $f:\beta\to\alpha$」的副本全部落在 $V_{\theta+\omega}$ 内（上述 rank 界），所以**段内公式的外延与 $V$ 中完全一致（绝对）**。
- **无参数**：$\omega$ 可由纯集合公式定义（最小极限序数），不需参数。所以 $\theta$、$\mu$ 在 $(V_{\theta+\omega},\in)$ 中无参数可定义且唯一。
- 初等性 $k$：由 $k$ 保真且 $\theta,\mu$ 是唯一满足相应公式的序数，$k(\theta)=\theta$、$k(\mu)=\mu$。**（1）成立。**

零碎但值得记：$\theta=\mu^+$ 是**后继基数**、**极限序数**（无限基数总是极限序数），所以「直接前驱基数」是唯一的 $\mu$，不像「直接前驱序数」那样不存在。SM:22 的说法与之一致。

**1.A.3　$s$ 与 $U$（SM:31）——通过**

> SM:31：「令 $s=k\,''\theta$，并令 $U=\{A\subseteq\mathcal P(\theta):s\in k(A)\}$。…由种子定义，$U$ 是 $\mathcal P(\theta)$ 上的细超滤子。对每个 $i<\theta$，$k(i)\in s$，给出细性。若给出按 $\theta$ 编号的 $U$ 成员列，在目标处对 $s$ 内每个位置检查，只需检查 $k(i)$，故对角交仍在 $U$ 中，给出正规性。」

- **$s$ 的段内性**：$s\subseteq k(\theta)=\theta$，故 $s\in\mathcal P(\theta)\subseteq V_{\theta+1}\subseteq V_{\theta+\omega}$。$s$ 存在。
- **超滤**：$k$ 处处固定 $\theta$，$k(\mathcal P(\theta))=\mathcal P(\theta)$；$A$ 与 $\theta\setminus A$ 的像互补；恰有一个含 $s$。**已核对。**
- **细**：$i<\theta\Rightarrow k(i)\in k''\theta=s$，故 $\{x\subseteq\theta:i\in x\}\in U$。**已核对。**
- **正规**（Goldberg 的定义是对角交封闭，不是 Fodor 版）：若 $\langle A_i:i<\theta\rangle\subseteq U$，则
  $s\in k(\triangle_i A_i)\iff\forall y\in s\,[s\in k(A)_y]$。而 $s=k''\theta$，$s$ 的每个 $y$ 都是 $y=k(i)$；
  对这样的 $y$ 有 $k(A)_y=k(A_i)\ni s$，故 $s\in k(\triangle_i A_i)$。**此处「只查 $k(i)$」是合法的：因为 $s$ 的每个元素都是 $k(i)$（$i<\theta$），没有漏掉的 $y$。** 已核对。
- **记法澄清**：$k(A)$ 指 $k(\langle A_i:i<\theta\rangle)$，其第 $k(i)$ 项是 $k(A_i)$。$i<\theta$ 不必被 $k$ 固定（只有 $i<c$ 必然固定），所以不能把 $k(i)$ 当作 $i$；正规性论证只用到「$s$ 的每个元素都是某个 $k(i)$」，不要求 $k(i)=i$。**这一点成立，不是漏洞。**

**1.A.4　$U$ 的 $c$ 完备与 $\kappa_U=c$（SM:33）——通过**

> SM:33：「对长度小于 $c$ 的列，索引逐点固定，故 $U$ 为 $c$ 完备。另一方面，每个 $\{x\subseteq\theta:i\in x\}$（$i<c$）都在 $U$ 中，但它们的交不在。因为 $c\notin s$，而 $c<k(c)$，所以 $k(c)\nsubseteq s$。于是 $U$ 非主且 $\kappa_U=c$。」

- **$\langle A_i:i<\gamma\rangle\subseteq U$，$\gamma<c$**：$k(\gamma)=\gamma$、$k(i)=i$（$i<\gamma<c$），故
  $k(\cap A_i)=\cap_{i<\gamma}k(A_i)\ni s$，即 $\cap A_i\in U$。**已核对索引被逐点固定（$k$ 在 $<c$ 上恒等，不是只对 $\gamma$）。**
- **$c\notin s$**：若 $c=k(\alpha)$，$\alpha<c\Rightarrow$ 矛盾（$k(\alpha)=\alpha$）；$\alpha=c\Rightarrow k(c)>c$；$\alpha>c\Rightarrow k(\alpha)\ge k(c)>c$。均不可能。**成立。**
- **$k(c)\nsubseteq s$**（题面写作「$k(c)\unlhd s$」，按 SM:33 的上下文即此）：$c<k(c)$ 且 $c\in k(c)$（作为序数元素），若 $k(c)\subseteq s$ 则 $c\in s$，矛盾。**成立。**
- **交不在**：$\cap_{i<c}\{x:i\in x\}=\{x:c\subseteq x\}$，其 $k$-像是 $\{y:k(c)\subseteq y\}$；$s$ 不在其中（上一行）。**成立。** 于是 $U$ 不是 $c^+$ 完备（长度 $c$ 的族就破了），而 $U$ 是 $c$ 完备：$\kappa_U=c$（按「largest cardinal $\kappa$ with $\kappa$-完备」）。
- **非主**：主超滤的完备度不存在/无穷；$\kappa_U=c<\theta$ 已证，故非主。**成立。**
- **约定核对**（重要，因为 SM:11 自设了约定）：SM:11 说「这里按通常约定，$\xi$ 完备指对长度严格小于 $\xi$ 的给定序数列取交封闭」。Goldberg 的用法与此一致：引理 3.5 的证明里「partition of $S$ into fewer than $\kappa$-many sets, and so since $F$ is $\kappa$-complete there is $\alpha$…」正是把 $\kappa$-完备当「$<\kappa$ 长」用。**因此 SM 全文的「$c$ 完备」「$c^+$ 完备」与 Goldberg 的 $\kappa_U$、$\kappa_U^+$ 两个词是同义的，**不存在口径错位**。**已核对。**

### 1.B　§3：滤子 $F$——通过

> SM:37–41：$S=\{\alpha<\theta:\operatorname{cf}(\alpha)=\omega\}$，$F=\{X\subseteq\theta:\exists B\subseteq\theta\text{ 闭无界}\quad B\cap S\subseteq X\}$。
> SM:43：「$\theta$ 正则不可数，所以 $S$ 平稳。$F$ 是真滤子且包含所有尾段。由 [Goldberg 定理 3.3] 普通闭无界滤子为 $\mu$ 完备。…对后者取交即可得到 $F$ 的 $\mu$ 完备性，不用选取各自的闭无界见证。」
> SM:45：「由 (1) 和秩余量，$k(F)=F$。$s$ 无界，且对可数递增序列的上确界封闭，因 $k$ 固定 $\omega$，可沿 $k\restriction\theta$ 取唯一原像。于是 $s$ 的闭包中共尾度为 $\omega$ 的点都在 $s$ 中。…故 $s\in F=k(F)$，即 $F\in U$。」

逐条：
1. **$\theta$ 正则不可数**。由推论 2.18（Goldberg 原文）：“If $\eta$ is almost supercompact, then every successor cardinal
   greater than or equal to $\eta$ has cofinality at least $\eta$.” 取 $\eta=\mu$、$\theta=\mu^+$：$\mathrm{cf}(\theta)\ge\mu$。
   $\mathrm{cf}(\theta)$ 是正则基数（ZF 内），$\mu$ 奇异而 $\theta=\mu^+$，若 $\mathrm{cf}(\theta)<\theta$ 则 $\mathrm{cf}(\theta)=\mu$ 与「正则」矛盾，
   故 $\mathrm{cf}(\theta)=\theta$。**成立，且没有假设「后继基数正则」——作者用的正是推论 2.18，不是把后继基数正则当公理。**
2. **$S$ 平稳（ZF 内）**。给定闭无界 $C\subseteq\theta$，取 $\alpha_0\in C$，$\alpha_{n+1}=\min(C\setminus(\alpha_n+1))$（最小值→无选择），$\alpha_\omega=\sup_n\alpha_n\in C$（$C$ 闭），且 $\mathrm{cf}(\alpha_\omega)=\omega$。**已核对：没有用 DC，递归由「最小」唯一确定。**
3. **$F$ 是真滤子含尾段**：上闭显然；$\emptyset\notin F$ 由 $S$ 平稳（每个闭无界 $B$ 都碰 $S$）；取 $B\subseteq[\gamma,\theta)$ 闭无界得 $[\gamma,\theta)\in F$。**成立。**
4. **$F$ 的 $\mu$ 完备**。若 $\langle X_i:i<\gamma\rangle\subseteq F$、$\gamma<\mu$，
   则 $Y_i:=X_i\cup(\theta\setminus S)$ 含某个闭无界集（$X_i$ 的见证 $B_i$ 满足 $B_i\subseteq Y_i$），故 $Y_i\in$ 闭无界滤子；
   $B=\cap_i Y_i$ 由定理 3.3 的 $\mu$-完备仍在闭无界滤子中（定理 3.3 的完备度对 $X\in V_\mu$ 的族讲；$\gamma<\mu$ 是其特例）；
   $B\cap S\subseteq\cap_i X_i$，即 $\cap_iX_i\in F$。**没有选 $B_i$：$Y_i$ 由 $X_i$ 定义，$B$ 是全体 $Y_i$ 的交。已核对。**
   定理 3.3 的原文假设是「$\eta$ almost supercompact 与 $\mathrm{cf}(\delta)\ge\eta$」；$F$ 在这里是对 $\delta=\theta$、$\eta=\mu$ 用。
5. **$k(F)=F$**。$F$ 在 $V_{\theta+\omega}$ 中由参数 $\theta$（及可无参定义的 $\omega$）用纯公式定义，$k$ 固定 $\theta$、$\omega$，故 $k(F)=F$。
   **已核对「秩余量」：$F\subseteq\mathcal P(\theta)$ 的 rank $\le\theta+2<\theta+\omega$，且公式里出现的闭无界、共尾度、$S$ 的见证都在段内（$S$ 由 $\theta,\omega$ 定义，$\mathrm{cf}(\alpha)=\omega$ 的见证 $f\subseteq\omega\times\alpha$ 的 rank $<\theta+\omega$）。**
6. **$s$ 无界、$\omega$-上确界封闭**：$k|V_{\theta+\omega}$ 保序、连续（$k$ 保存并集），$k(\theta)=\theta$ 给出 $s=k''\theta$ 共尾于 $\theta$；若 $x_n=k(\alpha_n)$ 递增，则 $\sup_n x_n=k(\sup_n\alpha_n)\in s$ 因 $\sup_n\alpha_n<\theta$（$\theta$ 不可数正则）。**成立。**
7. **闭包中 $\mathrm{cf}=\omega$ 的点 $\in s$**：设 $\alpha<\theta$，$\mathrm{cf}(\alpha)=\omega$，$s\cap\alpha$ 无界于 $\alpha$。取 $\alpha$ 的一条共尾 $\omega$-列 $\langle\gamma_n\rangle$；
   递归取 $m(n)=\min\{m:\gamma_m>x_n\}$、$x_{n+1}=\min\big(s\cap(\gamma_{m(n)},\alpha)\big)$（起步 $x_0=\min(s\cap(\gamma_0,\alpha))$）。
   于是 $x_{n+1}>x_n$、$\sup_n x_n=\alpha$，且每一步只用「最小下标/最小元」，**无选择**。令 $\beta_n=k^{-1}(x_n)$（$k|\theta$ 单射），$\beta=\sup_n\beta_n<\theta$，
   $k(\beta)=\sup_n x_n=\alpha$，故 $\alpha=k(\beta)\in s$。**已核对「$k$ 连续性 / $k$ 固定 $\omega$ / $\beta<\theta$ / 序列严格递增」四处。**
8. **$s\in F$**：$B=\operatorname{cl}(s)$（$s\cup\operatorname{acc}(s)$）闭无界于 $\theta$（$s$ 无界），且 $B\cap S\subseteq s$（第 7 条），故 $s\in F$。
   **$F\in U$**：$F\subseteq\mathcal P(\theta)$，$s\in k(F)=F$，按 $U$ 的定义即 $F\in U$。**成立。**

### 1.C　§4：「低秩 Hartogs 界」与良基性的高度余量

**1.C.1　良基性的高度余量（SM:53）——通过（附 Y2/Y3 小补）**

> SM:53：「按 [Goldberg 第 3.2 节]，良基指每个序数的相应约化积都良基。对固定集合 $\mathcal P(Y)$ 上的所有超滤子，若有不良基者，逐个取最小失败序数。替代公理给出这些序数的一个共同严格上界。选极限高度 $\nu$ 超过该界和所用参数并留出 $\omega+\omega$ 的秩余量。于是对这个固定底集，$V_\nu$ 内的良基判断向外有效。每个相关函数集、商集及可能见证不良基的子集都在范围内。这一取界没有预设待构造的 $W$。」

- **「所有超滤子」是一个集合**：底集 $X=\mathcal P(Y)$，每个超滤子 $\subseteq\mathcal P(X)$，全体超滤子 $\subseteq\mathcal P(\mathcal P(X))$ 是集合（幂集 + 分离）。**已核对。**
- **「最小失败序数」逐 U 唯一**：对每个 U，集合 $\{\gamma:\gamma^X/U\ \text{不良好序}\}$ 若非空，其最小元由序数的良好序唯一确定；若空取 0。函数 $U\mapsto\gamma_U$ 由公式定义，**替代公理**给出值域为集合，**取其上确界再加一**得共同严格上界 $\beta$。**这里没有对每个 U 做任何选择：公式唯一、sup 由并/替代得。已核对。**
- **$V_\nu$ 与 $V$ 的良基判断一致**：取极限 $\nu>\max(\beta,\text{参数})$ 并留 $\omega+\omega$。若 $U\in V_\nu$ 且 $V\models$「$\gamma^X/U$ 不良基」，则 $\gamma\le\beta<\nu$，且 $V_\nu$ 含 $\gamma^X$、其商、以及该不良基的见证子集（rank 界 $\le\max(\gamma,\operatorname{rank}X)+O(1)<\nu$，由 $\nu$ 极限、留余量）；故在 $V_\nu$ 中已经不良基。反向平凡。**这一步对「所有 $U\in V_\nu$」成立；没有预设 $W$。已核对「每个相关函数集、商集及可能见证子集都在范围内」的 $\nu$-余量要求——$\nu$ 是先于 $W$ 取定的，没有循环。** 另注意：SM:55 要用 almost supercompact 性，故这个 $\nu$ 须 $>\mu$（定义要求「对一切 $\nu>\mu$」）；SM:53 的「所用参数」应读作包含 $\mu$（取 $\nu$ 时一并超过），这不是额外假设。
- 对 §4 的用法：由初等性，$V_{\bar\nu}$ 中 $\bar W$ 良基 ⇒ $V_\nu$ 中 $W=\pi(\bar W)$ 良基 ⇒ 前述 $V$ 与 $V_\nu$ 一致 ⇒ $V$ 中 $W$ 良基。**总路线成立。**
- **小补 Y2**：这里要 $V_{\bar\nu}$ 的「良基」判断也能被初等性搬运，须有 $V_{\bar\nu}$ 内「$\bar W$ 良基」为一阶句子。$V_{\bar\nu}$ 里量词「所有序数 $\gamma$」只覆盖 $\gamma<\bar\nu$，且需要 $\gamma^{\bar X}$、商、子集都在 $V_{\bar\nu}$ 内；由 SM:62 断言 $\bar\nu$ 是极限高度，这可以保证（$\bar\nu$ 极限、$\bar X$ 的 rank $<\bar\nu$、$\gamma<\bar\nu\Rightarrow\gamma^{\bar X}$ 与商及其幂集的 rank $<\bar\nu$）。**建议在 SM:62 前补明 $\bar\nu$ 极限的理由**（见 §2 补丁 P2）：取 $\nu$ 为极限，句子「无最大序数」真于 $V_\nu$，由初等性真于 $V_{\bar\nu}$，故 $\bar\nu$ 是极限序数。**注意不能用「$\pi(\bar\nu)=\nu$」来说：$\pi$ 只定义在 $V_{\bar\nu}$ 上，$\bar\nu\notin V_{\bar\nu}$。** 另需 $\bar W\in V_{\bar\nu}$：$\bar Y\in V_{\bar\nu}$ 给出 $\bar\theta+1<\bar\nu$，于是 $\bar W\subseteq\mathcal P(\mathcal P(\bar Y))$ 的 rank $\le\bar\theta+3<\bar\nu$。

**1.C.2　「低秩 Hartogs 界」（SM:51）——黄牌 Y1**

> SM:51 逐字：「**低秩的 Hartogs 界。** 对每个 $b<\mu$，有 $\operatorname{hartogs}(\mathcal P(V_b))<\mu$。取足够高的 $V_\nu$，其中存在一个不能单射进 $\mathcal P(V_b)$ 的序数 $\xi$，且 $\xi+\omega,b+\omega$ 均在该秩段内。由 almost supercompact 性取固定 $b$ 的初等映射从高度小于 $\mu$ 的秩段进入 $V_\nu$。源段也有相应见证，其高度余量及 $b$ 以上的秩余量保证不存在单射向外绝对。具体可在反射公式中一并要求 $b+\omega$ 存在。故见证小于 $\mu$。」

判定：**论证方向对，但「源段见证」到「$V$ 中无单射」这一步没有可核对的公式化秩余量**——因为 $\pi$ 给的源高度 $\bar\nu$ 只知 $<\mu$，它可能离 $\mu$ 很近，也可能不高于「该见证」的秩。文中「其高度余量及 $b$ 以上的秩余量」这句把两个未给的量推给读者。**这不是不可救的：可改用 Lemma 2.6(2)（almost supercompact 的反射句）显式取最小高度，得到严格证明。** 精确补丁见 §2 P1（并把「$\xi+\omega$ 在该秩段内」那句换成「取极限 $\rho$，$b+\omega<\rho$ 且见证 $\xi<\rho$」）。**判定：黄牌，不是红牌——有下述补丁后该命题（以及对 3.12 的 ℵ 条件 $\epsilon=\mu$）成立。**

**1.C.3　种子构造 $\pi,\bar W,W$（SM:55–64）——通过（附 Y2、Y3）**

> SM:55：「由引理 2.7，因 $c<\lambda_0<\mu$，可取 $\pi:V_{\bar\nu}\to V_\nu$，$\bar\nu<\mu$，临界点严格超过 $c$，且 $\mu,Y$ 在值域内。记 $\pi(\bar\mu)=\mu,\ \pi(\bar Y)=Y$。取」
> $$\bar W=\{A\subseteq\mathcal P(\bar Y):\pi\,''\bar Y\in\pi(A)\},\qquad W=\pi(\bar W).$$
> SM:62：「$\bar\nu$ 是极限高度，故 $\bar W\in V_{\bar\nu}$。$\bar W$ 细，且对至多 $c$ 项的交封闭，因为 $\pi$ 逐点固定 $c+1$。在源段内，对任一序数值函数的约化积，将 $[f]$ 送到 $\pi(f)(\pi\,''\bar Y)$，给出向序数的严格保序映射。因此任一非空子集取此值最小的类即得最小元，源段判断相应约化积良基。…初等性和前述高度余量把细性、$c^+$ 完备性和良基性传给 $V$ 中的 $W$。最后，$\pi\,''\bar Y$ 可由逆映射单射进 $V_{\bar\nu}$，$\bar\nu<\mu$。按种子定义，$\bar W$ 集中在能单射进某个 $V_b$（$b<\bar\mu$）的集合上。于是 $W$ 集中在能单射进某个 $V_b$（$b<\mu$）的集合上。」

核对：
1. **引理 2.7 的条件**：原文 “If $\kappa$ is almost supercompact and $\lambda$ is the least rank Berkeley cardinal, then for any ordinal $\nu<\min(\kappa,\lambda)$, the almost supercompactness of $\kappa$ is witnessed by elementary embeddings with critical point greater than $\nu$.”
   取 $\kappa=\mu$、$\lambda=\lambda_0$、$\nu=c$（$c<\lambda_0<\mu$）；**再叠加「$\mu,Y$ 在值域内」——这是 Goldberg 在 (γ,∞)-supercompact 定义下的 Footnote 8 强化（可取 $\pi$ 使任意 $x\in V_\nu$ 在值域内）**。引理 2.7 说的是「去掉小临界点的见证仍见证 supercompactness」，它与该强化可同时取；这一点对，但不是字面引理 2.7 的全部内容（补一句引用即可，非漏洞）。
   **$\mathrm{crit}(\pi)>c$ 且 $\mathrm{crit}(\pi)$ 是基数（初等嵌入临界点的标准事实）⇒ $\mathrm{crit}(\pi)\ge c^+$。** 所以在 $\bar W$ 的「至多 $c$ 项交」之余，实际上 $\pi$ 逐点固定 $<c^+$ 的序数，**$\bar W$ 是 $c^+$-完备**（这个更强的版本可顺手得到）。**已核对，无选择问题。**
2. **$\bar W$ 是 $\mathcal P(\bar Y)$ 上的（超）滤子、细**：按定义逐条（$A$ 与补恰一个含 $\pi''\bar Y$；细：对 $y\in\bar Y$，$y$ 的集合 $\{A\subseteq\mathcal P(\bar Y):y\in A\}$ 在 $\bar W$ 中，因为 $\pi(y)\in\pi''\bar Y$）。**成立。**
   **细性传回 $W$ 用的是初等性**：把「$U$ 是 $\mathcal P(\bar Y)$ 上的细超滤子」写成纯集合句子（对一切 $y\in\bar Y$ 的相应集合属于 $U$），它真于 $V_{\bar\nu}$；$\pi$ 初等给出 $V_\nu$ 中「$W$ 是 $\mathcal P(Y)$ 上的细超滤子」。这里**不需要**把 $Y$ 的每个元素写成 $\pi(y)$（一般也做不到）——细性是整体句子，不是逐点验证。同理正规性（虽定理 3.12 对 $W$ 不要求正规）、$c^+$ 完备性都由初等性转移。
3. **$\bar W$ 的 $c^+$-完备**：对 $\gamma<c^+$ 与 $\langle A_i:i<\gamma\rangle\subseteq\bar W$，由 1 的 $\mathrm{crit}(\pi)\ge c^+$ 有 $\pi(\gamma)=\gamma$，且 $\pi''\bar Y\in\cap_{i<\gamma}\pi(A_i)=\pi(\cap A_i)$，故 $\cap A_i\in\bar W$。**已核对（长度用 $<c^+$ 而非「至多 $c$」，正是 Goldberg 的「$c^+$-完备」口径）。**
4. **保序映射（Y3）**：对 $f:\bar X\to\gamma$（$\bar X=\mathcal P(\bar Y)$，$\gamma<\bar\nu$，$f\in V_{\bar\nu}$），$[f]\mapsto\pi(f)(\pi''\bar Y)$。
   - **良定性**：$[f]=[g]\iff\{x\in\bar X:f(x)=g(x)\}\in\bar W\iff\pi''\bar Y\in\pi(\{x:f(x)=g(x)\})\iff\pi(f)(\pi''\bar Y)=\pi(g)(\pi''\bar Y)$；这是纯集合公式的初等性，且 $\pi''\bar Y\in\pi(\mathcal P(\bar Y))=\mathcal P(\pi\bar Y)$ 保证取值合法。**成立（SM:62 未写这一句，建议补，见 P3）。**
   - **严格保序**：$[f]<[g]\iff\{x:f(x)<g(x)\}\in\bar W\iff\pi''\bar Y\in\{y:\pi(f)(y)<\pi(g)(y)\}$。**成立。**
   - **推出良基**：$\gamma^{\bar X}/\bar W$ 的任一非空子集 $S$，像集 $T\ne\emptyset$ 是序数（$\pi(\gamma)$）的子集，取 $\min T$ 得某个 $[f]\in S$ 为最小元。**不选 $S$ 的见证（序数最小组唯一），无 AC。成立。**
   - **措辞问题**：SM:62 说「任一序数值函数」——应为「$f\in V_{\bar\nu}$、$\gamma<\bar\nu$」；对 $V$ 中更大的 $f$ 这个 $\pi(f)$ 没有定义，但论证只需要前者（$V_{\bar\nu}$ 内的判定），**故不影响结论**。建议改稿（P3）。
5. **$\bar W$ 的集中性（Y4：SM:64 的「$b<\bar\mu$」应改成「$b<\mu$」）**：$\bar Y=\pi^{-1}(Y)\in V_{\bar\nu}$。$\pi|_{\bar Y}$ 是 $\bar Y\to\pi''\bar Y$ 的双射（它作为集合的 rank 由 $\bar Y,Y\in V_\nu$、$\nu$ 极限保证 $<\nu$，故在 $V_\nu$ 内），故在 $V_\nu$ 中 $\pi''\bar Y$ 可单射进 $V_{\bar\nu}$（$\bar Y\subseteq V_{\bar\nu}$）。而 $\bar\nu<\mu$（SM:55 的条件），取 $b:=\bar\nu$ 得目标侧「$\exists b<\mu$，$\pi''\bar Y\hookrightarrow V_b$」。
   令 $A=\{\sigma\subseteq\bar Y:\exists b<\bar\mu\ \sigma\hookrightarrow V_b\}$（这个 $A\in V_{\bar\nu}$）；由初等性 $\pi(A)=\{\sigma\subseteq Y:\exists b<\mu\ \sigma\hookrightarrow V_b\}$，且刚说明 $\pi''\bar Y\in\pi(A)$。按 $\bar W$ 的定义即 $A\in\bar W$。故 $W=\pi(\bar W)$ 集中 $\pi(A)$，即「$\sigma\subseteq Y$ 可单射进某个 $V_b$，$b<\mu$」。
   **注意**：这里能逼出的只是 $b=\bar\nu<\mu$，**不是** $b<\bar\mu$。实际上 $\bar\mu<\bar\nu$（$\bar\mu\in V_{\bar\nu}$）且 $\pi(\bar\mu)=\mu$、$\pi(\bar\nu)$ 未定义；「单射进 $V_{\bar\mu}$」无依据。SM:64 第一句的「$b<\bar\mu$」是笔误（Y4），紧接着的「$b<\mu$」才是对的那个；证明本身（用 $\bar\nu<\mu$）不受影响。
6. **结论落地**：$\sigma\subseteq\mathcal P(Y)$ 可单射进某个 $V_b$（$b<\mu$）⇒ $\mathcal P(\sigma)\hookrightarrow\mathcal P(V_b)$（取 $\mathcal P$ 函子）⇒ 由 1.C.2 的 Hartogs 界 $\aleph(\mathcal P(\sigma))\le\aleph(\mathcal P(V_b))<\mu$。**这正是定理 3.12 在 $\epsilon=\mu$ 时所需的集中条件。**（此处把「希」写成 $\aleph$，即 Goldberg 的 $\aleph(P(\sigma))=\text{hartogs}$——原文 “If $X$ is a set, the Hartogs number of $X$, denoted $\aleph(X)$, is the least ordinal $\alpha$ such that there is no injection from $\alpha$ to $X$”，与 SM:49 的「Hartogs 数指不能单射进给定集合的最小序数」**完全一致**。**已核对记法一致。**）

### 1.D　§5：定理 3.12 的实例化与完备度提升——通过

> SM:68：「现在 [Goldberg 定理 3.12] 可用，参数取 $\theta,\mu,U,F,W$。得到 $F$ 的一个原子 $A$，所以 $F$ 限制到 $A$ 所得的滤子是 $\theta$ 上的超滤子，包含所有尾段。它仍为 $\mu$ 完备，因为 $X$ 属于限制滤子当且仅当 $X\cup(\theta\setminus A)\in F$。取一条长度 $\operatorname{cf}(\mu)<\mu$ 的共尾列，对已给的 $\mu$ 项先沿共尾列取初段交，再取这些交的交。最后把任意小于 $\mu^+$ 长度的列重排到 $\mu$。这样得到所需的 $\theta$ 完备超滤子。$\square$」

Goldberg 定理 3.12 的原假设（HTML v3，§3.3）与本文对应：

> “Suppose $\delta$ and $\epsilon$ are ordinals, $\mathcal U$ is a nonprincipal normal fine ultrafilter on $P(\delta)$, and
> $F\in\mathcal U$ is an $\epsilon$-complete filter. Suppose there is a wellfounded $\kappa_{\mathcal U}^+$-complete fine ultrafilter
> $\mathcal W$ on $P(P(\delta))$ that concentrates on the set of $\sigma\subseteq P(\delta)$ such that $\aleph(P(\sigma))<\epsilon$.
> Then $\delta$ can be partitioned into fewer than $\kappa_{\mathcal U}$-many atoms of $F$.”

| 原假设 | 本文 | 核对 |
|---|---|---|
| $\delta$ 序数 | $\delta=\theta$ | ✓（SM:11） |
| $\mathcal U$ 非主正规细超滤子 on $P(\delta)$ | $U$ | ✓（§2：细 SM:31、正规 SM:31、非主 SM:33；$U$ 在 $P(\theta)$ 上） |
| $F\in\mathcal U$，$\epsilon$-完备 | $F\in U$，$\epsilon=\mu$ | ✓（SM:45 $F\in U$；SM:43 $F$ $\mu$-完备） |
| 存在良基 $\kappa_{\mathcal U}^+$-完备细超滤子 $\mathcal W$ on $P(P(\delta))$ | $W$（$c^+$-完备、细、良基） | ✓（SM:62–64；$\kappa_U=c$ 由 SM:33，故 $c^+=\kappa_U^+$） |
| $\mathcal W$ 集中 $\aleph(P(\sigma))<\epsilon$ | $W$ 集中 $\aleph(P(\sigma))<\mu$ | ✓（SM:64 + Y1 补丁） |

**结论**：定理 3.12 给「$\delta$ 可分成 $<\kappa_U$-多个 $F$ 的原子」，特别地 $F$ **有原子**（$\theta\ne\emptyset$，$c=\kappa_U>0$）。SM:68 用「一个原子 $A$」是正确弱化，**$\theta$ 上原子在集 $F$ 中的定义即 $F\restriction A$ 为超滤子**（原文 “an $F$-positive set $A$ is an atom of $F$ if $F\restriction A$ is an ultrafilter”）。**已核对。**

**「$F\restriction A$ 仍 $\mu$ 完备」**：$F\restriction A=\{X\subseteq\theta:X\cup(\theta\setminus A)\in F\}$（$F$ 是滤子，$A$ 为 $F$-正集）；若 $X_i\in F\restriction A$（$i<\gamma<\mu$），则 $\cap_i(X_i\cup(\theta\setminus A))\in F$（$F$ $\mu$-完备），而 $\cap_i(X_i\cup(\theta\setminus A))=( \cap_i X_i)\cup(\theta\setminus A)$，故 $\cap_iX_i\in F\restriction A$。**已核对无选择（family 的补集用公式）。**

**奇异升到 $\mu^+$ 完备**：$\mu$ 奇异，有 $\lambda=\mathrm{cf}(\mu)<\mu$ 与共尾 $\langle\mu_j:j<\lambda\rangle$（存在一次；$\mu_j<\mu$）。
若 $\langle X_i:i<\mu\rangle\subseteq U$，则 $Y_j=\cap_{i<\mu_j}X_i\in U$（$\mu$-完备），$\cap_j Y_j=\cap_{i<\mu}X_i\in U$（$\lambda<\mu$）。故 $U$ 对 $\mu$-长交封闭；
$\gamma<\mu^+$ 时取单射 $\gamma\to\mu$（存在性一次），拉长补 $U$ 成员即归约到 $\mu$-长。**已核对：不需要 $\mathrm{cf}(\mu)=\omega$，只要「奇异」（$<\mu$）。本题 $\eta=\sup_n\eta_n$ 确实 $\mathrm{cf}=\omega$，但不依赖它。**
**已核对「长度 $\operatorname{cf}(\mu)$ 的共尾列」的存在与「按 $\lambda$ 长的交」两次取交的准确性。** 结论：$\theta$ 上含尾段、$\theta$-完备超滤子。**通过。**

### 1.E　总问题：这一步是否严密补上 B5 的 (H)？

B5:199–200 的 (H) 逐字：「$\exists\alpha>\eta\ \exists j:V_\alpha\to V_\alpha$ 初等，$j(\eta)=\eta$，$\mathrm{crit}(j)<\lambda_0$（$\lambda_0$ 为最小 rank Berkeley）。」

**实例化（Y5：SM 正文没把这句写出来，但它是唯一的额外一步）**：把 SM:11 的一般 $\mu$ 取成**项目的 $\eta$**。核验三项：
- $\eta$ 是 almost supercompact（`SmallProjection.md:14` 已写：按 Goldberg 定义 $\eta$ 本身也 almost supercompact，用 $\eta_n$ 的见证）；
- $\eta$ 奇异：$\eta=\sup_n\eta_n$、$\eta_n$ 严格递增，故 $\mathrm{cf}(\eta)=\omega<\eta$（SM:11 要的是「奇异」，这条够）；
- $\eta>\lambda_0$：$\eta>\lambda=\sup_n j^n(\mathrm{crit}(j))\ge\kappa_\omega(j)$ 且 $\lambda_0\le\kappa_\omega(j)$（命题 2.1），故 $\eta>\lambda_0$。

于是定理的 $\theta=\mu^+$ 成为 $\delta=\eta^+$，$\mu$ 成为 $\eta$，$c<\lambda_0$ 照旧。

**取 $\alpha=\delta+\omega$（$\delta=\eta^+>\eta$），$j=k$（SM 的 rank Berkeley 自嵌入，$k:V_{\delta+\omega}\to V_{\delta+\omega}$，$\delta$ 与 $\eta$ 分别是该段最大/次大无限基数）。则**
- $\alpha=\delta+\omega>\eta$ ✓；
- $k$ 初等 ✓；
- $k(\eta)=\eta$（次大基数，无参数定义）✓；
- $\mathrm{crit}(k)<\lambda_0$（rank Berkeley 定义取 $\alpha=\omega$）✓。

**(H) 逐字成立。** 因此「把 (H) 换成另一个未证假设」的担心可以排除：**SM 用的是 rank Berkeley 定义本身（对 $\beta$ 无上界，$\beta=\delta+\omega$ 合法），不需要任何额外的嵌入存在假设。**「需要最小 rank Berkeley 基数 $=\sup_n j^n(\mathrm{crit}(j))$」不必；全程只用 $\lambda_0\le\kappa_\omega(j)$ 与 $c<\lambda_0<\mu$（SM:55）。**SM:9 的那句声明成立。**

同时：SM 在 §4 末尾明说「仍将引理 2.7、定理 3.3、定理 3.12 等列为外部输入。没有将它们计入 Lean 验证」，**所以「补上 (H)」不等于「证明 ZF(j) 不一致」——它只把 B5 的缺口补成了外部输入可实例化的形式；这与 B5 的「归约合并」口径一致，且更紧（H 已证）。需要提醒的仅剩「用到的 Goldberg 定理本身是外部结果、含其自己的 ZFC 外推/无选择约定」这一层，SM:70 已写明。** 这不构成黄牌。

### 1.F　`LongIntersections.md` §2–§4

#### 1.F.1　§2 指标换 $V_\eta$（LI:46–60）——通过

> LI:48：「若没有非空模式，$D=\delta$，以下可用一项全集替代。否则对每个非空模式 $P_y$，把它自己当作一个非空见证集。各模式按首次出现排序，序型小于 $\delta$，可用一次单射重排至 $\eta$。由[小投影第 2 节的命中引理](SmallProjection.md)，有从 $V_\eta$ 的子集出发的表，值域命中所有这些模式。去掉无关输出并用一个固定指标补齐，得 $p:V_\eta\to I$。于是」$D=\bigcap_{v\in V_\eta}C_{p(v)}$（LI:50–52 的式子）。
> LI:54：「若某点不在左边，它的非空排除模式已被命中，故也不在右边。逆向包含直接成立。」

逐条（问答任务里点到的两点）：
- **「首次出现排序吗，有没有隐含选择？」** 没有：对每个非空模式 $P$ 置 $f(P)=\min\{y<\delta:P_y=P\}$，这是非空序数子集的最小元，唯一；$P\ne Q\Rightarrow f(P)\ne f(Q)$，故按 $f(P)$ 的序把模式集排列，序型 $\le\delta$。由「非空模式 <$\delta$ 种」的假设，序型 $\xi<\delta=\eta^+$，**对这一个 $\xi$ 有单射 $\xi\to\eta$（存在一次；不选族）**。**已核对：没有 AC。**
- **「命中引理在 $V_\eta$ 上使用是否合法？」** 合法：SM §2（B5:67–69、(S5)）的命中引理要求「$\langle A_i:i<\eta\rangle$ 非空」。把序列补到长 $\eta$（不足时重复某个非空模式；若一个非空模式都没有已归入前一句 $D=\delta$），各 $A_i$ 非空（$P$ 本身）。故得一张定义域 $L\subseteq V_\eta$（「以 $V_\eta$ 的子集为定义域」= 定义域 $\subseteq V_\eta$，SM §2 原文如此）且值域命中所有 $A_i$ 的表。**已核对 SM §2 的 $\langle A_i:i<\eta\rangle$ 的长度与「非空」条件。**
- **$p$ 的定义无选择**：对 $v\in L$，令 $p(v)=v$（$v\in P\subseteq I$，因为被命中即 $v$ 属于某个模式 $P\subseteq I$）；对 $v\in V_\eta\setminus L$ 令 $p(v)=i_0$（一个固定指标；$I\ne\emptyset$ 因有非空模式，取一次存在实例化）。**「固定指标补齐」是选一个常数、不是选函数，合法。** 已核对 $p$ 的值域 $\subseteq I$。
- **$D=\cap_{v\in V_\eta}C_{p(v)}$**：$\supseteq$ 平凡（$p(v)\in I$）。$\subseteq$：$x\notin D\Rightarrow\exists i\in I\ x\notin C_i\Rightarrow P_x=\{j:x\notin C_j\}\ne\emptyset$；按「非空模式全部命中」，$\exists v\in L$ 使 $v\in P_x$；于是 $p(v)=v\in P_x\Rightarrow x\notin C_{p(v)}$。**已核对。** 之后记 $I_n=V_{\eta_n}$、$D_n=\cap_{v\in I_n}C_v$、$D=\cap_nD_n$（LI:57）只是个并，**无选择**。

#### 1.F.2　§3：端点取可数交（LI:62–76）——通过

> LI:64：「固定不可数正则基数 $\tau$，满足 $\Theta(V_{\eta_0})<\tau<\eta$。这里不要求 $j(\tau)=\tau$。」
> LI:74：「令 $W_n$ 为 $\alpha$ 中所有见证 $M_\alpha(D_n)$ 的闭无界集组成的非空集合。用 [Goldberg 推论 2.22] 在 $\eta_0$ 处取按 $V_{\eta_0}$ 的子集编号的一张表，值域命中所有 $W_n$。仅保留在 $\bigcup_n W_n$ 中的输出，取全部保留输出的交 $E$。由 $\operatorname{cf}(\alpha)=\tau>\Theta(V_{\eta_0})$，这个交仍闭无界于 $\alpha$，见[全记录第 3 节](AllRecords.md)的取交证明。对每个 $n$，$E$ 包含于一项实际命中的见证，故 $j(E)\subseteq D_n$。于是 $M_\alpha(D)$。」

- **量词顺序与 Cor 2.22 的引文一致**：Goldberg 原文 “Suppose $\eta$ is a cardinal that is $(\gamma,\infty)$-supercompact for all regular $\gamma\le\beta$. Then for any sequence $\langle S_\xi:\xi<\beta\rangle$ of nonempty sets, there is a set $\tau$ such that $\mathrm{scott}^*(\tau)\le\eta$ and $S_\xi\cap\tau\ne\emptyset$ for all $\xi<\beta$.” 取 $\eta=\eta_0$、$\beta=\omega$、$S_n=W_n$。$\eta_0$ almost supercompact ⇒ 对一切正则 $\gamma<\eta_0$ 是 $(\gamma,\infty)$-supercompact，包含 $\gamma\le\omega$ ✓；得 $\mathrm{scott}^*(\tau)\le\eta_0$ 且 $\tau\cap W_n\ne\emptyset$ 对一切 $n$（**∀n 在结论里，不交换量词**）。**已核对：这一步是「一次命中所有 $n$」，不是「对每 $n$ 选一张表」。**
- **$\mathrm{scott}^*(\tau)\le\eta_0$ 读作「$\tau$ 是 $V_{\eta_0}$ 的部分满射像」**：与 Goldberg §2.1 的记号（「$|X|\le^*|Y|$ 表示 $Y$ 有部分满射到 $X$」；$\mathrm{scott}^*$ 对偶）一致，且 B5:282 已核对。**成立。**「按 $V_{\eta_0}$ 的子集编号」正是此意。
- **$E=\bigcap(T\cap\bigcup_nW_n)$ 闭无界**：$T$ 是 $V_{\eta_0}$ 的部分满射像，$T\cap\bigcup W_n\subseteq T$ 仍是其部分满射像，即「按 $V_{\eta_0}$ 的子集编号」的闭无界集族；AllRecords §3 的取交证明（LI 引用了它）适用条件「$\mathrm{cf}(\alpha)=\tau>\max(\omega,\Theta(V_{\eta_0}))$」成立（$\tau$ 不可数正则、$\tau>\Theta(V_{\eta_0})$），其证明只用最小值与 $\omega$-步递归/上确界，无 DC。**已核对。**
- **$j(E)\subseteq D_n$**：$E\subseteq E^{(n)}$ 对任一 $E^{(n)}\in T\cap W_n$（存在性，因 $T\cap W_n\ne\emptyset$）；$E^{(n)}\in W_n$ 即 $j(E^{(n)})\subseteq D_n$；$j$ 初等保 $\subseteq$。**已核对：只用「存在一项」，不对 $n$ 选一列 $E^{(n)}$；这是证明 $\forall n$ 的陈述，不是取序列。**
- **「先从源端取交再用包含关系」无 $j(\cap)$ 的无限分配**：$E$ 是源端集合（用 $T$ 定义，不涉及 $j$）；$j(E)\subseteq D_n$ 从单个 $E^{(n)}$ 推出。**无漏洞。**
- **隐藏 DC 检查**：没有用到可数选择的「选一列见证」；$T$ 的一次命中与 $E$ 的公式定义封死。**通过。**

#### 1.F.3　§4：着色压色（LI:78–134）——通过（附 Y6）

> LI:80：「设 $S=\{\alpha<\delta:\operatorname{cf}(\alpha)=\tau\}$。预先固定 $m$ 使 $\eta_m>\max(\lambda,j(\tau))$，写 $Z=V_{\eta_m}$。对 $A=\{\alpha\in S:\neg M_\alpha(D)\}$ 中的每个 $\alpha$，取使 $M_\alpha(D_n)$ 失败的最小 $n=n_\alpha$。它由第 3 节存在。」
> LI:113：「$\mathcal W_\alpha\subseteq\mathcal P(V_{\eta_{n_\alpha}}),\qquad (n_\alpha,\mathcal W_\alpha)\in V_\eta .$」
> LI:117：「不同颜色按首次出现可良序，由 $\Theta(V_\eta)=\delta$，共有少于 $\delta$ 种。由[平稳分割界第 2 节]，删去非平稳颜色纤维的并后，剩下少于 $\lambda$ 种颜色。取闭无界集 $B_1$ 避开删去的部分。」
> LI:121：「…对这少于 $\lambda<\eta_m$ 个见证集再用一次命中推论。删除无关输出并补齐，得到 $p_*:Z\times Z\to V_\eta$，使每种剩余颜色都有一个 $J\in\mathcal W$ 包含于 $\operatorname{ran}(p_*)$。…」
> LI:134：「注意一般只有 $D\subseteq D_*$。式 (6) 传递存在性，不保证对 $D_*$ 的某个特定见证原封不动也可用于 $D$。」

逐条：
- **$n_\alpha$ 的取法**：$\neg M_\alpha(D)\iff\exists n\,\neg M_\alpha(D_n)$（§3 引理），取最小 $n$（$\omega$ 良序，唯一）→ 函 $\alpha\mapsto n_\alpha$ 由公式定义；**无选择**。
- **第一步**（LI:91–106）的核对：给定 $\alpha\in A$，取正规共尾 $d:\tau\to\alpha$（存在一次）。（i）若 $\operatorname{ran}(d)$ 是见证，则 $j(\operatorname{ran}d)=\operatorname{ran}(j(d))$；但 $\neg M_\alpha(D_{n_\alpha})$，故必有 $z<j(\tau)$ 使 $j(d)(z)\notin D_{n_\alpha}$——否则 $j(\operatorname{ran}d)\subseteq D_{n_\alpha}$ 见证 $M_\alpha(D_{n_\alpha})$（$\operatorname{ran}d$ 确实是 $\alpha$ 的闭无界，$d$ 正规共尾）。(ii) $U_z=\{v\in I_{n_\alpha}:j(d)(z)\notin C_v\}$ 非空。 (iii) $j(\tau)<\eta_m$（$m$ 的选取），对 $\langle U_z:z<j(\tau)\rangle$ 在 $\eta_m$ 用 Cor 2.22（$\eta_m$ 几乎超紧，$\beta=j(\tau)<\eta_m$）得一张表，命中所有 $U_z$；取 $J=\operatorname{ran}f\subseteq I_{n_\alpha}$。**已核对三点：$\operatorname{ran}d$ 闭无界的证明、$\beta=j(\tau)$ 的合法性（不必 $\tau$ 被 $j$ 固定）、「$J$ 作为集合的秩」**。
- **第二步秩界**：$\mathcal W_\alpha\subseteq\mathcal P(V_{\eta_{n_\alpha}})$（$J\subseteq I_{n_\alpha}$）、$n_\alpha\in\omega\subseteq V_\eta$、$\mathcal W_\alpha\in V_\eta$（rank $\le\eta_{n_\alpha}+2<\eta$，$\eta=\sup\eta_n$ 极限），故 $(n_\alpha,\mathcal W_\alpha)\in V_\eta$。**「先有失败的 $n_\alpha$ 才有这个界」的注记正确。**
- **颜色数 $<\delta$**：颜色集 $\subseteq V_\eta$；若其基数 $\ge\delta$ 给出单射 $\delta\to V_\eta$，逆向得 $V_\eta$ 的某子集到 $\delta$ 的部分满射，与 $\Theta(V_\eta)=\delta$（$\Theta$ 的定义：非满射值最小序数）矛盾。**已核对：由 $\Theta(V_\eta)=\delta$ 得「$\delta$ 不是 $V_\eta$ 的部分满射像」，因而不能有 $\delta\hookrightarrow V_\eta$；这一步只是把 SM 的 (S3) 用在颜色集上。**
- **删非平稳后 $<\lambda$**：用 LimitReflection §2 的两条（「$S$ 内不能列出 $\lambda$ 个两两不交平稳集」；「少于 $\delta$ 个非平稳集的并非平稳」）。每个颜色纤维 $A_c\subseteq S$；先删去一切非平稳纤维（它们的并 $<\delta$ 个非平稳集，仍非平稳；取闭无界 $B_1$ 与之不交）；若余下 $\ge\lambda$ 个颜色，取 $\lambda$ 个，其纤维是 $\lambda$ 个两两不交的平稳集，矛盾。**已核对：需要「颜色数 $<\delta$」才能对『非平稳纤维的并』用「$<\delta$ 个非平稳集之并留非平稳」这一条——文中两点顺序（先 $<\delta$，再删）正好接上。**
- **第三步**：剩余颜色 $<\lambda<\eta_m$；对每色用 §4 第一步的结论（该色首次出现处给 $f$，$f$ 的 $\operatorname{ran}\in\mathcal W$；见 P6）定义「见证集」；再由 Cor 2.22 一次命中所有见证集，编码 $p_*$: $(v,x)\mapsto f_v(x)$，$Z\times Z\in V_\eta$；每色有某个 $J\in\mathcal W$ 满足 $J\subseteq\operatorname{ran}(p_*)$。**已核对 $(v,x)$ 的秩：$v\in Z$、$x\in Z$ 时 $\langle v,x\rangle\in V_\eta$（$\eta$ 极限、$Z=V_{\eta_m}\subseteq V_\eta$）。**
- **(6) 的传递**：$Z\times Z$ 是 $p_*$ 的定义域；对 $\alpha\in S\cap B_1$ 且 $\neg M_\alpha(D)$：$n_\alpha$ 由第一步可查，其色号未被删（$\alpha\in B_1$）；由第三步该色有 $J\in\mathcal W_\alpha$、$J\subseteq\operatorname{ran}(p_*)$，于是 $D_*=\cap_{z\in Z\times Z}C_{p_*(z)}\subseteq\cap_{v\in J}C_v$；若 $M_\alpha(D_*)$ 有见证 $E$，则 $j(E)\subseteq D_*\subseteq\cap_{v\in J}C_v$ 与 $J\in\mathcal W_\alpha$ 矛盾。**已核对：$D_*\subseteq\cap_{v\in J}C_v$ 来自 $J\subseteq\operatorname{ran}(p_*)$；$\mathcal W_\alpha$ 定义里的「$\neg M_\alpha(\cap_{v\in J}C_v)$」正是被反驳项。**
- **$D\subseteq D_*$ 与「一般严格」**：$D_*$ 的指标集 $Z\times Z\subseteq V_\eta$，与 §2 的 $D$ 的指标 $V_\eta$ 相比只有一部分，故 $D=\cap_{v\in V_\eta}C_v\subseteq\cap_{z}C_{p_*(z)}=D_*$；一般不等，因 $p_*$ 只覆盖需要的那些。**注记正确。**
- **「$\forall\alpha\exists$ 不可换成 $\exists$ 统一」**：全文处处是「对每个 $\alpha$ 取（最小的 $n_\alpha$、一次 $d$、一次 $f$）」，最后由「每个颜色一个见证集」+**一次** Cor 2.22 合并；**没有把「对每个 $\alpha$ 存在一个 $f_\alpha$」提升为「存在一个同时对所有 $\alpha$ 的 $f$」。** 唯一要改的是 LI:121 的「该颜色的任一出现处」——应取「该颜色**首次出现处**」（$A\subseteq\delta$ 良序，取最小，唯一），否则字面上「任选一个」需要一个选择函数（虽然可以逐色用「最小」补救）。**Y6，措辞级。**
- **隐藏 DC 检查**：§4 全程没有取可数序列；$m$ 是固定序数；$d$ 是一次存在；所有「取最小」是序数最小元。**通过。**

---

## 2　黄灯补丁清单

### P1（Y1，SM:51）：把「低秩 Hartogs 界」写成可核对的反射公式

现状问题：$\pi$ 给的 $\bar\nu<\mu$ 没有「比见证的秩高」的保证（只知 $\pi(b)=b$ 需 $b<\bar\nu$，文中「源段也有相应见证…高度余量及 $b$ 以上的秩余量」未写）。
**补丁（直接给完整论证，可替换 SM:51 第一段）**：

> 证：对 $b<\mu$，取纯集合公式
> $$\varphi(b)\equiv\exists\xi\ \exists\rho\ \Big[\rho\text{ 极限}\ \wedge\ b+\omega<\rho\ \wedge\ \xi<\rho\ \wedge\ \text{“无单射 }\xi\to\mathcal P(V_b)\text{”}\Big].$$
> 在 $V$ 中，$\xi=\aleph(\mathcal P(V_b))$、取 $\rho$ 为 $>\!\max(\xi,b)+\omega$ 的极限序数，见 $V\models\varphi(b)$；于是 $\varphi$ 的最小高 $\alpha_0$（使 $V_{\alpha_0}\models\varphi(b)$ 的最小 $\alpha$）存在。
> $b<\mu$、$\mu$ 几乎超紧，用 Goldberg **引理 2.6(2)**（「若 $\eta$ almost supercompact，$\varphi$ 公式，$\gamma<\eta$，则最小 $\alpha$ 使 $V_\alpha\models\varphi(\gamma)$ 小于 $\eta$」，原文 HTML v3 §2.2）得 $\alpha_0<\mu$。
> 在 $V_{\alpha_0}$ 中取 $\xi<\rho<\alpha_0$ 使 $V_{\alpha_0}\models$「无单射 $\xi\to\mathcal P(V_b)$」。若 $V$ 中有单射 $f:\xi\to\mathcal P(V_b)$，则 $f\subseteq\xi\times\mathcal P(V_b)$，$\operatorname{rank}(f)\le\max(\xi,b+1)+2<\rho<\alpha_0$（用 $\xi<\rho$、$b+\omega<\rho$、$\rho$ 极限），故 $f\in V_{\alpha_0}$，与 $V_{\alpha_0}$ 的断言矛盾。故 $V\models$ 无单射，$\aleph(\mathcal P(V_b))\le\xi<\alpha_0<\mu$。∎

要点：**不要**把「向外绝对」交给 $\pi$ 的 $\bar\nu$；用最小高度 $\alpha_0$ 与「$\rho$ 极限、$\rho>b+\omega$、$\xi<\rho$」的公式余量。判：**补上后此段从黄转绿**（外部输入只有 2.6(2)，是 almost supercompact 的定理）。

### P2（Y2，SM:62）：$\bar\nu$ 极限 + 源段良基判定的一阶化

现状：「$\bar\nu$ 是极限高度，故 $\bar W\in V_{\bar\nu}$」未证。建议加一句（**不要**写「$\pi(\bar\nu)=\nu$」——$\pi$ 只定义在 $V_{\bar\nu}$ 上，见 1.C.1 的 Y2）：
> 「$\nu$ 取极限，故 $V_\nu$ 满足句子『无最大序数』；由初等性 $V_{\bar\nu}$ 也满足它，故 $\bar\nu$ 是极限序数。又 $\bar Y\in V_{\bar\nu}$ 给 $\bar\theta+1<\bar\nu$，于是 $\bar W\subseteq\mathcal P(\mathcal P(\bar Y))$ 的 rank $\le\bar\theta+3<\bar\nu$，故 $\bar W\in V_{\bar\nu}$。对 $\gamma<\bar\nu$，$\gamma^{\bar X}$、其商及其幂集 rank $<\bar\nu$，所以 $V_{\bar\nu}$ 里可以一阶地谈『每个 $\gamma$ 的约化积良基』，把 1.C.1 的整句搬过去。」

### P3（Y3，SM:62）：保序映射的三个字

补为：「对 **$f\in V_{\bar\nu}$ 且 $\gamma<\bar\nu$**，令 $\Phi([f])=\pi(f)(\pi''\bar Y)$；由 $\bar W$ 的定义，$[f]=[g]\iff\Phi([f])=\Phi([g])$、$[f]<[g]\iff\Phi([f])<\Phi([g])$。因此 $\gamma^{\bar X}/\bar W$ 的每个非空子集 $S$，$\{\Phi([f]):[f]\in S\}$ 是序数集，取最小元即得 $S$ 的最小元。**外部映射只需验证 $V_{\bar\nu}$ 内每个给定的非空子集有最小元**（SM:62 已说），不需要 $\Phi$ 是内部对象。」

### P4（SM:62，非必需）：$\mathrm{crit}(\pi)$ 是基数

由初等性（不选 AC）：$\mathrm{crit}(\pi)$ 是基数，故 $\mathrm{crit}(\pi)>c\Rightarrow\mathrm{crit}(\pi)\ge c^+$；于是 $\pi$ 逐点固定 $<c^+$ 的序数，$\bar W$ 实际上是 $c^+$-完备（不只是「至多 $c$ 项」）。这样「$c^+$ 完备」的措辞与 Goldberg 口径完全对齐（见 1.A.4 的约定核对）。
另：$\pi(c)=c$ 且 $V_\nu$ 算基数正确 $\Rightarrow\pi(c^+)=c^+$（$c^+$ 用参数 $c$ 定义）；于是 $c^+\in V_{\bar\nu}$，而「$c^+$-完备」能在源段作为一阶句子写出，初等性把它原样搬到 $W$。

### P5（SM:31，可选）：$k(i)=i$ 不是必要条件

把「在目标处对 $s$ 内每个位置检查，只需检查 $k(i)$」改成：「$s$ 的每个元素都是 $y=k(i)$（$i<\theta$），$k(\langle A_i\rangle)$ 的 $y$ 位置是 $k(A_i)$」。原文这一句按字面读会被误作 $k(i)=i$，改掉更稳。

### P6（Y6，LI:121）：把「任一出现处」改成「首次出现处」

> 「由第一步对该颜色的**首次出现处**证明非空即可（该处 $\alpha$ 取 $\min\{\alpha\in A:\text{颜色}=\text{该色}\}$，唯一）。」
这样「每色见证集非空」的证明不依赖任何选择函数；虽然「存在一处」已足够在 ZF 里做证明，用最小处写更明白。

### P7（LI:48 措辞，可选）

「可用一次单射重排至 $\eta$」前补「对这一个序型 $\xi<\eta^+$，存在单射 $\xi\to\eta$；只为这一个 $\xi$ 取一次」，以与 §1 无 AC 的说法一致。

### P8（Y4，SM:64）：把（$b<\bar\mu$）改成（$b<\mu$）

原文：「按种子定义，$\bar W$ 集中在能单射进某个 $V_b$（$b<\bar\mu$）的集合上。于是 $W$ 集中在能单射进某个 $V_b$（$b<\mu$）的集合上。」
第一处应改为「$b<\mu$」，论证用 $b=\bar\nu<\mu$（来源：$\bar Y\subseteq V_{\bar\nu}$，$\pi|_{\bar Y}$ 给出 $\pi''\bar Y\hookrightarrow V_{\bar\nu}$）。$\bar\mu$ 不适用于此：$\bar\mu<\bar\nu$（$\bar\mu\in V_{\bar\nu}$），且 $V_{\bar\mu}$ 未必能容纳 $\pi''\bar Y$ 的单射。第二处（$b<\mu$）不变。见 1.C.3 点 5。

### P9（Y5，SM:11/29）：明确写出 $\mu=\eta$ 这一步

在 SM:11「设 $\mu>\lambda_0$ 为奇异的 almost supercompact 基数」之后加：「在把 (H) 用于本项目时取 $\mu=\eta$：$\eta$ 几乎超紧（`SmallProjection.md:14`）、$\eta=\sup_n\eta_n$ 故奇异、$\eta>\lambda\ge\lambda_0$。于是 $\theta=\eta^+=\delta$。」这样 SM:29「这已经给出 (H)」的所指就落地了。判：缺一句过渡，结论不受影响。

### P10（SM:45，可选）：共尾序列的严格递增

把「沿一条可数共尾列逐项取更大的 $s$ 的最小元素」写细为：先取共尾 $\omega$-列 $\langle\gamma_n\rangle$，递归用最小下标 $m(n)$ 使 $\gamma_{m(n)}>x_n$、$x_{n+1}=\min(s\cap(\gamma_{m(n)},\alpha))$；每步只取最小，无选择，且 $x_n$ 严格递增、共尾于 $\alpha$。见 1.B 点 7。

---

## 3　红牌

**无。** 逐条候选红牌与排除理由：

1. 「\emph{$V_{\theta+\omega}$ 中最大/次大无限基数} 是文字游戏，$k$ 不固定 $\theta$」——**不成立**。段内基数集 = $\{\text{基数}<\theta\}\cup\{\theta\}$（$\theta+n$ 与 $\theta$ 等势、非基数），故 $\theta$ 唯一最大、$\mu$ 唯一直接前驱；公式只含 $\in$，忠实绝对（见 1.A.2）。
2. 「rank Berkeley 定义量词 $\alpha<\lambda_0\le\beta$ 在 $\beta=\theta+\omega$ 不够用」——**不成立**：$\beta>\mu>\lambda_0$，取 $\alpha=\omega$（见 1.A.1）。
3. 「$U$ 的 $\kappa_U$ 与 Goldberg 的约定不一致」——**不成立**：SM:11 自定「$<\xi$ 长」与 Goldberg 的 $\kappa$-complete 用法一致（引理 3.5 的证明可证，1.A.4）。
4. 「构造 $W$ 预设了 $W$（循环）」——**不成立**：§4 先用 $\pi$（引理 2.7，与 $W$ 无关）与 $V_{\bar\nu}$ 的种子定义 $\bar W$，再用初等性搬；高度余量的上界 $\beta$ 是遍取「所有超滤子上的最小失败序数」的 sup，不指涉待构造的 $W$；SM:53 末句「没有预设待构造的 $W$」是对的。
5. 「$\mathrm{cf}(\mu)<\mu$ 可能不成立（$\mathrm{cf}(\mu)=\omega$？）」——**不影响**：只用奇异 $<$，不需 $=\omega$；SM 的写法「取一条长度 $\operatorname{cf}(\mu)<\mu$ 的共尾列」正是用奇异（1.D）。项目 $\eta$ 确为 $\mathrm{cf}=\omega$，是特例，不是假设。
6. 「LI §3 用了 DC 才能把 $T$ 的命中串成 $E$」——**不成立**：$E$ 是一个公式定义的集合交；闭无界性用 AllRecords §3 的 $\omega$-步「最小后继/上确界」递归，步由最小值唯一确定，无 AC（1.F.2）。
7. 「LI §4 的量词在『\(\forall\alpha\) 各自存在 $f_\alpha$』→『$\exists$ 统一表』处滑坡」——**不成立**：统一表 $p_*$ 只覆盖「剩余颜色各一个见证集」，由此是一次 Cor 2.22 的应用（$\beta=<\lambda<\eta_m$）；并未要求对每 $\alpha$ 的见证集同时在场（1.F.3）。

（其余「可能看着像红牌」的候选，均落在 §2 的黄灯层：例 1.C.2 的 Hartogs 反射缺公式（P1）、SM:62 的极限性（P2）、保序映射的良定（P3）、SM:64 的 $b<\bar\mu$ 笔误（P8）、SM:11 的 $\mu=\eta$ 未写（P9）；这些在 P1–P3、P8–P9 下可严格化或改正。）

---

## 4　隐藏选择公理自查表

逐条列出所用「选」的性质；**全部是单次存在实例化、序数最小元、或由公式定义的集合**，无 AC/DC/AC_ω/全局良序。

| # | 位置 | 「选」了什么 | 合法性 |
|---|---|---|---|
| 1 | SM:15–20 | 为给定的 $\alpha=\omega,\beta=\theta+\omega$ 取一次 rank Berkeley 见证 $k$ | 单次存在（定义给 $\exists$） |
| 2 | SM:22 | $\theta,\mu$ 由无参数公式定义 | 定义式，无选 |
| 3 | SM:33 | $c\notin s$、$k(c)\nsubseteq s$ 的论证 | 反证，无选 |
| 4 | SM:43 | $F$ 的 $\mu$ 完备：$Y_i=X_i\cup(\theta\setminus S)$ 与 $\cap Y_i$ | 公式定义；不选闭无界见证 |
| 5 | SM:45 | $\alpha$ 的 $\omega$-共尾列；递归用最小下标 $m(n)$ 与 $x_{n+1}=\min(s\cap(\gamma_{m(n)},\alpha))$ | 存在一次 + 最小元（见 1.B 点 7） |
| 6 | SM:51 | Hartogs 界的最小高度 $\alpha_0$ | 序数最小（改用 P1 后） |
| 7 | SM:53 | 对「所有超滤子」的 sup 取界 | 替代；每 $U$ 的最小失败序数公式唯一 |
| 8 | SM:55 | 取一次 $\pi$（引理 2.7） | 单次存在 |
| 9 | SM:62 | $\min$ 序数集（推良基） | 序数最小元 |
| 10 | SM:68 | 取一个原子 $A$（由「存在原子」，需选一个——只是单次存在实例化） | 单次存在 |
| 11 | SM:68 | 共尾列 $\langle\mu_j\rangle$、$\gamma\to\mu$ 的单射 | 单次存在 |
| 12 | LI:48 | 模式按首次出现排序（最小元）、$\xi\to\eta$ 单射一次、补位常数 $i_0$ | 最小元 + 单次存在 |
| 13 | LI:48/54 | $p(v)=v$（命中者）、$p(v)=i_0$ | 定义式 |
| 14 | LI:74 | $\langle W_n\rangle$ 的定义、一次 Cor 2.22、$E$ 的公式定义 | 无选（$W_n$ 由公式） |
| 15 | LI:80 | $n_\alpha=\min$、$m$ 固定 | 最小元 + 固定序数 |
| 16 | LI:91 | 对当前 $\alpha$ 取一次 $d$ | 单次存在 |
| 17 | LI:98 | 一次 Cor 2.22 得 $f$（对 $z<j(\tau)$ 一次性命中） | 无序列选择 |
| 18 | LI:117 | 颜色首次出现良序、$B_1$（非平稳集的并的补） | 最小元 + 非平稳定义 |
| 19 | LI:121 | 每色取见证集（由「首次出现处」给）、又一次 Cor 2.22、$p_*$ 编码 | 无选（P6 后） |

**没有**用到：可数选择、DC、$V$ 的良序、后续基数正则性、任意股票的 ω-序列同时选取；**也没用全局良序**（所有出现的「首次出现」都是对 $\delta$ 或 $\omega$ 这类给定良序集的最小元）。

---

## 5　自检声明

1. 未修改 `STATUS.md`、`HANDOFF.md`、`PROJECT_MAP.md`，以及 `01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/` 中任何现有文件；本次只新建 `work/ds_C1_successor_measure_audit.md`。
2. 未读 `D:\CodexData\`；未读 `work/gpt_log/`；未写 Lean；未运行任何会改文件的命令（只读 + 一次新建本文件）。
3. 外部引文均来自 arXiv:2106.05916v3 的 HTML（2021-11-02 版）：
   - rank Berkeley 定义、命题 2.1（§2.2）；almost supercompact 定义、引理 2.6、引理 2.7（§2.2–2.3）；
   - 命题 2.14、推论 2.18、推论 2.22（§2.3–2.5）；定理 3.3 及其证明（§3.1）；第 3.2 节良基滤子、Hartogs $\aleph(X)$ 定义、引理 3.5–3.11（§3.2–3.3）；
   - 定理 3.12 与证明、定理 3.13 与证明（§3.3）。
4. 判定口径：**未发现红牌**；\(\text{(H)}\) 的补证本身（SM §2）**通过**；SM §4 的低秩 Hartogs 界、$V_{\bar\nu}$ 极限性、保序映射良定性、SM:64 的 $b<\bar\mu$ 笔误、SM:11 的 $\mu=\eta$ 未写分别记 **Y1–Y5** 黄灯（补丁 P1–P4、P8、P9）；
   LI §2–§4 无实质漏洞，仅 LI:121 措辞（Y6→P6）与 LI:48 的说明性补充（P7）；SM:45 的序列细节列为可选补充 P10。
5. 结论不越界：本报告不声称 ZF(j) 不一致或一致；不声称 Goldberg 定理 3.12/3.3 已 Lean 化；
   「上是外部输入」与 SM:70 的声明一致。**总裁决：有黄牌待补**（补 P1–P3、P8、P9 后为核心定理链的通过性结论）。
