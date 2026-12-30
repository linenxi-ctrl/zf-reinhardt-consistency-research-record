# 05　文献与替代路线调研

日期：2026-12-27　｜　任务：task-5　｜　作者：literature

> 本文件只做文献与被证/未证状态核对，以及不依赖当前 $h$ 递归的替代路线头脑风暴。**不修改项目其它文件，不声称已证明 $\mathsf{ZF}(j)$ 不一致。**
> 引用分级：**【文献已证】**＝以下手论文/作者摘要明确陈述；**【文献宣称/预印本】**＝作者声明或未同行评审稿件/仓库；**【我的推测】**＝本文件作者的工作假设，需另行核查；**【未核实】**＝仅从检索摘要看到、未见全文或未确认细节。
> 所用工具：`web_search` / `web_fetch`。可用 skill 目录中没有与集合论文献调研匹配的 skill，故本任务**无匹配 skill**；office/web 类 skill 不适用。

---

## 0　结论先行（TL;DR）

1. **在 ZF 中是否一致地存在 Reinhardt 基数，仍是公开问题。** 2020 年代的主要文献（Goldberg、Schlutzenberg、Bagaria–Koellner–Woodin 等）都把它列为未决；2025/2026 年的综述仍说学界意见分歧。见 [Goldberg 2021](https://arxiv.org/abs/2107.13119)、[Goldberg 2021, 2106.05916](https://arxiv.org/abs/2106.05916)、[BKW 2019](https://par.nsf.gov/biblio/10149501-large-cardinals-beyond-choice)、[PNAS 2026](https://www.pnas.org/doi/10.1073/pnas.2528175123)。
2. **“单个 Reinhardt 嵌入能否给出临界点任意高的集合大小自嵌入”已有明确答案，但只到 $\delta=\kappa_\omega(j)$ 以下：**
   - Goldberg–Schlutzenberg（JEMS 2024，arXiv:2006.01103）第 6 节 **Theorem 6.1（标为 Folklore，Koellner 告知）**：在 $\mathsf{ZF}(j)$ 中，若 $j:V\to V$ 非平凡、$\lambda=\kappa_\omega(j)$，则对每个 $\alpha\ge\lambda$ 和每个 $\eta<\lambda$，存在初等
     $$k:V_\alpha\to V_\alpha,\qquad \operatorname{crit}(k)>\eta,\qquad \kappa_\omega(k)=\lambda.$$
     所以临界点可以**任意逼近 $\delta$，但严格小于 $\delta$**。这一条是“已证”的，来源：[arXiv:2006.01103 全文](https://ar5iv.labs.arxiv.org/html/2006.01103) 的 §6。
   - **临界点 $\ge\delta$（或 $>h$，其中 $h>\delta$）的集合大小自嵌入**：在所查文献中**没有**由单个 $j:V\to V$ 推出的定理，也没有反例。**【未核实】**
   - 不要把 **super Reinhardt**（临界点固定为 $\kappa$，但 $j(\kappa)$ 可任意大）与“临界点可任意高”混为一谈；前者是 BKW 的更强假设（[BKW 讲义](https://www.icrea.cat/security/files/researchers/researcher-sections/padova17.pdf)）。
3. **Berkeley 基数在 ZF/ZF+DC 中的状态需要修正一个常见误读：**
   - 文献已证的是 **BKW 定理**：若 $\gamma=\operatorname{cof}(\delta_0)$，其中 $\delta_0$ 是最小 Berkeley 基数，则 **$\gamma$-DC 失败**；Cutolo 证明这对 $\gamma=\omega,\omega_1$ 最优。因此这并**不**等于 $\mathsf{ZF}+\mathrm{DC}$ 已排除 Berkeley；文献中甚至把 $\mathsf{ZF}+\mathrm{DC}+\mathrm{BC}$ 当作可研究的假设（**[未核实 BC 缩写，但检索片段如此]**）。来源：[Cutolo 摘要](https://dl.acm.org/doi/10.1002/malq.201800006)、[BKW 相关摘要片段](http://www.collegepublications.co.uk/downloads/ifcolog00019.pdf)（检索片段，PDF 未成功抓取）。
   - **GitHub hzyhhzy/large-cardinal-research** 在 2026-12-26 上传并宣称“ZF proves no proto-Berkeley”（含 Lean 形式化）。这是**预印本/仓库声称**，未同行评审；如果正确，则 Berkeley 在 ZF 中不存在，远强于 BKW/Cutolo 的公开结论。项目第一轮把它作为审计对象，**不能把它当作文献已证的一致性定理**。来源：[仓库 README](https://github.com/hzyhhzy/large-cardinal-research)、[固定提交](https://github.com/hzyhhzy/large-cardinal-research/tree/dbd38d1d69f10c240b806e2f6db9d87e9e9def2d)、[No-Berkeley.md](https://github.com/hzyhhzy/large-cardinal-research/blob/main/berkeley/No-Berkeley.md)。
4. **McCallum arXiv:2601.10231**：v1/v2 声称证明 $\Sigma_1$-初等嵌入 $j:V_{\lambda+3}\prec V_{\lambda+3}$ 与 ZF 不一致（这会蕴含无 Reinhardt：取自 $j:V\to V$ 在 $\lambda=\kappa_\omega(j)$ 上的限制即可）。**v3（2026-08-23）已撤回**，撤回理由正是“Skolem 函数的连续性”有问题。此后未见修复版（**【未核实】**）。来源：[arXiv 摘要页](https://arxiv.org/abs/2601.10231)、[v2 HTML](https://arxiv.org/html/2601.10231v2)、[v1 HTML](https://arxiv.org/html/2601.10231v1)。项目 README §4 已给出直接反例。
5. **对项目当前缺口最有用的文献事实**不是“临界点任意高到 $h$”这一条（文献给不了），而是：
   - $\operatorname{crit}(Q_i)=\kappa_i$ 且 $\kappa_i\nearrow\delta$，故 $Q_i$ 对所有 $\alpha<\kappa_i$ 固定，因而对所有 $\alpha<\delta$ 最终固定；**这并不能推出 $Q_i(h)=h$（$h>\delta$）**。
   - 若 $h$ 作为“由 $\delta$ 一阶可定义的序数”被 $j$ 固定（**我的推测，见 §4.2 / 路线 R2**），则 $Q_i(h)=h$；但 $[\delta,h)$ 中可能被 $j$ 移动的序数仍是独立问题。
   - 若要真正用文献定理，必须把测试/见证的固定参数**改写到 $<\delta$**（路线 R1）；仅靠“换一个 $j$ 固定点高度”不够。

---

## 1　调研范围与边界

### 1.1 查了什么

- Reinhardt 基数 $j:V\to V$ 在 ZF / $\mathsf{ZF}(j)$ 中的最新结果与综述；
- Goldberg、Schlutzenberg、Goldberg–Schlutzenberg 的 2020 年代 arXiv/期刊论文；
- Bagaria–Koellner–Woodin 的 Berkeley 基数与 choice 的关系，Cutolo 的 cofinality/DC 结果；
- hzyhhzy/large-cardinal-research 的公开结论与 Lean 形式化范围；
- arXiv:2601.10231 的版本史、撤回理由与后续；
- “单个 Reinhardt 嵌入是否能推出临界点任意高（$\ge\delta$）的初等自嵌入”。

### 1.2 没有查/查不到的

- 没有逐篇读完全部 30+ 页 PDF；长文只阅读了 HTML/ar5iv 的摘要、导言、关键定理与相关章节（逐项标出）。
- 没有检索到 2026 年 12 月之后的新预印本（检索时点为 2026-12-27）。
- 没有核实 McCallum 在 arXiv 之外是否另有修复稿；没有核实 hzyhhzy 仓库是否被任何期刊接收。
- BKW 2019 的 BSL 正式版我只读到 NSF 摘要与若干片段，未逐页核对定理编号；涉及其定理编号的地方标“未核实”。

---

## 2　文献地图（按结论组织）

| # | 结论/材料 | 级别 | 与项目的关系 | 主要来源 |
|---|---|---|---|---|
| L1 | 在 ZF 中 Reinhardt 的一致性仍开放 | 文献已证（作为现状陈述） | 项目的总背景 | [Goldberg 2107.13119](https://arxiv.org/abs/2107.13119)、[2106.05916](https://arxiv.org/abs/2106.05916)、[BKW 2019](https://par.nsf.gov/biblio/10149501-large-cardinals-beyond-choice) |
| L2 | 若 $j:V\to V$，则存在真类多个可测基数、真类多个正则基数；对闭无界多个 $\kappa$，$\kappa$ 或 $\kappa^+$ 可测 | 文献已证 | 可能提供“高于 $h$ 的可测基数”或选择类原则 | [Goldberg 2106.05916](https://arxiv.org/abs/2106.05916)（Theorems 2.20, 2.24, 3.13） |
| L3 | 若 $j:V\to V$，$\lambda=\kappa_\omega(j)$：对所有 $\alpha\ge\lambda$、$\eta<\lambda$ 存在初等 $k:V_\alpha\to V_\alpha$，$\operatorname{crit}(k)>\eta$，$\kappa_\omega(k)=\lambda$ | 文献已证（标 Folklore） | 直接回答“临界点可任意高”但只到 $\delta$ 以下 | [Goldberg–Schlutzenberg 2006.01103](https://arxiv.org/abs/2006.01103)、[ar5iv §6](https://ar5iv.labs.arxiv.org/html/2006.01103) |
| L4 | $\kappa_\omega(j)$ 是 rank Berkeley 基数 | 文献已证（NBG） | 说明单个 Reinhardt 给的是 rank-Berkeley，不是 Berkeley | [Goldberg 2106.05916](https://arxiv.org/abs/2106.05916) Prop. 2.1 |
| L5 | BKW：Reinhardt 的“层级”含 super Reinhardt / total Reinhardt / Berkeley；Reinhardt 与 HOD 猜想冲突；若 choiceless cardinals 一致则 Ultimate-L 猜想失败 | 文献已证/宣称 | 说明“逃向 HOD”或“Ultimate-L”路线的边界 | [BKW 2019 摘要](https://par.nsf.gov/biblio/10149501-large-cardinals-beyond-choice)、[BKW 讲义](https://www.icrea.cat/security/files/researchers/researcher-sections/padova17.pdf) |
| L6 | 若 $\gamma=\operatorname{cof}(\delta_0)$（最小 Berkeley），则 $\gamma$-DC 失败；对 $\gamma=\omega,\omega_1$ 最优 | 文献已证（Cutolo 摘要转述 BKW） | 澄清 Berkeley 与 DC 的关系，不可写成“ZF+DC 已排 Berkeley” | [Cutolo 2019](https://dl.acm.org/doi/10.1002/malq.201800006) |
| L7 | GitHub 仓库声称“ZF proves no proto-Berkeley”，含 Lean 形式化；rank Berkeley 情形仍 open | 文献宣称/预印本 | 项目第 1 轮审计对象；不能当同行评审结论 | [仓库](https://github.com/hzyhhzy/large-cardinal-research)、[No-Berkeley.md](https://github.com/hzyhhzy/large-cardinal-research/blob/main/berkeley/No-Berkeley.md) |
| L8 | arXiv:2601.10231 v2 声称 $\Sigma_1$-初等 $j:V_{\lambda+3}\prec V_{\lambda+3}$ 与 ZF 不一致；v3 因 Skolem 连续性错误撤回 | 文献宣称（已撤回） | 与 README §4 反例对应；不能用作已知定理 | [arXiv:2601.10231](https://arxiv.org/abs/2601.10231) |
| L9 | 综述性：Reinhardt 集/choiceless 基数的一致性强度高于 ZF+WA 等；学界对一致性“意见分歧” | 文献已证/综述 | 任务 1 的“consistency strength 综述” | [Jeon–Matthews BSL 2024](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F533E7B36213B95F3326DF7C4B961C81/S1079898624000088a.pdf/div-class-title-very-large-set-axioms-over-constructive-set-theories-div.pdf)、[PNAS 2026](https://www.pnas.org/doi/10.1073/pnas.2528175123) |
| L10 | 在 ZF 中，$j:V\to V$ 不可由参数定义（Suzuki 1999），2020 年有加强版：$V\neq \mathrm{HOD}(X)$ 等 | 文献已证 | HOD/OD 路线的已知障碍 | [Goldberg–Schlutzenberg 2006.01103](https://arxiv.org/abs/2006.01103)、[Schlutzenberg 2002.01215](https://arxiv.org/abs/2002.01215) |

---

## 3　分项核对

### 3.1　无选择公理下的 Reinhardt：2020 年代状态

**【文献已证/综述陈述】**

- **仍是开放问题。** Goldberg 在《Reinhardt cardinals in inner models》开篇直接写：
  > “It is a longstanding open problem whether Reinhardt cardinals are consistent if AC is dropped.”
  来源：[arXiv:2107.13119](https://arxiv.org/abs/2107.13119)（4 页短文，2021-07-28）。
- Goldberg 在《Measurable cardinals and choiceless axioms》导言说，自 Woodin 发现“超越 Kunen 的 choiceless large cardinals”以来：
  > “despite significant efforts of many researchers, no one has managed to prove the inconsistency of a single one of these choiceless large cardinal axioms.”
  来源：[arXiv:2106.05916 v3](https://arxiv.org/html/2106.05916v3)（期刊版：Ann. Pure Appl. Logic 175 (2024) 103323；【未核实卷期细节】）。
- BKW（Bagaria–Koellner–Woodin 2019）摘要：
  > “It has remained open whether Reinhardt cardinals are consistent in ZF alone.”
  来源：[NSF PAR 摘要](https://par.nsf.gov/biblio/10149501-large-cardinals-beyond-choice)；期刊：Bull. Symbolic Logic **25** (2019), no. 3, 283–318。
- PNAS 2026 综述（Aguilera–Bagaria–Lücke）说，随着这些原则被理解得更好，“set-theorists become more confident in their consistency with ZF, but opinions are still divided.” 来源：[PNAS 2026](https://www.pnas.org/doi/10.1073/pnas.2528175123)。这可以视为**2026 年主流意见仍是未决**的证据。

**已证的正面后果（在 ZF 中由 Reinhardt 推出，不依赖 AC）：**

- Goldberg，[arXiv:2106.05916](https://arxiv.org/html/2106.05916v3)：
  - Theorem 2.20：存在 $j:V\to V$ 则存在真类多个正则基数。
  - Theorem 2.24（wellordered collection lemma）：存在 $j:V\to V$ 时，每个序数 $\kappa$ 都有一个 Scott cardinal $\mathfrak a$，使得任意 $\kappa$-长的非空集合族有大小至多 $\mathfrak a$ 的“命中集”$\sigma$；这是从 choiceless cardinals 推出的一种弱选择原则。
  - Theorem 3.13：对闭无界多个基数 $\kappa$，$\kappa$ 或 $\kappa^+$ 可测；因而对每个正则 $\gamma$，有任意大、共尾度为 $\gamma$ 的 $\kappa$ 使 $\kappa^+$ 可测。
  - 摘要总结：存在 $j:V\to V$ 则存在真类多个 measurable successor cardinals。
- Goldberg–Schlutzenberg，[arXiv:2006.01103](https://arxiv.org/abs/2006.01103)（JEMS 26 (2024) 2091–2126）：
  - Theorem 1.1：$j:V_\alpha\to V_\alpha$ 非平凡初等，则 $j$ 可从 $V_\alpha$ 内参数定义当且仅当 $\alpha$ 是奇数；偶数层有本质的不可定义性。
  - Theorem 6.1：见上；若存在 Reinhardt，则对每个 $\alpha\ge\lambda=\kappa_\omega(j)$ 有足够好的 $k:V_\alpha\to V_\alpha$，且 $\kappa_\omega(k)=\lambda$。这把“临界点高”与“临界点序列上确界固定为 $\delta$”分开了。
- Schlutzenberg，[arXiv:2002.01215](https://arxiv.org/abs/2002.01215)：在 $\mathsf{ZF}(j)$ 下研究 $(V,j)$ 的线性迭代 $M_\alpha=(N_\alpha,j_\alpha)$；定理包括每个集合在 $N_\alpha$ 上 set-generic、$N_\omega$ 不是 $V$ 的 set-ground、$\mathrm{HOD}\subseteq N_\omega$ 等。**这些是内模型 $N_\alpha$ 上的嵌入，不是 $V$ 上的类嵌入**；不能直接当成“另一个 $V\to V$ 或 $V_\alpha\to V_\alpha$ 的高临界点嵌入”使用。
- Goldberg，[arXiv:2107.13119](https://arxiv.org/abs/2107.13119)：
  - 定义 weakly Reinhardt（$j:V\to M$ 且 $j\restriction P(\alpha)\in M$ 对所有序数 $\alpha$），证明**真类多个 weakly Reinhardt 与真类多个 Reinhardt 在二阶无选择集合论中等一致**；
  - Theorem 2.6（证明略）：“If there is a Reinhardt cardinal, then for a closed unbounded class of cardinals $\nu$, there is a Reinhardt cardinal in $N_\nu(V_{\nu+1})$.” 这是**内模型中的 Reinhardt**，不是 $V$ 中更高临界点的嵌入。
- Goldberg 关于“weakly/ultrafilter Reinhardt”的问题仍开放（原文 §3 Questions）：Reinhardt 与 weakly Reinhardt 是否等一致？V=L(P(Ord)) 是否与 Reinhardt 相容？这些都说明文献没有把单个 Reinhardt 的“更高临界点”问题解决。

**结论**：没有 2020 年代的新结果证明或否证 ZF 中的 Reinhardt；主要进展是**在假定 Reinhardt 下推导结构后果**（可测基数、正则基数、Ketonen 序、HOD 结构等），以及**研究更强的 choiceless 层级**。项目不应从“文献有进展”误读成“Reinhardt 不一致”。

---

### 3.2　Berkeley 基数：ZF、ZF+DC 与“不可一致性”的准确表述

**【文献已证的部分】**

- **定义（BKW）**：$\delta$ 是 Berkeley，若对每个包含 $\delta$ 的传递集 $M$、每个 $\eta<\delta$，存在非平凡初等 $j:M\to M$ 且 $\eta<\operatorname{crit}(j)<\delta$。（[BKW 讲义](https://www.icrea.cat/security/files/researchers/researcher-sections/padova17.pdf)；[Goldberg 2106.05916](https://arxiv.org/html/2106.05916v3) 也给出相关定义。）
- **Berkeley 与 AC 不相容**：这是 BKW 的基本结果；Berkeley 定义本身在 ZF 中表述。
- **BKW 定理（由 Cutolo 摘要转述）**：设 $\delta_0$ 是最小 Berkeley 基数，$\gamma=\operatorname{cof}(\delta_0)$，则 **$\gamma$-DC 失败**。Cutolo 证明该结论在 $\gamma=\omega$ 或 $\gamma=\omega_1$ 时最优，并研究“最小 Berkeley 的共尾度独立于 ZF”等。来源：[Cutolo, MLQ 65 (2019)](https://dl.acm.org/doi/10.1002/malq.201800006)（摘要）、[zbMATH 摘要](https://zbmath.org/1521.03196)。
- **重要澄清**：$\gamma$-DC 失败**不**自动等于 $\mathrm{DC}=\omega$-DC 失败。若 $\gamma=\omega_1$，只说明 $\omega_1$-DC 失败；$\mathrm{DC}$ 仍可能成立。检索到的 BKW 讲义/章节片段中有 “Assume ZF + DC + BC” 的定理（Cutolo 的 forcing 结果），说明文献并没有把 ZF+DC+Berkeley 当作已排除。**因此“Berkeley 基数在 ZF+DC 中不可一致”这一说法，在正式文献中未被我找到；按所查材料，它是过强的。**
- **rank Berkeley 是严格（或至少是文献明确的）弱化**：$\lambda$ 是 rank Berkeley，若对所有 $\alpha<\lambda\le\beta$，存在初等 $j:V_\beta\to V_\beta$ 且 $\alpha<\operatorname{crit}(j)<\lambda$。Goldberg 引用 Schlutzenberg：rank Berkeley 是一阶可表述的、Reinhardt 的弱化；Proposition 2.1 (NBG)：若 $j:V\to V$ 非平凡，则 $\kappa_\omega(j)$ 是 rank Berkeley。来源：[Goldberg 2106.05916](https://arxiv.org/html/2106.05916v3) §2.2；[Goldberg–Schlutzenberg 2006.01103](https://ar5iv.labs.arxiv.org/html/2006.01103) Remark 6.2。

**【预印本/仓库声称】**

- hzyhhzy/large-cardinal-research（2026-12-26 更新）：
  - README 首句：“There is no Berkeley cardinal in ZF”；“ZF rules out even a single proto-Berkeley cardinal. This also rules out Berkeley and club Berkeley cardinals.”
  - 证明策略（README/No-Berkeley.md）：对失败高度作递归，得到两个在低序数上一致、在高处不同的初等嵌入；构造可数超滤子列，迫使自嵌入既固定又移动其临界点。作者强调不需要选择原则、不需要类嵌入。
  - Lean 核查（项目 README 引用）：`Bk.zf_proves_no_proto`、`Bk.zf_entails_no_proto`；即 Lean 证明了某个有限一阶 ZF 句子（四项测试）存在推导，且该句子在所有 ZF 模型中成立。**这不等于“Reinhardt 的 ZF 不一致已被 Lean 证明”，也不是对该 Berkeley 论证全部集合论步骤的形式化。**
  - 同一仓库把“rank Berkeley”的其他结果列为 paper arguments / open to independent review；README 明确说 “The rank Berkeley hypothesis remains open here.”（[仓库 README](https://github.com/hzyhhzy/large-cardinal-research)）
  - 结论定位：**这是一个未经同行评审的强声明**。如果它成立，会改写“Berkeley 在 ZF 中一致性是否开放”的主流判断；在独立复核前，不能写进“文献已证”一栏。项目第 1 轮已把它作为审计对象；本项目内可以引用为“上游工作”，但对外应标注“ preprint / 未同行评审”。
- 与之相关但更弱的已有文献结论是：**Reinhardt 只给出 rank Berkeley（$\lambda=\kappa_\omega(j)$），不给出 Berkeley**。因此即使仓库的 Berkeley 排除成立，也不能直接推出 Reinhardt 不一致；还需要“rank Berkeley ⇒ Berkeley”或直接排除 rank Berkeley，而仓库自己承认 rank Berkeley 仍开放。**这是两条路之间最容易混淆的地方。**

---

### 3.3　arXiv:2601.10231：内容、撤回与后续

**【版本事实（arXiv 摘要页）】**

| 版本 | 日期 | 内容/状态 |
|---|---|---|
| v1 | 2026-01-15 | 14 KB；标题 *Inconsistency of Reinhardt cardinals with ZF*；摘要声称证明 $\Sigma_1$-初等 $j:V_{\lambda+3}\prec V_{\lambda+3}$ 与 ZF 不一致；§1–2 回顾 Goldberg2020、Schlutzenberg2020、Woodin2010；§3 引入 $\mathsf{I_3}$ 与 $\mathsf{I_2}$ 之间、及强于 $\mathsf{I_1}$ 的新大基数性质；§4 给出证明。 |
| v2 | 2026-02-12 | 17 KB；与 v1 同一摘要与结构。 |
| v3 | 2026-08-23 | 1 KB；**withdrawn by Rupert McCallum**。评论原话：“An issue has been identified with the claim about continuity of Skolem functions, in the final section of the paper. Although I will attempt to repair this problem, I thought it best to indicate that an error has been found”。 |

来源：[arXiv:2601.10231 摘要与提交历史](https://arxiv.org/abs/2601.10231)、[v2 HTML](https://arxiv.org/html/2601.10231v2)、[v1 HTML](https://arxiv.org/html/2601.10231v1)、[v3 摘要页（撤回）](https://arxiv.org/abs/2601.10231v3)。

**内容定位：**

- 这篇论文**不是**直接证明 $j:V\to V$ 不存在，而是证明更强的/不同的 $\Sigma_1$-初等 $V_{\lambda+3}\to V_{\lambda+3}$ 不一致。由于 $j:V\to V$ 令 $\lambda=\kappa_\omega(j)$，有 $j(\lambda)=\lambda$、$j(\lambda+3)=\lambda+3$，且 $j\restriction V_{\lambda+3}$ 是初等自嵌入，因此**如果 McCallum 的定理成立，它会推出 Reinhardt 不存在**。所以标题虽写 Reinhardt，实际技术核心是 rank-to-rank 的 $\Sigma_1$-初等方式。
- v2 的 §2、§4 声称在 ZF 中可证；§3 除最后两个定理外声称在 ZFC 中可证。**这些是作者声明，不是已审结论。**
- 撤回点是“Skolem 函数的连续性”。项目 [README §4](../README.md) 已给出一个直接反例（在 $X=V_{\lambda+1}$ 上取固定真句 $\forall x\exists y\,[(x=\varnothing\land y=0)\lor(x\neq\varnothing\land y=1)]$，任何见证函数在有限截断下都不连续）；本文件不重复证明，只记录其存在。该反例说明：**即使加入选择公理，截断拓扑下的连续选取原则也不成立**；这是对 v2 一般 Skolem 选取步骤的攻击，不等同于排除一切重新编码的修复。
- **后续**：截至 2026-12-27 的 arXiv 检索，没有发现 McCallum 的新版本或修复论文（**【未核实】**：未查 arXiv 之外的渠道）。对项目而言：不能把 2601.10231v2 当作“文献已证 Reinhardt 不一致”的引用；只能当作已撤回的尝试来引用，或作为“连续性步骤不成立”的案例引用。

---

### 3.4　单个 Reinhardt 嵌入能否给出临界点任意高（≥δ）的初等自嵌入？

这是本任务的核心问题之一。分层回答：

#### 3.4.1　能：临界点任意高，但 <δ（**【文献已证】**）

- **Goldberg–Schlutzenberg Theorem 6.1**（[ar5iv §6](https://ar5iv.labs.arxiv.org/html/2006.01103)）：
  > Assume $\mathsf{ZF}(j)$ and $j:V\to V$ is elementary (non-identity). Let $\lambda=\kappa_\omega(j)$. Then for all $\alpha\ge\lambda$ and all $\eta<\lambda$, there is an elementary $k:V_\alpha\to V_\alpha$ such that $\operatorname{crit}(k)>\eta$ and $\kappa_\omega(k)=\lambda$.
  原文把该结果标为 “Folklore?”，并说 Koellner 几年前告知作者。
- 它比 rank Berkeley 强：rank Berkeley 只要求 $\operatorname{crit}(j)$ 在 $(\alpha,\lambda)$ 内；Theorem 6.1 给出对任意 $\eta<\lambda$ 的 $\operatorname{crit}>\eta$，并让 $k$ 的临界序列上确界仍是同一个 $\lambda$。
- **边界**：$\operatorname{crit}(k)<\lambda$ 是定理本身的要求；不能取 $\eta\ge\lambda$。当 $\eta$ 趋近 $\lambda$ 时，$\operatorname{crit}(k)$ 可以任意接近 $\lambda$。
- 另外，Theorem 6.1 还说明**$\lambda$ 对 $k$ 是固定点**（因为 $\kappa_\omega(k)=\lambda$ 意味着 $\sup_n k^n(\operatorname{crit}(k))=\lambda$；且 $k(\lambda)=\lambda$；需要逐行核对原文，但由 Italic 定义显然）。
- 对项目的含义：若测试只涉及 $\delta$ 以下的参数，这已经足够（见路线 R1）。对于 $h>\delta$ 的固定性，它**无能为力**。

#### 3.4.2　不能（目前）：临界点 ≥δ 或 >h（$h>\delta$）的自嵌入

- 在所查文献（BKW、Goldberg 2021、Schlutzenberg 2020/2021、Goldberg–Schlutzenberg 2020、Goldberg 2022/2024、2025/2026 新预印本）中，**没有**“单个 $j:V\to V$ 蕴含对所有 $\eta$ 存在 $k:V_\alpha\to V_\alpha$ 且 $\operatorname{crit}(k)\ge\eta$”的定理；也没有反例。**【未核实：不能排除有未检索到的结果】**
- 为什么 BKW 的更强概念不能直接用：
  - **super Reinhardt**：存在 $j:V\to V$ 使 $\operatorname{crit}(j)=\kappa$ 固定，且 $j(\kappa)$ 任意大；它不改变“临界点是 $\kappa$”（仍 $<\delta$），只是把 $\kappa$ 的像推高。定义见 [BKW 讲义](https://www.icrea.cat/security/files/researchers/researcher-sections/padova17.pdf)、[BKW 2019](https://par.nsf.gov/biblio/10149501-large-cardinals-beyond-choice)。
  - **rank-Berkeley**：只要求每个 $\alpha<\lambda$ 有 $\operatorname{crit}\in(\alpha,\lambda)$ 的嵌入；$\operatorname{crit}$ 仍 $<\lambda$。
  - **Berkeley**：要求对每个传递集 $M\ni\delta$ 有嵌入，是更强的概念；单个 Reinhardt 不推出（只推出 rank-Berkeley）。而且 Berkeley 在 ZF 中的一致性本身按主流文献是开放的（见 §3.2）。
  - **total Reinhardt**、**club Berkeley** 等更强概念同样不能由单个 $j$ 推出。
- **【我的推测】**：仅凭一个 $j:V\to V$ 及其有限/超限迭代（$j^n$、$j^\alpha$、$Q_i$、$N_\alpha$）不能产生临界点 $\ge\delta$ 的 $V_\alpha$ 自嵌入；因为所有由 $j$ 生成的临界点都落在 $\kappa$ 的迭代序列上，其上确界就是 $\delta$（Goldberg 的 $\kappa_\omega$ 是 $j$ 的临界序列上确界，且 $j(\delta)=\delta$，之后 $j$ 在 $\delta$ 上不再移动）。这是工作假设，不是已证命题；正式证明需要分析 $j$ 的类迭代及其临界点。
- 项目当前的 $Q_i=j^i(j\restriction V_\Gamma)$ 正是“由 $j$ 生成的临界点”序列：$\operatorname{crit}(Q_i)=\kappa_i$。因此**不要期待从 $Q_i$ 族中挑出 crit>h 的成员**；这是路线 R3 为什么低优先级的原因。

#### 3.4.3　与项目缺口直接相关的细点

1. 审计 §1 写“$Q_i(\alpha)=j^{i+1}(\alpha)$”，并据此说“对 $\alpha<\delta$ 存在 $m$ 使所有 $i\ge m$ 固定 $\alpha$”。若 $Q_i$ 是 $j^i(j\restriction V_\Gamma)$ 的**迭代像**（对函数作 $j^i$），则：
   - $\operatorname{crit}(Q_i)=\kappa_i$（因为 $j$ 把“$\operatorname{crit}(f)=\kappa$”送到“$\operatorname{crit}(j^i(f))=\kappa_i$”），所以 $Q_i$ 固定所有 $\alpha<\kappa_i$；这确实给出“$\alpha<\delta$ 最终固定”的结论。
   - 但 $Q_i(\alpha)$ 一般**不等于** $j^{i+1}(\alpha)$：只有对 $j^i$ 的像点 $\alpha=j^i(\beta)$ 才有 $Q_i(\alpha)=j^i(j(\beta))$。例如对 $\kappa$（$\kappa$ 不在 $j$ 的像中），$Q_1(\kappa)$ 不是 $j^2(\kappa)$，而是 $j(f)(\kappa)$；这里 $f=j\restriction V_\Gamma$。审计 §1 的等式需要 task-1 核对并修正（这可能是比“$Q_i(h)=h$”更基础的表述问题）。
   - 无论如何，$\operatorname{crit}(Q_i)=\kappa_i<\delta$ 是可靠的结构：它只保证固定 $<\kappa_i$ 的序数，**不保证 $Q_i(h)=h$**。
2. 即使把 $h$ 取为 $j$ 的固定点，$Q_i$ 也未必固定 $[\delta,h)$ 中的序数：因为 $\operatorname{crit}(Q_i)=\kappa_i<\delta$，而 $Q_i$ 在这些点上的行为取决于 $j$ 在这些点的行为；$j$ 的固定点不是“向下封闭的区间”（若 $\alpha$ 被 $j$ 移动，则 $\delta+\alpha$ 等也可能被移动；需要 task-1 给出精确刻画）。所以审计 §3 的条件
   $$h\le\delta\quad\text{或}\quad[\delta,h)\subseteq\operatorname{Fix}(j)$$
   是准确的（但实际很可能是不可满足的强条件，除非 $h$ 很小）。
3. 若 $h$ 是 **由 $\delta$ 一阶可定义** 的序数（见 R2），则 $j(h)=h$，从而 $Q_i(h)=h$。这只修复“$h$ 本身”的固定性；**$[\delta,h)$ 的逐点固定**仍需要单独论证或改写测试。不要把“$h$ 固定”和“$h$ 以下所有序数固定”混为一谈。

---

### 3.5　“Reinhardt cardinal without choice consistency strength”相关综述

- **Jeon–Matthews，BSL 30 (2024), no. 4**：*Very large set axioms over constructive set theories*。摘要说 Reinhardt 集的一致性强度超过 ZF+WA；并研究 super Reinhardt sets 与 TR（constructive analogue of “$V$ is totally Reinhardt”），其证明论强度超过带 choiceless large cardinals 的 ZF。来源：[Cambridge 预印 PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F533E7B36213B95F3326DF7C4B961C81/S1079898624000088a.pdf/div-class-title-very-large-set-axioms-over-constructive-set-theories-div.pdf)。这是**构造性集合论背景**下的强度结果，不是 ZF(j) 中 Reinhardt 的一致性证明。
- **Aguilera–Bagaria–Lücke，PNAS 123 (2026), no. 15, e2528175123**：*Large infinities and definable sets*。综述性文章；结论是“理解得更好，更相信与 ZF 一致，但意见仍有分歧”；讨论 rank-Berkeley 等新概念与 $V=\mathrm{HOD}$ 的张力。来源：[PNAS](https://www.pnas.org/doi/10.1073/pnas.2528175123)。可作为“2026 年主流状态”的引用。
- **Karagila 讲义 LC-2025**（二手）：Fact 9.8 称若存在 Reinhardt，则有真类多个正则基数、真类多个可测基数；Fact 9.9 称 SVC 失败；并给出 super-Reinhardt 定义。来源：[karagila.org/files/LC-2025.pdf](https://karagila.org/files/LC-2025.pdf)。属于教学/综述材料，不当作原始定理引用。
- 近年的具体研究（2026）：
  - Lücke–Poveda，[arXiv:2609.32338](https://arxiv.org/abs/2609.32338)：forcing 对 exacting/ultraexacting 基数的影响；提到从 $I_2$ 嵌入得到 ZFC 的传递集合模型含真类多个 exacting；以及 choiceless large cardinal 的 ZF 模型可强迫成 ZFC 模型中某正则基数为 ultraexacting 的平稳极限。**不直接解决 Reinhardt。**
  - Osinski，[arXiv:2609.25291](https://arxiv.org/abs/2609.25291)：用紧致性/logic 刻画 exacting、rank-Berkeley、Berkeley、club Berkeley；说明这些假设可以与 AC、V=HOD 冲突。**继续把 rank-Berkeley/Berkeley 作为研究对象而非已排除。**
  - Mohammd，[arXiv:2505.00637](https://arxiv.org/abs/2505.00637)，已发表于 Arch. Math. Logic 65 (2026) 691–699：研究 Reinhardt 嵌入与 eventually dominating functions；给出局部 extendibility 型嵌入；最后重证 Kunen 不一致。**其摘要未声称证明 Reinhardt 不一致。**
- 综述性结论：**没有“consistency strength of Reinhardt without choice”这一问题的解决；只有相对强度下界、条件性构造和大量结构后果。**

#### 3.5.1　与第二十九轮根族审计直接对应的文献接口

- **Mohammd** 在 [Theorem 2.2](https://arxiv.org/pdf/2505.00637#page=2) 排除值域中函数的最终支配。在 [Theorem 3.8 后的说明、Definition 3.9 与 Theorem 3.10](https://arxiv.org/pdf/2505.00637#page=5) 中，正则固定点 `δ>λ` 上的 `J∈j(X)` 已经推出某一坐标的值共尾。第二十九轮用它检查短固定坐标递归。
- **Goldberg，*Measurable Cardinals and Choiceless Axioms***（[Annals of Pure and Applied Logic 175 (2024), 103323](https://par.nsf.gov/servlets/purl/10472499)）第 2.4 节证明 rank Berkeley 假设下正则基数构成真类。结合 Reinhardt 嵌入推出 rank Berkeley 的已知结果，可把正则固定点的存在性写成一个参数自由枚举推论。项目在第二十九轮把这一步标为外部定理接口，没有把文献结果冒充本地重证。

#### 3.5.2　第三十轮使用的迭代根族接口

- [Mohammd 第四节](https://arxiv.org/pdf/2505.00637#page=7)的 Lemma 4.7 说明，对每个 `γ` 都有应用迭代 `j_n` 固定 `γ`。Theorem 4.8 对 `R_γ(j_n|V_δ)` 给出单坐标共尾逃逸，Corollary 4.9 在正则极限层把这些逃逸坐标汇总为闭无界的 almost extendible 结构。
- 第三十轮的新增检查是集合级而非局部的：`j` 把迭代层送到下一层，`j(J_0)=J_0` 却不把恒等首项移到 `J_1`。因此逐点最终稳定的迭代轨道不能直接满足 `j|V_δ∈j(X)`。这一步是项目对文献接口的应用审计，不是文献定理的改写。

#### 3.5.3　第三十三轮的外部输入

- [Hamkins、Kirmayer、Perlmutter 对 Ulam–Solovay 定理的陈述](https://arxiv.org/pdf/1106.1951#page=10)及[单谓词 HOD 约定](https://arxiv.org/pdf/1106.1951#page=22)用于[只对给定函数族分割](../01_主线/WellorderedBounds.md)。只将对指明闭集的相交见证带回外部。
- [Mohammd, Propositions 4.3–4.5](https://arxiv.org/pdf/2505.00637#page=6) 和 [Goldberg, Corollary 2.18](https://arxiv.org/pdf/2106.05916#page=10) 给出选取无界多个正则后继层所需的外部事实。另见 [Proposition 2.23 与 Theorem 2.24](https://arxiv.org/pdf/2106.05916#page=12) 的命中集与 Scott 界。
- [Goldberg, Lemma 3.23](https://arxiv.org/pdf/2006.01084#page=17) 和 [Theorem 3.27](https://arxiv.org/pdf/2006.01084#page=20) 用于[整图编码下界](../01_主线/FullGraphCodes.md)。未引用额外的 DC 假设。按上界分组的论证可以独立阅读。

---

## 4　与项目缺口的对照（只读分析，不改项目）

### 4.1　当前缺口用文献语言重述

- 设 $j:V\to V$，$\kappa=\operatorname{crit}(j)$，$\kappa_i=j^i(\kappa)$，$\delta=\sup_{i<\omega}\kappa_i=\kappa_\omega(j)$。
- $Q_i=j^i(j\restriction V_\Gamma)$ 是集合大小的初等自嵌入，$\operatorname{crit}(Q_i)=\kappa_i$。
- 对任意固定 $\alpha<\delta$，存在 $i$ 使 $\kappa_i>\alpha$，于是 $Q_i(\alpha)=\alpha$；故“$\alpha<\delta$ 最终固定”。
- 但 $h>\delta$：$\kappa_i<\delta<h$，故从临界点序列**完全不能**推出 $Q_i(h)=h$。
- 文献中的 Theorem 6.1 只能给 $\operatorname{crit}(k)>\eta$ 对 $\eta<\delta$，不能给 $\eta\ge\delta$；且 $k$ 的临界序列上确界仍是 $\delta$，所以 $k$ 同样不保证固定 $h$。
- 若试图用“$h$ 是 $j$ 固定点”，审计 §6 指出最小无界高度论证会失去共同限制；这是**另一个**问题，不能只靠换高度解决。

### 4.2　【我的推测，需 task-2 核查】$h$ 可能本来就是 $\delta$-可定义的

第三轮 §2 的 $h$ 定义为：

> 取使**合格图**的 $q(h)$ 无界的最小序数 $h$；合格图＝所有极限基数高度 $V_\tau$ 的初等自嵌入，要求固定 $\delta$ 且临界点小于 $\delta$。

如果“合格图”这个类在纯集合语言中由 $\delta$ 定义（$q$ 是集合大小的关系/函数，$V_\tau$ 的满足关系是集合；$\tau$ 由“极限基数”定义），那么“$q(h)$ 无界”也是从 $\delta$ 一阶可定义的性质；其最小 $h$ 是从 $\delta$ 唯一可定义的序数。由 $j$ 对纯集合语言的初等性且 $j(\delta)=\delta$，立刻有 $j(h)=h$。进而若 $h\in V_\Gamma$ 且 $j(h)=h$，则
$$Q_i(h)=j^i(j\restriction V_\Gamma)(h)=j^i(j(h))=j^i(h)=h$$
（最后一个等式因 $j(h)=h$ 而 $j^i(h)=h$）。这会把“$Q_i(h)=h$”从假设变成推论——**但只在 $h$ 的上述定义确实是纯集合论可定义的前提下**。需要核查：
1. “合格图”是否在同一语言中定义（不含量词 over proper classes、不用“真类”作为对象）；
2. “初等”是否用集合满足关系表达（对 $V_\tau$ 可以，因为有 $\mathrm{Sat}(V_\tau)$ 这个集合；但若原文用“对所有公式”的 schema 来定义类，仍需证明等价）；
3. 是否使用了额外参数（如 $R$、反射高度）导致 $h$ 不可从 $\delta$ 定义；
4. 如果成立，是否仍需要 $[\delta,h)$ 的逐点固定（是的，见 §4.1 第 3 条）。
**这不是文献定理，只是本文件作者的初查；task-2 应优先核对。** 若成立，审计中“$h$ 未必固定”的判断就过强，但“缺口”不会自动消失，因为 $B\subset h$ 的任意性仍在。

#### 4.2.1　第三十二轮核查结果

第三十二轮已把上述四点写成直接证明。第三轮的 `h` 只由 `δ` 和集合大小的合格图谓词定义，`V_τ` 的满足关系是集合，且不存在对全局类 `j` 的隐藏量词。因此 `h` 是 `δ`-参数的唯一最小见证，`j(δ)=δ` 立即给出 `j(h)=h`。这关闭了“`h` 可能被移动”的定义层悬项。它没有关闭对任意 `V_h` 集合输入的集合级固定性，也没有改写最小公共限制论证。

### 4.3　已知不可定义性结果对“靠 HOD/OD 直接找矛盾”的限制

- Suzuki 1999：$j:V\to V$ 不可从参数定义（**文献已证**；见 [Goldberg–Schlutzenberg 2006.01103](https://ar5iv.labs.arxiv.org/html/2006.01103) 导言与定理 1.1 的讨论）。
- Goldberg–Schlutzenberg 2006.01103 Theorem 1.1 / 5.7 / 5.9：偶数层 $j:V_\alpha\to V_\alpha$ 不可从 $V_\alpha$ 参数定义（偶数层）；极限层的 $\Sigma_1$ 嵌入不可定义。
- Schlutzenberg 2002.01215：若存在 Reinhardt，则对每个集合 $X$，$V\neq \mathrm{HOD}(X)$；若 total Reinhardt 或 Berkeley，则对任意类 $A$ 和集合 $X$，$V\neq \mathrm{HOD}_A(X)$。这是对“$V$ 接近 HOD”的直接否定。
- BKW / Goldberg 幻灯片：在 HOD 猜想 + 真类多个 extendible 的假设下，没有 $j:V\to V$；Weak HOD Conjecture 也可排除 Reinhardt + 位于 $\kappa_\omega(j)$ 之上的 $\omega$-huge（**【未核实定理编号】**）。来源：[Goldberg slides, Consistency beyond the Kunen inconsistency](https://math.berkeley.edu/~goldberg/Slides/CoverExact.pdf)（检索片段：“Assume the HOD conjecture and assume there is a proper class of extendible cardinals. Then there is no elementary embedding from $V$ to itself.”）。
- 这些结果的含义：HOD/OD 路线若要产生矛盾，必须证明一个尚未知的 HOD 猜想/反射定理；单靠“j 不可定义”只会阻止你直接定义 $j$，不会给出矛盾。**因此该路线只宜作为长期方向，不宜作为当前任务第一步。**

---

## 5　不依赖当前 $h$ 递归的替代路线（排序）

> 排序依据：①是否直接针对审计 §2/§3 的缺口；②是否能接上已证文献；③所需新引理的大小；④风险。不是“成功概率”的精确数值。

### R1（最高优先级）　把测试改写到 $\delta$ 以下，使用 Goldberg–Schlutzenberg Thm 6.1

**想法**：既然文献已经给出任意高（$<\delta$）临界点的 $k:V_\alpha\to V_\alpha$ 且 $k(\delta)=\delta$，就把第三至十二轮中所有“需要 $Q_i$ 固定”的参数（$h$、反射高度 $R$、$B\subset h$、$\xi<h$、$\beta<h$ 等）重写为只依赖 $\delta$ 与有限个 $\delta$ 以下序数；$h$ 只作为测试的“外部高度”出现，却不用它作固定参数。若能做到，则对给定 $\delta$ 以下有限参数 $\eta<\delta$，取 Theorem 6.1 的 $k$ 使 $\operatorname{crit}(k)>\eta$；$k$ 固定 $\eta$、固定 $\delta$，并可用于替代 $Q_i$ 的角色。

**所需新引理**：
- **L-R1a（参数压缩）**：当前 $\mathcal C$ 的定义、阈值递归、有限测试、可移动性引理 §3–§5 中每一个被要求被 $Q_i$ 固定的序数，都可限制到 $\delta$ 或由 $\delta$ 可定义；所有用到 $h$ 的“高度/封闭性/Hartogs/$\Theta(V_\xi)$”步骤要么改写为对 $\delta$ 级结构，要么改为只用 $h$ 的固定性（见 R2）。
- **L-R1b（覆盖 Lemma）**：对任意有限参数 $\eta<\delta$，存在 $k:V_\alpha\to V_\alpha$ 固定 $\eta$ 和 $\delta$ 并在 $V_\delta$（或所需低层）上与给定映射一致；直接由 Thm 6.1 加“取 $\operatorname{crit}$ 大于 $\eta$ 与所用有限个参数”得到，但需核对 $\alpha$ 是否足够大以包含所有结构。
- **L-R1c（非 $h$ 版共同限制）**：原来由“最小无界高度 $h$”提供的共同限制，需要一个只基于 $V_\delta$ 的替代（比如所有合格图限制在 $V_\delta$ 的某个集合，或由 $\delta$ 的 rank-Berkeley 性取共同限制）。

**风险**：
- 高。审计 §2 的 $h$ 封闭性、$\Theta(V_\xi)<h$、Hartogs 论证都依赖 $h>\delta$ 的“最小无界高度”；把它降到 $\delta$ 可能需要重建整套计数。
- Theorem 6.1 的 $k$ 只固定 $\eta$ 与 $\delta$，不固定 $V_\delta$ 中的所有元素，更不固定 $h$；所以 R1 是“重写”而非“自动修补”。
- 但这是**唯一有直接已证文献支持**的正面路线，值得排第一；与 task-3 的修复方向二目标一致。

**与当前缺口关系**：直接针对“$Q_i$ 只固定 $<\delta$”这一限制；如果测试真的只需要 $<\delta$，缺口消失；如果需要 $h$ 或 $[\delta,h)$，R1 不单独解决。

---

### R2　证明 $h$ 是 $\delta$-可定义（从而 $j(h)=h$）；同时处理 $[\delta,h)$

**想法**：如 §4.2，$h$ 作为“合格图的 $q(h)$ 无界”的最小高度，可能从 $\delta$ 一阶可定义；于是 $j(h)=h$，进而 $Q_i(h)=h$。这修复“$h$ 的固定性”本身。但 $Q_i$ 的临界点 $\kappa_i<\delta$，不能固定 $[\delta,h)$ 中的非 $j$-不动点；所以 R2 必须与 R1（把 $B$ 限制到 $<\delta$）或新的“$[\delta,h)$ 固定”引理合并。

**所需新引理**：
- **L-R2a**：$h$ 在纯集合语言中由 $\delta$ 定义（核查定义语言/满足关系/无额外参数）。
- **L-R2b**：$[\delta,h)$ 中每个被测试用到的序数是由 $\delta$ 与有限参数可定义/可固定，或测试可避开它们；否则需要 $[\delta,h)\subseteq\operatorname{Fix}(j)$（审计 §3），这看起来过强且未必可由假设推出。
- **L-R2c**：$Q_i$ 在 $h$ 上的作用：一旦 $j(h)=h$，用 $Q_i$ 的“迭代像”定义核对 $Q_i(h)=h$（注意 §3.4.3 的等式修正）。

**风险**：中。核查定义语言是关键；若 $h$ 依赖额外参数（例如 $R$、选定的 $G$），则失败。即使成功，$[\delta,h)$ 问题仍在。**推荐与 R1 合并检查**。

**与当前缺口关系**：直接修复审计 §1 的“$Q_i(h)$”；但不自动修复“所有 $h$ 以下序数”与“有限测试非空”。

---

### R3　直接证明存在临界点高于 $h$ 的 $V_\alpha\to V_\alpha$ 自嵌入

**想法**：若对每个 $h$ 存在初等 $k:V_\alpha\to V_\alpha$ 且 $\operatorname{crit}(k)>h$，则任何 $h$ 以下序数都被固定，原问题立即消去。文献里：
- 单个 $j$ 只给 $\kappa_\omega(j)=\delta$ 的 rank-Berkeley，给不了 $\operatorname{crit}>\delta$ 的嵌入；
- 若额外假设某个 rank-Berkeley $\lambda>h$（或 Berkeley），则可能得到；但这是更强假设，不在 $\mathsf{ZF}(j)$ 中。
- 若要由单个 $j$ 推出，等于证明“$\operatorname{crit}$ 任意高”的超 Reinhardt 型结论，文献没有；可能与现有层级不相容。

**所需新引理**：存在 rank-Berkeley $>h$ / 或 single Reinhardt implies proper class of rank-Berkeley（目前未见）。
**风险**：很高，且可能是错误方向（若真能推出会是大结果，需先排除与 $\kappa_\omega$ 障碍的矛盾）。
**与当前缺口关系**：如果成立则一劳永逸；但文献支持为零，**低优先级**。

---

### R4　用超限迭代 / 内模型 $N_\alpha$ 产生新临界点（$=\delta$ 或以上）

**想法**：Schlutzenberg 的线性迭代 $M_\alpha=(N_\alpha,j_\alpha)$ 在极限步取直极限，可能给出临界点达到 $\delta$ 的嵌入 $j_\omega:N_\omega\to N_\omega$，以及后续 $N_\alpha$ 上的 Reinhardt 嵌入。若能把 $N_\alpha$ 的嵌入转成 $V_\alpha$ 的集合大小自嵌入（或把测试搬到 $N_\alpha$），就可能绕开 $Q_i$ 的 $\kappa_i<\delta$ 限制。

**所需新引理**：$N_\omega$ 与 $V$ 在所需秩段上的一致性/可转移性；或者“$N_\alpha$ 中的自嵌入限制到 $V_\beta$ 仍是 $V_\beta$ 到自身的初等嵌入”（一般不对：$N_\alpha\subseteq V$ 但 $V_\beta^{N_\alpha}$ 未必等于 $V_\beta^V$；Schlutzenberg 证明每个集合在 $N_\alpha$ 上 set-generic，$N_\alpha$ 不是 $V$ 的 set-ground）。
**风险**：高。即便 $\operatorname{crit}(j_\omega)=\delta$，仍 $<\ h$；要固定 $h$ 需要 $\alpha$ 足够大且临界点直接 $\ge h$，并非迭代的显然结果。**【我的推测/未核实】**
**与当前缺口关系**：提供“新嵌入”的思路，但转换成本高；排 R1/R2 之后。

---

### R5　用 Goldberg 的可测基数/wellordered collection 改变选择步骤

**想法**：Goldberg [2106.05916](https://arxiv.org/abs/2106.05916) 从 Reinhardt 推出真类多个可测基数和 wellordered collection lemma。这些**弱选择原则**可能替代当前证明中隐式使用的“选共同限制/选分支/选序列”步骤（项目 §3 的 movable lemma 与 §2 的替代选取），从而不需要把 $h$ 取成 $j$ 固定点。进一步，若能在 $h$ 之上找到可测基数 $\lambda$，则其正规测度给出 $j_U:V\to M$，但这只到内模型 $M$，不是 $V_\alpha\to V_\alpha$；需要 conversion lemma。

**所需新引理**：
- 用 wellordered collection 构造 current proof 所需的共同限制/选择序列（“给定 $\delta$ 和类 $\mathcal C$，选一个固定限制 $s$”这一步可显式化）；
- 若用可测基数：把 $j_U$ 的性质转成对 $V_\beta$ 自嵌入的需求（可能不成立）。
**风险**：中高；可以只修“选择”而不修“$h$ 固定”，所以需与 R1/R2 组合。**优先级中等**。

---

### R6　HOD/OD、可定义性、HOD 猜想方向

**想法**：由 $j$ 研究 $\mathrm{HOD}$、$\mathrm{OD}(X)$、$j\restriction\mathrm{HOD}$；利用 BKW 的 HOD 二分、Weak HOD Conjecture 排除 Reinhardt 的结果，反证。
**障碍**：
- $j$ 不可由参数定义（Suzuki；Goldberg–Schlutzenberg 的加强），$V\neq\mathrm{HOD}(X)$；所以不能直接取 $j$ 作 HOD 中的类。
- $j\restriction \mathrm{HOD}: \mathrm{HOD}\to\mathrm{HOD}$ 是初等，但**未必对 HOD 可 amenable**；若它可被 HOD 定义/是 HOD 的类，则 HOD⊨ZFC 中的 Kunen 定理立即矛盾——但这恰好等价于 $j$ 可定义，已知不可能。因此不能靠“HOD 满足 AC”直接推导。
- 需要证明 HOD 猜想或弱 HOD 猜想（或足够版本的“HOD 反射”）才能用 BKW 的结论；这是公开的大问题，不属本项目当前可完成的引理。
**风险**：极高；不是当前第一步。**排最后**。
**关系**：说明为什么“用 HOD/OD 找矛盾”在文献上被已知不可定义性结果挡住；但作为长期边界条件，项目应保留。

---

### R7　转用 Berkeley/rank-Berkeley 的已知/声称定理

**想法**：若 hzyhhzy 仓库的 “ZF proves no proto-Berkeley” 被接受，则 Berkeley 家族被排除；再从 Reinhardt 推出 Berkeley 是否可能？。
**障碍**：
- 单个 Reinhardt 只推出 **rank Berkeley**（$\kappa_\omega(j)$），不推出 Berkeley（来源：Goldberg 2106.05916 Prop. 2.1 与 “rank Berkeley 是 Reinhardt 的弱化”）。
- 仓库自己也把 rank-Berkeley 情形列为 open；没有 “rank-Berkeley ⇒ Berkeley” 的已证命题。
- 因此 R7 目前 **不能** 把 Reinhardt 归约到被排除的 Berkeley；除非证明一个全新的蕴含（很可能本身比 Reinhardt 更难）。
**风险**：高；且依赖未经同行评审的仓库结论。**低优先级**，但应在文献中明确标注“为什么不能直接用”。

---

### R8　保留 $h$，证明“共同限制引理”对 $j$ 固定高度也成立

**想法**：按 HANDOFF 修复方向一：选一个 $j$ 固定点 $\beta> \delta$ 代替最小 $h$，然后重新证明共同限制（审计 §6 说最小性失去）。可尝试用 rank-Berkeley/Theorem 6.1 产生大量 $V_\alpha$ 自嵌入，使限制族仍有足够多样性；但共同限制需要“每个见证在 $V_h$ 上的像仍落在 $V_h$”或类似闭性，固定 $\beta$ 未必提供。
**所需新引理**：一个**不依赖最小性**的共同限制引理：对所有合格图 $q$，$q\restriction V_\beta$ 落在集合多的固定类里（或存在共同 $s$ 使任意高目标上有延拓）。**风险**：高；但若 $h$ 的 $\delta$-可定义性（R2）成立，原最小 $h$ 本来就是 $j$ 固定的，可能无需换 $\beta$；因此 R8 的优先级取决于 R2 的核查结果。
**与当前缺口**：直接对应审计 §6。

---

### 路线排序总表

| 排名 | 路线 | 文献支持 | 所需新引理量 | 风险 | 与缺口的直接性 |
|---|---|---|---|---|---|
| 1 | **R1** 改写到 $<\delta$ + GS Thm 6.1 | 强（已证） | 中-大（重写整套计数） | 中-高 | 直接针对只固定 $<\delta$ |
| 2 | **R2** $h$ 的 $\delta$-可定义性 + 修正 $Q_i$ 等式 | 无（我的推测） | 小-中（核查定义） | 中 | 直接针对 $Q_i(h)=h$；不解决 $[\delta,h)$ |
| 3 | **R5** Goldberg wellordered collection | 强（已证工具） | 中 | 中高 | 修“选择”步骤，不单独修 $h$ |
| 4 | **R8** 固定高度共同限制引理 | 无（新证明） | 大 | 高 | 对应审计 §6 |
| 5 | **R4** 超限迭代/内模型转移 | 中（迭代存在，但非 V 自嵌入） | 大 | 高 | 提供新嵌入但转换难 |
| 6 | **R3** 证明 crit>h 的自嵌入存在 | 无（比已知强） | 很大 | 很高 | 一劳永逸但不现实 |
| 7 | **R7** 归约到 Berkeley/rank Berkeley | 仅未评审仓库 | 很大 | 很高 | 需新蕴含 |
| 8 | **R6** HOD/HOD 猜想 | 强（但为开放猜想） | 很大 | 极高 | 长期方向，非当前 |

**推荐的第一步**：把 R1 与 R2 交给任务 2/3 合并审查——先核查 $h$ 的 $\delta$-可定义性（R2 的 L-R2a），同时列出 AdaptiveCover §3–§5 中所有无法压缩到 $\delta$ 以下的参数（R1 的 L-R1a）。如果 R1 的参数压缩失败且 R2 只固定 $h$ 不固定 $B\subset h$，那么当前缺口不能仅靠文献修补，需要新引理。

---

## 6　明确区分：已证 / 宣称 / 我的推测

### 【文献已证】（主要）

- ZF 下 Reinhardt 的一致性至今开放（作为多篇论文的现状陈述）。
- Goldberg 2106.05916 的 Theorem 2.20、2.24、3.13、4.7、4.11、4.14（结构后果）。
- Goldberg–Schlutzenberg 2006.01103 Theorem 1.1、6.1（奇偶周期、临界点任意接近 $\lambda$ 的自嵌入）。
- Goldberg 2106.05916 Prop. 2.1（$\kappa_\omega(j)$ 是 rank Berkeley）。
- BKW 2019 的 Berkeley/super Reinhardt/total Reinhardt 定义、HOD 二分、HOD 猜想排除 Reinhardt、$\gamma$-DC 失败（具体编号未逐一核实）。
- Cutolo 2019 的最优性结果（$\gamma=\omega,\omega_1$）。
- Schlutzenberg 2002.01215 的迭代结构；2006.01077 的 $I_0$ 相对一致性结果（后者与本任务间接相关）。
- Goldberg 2107.13119 的 weakly Reinhardt 与 Reinhardt 等一致、内模型 $N_\nu$ 中的 Reinhardt。
- Suzuki 1999 及 Goldberg–Schlutzenberg 的不可定义性结果。

### 【文献宣称 / 预印本】

- hzyhhzy/large-cardinal-research：“ZF proves no proto-Berkeley”，含 Lean；rank Berkeley open。
- 2601.10231 v2：$\Sigma_1$ 初等 $j:V_{\lambda+3}\prec V_{\lambda+3}$ 与 ZF 不一致；v3 已撤回。
- 2601.10231 的 §3 新大基数性质的一致性强度层级（作者声明，未审）。
- Goldberg 2107.13119 Theorem 2.6 证明略（原文 “whose proof is omitted”）；作为论文陈述但需自行补证/核验。

### 【我的推测 / 本文件工作假设】

- **$h$ 是 $\delta$-可定义，因此 $j(h)=h$**（R2；需要 task-2 核查；不是文献结论）。
- **仅凭单个 $j$ 及其迭代不能产生 critical point $\ge\delta$ 的 $V_\alpha\to V_\alpha$ 自嵌入**（R3 的背景；是工作假设，不是已证阻碍）。
- **超限迭代 $j_\omega$ 的临界点可能达到 $\delta$**（R4；需核对 Schlutzenberg 迭代的精确定义；我未完成核对）。
- 当前审计 §1 的“$Q_i(\alpha)=j^{i+1}(\alpha)$”若按“函数迭代像”解读则有误；正确可用的结构是 $\operatorname{crit}(Q_i)=\kappa_i$（任务 1 的核查范围）。

### 【未核实】

- BKW 2019 的定理编号（如 Theorem 5.1、8.4 等）与 BSL 正式版逐页内容；
- “BC” 在 Cutolo/ Bagaria 讲义中是否确指 Berkeley cardinal；
- McCallum 是否在 arXiv 之外修复；
- hzyhhzy 仓库是否被任何期刊/会议接收；
- 是否存在未检索到的“single Reinhardt ⇒ critical point above $\delta$”定理或反例；
- PNAS 2026 文章的卷期与页码细节（搜索结果显示 Vol. 123 No. 15，2026-04-14；我未打开全文 PDF）。

---

## 7　引用 URL 清单

### Reinhardt / choiceless large cardinals

1. Gabriel Goldberg, *Reinhardt cardinals in inner models*, arXiv:2107.13119 (2021). https://arxiv.org/abs/2107.13119 ；HTML：https://ar5iv.labs.arxiv.org/html/2107.13119
2. Gabriel Goldberg, *Measurable cardinals and choiceless axioms*, arXiv:2106.05916; Ann. Pure Appl. Logic 175 (2024) 103323. https://arxiv.org/abs/2106.05916 ；HTML：https://arxiv.org/html/2106.05916v3
3. Gabriel Goldberg, Farmer Schlutzenberg, *Periodicity in the cumulative hierarchy*, arXiv:2006.01103; JEMS 26 (2024) 2091–2126. https://arxiv.org/abs/2006.01103 ；HTML：https://ar5iv.labs.arxiv.org/html/2006.01103
4. Farmer Schlutzenberg, *Reinhardt cardinals and iterates of V*, arXiv:2002.01215. https://arxiv.org/abs/2002.01215 ；HTML：https://ar5iv.labs.arxiv.org/html/2002.01215
5. Farmer Schlutzenberg, *On the consistency of ZF with an elementary embedding from $V_{\lambda+2}$ into $V_{\lambda+2}$*, arXiv:2006.01077. https://arxiv.org/abs/2006.01077
6. Gabriel Goldberg, *Even ordinals and the Kunen inconsistency*, arXiv:2006.01084. https://arxiv.org/abs/2006.01084
7. Gabriel Goldberg, *Choiceless cardinals and the continuum problem*, arXiv:2201.11557. https://arxiv.org/abs/2201.11557
8. Gabriel Goldberg, *Atomicity and splitting above a Reinhardt cardinal* (slides, 2025-06-24). https://math.berkeley.edu/~goldberg/conference/Slides/goldberg.pdf （本次 web_fetch 404；仅检索片段；【未核实】）
9. Gabriel Goldberg (with Doug Blue), *Consistency beyond the Kunen inconsistency* (slides, 2026-07-01). https://math.berkeley.edu/~goldberg/Slides/CoverExact.pdf
10. Marwan Salam Mohammd, *Reinhardt Cardinals and Eventually Dominating Functions*, arXiv:2505.00637; Arch. Math. Logic 65 (2026) 691–699. https://arxiv.org/abs/2505.00637

### Berkeley / DC / HOD

11. Joan Bagaria, Peter Koellner, W. Hugh Woodin, *Large cardinals beyond choice*, Bull. Symbolic Logic 25 (2019), no. 3, 283–318. https://par.nsf.gov/biblio/10149501-large-cardinals-beyond-choice （摘要）；期刊页：https://www.cambridge.org/core/journals/bulletin-of-symbolic-logic
12. Joan Bagaria, *Large Cardinals beyond Choice* (slides, Padova 2017). https://www.icrea.cat/security/files/researchers/researcher-sections/padova17.pdf
13. Raffaella Cutolo, *The cofinality of the least Berkeley cardinal and the extent of dependent choice*, MLQ 65 (2019). https://dl.acm.org/doi/10.1002/malq.201800006 ；https://zbmath.org/1521.03196
14. hzyhhzy, *large-cardinal-research* (GitHub, 2026-12-26). https://github.com/hzyhhzy/large-cardinal-research ；固定提交：https://github.com/hzyhhzy/large-cardinal-research/tree/dbd38d1d69f10c240b806e2f6db9d87e9e9def2d ；No-Berkeley：https://github.com/hzyhhzy/large-cardinal-research/blob/main/berkeley/No-Berkeley.md
15. P. Aguilera, J. Bagaria, P. Lücke, *Large infinities and definable sets*, PNAS 123 (2026), no. 15, e2528175123. https://www.pnas.org/doi/10.1073/pnas.2528175123
16. Hanul Jeon, Richard Matthews, *Very large set axioms over constructive set theories*, Bull. Symbolic Logic 30 (2024), no. 4. https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F533E7B36213B95F3326DF7C4B961C81/S1079898624000088a.pdf/div-class-title-very-large-set-axioms-over-constructive-set-theories-div.pdf
17. Asaf Karagila, *The Landscape of Large Cardinals* (lecture notes, LC-2025). https://karagila.org/files/LC-2025.pdf

### McCallum

18. Rupert McCallum, *Inconsistency of Reinhardt cardinals with ZF*, arXiv:2601.10231. https://arxiv.org/abs/2601.10231 （v3 withdrawn）；v2 HTML：https://arxiv.org/html/2601.10231v2 ；v1 HTML：https://arxiv.org/html/2601.10231v1

### 2026 相关新预印本

19. Philipp Lücke, Alejandro Poveda, *The effects of forcing on exacting and ultraexacting cardinals*, arXiv:2609.32338. https://arxiv.org/abs/2609.32338
20. Jonathan Osinski, *Compactness beyond choice and HOD*, arXiv:2609.25291. https://arxiv.org/abs/2609.25291

### 项目内参考（不修改）

21. 项目 [README.md](../README.md) §1、§4；[高度审计](../04_审计/FixedHeightAudit.md)；[Reinhardt 桥接审计](../04_审计/ReinhardtBridge.md)；[AdaptiveCover](../01_主线/AdaptiveCover.md) §2–§3。

---

## 8　给 lead / 其他任务的交接要点

1. **文献已经给了“临界点任意高但<δ”的明确定理**（G–S Thm 6.1）。如果项目能接受把测试限制在 $\delta$ 以下，这是最实际的正面路线；如果不接受，则必须承认“文献无已知手段给出 crit≥δ 的 $V_\alpha$ 自嵌入”。
2. **不要用 McCallum v2 作为文献依据**；它已撤回，且撤回理由与 README §4 的反例一致。
3. **不要把 hzyhhzy 的 Berkeley 声称直接写成“文献已证”**；它是未同行评审的预印本/Lean 仓库；并且其结论（Berkeley/proto-Berkeley）与 Reinhardt 之间还隔着 rank-Berkeley 的蕴含，仓库自己把 rank-Berkeley 列为 open。
4. **对 project 的高度审计有两处值得 task-1 立即核对**：
   - $Q_i(\alpha)=j^{i+1}(\alpha)$ 的等式（按迭代像理解可能不成立；应以 $\operatorname{crit}(Q_i)=\kappa_i$ 为主要依据）；
   - $h$ 的 $\delta$-可定义性（若成立，$j(h)=h$；审计所说“$Q_i(h)=h$ 未证明”可能只需一小步，而不是需要全新大基数原则；但 $[\delta,h)$ 的逐点固定仍是独立问题）。
5. **给 task-2 的建议**：优先核查 R2 的 L-R2a（$h$ 定义是否纯集合语言），再核查若 $j(h)=h$ 后 $[\delta,h)$ 与 $B\subset h$ 是否还能通过改写（R1）避免；**不要**把“换成 $j$ 固定点 $h$”当作自动修复（审计 §6 的共同限制问题真实存在）。
6. **给 task-3 的建议**：R1 是本任务推荐的第一路线；它需要的不只是“找一个 crit>η 的嵌入”，而是整套 $h$-free 的测试与计数重写。Goldberg–Schlutzenberg Thm 6.1 可以作为工具引理，但不能替代“参数压缩”本身。

---

*本文件只写出 `work/05_literature.md`，未改动项目任何其它文件；未声称证明 $\mathsf{ZF}(j)$ 不一致。*
