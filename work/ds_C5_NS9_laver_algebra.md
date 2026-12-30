# C5 · NS9　Laver 表、左分配代数与 $E_\delta$ 代数结构（一轮可行性初筛）

日期：2026-12-28　任务板：`task-44`　执行：`c5-ns9-laver`
性质：**只做一轮可行性初筛**（不深推、不写 Lean、不审旧文档）。本文件是本次唯一写入。

> 已读接口：`HANDOFF.md` §二/§六/§七/§十；`work/28_deepseek_screening_summary.md`（NS1–NS5 判死理由、8 条墓碑）；`01_主线/Round37Summary.md`、`Round35Summary.md`；`01_主线/RootFibres.md`；`work/31_iterated_root_shift.md`；`work/27_deepseek_new_directions_screening.md`。
> skill 检查：本会话 skill 目录只有 `office*`、`kiant-hoi4-*`、`ppt-master`、`minimax-h3-local-pipeline`、`nms-base-build`、`game-client-to-server-reverse`、`dsh-doc`、`diagnose-windows-sandbox-acl`，**无一与集合论 / 无选择大基数 / Laver 代数匹配**；未加载任何 skill。

---

## 0　摘要表

| 变体 | 一句话内容 | 裁决 | 主死因 |
|---|---|---|---|
| **V1** | Laver 自由性定理、Laver–Steel 临界点共尾、Laver 表有限商、Dehornoy 左除序，作为 $\mathsf{ZF}(j)$ 的新约束 | **明确死胡同** | 红线 1（全部可复现于 $\mathsf{ZFC}+\mathrm{I3}$ 的 $V_\lambda$ 层）；红线 3（全是 1990s 已知定理）；Dehornoy 序在 PRA 可证，连大基数含量都没有 |
| **V2** | $E_\delta$ 上的代数结构（临界点序列、应用运算、周期/「不嵌入」型结论，含任务书所称 "Braun–Scherer" 型） | **明确死胡同** | 红线 1（$E_\delta$ 的非空性由 $j\restriction V_\delta$ 提供，仍是单层 I3/I1 视角）；附加红线 2 伤（Laver–Steel 的 ZF 形态未核）；"Braun–Scherer" 检索无出处 |
| **V3**（自创） | 全局类代数：项 $t(j)$ 的临界点集 $\Gamma_j$、类自应用 $j(j)$、$j(j)\le j$ | **明确死胡同** | 红线 1（每条不等式都已在 I3 层成立；$\Gamma_j$ 的 $\sup=\lambda$ 是 Laver–Steel 的 I3 复本）；另有「类代数不可集合化」墙 |
| **总计** | — | **明确死胡同，0 存活** | 三变体全部在红线 1 上与 I3/I1 校准相撞，无一提供超越 I1 的新约束 |

**一句话结论**：Laver / Dehornoy 这一整套是「**从 I3 往下**」的一致内容（自由性、周期性、刚性），方向与「找矛盾」相反。在 $\mathsf{ZF}(j)$ 里它们的载体必须在某个 $V_\lambda$ 上集合化，一集合化就掉回 I3，红线 1 全中。**判【明确死胡同】**。

### 0.1　裁决口径（本轮三选一的判据）

- **【有希望推进】**：能给出一个 1 轮内可证或可否的最小试金石引理，且该引理的「若真/若假」双方都不与红线 1/2/3/4 相撞。**本轮 0 个。**
- **【弱存活-I1 可复现】**：有一条真实的新观察，但它在 I1 里同样成立（不能贡献 ZF(j) 的矛盾）。**本轮 0 个**（§2 的两条校准命题只算「记录」，不算存活）。
- **【明确死胡同】**：在红线 1 或红线 2 上明确失败，并给出精确死因。**本轮 3 个变体全在此列。**
- 判定时一律先问「**若它给出矛盾，先倒谁？**」——答案必须是 $\mathsf{ZF}(j)$ 本身；若答案是 I3 或 I1，则直接归【明确死胡同】。本轮三个变体都先倒 I3。

---

## 1　逐个变体

### 1.0　前置：$\mathsf{ZF}(j)$ 里能合法说的几件事，以及「截层律」

**(a) 最小 $j$-不动点 $\lambda=\kappa_\omega$ 给出 I3。**
记 $\kappa=\operatorname{crit}(j)$，$\kappa_n=j^n(\kappa)$（$n<\omega$），$\lambda=\kappa_\omega(j)=\sup_{n<\omega}\kappa_n$。在 $\mathsf{ZF}(j)$ 中 $n\mapsto\kappa_n$ 由**含 $j$ 的**递归/替代得到（$n<\omega$ 是集合、$\kappa_n$ 由 $j$ 逐次取出），故 $\lambda$ 是集合。又
$$j(\lambda)=\sup_n j(\kappa_n)=\sup_{n\ge1}\kappa_n=\lambda .$$
于是 $j\restriction V_\lambda:V_\lambda\to V_\lambda$ 是非平凡初等自嵌入（$\operatorname{crit}=\kappa$），即 **I3 的见证**；$\lambda$ 是 $\ge\kappa$ 的最小 $j$-不动点。

> 由此 $\mathsf{ZF}(j)\vdash$「存在 I3 嵌入」。所以（元理论）**$\operatorname{Con}(\mathsf{ZF}(j))\Rightarrow\operatorname{Con}(\mathsf{ZF}+\mathrm{I3})$**。这句话是红线 1 的标尺：**凡是在 $V_\lambda$（$\lambda=\kappa_\omega$）一层就能做完的论证，若它给出矛盾，那先倒的是 I3，而不是 $\mathsf{ZF}(j)$。**

**(b) 应用运算（Laver application）。** 对极限 $\lambda$、$k,i\in\mathcal E_\lambda:=\{\text{非平凡初等}\,V_\lambda\to V_\lambda\}$，
$$k\cdot i:=\bigcup_{\alpha<\lambda}k(i\restriction V_\alpha).$$
由初等性（逐公式，无需选择）：$k\cdot i\in\mathcal E_\lambda$；**左分配** $k\cdot(i\cdot m)=(k\cdot i)\cdot(k\cdot m)$；临界点公式
$$\operatorname{cr}(k\cdot i)=k(\operatorname{cr}i),\qquad \operatorname{cr}(k\circ i)=\min(\operatorname{cr}k,\operatorname{cr}i).$$
以上是 Laver 1992 的起手式，与 I3 同层。

**(c) $E_\delta$。** 对极限 $\delta$，记 $E_\delta=\{K:V_\delta\to V_\delta\text{ 非平凡初等}\}$。若 $j(\delta)=\delta$，则 $j\restriction V_\delta\in E_\delta$，故 $E_\delta\neq\varnothing$（这是第三十三轮的 $\delta=\eta^+$ 与 $J=j\restriction V_\delta$ 的一般位置）。$E_\delta$ 是集合（分离），**不需要** $E_\delta$ 可良序。注意 $j(E_\delta)=\{j(K):K\in E_\delta\}\subseteq E_\delta$，未必取等（这正是第 29/30 轮的「像成员」缺口）。

**(d) 截层律（本方向的第一杀手，记作 W1）。** 设 $\Phi$ 只谈某个固定 $\lambda$（及 $V_\lambda,E_\lambda$、应用运算），且**不提到 $j$ 的全局行为**。若 $\mathsf{ZF}(j)\vdash\Phi$，则 $\Phi$ 的证明可在「$\lambda=\kappa_\omega$ 且 $j:V_\lambda\to V_\lambda$」中重放，即 $\mathsf{ZFC}+\mathrm{I3}$（若证明不用选择，则更强：$\mathsf{ZF}+\mathrm{I3}$）已证 $\Phi$。因此「$\Phi$ 矛盾」会先推倒 I3。**红线 1 因此不是一个检查项，而是整个方向的覆盖律。**

**(e) 项目里已经在用应用运算，NS9 不是新工具。** 第三十三轮 [RootFibres.md](../01_主线/RootFibres.md) 第 1 节对极限高度 $\nu$ 的嵌入定义 $u[v]=\bigcup_{\alpha<\nu}u(v\restriction V_\alpha)$，并写 $R(w)=\{u\in\mathcal E_\nu:u[u]=w\}$；Round29/30 用它验证 $j(r)=r[r]$、$j(J)=J[J]$。**NS9 的「$E_\delta$ 代数」就是主线的这个代数**，区别只在研究旨趣：主线取其中的 $R(J)$ 去做拆族与逃逸；NS9 问代数本身是否自由/周期/可嵌入。同对象不等于同命中：主线被逃逸墙挡住，NS9 被截层律挡住（§3 墓碑 5、6）。

**(f) 红线 1 的可操作判据（NS9 版）：** 一条 NS9 论证若所有量词都落在某个固定 $\lambda$、所有对象都在 $V_\lambda$（或 $V_{\lambda+1}$ 的子集）里、且只用 $j$ 的初等性 scheme，则红线 1 自动命中，无需再做任何事。只有当论证**必须**使用跨层数据（例如「所有 $j$-不动点 $\lambda$ 上的代数之间的一致性」、或把 $j$ 当 proper class 的真类对象）时才值得继续检查——而那正是 §1.3 试图做、并被校准反例打回层内的地方。

---

### 1.1　V1　Laver 定理 / Laver–Steel / Laver 表 / Dehornoy 序

**变体陈述**：把以下已知定理直接拿到 $\mathsf{ZF}(j)$ 里当「约束」，看能否产生新矛盾（不超 $\lambda=\kappa_\omega$ 层）。

**文献内容（全部在 $V_\lambda$ 上陈述）**

1. **Laver 自由性**（[Laver 1992, Adv. Math. 91, 209–231](https://zbmath.org/pdf/00040619.pdf)；[Laver 1995](https://arxiv.org/abs/math/9204204)）：若 $j:V_\lambda\to V_\lambda$ 非平凡，则 $A_j=\{t(j):t\in T_1\}$（$T_1$ 为 1-生成左分配项代数）对左分配律是**自由代数**；由右-左，元素互异。
2. **Laver–Steel**（Dougherty–Jech 1997 第 2 节带证明）：对 $k_0,k_1,\dots\in\mathcal E_\lambda$，$\sup_n\operatorname{cr}(k_0\cdot\cdots\cdot k_n)=\lambda$（当 $\lambda=\kappa_\omega$）。
3. **Laver 有限临界点数**（Laver 1995）：$F(n)=|\{\operatorname{cr}k:k\in A_j,\ \kappa_n<\operatorname{cr}k<\kappa_{n+1}\}|<\infty$；$F$ 增长快于一切原始递归函数（Dougherty 1993）。
4. **Laver 表** $A_n$（大小 $2^n$）：$A_j$ 的有限同态像；$t(j)$ 按临界点层 $\gamma_n$ 商化即得，且 $A_n$ 是 $A_j/{\equiv_{\gamma_n}}$ 的显式实现。
5. **Dehornoy 左除序**（[Dehornoy 1994, TAMS 345](https://zbmath.org/?q=an%3A1198.03061)；[Dougherty–Jech 1997](https://ar5iv.labs.arxiv.org/html/math/9209202) 引言）：$<_{L}$ 在自由 1-生成 LD 代数上线性；**其 irreflexivity 已在 PRA 内可证**。

**两点定量补充（读自文献，用来说明「方向反了」）**

- Laver 表 $A_n$ 是**纯组合对象**：在 $\{1,\dots,2^n\}$ 上，$2^n*_nb=b$、$a*_n1=a+1\pmod{2^n}$、$a*_n(b+1)=(a*_nb)*_n(a+1)$。它不需要 $j$ 即可构造。已知：$A_n$ 是 $A_j$ 的有限同态像（Laver）；$A_n$ 的每一行按某个 $2$ 的幂为周期（Wehrung）。小表首行周期的值 $2,4,4,8,\dots$（$n=2,3,4,5$ 对应表大小 $4,8,16,32$）可手工核出。**「$p_n$ 无界」才是需要大基数的句子**（由 I3 推出），而表本身是 $\Delta_0$ 的算术，在任何 $V_\lambda$ 里同样成立，不可能与 $j$ 的全局性冲突。
- Dougherty–Jech（1997）把「$A_\infty$ 自由」与「存在非平凡 embedding algebra（$\omega$ 上的递增函数代数）」在 PRA 内等价化，并证「$A_\infty$ 自由」不能由 PRA 证明（而 irreflexivity 可以在 PRA 证）。**这一定位说明：自由性/刚性是「需要大基数的下方命题」，而不是「会产生矛盾的上方命题」。**

**四道红线逐条**

| 红线 | 检查 |
|---|---|
| **1（I0/I1 校准）** | **全中**。1–5 每条只涉及 $V_\lambda$、$\mathcal E_\lambda$、应用运算，即 $\mathsf{ZF}+\mathrm{I3}$ 已有；4 甚至只是 $A_j$ 的商化。按 W1 直接判死。 |
| **2（无选择底线）** | 本节用到的初等性、临界点公式、序数单调性都不用 $\mathsf{AC}/\mathsf{DC}$。但那也无从产生新力量。**附注（接口风险）**：Laver–Steel 的标准证明调用「$\lambda=\sup_n\kappa_n$」的 Kunen 型事实（ZFC 证）；在 $\mathsf{ZF}(j)$ 中 $\lambda=\kappa_\omega$ 由 (a) 由 $j(\kappa_\omega)=\kappa_\omega$ 即得，可绕过，但「$\mathcal E_\lambda$ 全体元素临界点共尾 $\lambda$」这一条的 ZF 形态**未核**。 |
| **3（已知文献边界）** | **全中**：只是复述 Laver 1992/1995、Dougherty 1993、Dehornoy 1994、Dougherty–Jech 1997 的已知定理；不构成 $\mathsf{ZF}(j)$ 的新信息。 |
| **4（禁撞区）** | 与 NS1–NS5、第 19–27 轮读数（$R(t)$、$H_B$、`LagCancellation`、CW 系列）、方案一/三 N1–N4 **不相交**。 |

**「若它真给出矛盾」的收敛性**：因 $\mathsf{ZF}(j)\vdash\mathrm{I3}$，这种矛盾会先读作「$\mathsf{ZFC}+\mathrm{I3}$ 不一致」。这不是本项目的目标（本项目要的是 $\mathsf{ZF}(j)$ 的矛盾）。**判死。**

**唯一的接口价值（不改变裁决）**：Dehornoy 序的 irreflexivity 已在 PRA 内可证（D–J 1997 引言原文），所以它**连大基数含量都没有**，绝不可能与 $\mathsf{ZF}(j)$ 相撞——这一条可以一字不改地写进墓碑。

---

### 1.2　V2　$E_\delta$ 代数结构（临界点序列、应用、周期/不嵌入）

**变体陈述**：取 $\delta$ 为 $j$-固定的极限（项目主线是 $\delta=\eta^+$，$\eta=\sup_n\eta_n$），考察 $E_\delta$ 的代数结构：临界点序列 $\langle\kappa_i\rangle$、应用运算、Braun–Scherer / Laver 型周期性或不嵌入定理。在无选择下是否受阻。

**能说什么（已核）**

- 对任意极限 $\delta$，$(E_\delta,\cdot)$ 有左分配律与 (b) 的临界点公式（纯初等性）。$E_\delta$ 是集合，不需要可良序。
- 由 (c)，$\delta=\eta^+$ 的 $E_\delta$ 非空性**完全来自 $j\restriction V_\delta$**；它正是第三十三轮的 $J$ 所在集合。**不是新对象**。
- 若 $\delta=\lambda=\kappa_\omega$，Laver 自由性对 $j\restriction V_\delta$ 成立，且 $E_\delta$ 的「项代数」 $\langle j\restriction V_\delta\rangle$ 是 $A_j$ 的像，有限商为 Laver 表。
- **$\delta=\eta^+>\lambda$ 的层次有何不同**：$\operatorname{crit}(j\restriction V_\delta)=\kappa$、$\kappa_\omega(j\restriction V_\delta)=\lambda<\delta$。所以「$\kappa_i$ 序列」在 $\delta$ 层**不共尾**：$\sup_i\kappa_i=\lambda<\delta$。任何「$E_\delta$ 的临界点谱 $=\{\kappa_i\}$」式断言都是假的；$E_\delta$ 里还有大量其它临界点（$\eta$ 下的）。**这是 $V_\lambda$ 与 $V_\delta$ 的层差**，而不能拿 $\delta$ 去换取比 I3 更强的东西。
- 项代数的「自由性」在 $E_\delta$ 层仍从 $\lambda$ 层来：$t(j\restriction V_\delta)$ 与 $s(j\restriction V_\delta)$ 若相异，须在某个 $\gamma<\lambda$ 的临界点处相异（Laver：$A_j$ 的成员以 $\Gamma\subseteq\lambda$ 的临界点区分），故 $E_\delta$ 里的项代数不产生额外信息。

**多生成版本 $E_\delta=\langle j_1,\dots,j_n\rangle$（任务书点名的形式）**

- 「取有限个 $j_1,\dots,j_n\in E_\delta$」在 ZF 里是**有限选择**，不需要 $\mathsf{AC}$；生成的子代数由 $n$-生成项集 $T_n$（仍可数）枚举。这一步没有问题。
- 但「$n$-生成自由 LD 代数」的现有定理要 **I2**（[Brooke-Taylor–Cramer–Miller Edwards 2025, arXiv:2508.02244](https://arxiv.org/abs/2508.02244) 的两生成自由性），而 $\mathsf{ZF}(j)$ 只直接给 I3（$j:V_\lambda\to V_\lambda$）。**是否给 I2 未知**。所以多生成自由性在 $\mathsf{ZF}(j)$ 里**不能引用**；强行引用就是强度越级，正撞红线 1 的极端版。
- 更基本的：$E_\delta$ **作为代数本身显然不自由**（它含巨多自嵌入，远超一个生成元的轨道），一个 $n$-生成子代数是否自由取决于生成元的选择，而非 $j$ 的全局性质。**「$E_\delta$ 代数结构」若不指明生成元集合，连自由性这个陈述都是含糊的。**

**「Braun–Scherer」的核实**：检索了 arXiv/zbMath/Google（含 `"Braun" "Scherer" Laver`、`"left distributive"`、`"elementary embedding"` 等组合），**未找到集合论 / 大基数语境下以 Braun–Scherer 命名的 Laver / 嵌入代数定理**。可能是任务书的误记；对应的真实文献是 Laver 1992/1995、Laver–Steel、Dougherty 1993、Dougherty–Jech 1997、Dehornoy 1994/2010、Brooke-Taylor–Cramer–Miller Edwards 2025（两生成 free LD，假设 I2）、以及 [Cramer 等 2026 预印本](https://arxiv.org/abs/2604.08768)。**按「无此定理」处理，不影响裁决**（补一个出处反而只会再落红线 1）。

**四道红线逐条**

| 红线 | 检查 |
|---|---|
| **1** | **全中**：$E_\delta$ 的全部结构由 $j\restriction V_\delta$ 提供；周期/有限商只在 $\lambda=\kappa_\omega$ 成立；$\delta=\eta^+$ 层的 $\kappa_i$ 不共尾，这一层只是「$j$ 的又一片段」。 |
| **2** | 构造 $E_\delta$、应用运算、项代数都不用 $\mathsf{AC}/\mathsf{DC}$。**附伤**：引文里的 Laver–Steel 用 Kunen 型「$\lambda=\kappa_\omega$」；ZF 形态未核（同 V1 注）。 |
| **3** | 有限 Laver 表 / 周期性（Laver、Wehrung、Drápal）都是已知组合定理，不是新约束。 |
| **4** | 不相交；不碰 NS1–NS5 也不碰第 19–27 轮。 |

**判定**：**死**（红线 1；另附红线 2 未核接口、以及「Braun–Scherer」无出处）。

---

### 1.3　V3（自创）　全局类代数：$\Gamma_j$、$j(j)$、$j(j)\le j$

**变体陈述**：不落层，直接把 $j$ 当类，用 $\mathsf{ZF}(j)$ 允许的「含 $j$ 的替代」造一个**全局**对象：
$$T_1=\text{1-生成左分配项（可数）},\qquad \Gamma_j:=\{\operatorname{cr}(t(j)):t\in T_1\},$$
并考察 $j$ 的自应用 $j(j)$ 与 $j(j)\le j$。

**为何看似能越过红线 1**：$j$ 是**类**（proper class），不在任何 $V_\lambda$ 里；$\Gamma_j$ 用 $T_1$ 索引，$T_1$ 可数，故由**含 $j$ 的替代**（任务书明确允许）$\Gamma_j$ 是集合。若这能造出「超出每层的 $j$-信息」，似乎就不是「某个 $V_\lambda$ 上可复现」的东西。

**自检的 I1 校准反例（这是关键的一步）**：
对任一项 $t$，$t(j)$ 与 $t(j\restriction V_\lambda)$ 在 $V_\lambda$ 上一致（应用运算只用 $k\restriction V_\alpha$，$\alpha<\lambda$，逐项归纳）。于是
- 若 $\gamma:=\operatorname{cr}(t(j\restriction V_\lambda))<\lambda$（Laver–Steel 对 $\lambda=\kappa_\omega$ 给出全部项都如此），则 $t(j)$ 也移动 $\gamma$ 且不移动任何 $<\gamma$，故 **$\operatorname{cr}(t(j))=\gamma<\lambda$**。
- 归纳得 $\Gamma_j=\Gamma_\lambda:=\{\operatorname{cr}(t(j\restriction V_\lambda))\}$，$\Gamma_j\subseteq[\kappa,\lambda)$，$\sup\Gamma_j=\lambda$。含 $\kappa_n$ 的显式项：取 $t_1=j$、$t_{n+1}=j\cdot t_n$，则 $\operatorname{cr}(t_{n+1})=j(\operatorname{cr}(t_n))=\kappa_n$（$n\ge1$）；故 $\sup\Gamma_j\ge\lambda$，结合 $\Gamma_j\subseteq\lambda$ 得 $\sup\Gamma_j=\lambda$，进而 $\operatorname{otp}(\Gamma_j)=\lambda$。
- 自应用 $j(j)$ 在每层 $V_\lambda$ 上等于 $j(j\restriction V_\lambda)\in A_{j\restriction V_\lambda}$，故 $\operatorname{cr}(j(j))=j(\kappa)=\kappa_1$，恒等式 $j(j)(\alpha)\le j(\alpha)$（Dehornoy 的引理，证明只用初等性）也在 I3 内成立。

**因此 V3 的每一句都在 $\mathsf{ZFC}+\mathrm{I3}$ 内**：所谓「全局」只是**句法**上的把 $j$ 当一元谓词，其在序数上的算术行为与 $j\restriction V_\lambda$ 完全一样。**红线 1 全中**。

**另有一条结构性障碍（记作 W2，类代数不可集合化墙）**：$t(j)$ 的每一项都是 proper class（不是集合），$\langle t(j)\rangle$ 不是集合；Laver 型「自由性=互异」这一语句在全局层只能读成：对每个公式 $\varphi$，$\mathsf{ZF}(j)\vdash\varphi$ 逐条 scheme。**任何真正的代数归纳论证必须在某个 $V_\lambda$ 上做**——一落层就回到 W1。$\Gamma_j$ 是集合不代表能把它当代数元素：它的元素是**序数**，不是嵌入。

**四道红线逐条**

| 红线 | 检查 |
|---|---|
| **1** | **全中**：$\Gamma_j=\Gamma_\lambda$、$\sup=\lambda$、$j(j)\le j$ 全是 I3 内已成立的事实；若它给矛盾，先倒 I3。 |
| **2** | $\Gamma_j$ 的构造不需要选择（$T_1$ 按长度自然枚举）。$\sup\Gamma_j=\lambda$ 用到 Laver–Steel 的 I3 形态。**不引 AC**。
| **3** | $\Gamma_\lambda$ 的序型 $=\lambda$、$\sup=\lambda$ 与 NS3-C3 的「引理 R」同型（那里$S_\lambda$ 的 $\operatorname{otp}=\lambda$ 也由 $j(\lambda)=\lambda$ 得到），**明标 I1/I3 可复现的重证**，不得当作新定理。 |
| **4** | 不相交。 |

**判定**：**死**。唯一带回的东西是下面第 2 节的两条校准命题（**不推荐为主线**）。

**「看似能突破」的完整自检**：V3 是唯一有「动用了 $j$ 的全局性」外观的思路。按任务要求先做隐藏选择公理 + I1 校准反例自检：
1. **隐藏选择公理**：$\Gamma_j$ 用 $T_1$ 的自然枚举，不选；$\operatorname{otp}$ 唯一，不选；$j$ 沿 $\kappa_n$ 递归，不选。**过关（无 choice）**。
2. **I1 校准**：取 $j:V_{\lambda+1}\to V_{\lambda+1}$（I1）。上面的 $j(j|V_\lambda)$、$\Gamma$ 的 $\sup=\lambda$、$j(j)\le j$ 的 $V_\lambda$ 版本全部在 $V_\lambda$ 内可证。$\Gamma_j$ 的 $\sup=\lambda$ 甚至只用到 $\lambda=\kappa_\omega$ 与 Laver–Steel。**不过关（I1 可复现）**。⇒ **不报【有希望推进】**。

### 1.4　三处任务书订正 + 未核清单（不影响裁决）

**订正 1（Braun–Scherer）**：检索未获，疑为误记（§1.2）。不得以此立论。

**订正 2（「$E_\delta=\langle j_1,\dots,j_n\rangle$」的写法）**：$\mathsf{ZF}(j)$ 中 $j$ 是类、$E_\delta$ 是集合；取 $j_1,\dots,j_n\in E_\delta$ 是**有限选择**（ZF 内可得），这一步合法。但「多生成自由 LD 代数」的定理现在只到 I2（2025），$\mathsf{ZF}(j)$ 是否给 I2 未知，**不能引用**。且 $E_\delta$ 本身作为代数不自由，所以「$E_\delta$ 的代数结构」必须先指明生成元集合，否则自由性陈述含糊（§1.2）。

**订正 3（「不嵌入定理」）**：文献中的「嵌入型」结果是 Laver 表的同行态 $A_{n+1}\to A_n$（满同态、有核）与 $A_j\to A_n$ 的商映射；**没有**「某有限代数不可嵌入 $E_\delta$」式结果。按「只有同态，无嵌入型定理」处理。

**未核清单（全部不影响裁决，但下轮若有人接须先补）**

- (u1) Laver 1992 的自由性证明是否逐行不用 $\mathsf{AC}$：未核。即便完全不用，红线 1 已判死。
- (u2) Laver–Steel 的 ZF 形态（「$\mathcal E_\lambda$ 全体临界点共尾」）：未核（§3 墓碑 6）。
- (u3) 2026 的「Laver 表周期无界 $\iff$ uniform $\Sigma^0_1$ 反射」预印本：AI 生成，未见同行评审；仅作强度定位，不作依据。
- (u4) 是否真存在「$E_\delta$ 上某项代数结论在 $\mathsf{ZF}(j)$ 中不可由 $V_\lambda$ 层复现」的正例：未找到。**谁若找到，那才是红线 1 的可能漏口。**

---

### 1.5　附加变体 V4（自检用，不立项）：用 Laver 代数去喂第 33 轮的 small-family 试金石？

这是本轮唯一一个「把 NS9 接回主线」的念头，记下来是为了明确它为什么**不**成立（避免下轮重复）。

- **念头**：第三十三轮试金石要求 $X\subseteq\mathcal E_\delta$，$J\in j(X)$，且 $\forall\xi<\delta\ \sup_{K\in X}K(\xi)<\delta$，则矛盾。NS9 能提供一个自然族：**项代数** $X=\{t(J):t\in T_1\}$（$J=j\restriction V_\delta$）。若它同时满足「像成员」与「逐坐标有界」，就能收尾。
- **为什么「像成员」失败**：$j(X)=\{t(j(J)):t\in T_1\}=\{t(J\cdot J):t\in T_1\}$（因 $j(J)=J\cdot J$，这是 Round33 已写的 $J[J]=j(J)$）。由自由性（I3 层），$t(J\cdot J)\ne J$ 对每个 $t$ 成立，故 **$J\notin j(X)$**。这与 Round30 对迭代根族 $j(J_n)=J_{n+1}$ 观察到的「像里缺首项」**是同一个移位现象**；第 30 轮已判其不能改善像成员条件（`work/31_iterated_root_shift.md` §二）。
- **为什么「逐坐标有界」也救不了**：第三十三轮试金石要的是对**每个** $\xi<\delta$ 的 $\sup_{K\in X}K(\xi)<\delta$。Laver–Steel 只控制**临界点** $\operatorname{cr}(t(J))$（由 $t(J)\restriction V_\lambda=t(j\restriction V_\lambda)$ 得 $\sup_t\operatorname{cr}(t(J))=\lambda<\delta$）；它**不控制** $t(J)(\xi)$ 对 $t$ 的上确界。对 $\xi\ge\lambda$，$t(J)$ 的值是否随 $t$ 无界，本轮**没有**任何依据。故「关键的那条坐标有界」无从得出。
- **结论**：V4 与第 30 轮的「像成员缺失」同型，**不得重提**（红线 4）。不立项。

---

## 2　存活候选的最小试金石引理

**本轮 0 存活**，故不列「有希望」的候选。为了免得把死路当活路，下面只登记**两条校准命题**，**明标 I3/I1 可复现，不建议进入下一轮主线**：

**校准 C1（$\Gamma_j$ 校准，I3 可复现）**。设 $\lambda=\kappa_\omega(j)$，$\Gamma_\lambda=\{\operatorname{cr}(t(j\restriction V_\lambda)):t\in T_1\}$。则 $\Gamma_\lambda\subseteq[\kappa,\lambda)$，在 $\lambda$ 中共尾，$\operatorname{otp}(\Gamma_\lambda)=\lambda$，且 $\Gamma_j=\Gamma_\lambda$。
*证要*：区域见 (b)；共尾与 $\operatorname{otp}$ 用 Laver–Steel（I3）；$\Gamma_j=\Gamma_\lambda$ 由「$t(j)$ 与 $t(j\restriction V_\lambda)$ 在 $V_\lambda$ 上一致」归纳。$\square$
（此命题两条里唯一可能算「新」的地方是「$\Gamma_j=\Gamma_\lambda$」；它只是把全局 $j$ 的每一句化回 I3，不是新约束。）

**校准 C2（应用闭包不升层，I3 可复现）**。对 $\lambda=\kappa_\omega(j)$，$\{\operatorname{cr}(t(j)):t\in T_1\}$ 恰是 $A_{j\restriction V_\lambda}$ 的临界点集，且它不被任何 $t(j)$ 送到 $\lambda$ 以外：$\forall t\,\operatorname{cr}(t(j))<\lambda$。
*证要*：同上；后半由「$t(j)$ 在 $V_\lambda$ 上作用为 $t(j\restriction V_\lambda)$、后者在 I3 内临界点 $<\lambda$」。

**若硬要一个「0.5 轮内可判」的句子**（我**不**认为它能越过红线 1）：
> **Q**：在 $\mathsf{ZF}(j)$ 中，是否每个 $t\in T_1$ 都满足 $\operatorname{cr}(t(j))<\kappa_\omega(j)$？
> 已核：在 I3 内（对 $j\restriction V_\lambda$）为真（Laver–Steel）。由上面 $\Gamma_j=\Gamma_\lambda$ 得 ZF(j) 中亦真。**若把此问改成「是否存在项 $t$ 使 $\operatorname{cr}(t(j))=\lambda$ 或 $>\lambda$」——答案是「不存在」，故该问无信息。**

**结论**：本方向没有任何「越出 $V_\lambda$ 一层」的对象可以当试金石；**故报【明确死胡同】，不报【弱存活-I1 可复现】**。

---

## 3　死胡同墓碑

1. **截层律（W1）**：任何只用到某个 $V_\lambda$ 上 $\mathcal E_\lambda$ 与应用运算的论证，都能在 $\mathsf{ZFC}+\mathrm{I3}$（甚至 $\mathsf{ZF}+\mathrm{I3}$）中重放。因 $\mathsf{ZF}(j)\vdash\mathrm{I3}$，此类矛盾先读作「I3 不一致」。**红线 1 对 Laver 方向是覆盖律，不是检查项。**
2. **方向反了**：Laver 自由性、Laver–Steel、$F(n)<\infty$、Laver 表周期，全是「从 I3 **往下**」的**一致内容**；它们不可能反过来制造 $\mathsf{ZF}(j)$ 的矛盾。1990s 文献已把这块「装好」。
3. **Dehornoy 序无大基数含量**：自由 1-生成 LD 代数的 $<_L$ 线性、irreflexivity 已在 PRA 内可证（Dehornoy 1994；Dougherty–Jech 1997 引言）。**永不可能与 $\mathsf{ZF}(j)$ 相撞**；任何以「Dehornoy 序」作新约束的构想直接死。
4. **类代数不可集合化（W2）**：$\langle t(j)\rangle$ 的项可数但每项是 proper class，不能形成集合代数；freeness 的常规形式只能在某个 $V_\lambda$ 上表述。**一落层 ⇒ W1。**
5. **层差**：$\delta=\eta^+$ 层的 $E_\delta$ 冷却的是 $\lambda=\kappa_\omega(j)$ 的层（$\kappa_\omega(j\restriction V_\delta)=\lambda<\delta$），$\{\kappa_i\}$ 在 $\delta$ 中**不共尾**；「$E_\delta$ 临界点谱 $=\{\kappa_i\}$」是假的。$E_\delta$ 里的项代数不带比 $V_\lambda$ 层更多的信息。
6. **Laver–Steel 的 ZF 形态缺口**：其标准证明调用了「$\lambda=\sup_n\kappa_n$」的 Kunen 型事实（ZFC）；在 $\mathsf{ZF}(j)$ 中 $\lambda=\kappa_\omega$ 可由 $j(\kappa_\omega)=\kappa_\omega$ 得到，可绕，但「$\mathcal E_\lambda$ 全体临界点共尾」这一条**未核**。若要在 $\mathsf{ZF}(j)$ 中使用，须先无 choice 地补这一条（红线 2）。
7. **Laver 表周期无界的强度定位**：记 $p_n$ 为 $A_n$ 首行周期。文献（[2026 预印本，AI 生成、未评审，仅作定位参考](https://raw.githubusercontent.com/Rogerhu12/math-preprints/main/laver-tables/lt-n-huge-en.tex)）在 PA 内证「$p_n$ 无界」$\iff$ 对 $\mathsf{ZF}+\mathrm{WA}_0$（或 ZFC+「每个 $n$ 存在 $n$-huge」）的 uniform $\Sigma^0_1$ 反射。**即使取最弱读法（I3 推 $p_n$ 无界），也只是由大基数向下得到的一致后果**，不是矛盾。呼应上一轮的 NS5「强度悬崖」。
8. **「Braun–Scherer」无出处**：检索 arXiv/zbMath/Google 未见集合论/大基数语境下以 Braun–Scherer 命名的 Laver/嵌入代数定理；真正对应的是 Laver 1992/1995、Laver–Steel、Dougherty 1993、Dougherty–Jech 1997、Dehornoy 1994/2010、Brooke-Taylor–Cramer–Miller Edwards 2025（[arXiv:2508.02244](https://arxiv.org/abs/2508.02244)，两生成 free LD 假设 I2）、Cramer 等 2026（[arXiv:2604.08768](https://arxiv.org/abs/2604.08768)）。**不要把误记当文献使用。**
9. **算术绝对性**：$A_n$、$p_n$ 的语句是 $\Delta_0$/$\Sigma_1$ 算术；$\omega$ 在 $\mathsf{ZF}(j)$ 中是绝对的。有限 Laver 表在 $\mathsf{ZF}(j)$ 的模型中与 V 中完全一样。**「ZF(j) 会改变 Laver 表」的想法不可能成立**——表由有限定义决定，不由 $j$ 决定。
10. **两生成须 I2**：$\mathsf{ZF}(j)$ 是否给 I2（比 I3 强）**未知**；$n\ge2$ 的「free LD on $n$ generators」现有定理假设 I2（2025），不能引用。若要借，先得 $\mathsf{ZF}(j)\vdash\mathrm{I2}$，而那本身是一个未解决的开放问题。
11. **E_δ 不是新对象**：NS9 的「$E_\delta$ 代数」正是第三十三轮 Round33（$R(J)$、$j(r)=r[r]$、$j(J)=J[J]$）在用的工具。若本报告被引，只能作「该工具不能产生矛盾」的**负面**结果，不能声称引入新工具。

---

## 4　自检声明

- **只做一轮初筛**：本报告所有「已证」均为短引理/校准级（$\Gamma_j=\Gamma_\lambda$ 一段、截层律一句）；没有长证明展开，没有 Lean。
- **红线 1**：三个变体全部逐条过查（§1.1/§1.2/§1.3 表），全部判「全中」；无一项能说「只把 $j$ 限制在 $V_\lambda$/$V_{\lambda+1}$/$L(V_{\lambda+1})$ 就跑不通」。因此**不报【有希望推进】**。
- **红线 2**：全程未用 $\mathsf{AC}$、$\mathsf{DC}$、$\mathsf{AC}_\omega$、超滤子引理、后继基数正则性或良序。唯一选择相关的接口是 Laver–Steel 标准证明里的 Kunen 型 $\lambda=\kappa_\omega$（ZFC）；在 $\mathsf{ZF}(j)$ 中由 $j(\kappa_\omega)=\kappa_\omega$ 绕过。**未核**的是「$\mathcal E_\lambda$ 全体临界点共尾 $\lambda$」的 ZF 形态。
- **红线 3**：判死理由逐条对应已知文献（上列引用、链接），未把重证当新结论。
- **红线 4**：不碰 NS1–NS5 任何变体；不碰第 19–27 轮（$R(t)$、$H_B$、`LagCancellation`、CW 系列）；不碰方案一/三 N1–N4；不重提「$\rho^*\ge\kappa\implies j(\rho^*)>\rho^*$」。
- **不动点逃逸墙**：代数律让 $\Gamma_j$ 全落在 $[\kappa,\lambda)$ 且 $\sup\Gamma_j=\lambda$，**没有任何临界点 $\ge\lambda$**；$\lambda$ 恰是 $\ge\kappa$ 的第一个 $j$-不动点。这正是「不动点逃逸墙」在代数上的重演：临界点谱「摸到」边界却「越不过」边界；换到 $\lambda'=\kappa_\omega^{j^m}$ 或任何 $j$-不动点上，同一律重来。**无法据此造 small 族**（$\Gamma_j$ 是序数集合，不是 $\mathcal E_\delta$ 的元素族，无「$j\restriction V_\delta\in j(X)$」形式）。
- **HOD amenability**：本方向不涉及；对象为 $\mathcal E_\lambda$ 的集合代数，不进入 HOD 的 amenable 语境。
- **缺 AC/DC**：本方向可运行部分不用任何 choice；也不比项目现状更强（也就无新力量），不死于缺 AC。
- **「看似能突破」思路的校准反例自检**：V3（全局类代数）已按任务书要求先查「隐藏选择公理」与「I1 校准反例」：无隐藏 choice；在 $\mathsf{ZF}+\mathrm{I1}$ 中 $j\restriction V_\lambda$ 的同一组命题成立（$\Gamma$ 的 $\sup=\lambda$、$j(j)\le j$、$\operatorname{otp}\Gamma=\lambda$）。**不过关**，故未报存活。
- **纪律**：只写 `work/ds_C5_NS9_laver_algebra.md`；未修改 `STATUS.md`、`HANDOFF.md`、`PROJECT_MAP.md`、`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/` 中任何文件；未读 `D:\CodexData\`、未读 `work/gpt_log/`；未新建 Lean 文件；未对 $\mathsf{ZF}(j)$ 宣称证伪或证相容。
- **外部文献使用**：均只作资讯，已在正文以链接给出：Laver 1992（zbMath）、Laver 1995（arXiv math/9204204）、Dougherty–Jech 1997（ar5iv math/9209202）、Dougherty 1995（ar5iv math/9503204）、Dehornoy 综述（Handbook, zbMath）、Brooke-Taylor–Cramer–Miller Edwards 2025（arXiv:2508.02244）、Cramer 等 2026（arXiv:2604.08768）、Goldberg 2020（[ar5iv 2006.01084](https://ar5iv.labs.arxiv.org/html/2006.01084)）、Schlutzenberg 2020（[ar5iv 2002.01215](https://ar5iv.labs.arxiv.org/html/2002.01215)）、以及 2026 的 Laver 表预印本（注明 AI 生成、未评审）。
- **任务板**：`task-44` 已 claim 并（写完后）complete。

### 4.1　抗辩检查（把可能被误读成「有希望」的五个念头顶回去）

1. **「$A_j$ 的项互异 ⇒ 有真类多嵌入？」** 否：项集 $T_1$ 可数；每个 $t(j)$ 是类函数，但只有可数多个。没有基数冲突。
2. **「$p_n$ 无界 ⇒ $\mathrm{WA}_0$ 不一致？」** 否：$p_n$ 无界是 I3 的后果（向下），2026 预印本只把强度定到 reflection；没有矛盾结论。
3. **「$j(j)\le j$ 与 freeness 冲突？」** 否：$j(j)$ 就是项 $j\cdot j$（在 $A_j$ 中），$\operatorname{cr}(j\cdot j)=j(\kappa)=\kappa_1>\kappa=\operatorname{cr}(j)$，故 $j\cdot j\neq j$；$j(j)\le j$ 逐点成立且不冲突。
4. **「$\sup_n\kappa_n=\lambda$ 且 $\lambda$ 是基数 ⇒ 冲突？」** 否：$\lambda=\kappa_\omega$ 有 $\operatorname{cf}(\lambda)=\omega$ 且是基数（Dougherty–Jech 引言明说 λ「不是正则、共尾度 ω」，同时是基数、是临界点的极限）。这与 I3 一致（I3 本身就要求它）。
5. **「换更大的 $\lambda$（j-不动点）能否翻越？」** 否：对每个 $j$-不动点 $\lambda'$（尤其 $\kappa_\omega$ 的迭代），同一层的 $\Gamma_{\lambda'}$ 仍 $=\lambda'$，$\sup=\lambda'$。**换层不换墙**。

**本轮推荐处置**：NS9 整方向**关闭**；不列入下一轮主线，不设后续变体。唯一可留作引用的，是 §2 的两条校准命题（明标 I3 可复现），以及 §3 的 11 条墓志（特别是 W1 截层律、W2 类代数不可集合化、Dehornoy 序 PRA 可证三条）。

### 4.2　引用核对表（读到的程度）

| 文献 | 读到的程度 | 用途 |
|---|---|---|
| Laver 1992, Adv. Math. 91 | zbMath 摘要与引文（未逐行读原文） | 自由性定理的陈述 |
| Laver 1995, Adv. Math. 110 / arXiv:math/9204204 | abstract（网站摘要） | 有限临界点数、Laver 表 |
| Laver–Steel | 通过 Dougherty–Jech 1997 §2 的转载证明 | $\sup_n\operatorname{cr}(k_0\cdot\cdots)=$ 临界点共尾 |
| Dougherty–Jech 1997（ar5iv math/9209202） | 大部分正文 | 有限 LD 代数、embedding algebra、PRA 强度定位 |
| Dougherty 1995（ar5iv math/9503204） | 大部分正文 | 临界点代数、Laver 表的列结构 |
| Dehornoy 1994/2010 综述 | 目录与若干段（网页摘录），未读全文 | $<_L$、PRA 可证性的出处 |
| Brooke-Taylor–Cramer–Miller Edwards 2025（arXiv:2508.02244） | abstract 与若干段 | 两生成自由 LD（假设 I2） |
| Cramer 等 2026（arXiv:2604.08768） | abstract | 「多生成自由性」的最新进度（I2 级） |
| Goldberg 2020（ar5iv 2006.01084） | §1、§6 大段 | choiceless 大基数与 I1/I0 校准的上下文（仅作背景） |
| Schlutzenberg 2020（ar5iv 2002.01215） | §1–§4 大段 | ZF(j) 的迭代与 $\mathrm{ZFR}$ 背景（仅作背景） |
| 2026 Laver 表预印本（github/Rogerhu12） | 引言段 | 仅作「$p_n$ 无界」强度定位，注明 AI 生成未评审 |
| 「Braun–Scherer」 | 检索无果 | 按「无此定理」处理 |
