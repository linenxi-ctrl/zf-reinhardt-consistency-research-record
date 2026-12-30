# 第 13 轮固定性缺口：影响清单、最小重证集合与依赖图

> 性质：**依赖审计 / 整理稿**。只汇总现有结论与证据，不重新证明任何结论，不声称已证明 $\mathsf{ZF}(j)$ 不一致。
> 唯一改动文件：`work/04_dependency.md`。
> 证据来源：`01_主线/`（8 篇）、`02_覆盖与正规理想分支/`（15 篇）、`03_辅助/`（8 篇）、`04_审计/`（2 篇）、`README.md` 十三轮进展、`PROJECT_MAP.md` / `STATUS.md` / `HANDOFF.md`、`05_Lean形式化/` 抽查（`AdaptiveCover.lean`、`FixedRanks.lean`）以及 `work/00_lead_notes.md`（lead 初步核对，待 audit-q 复核）。
> 记号：$\kappa=\operatorname{crit}(j)$，$\kappa_i=j^i(\kappa)$，$\delta=\sup_{i<\omega}\kappa_i$，$Q_i=j^i(j\restriction V_\Gamma)$（解释见 §1.2），$h$ 为 [AdaptiveCover §2](../01_主线/AdaptiveCover.md) 的“第一处无界外移高度”。

---

## 0　判定口径

任务要求把每条定理/引理按“是否使用‘充分晚的 $Q_i$ 固定 $h$ 及所有 $V_h$ 输入’”分类。为避免把“未写 $Q_i$ 但以前文为跳板”漏掉，本清单把依赖分成两种：

- **直接**：证明文字中出现 $Q_i$ / “充分晚的 $Q_i$” / “取足够高的 $j$ 不动极限 $\Gamma$”并据此固定 $h$、$R$、$\tau$、有限序数标记、$\xi<h$、集合/秩层等。
- **传递**：本条本身不写 $Q_i$，但陈述或证明引用了一条已被标为直接/传递依赖的结论。

并且把“缺口”拆成三个子条件，便于区分可救程度：

- **(i) 固定 $h$**：$Q_i(h)=h$；
- **(ii) 固定 $h$ 以下全部序数**：对每个 $\alpha<h$，充分大的 $i$ 满足 $Q_i(\alpha)=\alpha$；
- **(iii) 固定由 $h$ 构造的对象/任意有限参数**：如 $X_u=\{D\in\mathcal W_h:\rho_h(D)=u\}$、$W_{u,y}$、$C_b$、反射高度、任意序数标记 $a$、$B\subset h$ 等。

分类：

| 类 | 含义（本清单的用法） |
|---|---|
| **(a)** | 完全不受该缺口影响：证明不使用 $Q_i$ 固定 $h$，也不依赖受影响的结论；所需固定只涉及 $\kappa$、$\delta$ 或 $< \delta$ 的序数（这些确实最终固定）。 |
| **(b)** | 只需“$h$ 是 $j$-固定点”（或等价弱形式）即可救；不需要逐点固定 $[\delta,h)$。 |
| **(c)** | 需要 $[\delta,h)\subseteq\operatorname{Fix}(j)$，或等价地需要逐点固定 $V_h$ 中任意输入（含 (ii)/(iii)）。 |
| **(d)** | 可改写为更弱假设（例如把“$V_h$ 任意输入”缩到 $V_\delta$，或把固定图存在性写成显式假设）而保留一个较弱结论；原陈述本身仍属 (c)。 |
| **(e)** | 其他/需人判：独立缺口、文本分歧、或需要新引理；与本次高度缺口分开记账。 |

**重要限定**：本文件的“(a)”只是“不依赖本缺口”，仍依赖 $\mathsf{ZF}(j)$ 与前文定义；“已证”均指项目文本中的纸面推导（经本次阅读核对，未独立重证）。项目**没有**证明 $\mathsf{ZF}(j)$ 不一致（README、STATUS、HANDOFF 均反复声明）。

---

## 1　缺口原文与一处需更正的公式

### 1.1 文档中的原句

1. [AdaptiveCover §2](../01_主线/AdaptiveCover.md)（L30）：“取使合格图的 $q(h)$ 无界的最小序数 $h$。……显然 $h>\delta$。” 这里的合格图是“所有极限基数高度 $V_\tau$ 的初等自嵌入，要求固定 $\delta$ 且临界点小于 $\delta$”（§2 第 2 段，L28）。
2. [TestChain §5](../01_主线/TestChain.md)（L91，“见证确实存在”）：“取 $j$ 固定的极限高度 $\Gamma>h+\omega$，令 $Q_i=j^i(j\restriction V_\Gamma)$。……故充分晚的 $Q_i$ 固定 $h$。它们全固定 $\delta$，临界点为 $\kappa_i$。……且每个 $h$ 以下的序数最终都被固定。用第 2 节尾交论证，每个有限阶段均非空。”
3. [FixedHeightAudit §1](../04_审计/FixedHeightAudit.md)（L19–25）：“在 $V_\Gamma$ 内，$Q_i$ 的作用就是 $j^{i+1}$ 的限制。因此对任意 $\alpha<\Gamma$，$Q_i(\alpha)=j^{i+1}(\alpha)$。”并指出“若 $\alpha\in[\delta,h)$ 不是 $j$ 的固定点，则 $Q_i(\alpha)$ 不会因 $i$ 足够大而稳定为 $\alpha$”。
4. [FixedHeightAudit §2](../04_审计/FixedHeightAudit.md)（L39–44）点名四类受影响步骤：
   - “用每个 $E_n$ 包含一个 $Q_i$ 的不动点尾交来证明有限测试非空”；
   - “在第三轮 §3 中固定 $h$、低秩关系和给定有限参数”；
   - “在第五轮以及后续计数中，要求一张图逐点固定 $V_h$ 中的输入”；
   - “在第十二轮中对所有 $V_h$ 截段和低参数同时取共同固定图”。
5. [FixedHeightAudit §4](../04_审计/FixedHeightAudit.md)（L62–68）：“在修复前，以下结论不能作为 Reinhardt 下已完成的推导”：TestChain §5 的“每个有限初段都有见证”、AdaptiveCover §3 的可移动性引理、FixedRanks / CofinalityMerge / UniversalTrace 中依赖逐点固定 $V_h$ 输入的计数；并说第三轮的最小无界高度本身“仍可能成立”，但不能替代“同一高次限制最终固定 $h$”。
6. [FixedHeightAudit §3](../04_审计/FixedHeightAudit.md)（L48–58）给出修复条件：“若把高度改为一个满足 $j(h)=h$ 的固定点，则 $Q_i(h)=h$。并且对每个 $\alpha<h$，只要 $\alpha<\delta$ 就最终固定。要得到‘所有 $\alpha<h$ 最终固定’，还需 $h\le\delta$ 或 $[\delta,h)\subseteq\operatorname{Fix}(j)$，而第三轮要求 $h>\delta$，所以后一条件必须单独证明。”另有两条替代：“为每个要固定的 $\alpha$ 选择临界点大于 $\alpha$ 的高处自嵌入”（现无）；“把每一步只需要固定的参数限制在 $V_\delta$”（当前递归还需固定 $h$、反射高度、秩图和部分 $V_h$ 输入，不能直接改）。
7. [FixedHeightAudit §6](../04_审计/FixedHeightAudit.md)（L79–89）：“先找无界高度，再取其上方的 $j$ 固定点”还缺新的共同限制引理：共同限制的证明使用最小性来得到 $q\restriction V_h:V_h\to V_h$；换成较大 $\beta$ 后最小性失效，见证图可能把某个 $\alpha<\beta$ 送到 $\beta$ 以上。
8. [ReinhardtBridge §2–§3](../04_审计/ReinhardtBridge.md)（L30–50）：$Q_i$ 最终固定每个 $\alpha<\delta$，对 $\alpha>\delta$ 没有这个结论；项目在 TestChain §5 写成的“充分晚的 $Q_i$ 固定 $h$”目前没有证明；正确状态是“Reinhardt 固定点高度 $\Rightarrow$ 任意高处部分自嵌入来源”，而“部分自嵌入来源 $\Rightarrow$ 共同固定 $h$ 以下全部所需数据”仍需补证。

### 1.2 一处公式需更正（lead 已指出；待 audit-q 复核）

`work/00_lead_notes.md` §1–§2 指出了一个与本缺口结论方向无关、但影响引用准确性的问题：

- 若把 $Q_i=j^i(j\restriction V_\Gamma)$ 读成“$j^{i+1}$ 的限制”，则 $\operatorname{crit}(Q_i)=\kappa$ 恒为 $\kappa$，且 $\kappa<\delta$ 永远不会被固定；这与 TestChain §5（L91）“临界点为 $\kappa_i$”以及 FixedHeightAudit §1“对 $\alpha<\delta$ 最终固定”自相矛盾。
- lead 的读法：$j^i(j\restriction V_\Gamma)=j^i(j)\restriction V_\Gamma$（把 $j$ 当作类函数，施加 $j^i$ 后再限制）。此时 $\operatorname{crit}(j^i(j))=\kappa_i$，故 $Q_i$ 逐点固定所有 $\alpha<\kappa_i$，于是每个 $\alpha<\delta$ 最终固定；对 $\alpha\ge\delta$ 没有自动结论。**缺口的结论方向不变，但应把 $Q_i(\alpha)=j^{i+1}(\alpha)$ 改为 $Q_i(\alpha)=j^i(j)(\alpha)$。**
- lead §2 进一步：若“最小无界高度 $h$”的定义（只含 $\delta$ 及纯集合语言）确实是一阶的，则 $j(h)=h$（待 audit-q 严格核对“极限基数/无界”的一阶化）。若成立：$Q_i(h)=j^i(j)(h)=h$（因为 $h$ 是 $j$-不动点 ⇒ 也是 $j^i(j)$-不动点）。这时“固定 $h$”这一半可以补上，**剩下的真缺口是 $[\delta,h)$ 中非 $j$-不动点，以及“逐点固定 $V_h$ 输入”**。

**本清单的处理**：把 (b) 类“只需 $h$ 是 $j$-固定点”记为**待核/待补**（审计 §5 列为待办，lead 给了论证），不把它当作已证；所有 (c) 类的判定不依赖这个争议，因为即使 $j(h)=h$，要固定 $[\delta,h)$ 中非 $j$-不动点仍需要额外条件。

### 1.3 当前能无条件（在项目定义下）用的部分

- $j(\delta)=\delta$：$\delta=\sup_i\kappa_i$，见 TestChain §5（L67）与 FixedHeightAudit §1。因此 $Q_i$ 固定 $\delta$。
- 对每个 $\alpha<\delta$，充分大的 $i$ 满足 $Q_i(\alpha)=\alpha$（取 $i$ 使 $\kappa_i>\alpha$）。见 FixedHeightAudit §1（L25）。
- 按 §1.2 的读法，$Q_i$ 固定任何 $j$-不动点 $\alpha$：若 $j(\alpha)=\alpha$，则 $j^i(\alpha)=\alpha$，且
  $j^i(j)(j^i(\alpha))=j^i(j(\alpha))=j^i(\alpha)$，故 $Q_i(\alpha)=j^i(j)(\alpha)=\alpha$。
- $h>\delta$、$h$ 封闭（AdaptiveCover §2，L30–32 及 §2 后文）。
- 若某证明只需固定 $\alpha<\delta$ 的序数、$\delta$ 本身、以及 $\kappa_i$（不固定 $h$、不固定 $[\delta,h)$），则不受本缺口影响。

### 1.4 未证 / 不能当作已证的部分

- $j(h)=h$（审计 §1 说“除非另外证明”；lead §2 有论证，待核）。
- $[\delta,h)\subseteq\operatorname{Fix}(j)$；或对每个 $\alpha<h$，充分晚的 $Q_i$ 固定 $\alpha$。
- 存在对任意给定有限数据清单（含 $h$、反射高度 $R/\tau$、任意序数标记 $a$、$B\subset h$、秩 $\alpha$ 等）的共同固定图。现有 $Q_i$ 只保证固定 $\alpha<\delta$。
- 存在临界点大于任意给定 $\alpha$ 的高处自嵌入（审计 §3 第二条；现有一系列只给出 $\kappa_i<\delta$）。“$V_\delta$ 参数”可以被 $\kappa_i$ 超过秩后固定，但 $h$、$[\delta,h)$、任意 $\alpha\ge\delta$ 不是这种情形。

---

## 2　影响总表

> 说明：行内链接均指原文；“L 数字”是原文行号。分类列先给主类；括号里给可弱化/备注。“直接”与“传递”的判定见 §0。

### 2.1　`01_主线/`

| 编号 | 文档·节 | 关键定理 / 引理 | 是否用“$Q_i$ 固定 $h$ / 固定 $V_h$ 输入”，位置与证据 | 分类 |
|---|---|---|---|---|
| T1 | [TestChain](../01_主线/TestChain.md) §1–§4 | 二分定理；尾列论证；末项判定；首个失败位置 | **否**。全篇只对单图 $V_\kappa\to V_\kappa$（$\kappa=\operatorname{crit}(j)$）工作，未出现 $h$ 或 $Q_i$；$\kappa$ 以下被 $j$ 固定。 | (a) |
| T2 | TestChain §5「见证确实存在」 | 每个有限初段有见证（$Z_m\ne\varnothing$） | **直接**。§5「见证确实存在」段（L91）：“取 $\Gamma>h+\omega$，令 $Q_i=\cdots$ ……故充分晚的 $Q_i$ 固定 $h$ ……每个 $h$ 以下的序数最终都被固定。用第 2 节尾交论证，每个有限阶段均非空。” | **(c)** |
| T3 | TestChain §5 后半 | “每张候选恰通过一个有限初段，每个有限初段都被实现” | **传递**：由 T2 的非空 + 最小临界点论证（L93–97）。 | (c) |
| T4 | TestChain §6 | $u_n$ 最终避开短集；附加条件 | **直接**。L105：“充分晚的 $Q_i$ 固定所有参数和 $h$，临界点超过该低参数的秩及 $\operatorname{otp}(B)$，因而逐点固定 $B$”；“充分晚的一张图逐点固定全部输入”。 | (c)（可 (d)：把参数限制在 $\delta$ 以下） |
| T5 | [AdaptiveCover](../01_主线/AdaptiveCover.md) §2 | 最小无界高度 $h$：$h>\delta$、$h$ 封闭、两张合格图 $d,e$ 的共同限制存在 | **否**。只涉及合格图（固定 $\delta$、临界点 $<\delta$）与最小性；审计 §4（L68）也承认这部分“本身仍可能成立”。 | (a) |
| T6 | AdaptiveCover §3 | **可移动性引理** (2) | **直接**。§3 证明（L59）：“取足够高 $j$ 不动极限 $\Gamma$，$Q_i=\cdots$ 最终固定每个给定序数，临界点趋于 $\delta$。对 $h$ 以下各点最终固定，故每个可数完备 $E_l$ 包含一个不动点集的尾交。” | **(c)**（可 (d)：把 $B$ 限在 $\operatorname{Fix}(j)\cap h$ 或 $<\delta$） |
| T7 | AdaptiveCover §4 第 1 条 | “前项是后项的像”（$l_*E_{n+1}=E_n$、$u_n<u_{n+1}$） | **否**，纯投影/秩组合论证（L78）。 | (a) |
| T8 | AdaptiveCover §4 第 2、3 条 | 有限初段可实现、整列不可；整列秩不能被短集定义 | **传递**：第 2 条回到第二轮 §5 的尾交（L79），第 3 条回到第二轮 §6 的固定短集（L80）。 | (c) |
| T9 | AdaptiveCover §5–§6 | 排除任意低秩输入（定理 A 的证明）；统一排除一批规则 | **传递**：§5 用 (2)（L90），§6 用同一覆盖（L96–102）。 | (c) |
| T10 | [Fibre](../01_主线/Fibre.md) 全篇 | 定理 D；`otp{ρ(W):W∈R(D)}=o(D)`；$\lambda<o(D)$；同图二重超滤子族 | **否**。纯 ZF / HOD 内计算；只用 $h$ 封闭、$D\in\mathcal W_h$，不涉及 $Q_i$ 固定 $h$。 | (a) |
| T11 | [SeedGap](../01_主线/SeedGap.md) §1–§2、§4 | 判据 E；恢复的相邻项等价；冗余编码与下界 | **否**。集合论/求值计算，未使用 $Q_i$。 | (a) |
| T12 | SeedGap §3 末句 | “可移动性引理及后续覆盖证明也适用于按此新规则定义的族” | **传递**：直接引用 T6 及定理 A。 | (c) |
| T13 | [FixedRanks](../01_主线/FixedRanks.md) §1 引理 1 | $\operatorname{otp}C(A)<\operatorname{crit}(q)$，特别 $\operatorname{otp}C(A)<\delta$ | **直接**。引理 1 证明末（L30）：“取充分高的 $j$ 不动极限 $\Gamma$。由第二轮 §§2、5，$Q_i=\cdots$ 最终固定每个给定序数……选一项固定全部有限标记和 $R,h,\delta$，临界点超过 $\gamma$，再限制到 $V_{R+\omega}$。” | **(c)**（可 (d)：把 $A,B$ 的元素限在 $\operatorname{Fix}(j)$） |
| T14 | FixedRanks §2–§3 | 定理 I（$\mu_{n+1}<c_n\le\theta_n<\mu_{n+2}<\delta$）；定理 J | **传递**：I 用 T2 的 $Z_m$ 非空（L40）+ 引理 1；J 用引理 1 的 $C(A)$ 估计（L81–83）。 | (c) |
| T15 | FixedRanks §4 | 定理 K（预测器消去超滤子参数） | **直接**。L115：“再取更高的 $j$ 不动极限 $\Gamma$，选一张 $Q_s$ 固定 $\tau$、定义参数及 $h,\delta,\alpha,i$。……于是每个有定义的 $G'(v,i)$ 都固定。” | **(c)**（可 (d)：只对 $\alpha<\delta$ 或 $j$-不动点） |
| T16 | FixedRanks §4 推论、§5 | 三种预测等价；分支上界解释 | **传递**：依赖 K 与 J（L119–135）。 | (c) |
| T17 | FixedRanks §6 | $\Theta(X_\alpha)<\delta$（$X_\alpha=\{D\in\mathcal W_h:\rho_h(D)=\alpha\}$） | **直接**。L146：“取固定 $\alpha,h$ 的一张 $Q_i$……它固定 $X_\alpha$ 并逐点固定其中每个对象。” | **(c)**（可 (d)：$\alpha<\delta$） |
| T18 | [LimitOrder](../01_主线/LimitOrder.md) §1–§2 | 同一良序 $\Omega$；定理 L（不可恢复的等价刻画） | **否**。$\Omega$、$J$、函数商等纯集合计算；定理 L 为等价式（L42–58）。 | (a) |
| T19 | LimitOrder §3 | $N(\xi)$、定理 M（$N(u_{n+1})=\max\{N(u_n),N(w_n)\}$，短集逃逸） | **直接**。L61：“取 $Q_i=j^i(j\restriction V_\Gamma)$，从某个 $i_0$ 起所有 $Q_i$ 固定 $h,\delta$”；L79：“充分晚的每张图固定定义参数、反射高度并且临界点超过 $\operatorname{otp}A$ 和低参数的秩，故逐点固定 $A$。” | **(c)** |
| T20 | LimitOrder §4 | $Q_i(u_{n+1})=u_{n+1}\iff Q_i(u_n)=u_n\land Q_i(x_n)=x_n$；可恢复步的限制 | **直接/传递**：L87–92 直接写 $Q_i$ 等价式。 | (c) |
| T21 | LimitOrder §5 | 推论 N（对 $V_{\lambda_n}$ 输入的逃逸） | **直接**。L121：“由最小尾界的定义，$Q_{s'_n}$ 移动 $u_{n+1}$……” | (c) |
| T22 | [RightMap](../01_主线/RightMap.md) §1 | $D_x$、$\Phi$、$a(y)$ 等定义 | **否**。只用 $d,e$ 的求值、$k\le d(x)<H(k)$、封闭性。 | (a) |
| T23 | RightMap §2 | $\theta_B(A)<\delta$；定理 O（$\theta_B(A)<c_B(\Phi[A])$） | **直接**。L42：“由第五轮引理 1，图族非空且 $c_B(A)\le\theta_B(A)<\delta$。前一不等式因为 $c_B(A)$ 以下逐点固定，后一不等式使用高处的 $Q_i$ 固定枚举。” | **(c)**（可 (d)：$A,B$ 限制） |
| T24 | RightMap §3 | 定理 P（共同固定关系沿 $\Phi$ 保持） | **传递**：用 (O) 的 $\xi<\operatorname{crit}(p)$（L84）。 | (c) |
| T25 | RightMap §4 | 整列限制：$D_{u_i}\lhd D_{u_n}$、$w_i\in C(w_n)$；整列避开短集 | **直接**。L105：“取足够高的 $Q_i$，固定 $u_0,h,\delta$ 并逐点固定 $A$。若无穷多个 $w_n$ 落入 $A$……这张图固定全部 $w_i$。” | (c) |
| T26 | RightMap §5 | $z_{i+1}=\Phi(z_i)$ 的下界序列逃出短集 | **传递**：L120 用“同一张高处图固定全部 $z_i$”归到第二轮 §5 的 $T_m$ 矛盾。 | (c) |
| T27 | [OrbitCover](../01_主线/OrbitCover.md) §1–§5 | 定理 Q、R、S、推论（标记类下界）、定理 T | **传递**：依赖 T23/T24/T14/T21 及定理 A 的右秩加强（Marginal 定理 H，见 A9）。 | (c) |
| T28 | OrbitCover §6 | 逐状态判据 $Y_s\subseteq K_{\tau,a}(s)$ | **传递**（用第五轮引理 1 处理 $K$ 的片段，L122）；另带自己的量词缺口（L124：“把这一项当成自动成立会使全局覆盖的论证失效”，与高度缺口不同）。 | (c) + **(e)**（另账） |

### 2.2　`03_辅助/`

| 编号 | 文档·节 | 关键定理 / 引理 | 是否用 $Q_i$ 固定 $h$ / $V_h$，位置与证据 | 分类 |
|---|---|---|---|---|
| A1 | [SeedBlocks](../03_辅助/SeedBlocks.md) 全篇 | 单图 $\kappa$ 的尾列 $r_i=j(s_i)$；首段/共尾/精确不动条件 | **否**。始终只谈 $V_\kappa$（$\kappa<L=j(\kappa)$），从不出现 $h$ 或 $Q_i$ 固定 $h$（L5、L29、L101）。 | (a) |
| A2 | [Branching](../03_辅助/Branching.md) §1–§3 | 定理 B：非空子族 $\mathcal C_*$，后继秩集合序型至少 $(h^+)^{\mathrm{HOD}}$ | **传递**：起始族是第三轮的 $\mathcal C$（L5），用定理 A（来自 T9）。 | (c) |
| A3 | Branching §4 | 可明确指出的“未实现分支”；最小延伸序列 | **传递**：用第三轮 §4 的固定短集限制（L47，来自 T8）。 | (c) |
| A4 | [Projection](../03_辅助/Projection.md) §1 | 定理 C（避开可恢复代价的保留分支族） | **传递**：建立在定理 B（L27）。 | (c) |
| A5 | Projection §2–§3 | 相邻项的严格二分；恢复代价的直接检测 | **否**（纯超滤子/函数商论证，L31–56；不引用 $Q_i$ 固定 $h$）。 | (a) |
| A6 | [LocalWindow](../03_辅助/LocalWindow.md) 全篇 | 定理 F：$I(v)\subseteq[A(v),B(v))$；$B(v)<\iota(D)$（高起点） | **否**。只用判据 E、定理 D、求值、封闭性；不引用 $Q_i$（L20–33）。 | (a) |
| A7 | [Marginal](../03_辅助/Marginal.md) §1 | 引理 G（$p(W)=W\iff p(D)=D\land p(P)=P$；式 G） | **否**。只用固定超滤子的对角论证（TestChain §3，L14–22）；对任意初等 $p$ 成立。 | (a) |
| A8 | Marginal §2 | “逐步覆盖的加强”：同一序列同时漏掉 $u_{n+1}$ 与 $w_n$ | **传递**：使用可移动性引理（T6）与定理 A §5（L41）。 | (c) |
| A9 | Marginal §3 | 定理 H：每类右投影秩、完整后继秩至少 $(h^+)^{\mathrm{HOD}}$ | **传递**：删除递归的起始族与避开见证依赖 T6/T9（L52）。 | (c) |
| A10 | Marginal §4 | 若从 $m$ 起总能恢复，$\forall i\ge m\ P_i\lhd E_m,\ h\le w_i<u_m$ | **否**：条件于高起点序列，用判据 E 与定理 F（L66–74）；无 $Q_i$ 固定 $h$ 输入。 | (a) |
| A11a | Marginal §5–§6 | 父项本身够小：$\lambda<u_0$；共同区间仍很宽 | **否**。主不等式只用定理 D 与 HOD 计算；“门限”估计是纯 HOD。 | (a) |
| A11b | Marginal §5 末、§6 | “这批见证仍足以完成第三轮的避开与本篇的分类删除”；“需要保留的附加条件” | **传递**：援引 T6/T9 及分类删除（L91、L111）。 | (c) |
| A12 | [RegularGaps](../03_辅助/RegularGaps.md) 全篇 | 定理 V、W：有限正则基数坐标；双向预测转换 | **传递**：使用 T27 定理 T 与 T9/T4 的避开结论（L22–26、L98）。 | (c) |
| A13 | [TailCuts](../03_辅助/TailCuts.md) 全篇 | 定理 X：上端点二分；交错不等式 (1) | **传递**：基于 RegularGaps 与 RightMap 的避开（L12、L22）。 | (c) |
| A14 | [ClubCover](../03_辅助/ClubCover.md) 全篇 | 定理 Y：闭无界集预测器；三种情形 | **传递**：基于 RegularGaps/TailCuts 与第三轮避开（L32、L67）。 | (c) |

### 2.3　`02_覆盖与正规理想分支/`

| 编号 | 文档·节 | 关键定理 / 引理 | 是否用 $Q_i$ 固定 $h$ / $V_h$，位置与证据 | 分类 |
|---|---|---|---|---|
| B1 | [LeastWidth](../02_覆盖与正规理想分支/LeastWidth.md) §1–§4 | 小族/正族；引理 2（旧状态可读）；定理 Z | **传递**：§1 全族正性用第三轮定理 A + 右秩加强（L15）；引理 2 用 $C(u_n)$（L27，来自 T23–T25）；定理 Z 在正族上做删除（L59）。 | (c) |
| B2 | [TraceLimits](../02_覆盖与正规理想分支/TraceLimits.md) 全篇 | 定理 AA、AB；四种情形 | **传递**：依赖 LeastWidth、RegularGaps 与 $M_n$、$C$ 序型（L34–57）。 | (c) |
| B3 | [TraceIdeal](../02_覆盖与正规理想分支/TraceIdeal.md) §1–§4、§6–§7 | 引理 AC、定理 AD、正规理想、定理 AF | **传递**：依赖小族/正族与 AB/AD（L9–15、L59–63、L89–97）。 | (c) |
| B4 | TraceIdeal §5 引理 AE | 短枚举集合只能包含有限多个真实命中二元组 | **直接**。L71：“取充分晚的第二轮高处图 $Q_i$，临界点严格超过 $\beta$ 和低参数的秩，并固定反射高度、全部有限序数参数。它固定枚举和 $F$，且逐点固定 $\beta$……” | **(c)**（可 (d)：参数限在 $<\delta$ 或 $\operatorname{Fix}(j)$） |
| B5 | [IdealSplit](../02_覆盖与正规理想分支/IdealSplit.md) 全篇 | 定理 AG、AH、AI；路径树 | **传递**：在 $\mathcal J$（来自 B3）上做操作，用 $b_m(v)$/$\chi$ 的 HOD 性质；没有新的 $Q_i$ 固定 $h$ 直接句。 | (c) |
| B6 | [MovingCells](../02_覆盖与正规理想分支/MovingCells.md) §1 | 引理 AJ 的图族 $\mathcal P$ 非空：$Q_i$ 固定 $R>\chi+\omega$ 及有限参数 | **直接**。L13：“由第二轮的 $Q_i$ 尾列，充分晚的 $Q_i$ 固定 $R$ 及上述有限序数参数，临界点超过 $\gamma$。” | **(c)** |
| B7 | MovingCells §2–§7 | 定理 AK、AL、AM、AP、AQ | **传递**：全部以 §1 的 $\mathcal P$ 和图族 $\mathcal P_c$ 为基础；无新 $Q_i$ 固定句。 | (c) |
| B8 | [TraceAtoms](../02_覆盖与正规理想分支/TraceAtoms.md) §1 | $\delta$ 为 HOD 强极限基数 | **否（只用 $<\delta$ 部分）**：L9 取 $\nu<\kappa_i<\delta$，令 $q=j^i(j\restriction V_\Gamma)$，临界点 $\kappa_i$；只固定 $\mathcal P(\nu)$ 及 $\nu<\delta$ 的对象。这是 $Q_i$ 的合法使用（$\nu<\delta$ 最终固定）。 | (a) |
| B9 | TraceAtoms §2–§5 | 定理 AN（原子分解）、定理 AO、有限树同时实现 | **传递**：§2 起在理想/正族（B3–B5）上推理；§4 用定理 AG（B5）。 | (c) |
| B10 | [AtomOracle](../02_覆盖与正规理想分支/AtomOracle.md) §3 | **引理 AT**：$\Theta(Z_k)\le c+1<\delta$ | **直接**。L47：“按第五轮第 6 节取足够高的 $j$ 不动极限 $\Gamma$ 和固定 $h,u$ 的 $Q_i$……由比较秩保护，$Q_i$ 固定 $X_u$ 并逐点固定其中每个超滤子。” | **(c)**（可 (d)：$u<\delta$ 或 $j$-不动点） |
| B11 | AtomOracle §1–§2、§4–§5 | 引理 AR、定理 AS、AU | **传递**：AS/AU 用 AT（B10）和 AR；§5 用定理 K（T15/T16）与 AT。 | (c) |
| B12 | [AtomBranches](../02_覆盖与正规理想分支/AtomBranches.md) 全篇 | 引理 AV、AX；定理 AW、AY | **传递**：用 AT/AR（B10/B11）与 J（T14）。 | (c) |
| B13 | [BoundedProfiles](../02_覆盖与正规理想分支/BoundedProfiles.md) §1 | 有界真值表数量界（HOD 大小 $\le(2^h)^{\mathrm{HOD}}$） | **直接**。L11：“对每个 $\xi<h$……选取一张足够高的 $Q_i$ 固定 $h,u,\xi$。它逐点固定 $X_u$，但临界点不能预设超过 $\xi$，所以不能假设它逐点固定 $V_\xi$。” | **(c)**（这是已显式弱化的版本：只需 $h,u,\xi$，不必逐点 $V_\xi$；仍属 (c)，可 (d)） |
| B14 | BoundedProfiles §2–§7 | 定理 AZ、双向匹配、无测度版本；§7 的条件性合并 | **传递**：AZ 用 §1 计数与 B10–B12。 | (c) |
| B15 | [CofinalityMerge](../02_覆盖与正规理想分支/CofinalityMerge.md) §1 | 共尾度二分 BA：$\operatorname{cf}^V h<\kappa$ 或 $\ge\delta$；$\nu=\operatorname{cf}^V h$ 被 $j$ 固定 | **断言了 $j(h)=h$**（L9：“第一处无界外移的定义只用 $\delta$ 及纯集合语言，所以 $j(h)=h$，从而 $j(\nu)=\nu$。”）。这是把本节结论直接架在 (b) 类的待证前提上；审计 §5 要求“证明选出的 $h$ 同时是 $j$ 的固定点并重查最小性”，lead §2 给了论证但待 audit-q 核验。 | **(b)**（待证/待核；若 $j(h)=h$ 成立则本行成立） |
| B16 | CofinalityMerge §2 | 对 $W_z$ 的“逐点固定假设”：对任意 $b<\delta$，可选 $Q_i$ 固定 $W_z,X_u$ 并逐点固定成员 | **直接**。L27：“给定任意 $b<\delta$，可选一张足够高的 $Q_i$，临界点在 $(b,\delta)$，同时固定 $W_z$ 和 $X_u$ 这两个集合并逐点固定其成员。”说明里又说“固定 $u,y$ 及子集的定义参数后，由引理 G 和比较秩保护逐点固定联合超滤子”。 | **(c)**（已写成显式假设，可视为 (d) 的条件化；但 $Q_i$ 固定 $X_u$ 一般需 $Q_i(h)=h,Q_i(u)=u$，$u$ 可能 $\ge\delta$） |
| B17 | CofinalityMerge §3–§5 | 定理 BB：不同完整表的最小代表至多 $\tau$ | **传递**：由 §2 假设与 AT（B10）、第十轮 §1（B13/B14）推出。 | (c) |
| B18 | [MatchedSuccessors](../02_覆盖与正规理想分支/MatchedSuccessors.md) 全篇 | 定理 BC：固定下一超滤子后逐段匹配 | **传递**：用 BB（B17）、AR（B11）、J（T14）；§5 的量词交换本身就是未解（L88）。 | (c)；另 (e) 量词交换未证 |
| B19 | [ParentTrace](../02_覆盖与正规理想分支/ParentTrace.md) 全篇 | 引理 BD、BE；定理 BF、BG | **传递**：用 BB/BC 与相对可定义代数；无新 $Q_i$ 直接句。 | (c) |
| B20 | [FixedTests](../02_覆盖与正规理想分支/FixedTests.md) §1 | FixPar；引理 BH | **直接**。L11：“对每一组这样的 $R,a,\gamma$……由第二轮在更高 $\Gamma$ 上取 $Q_i$，充分晚的 $Q_i$ 固定 $R,a,\delta,h$”；L39：“所有充分晚的 $Q_i$ 都固定 $C_b$ 并逐点固定其所有成员”；L41 定义“共同的逐点固定图”。 | **(c)**（可 (d)：把标记限制到 $<\delta$/$\operatorname{Fix}(j)$） |
| B21 | FixedTests §2–§4 | 定理 BI；$\mathcal B_*$ 的闭包性质 | **传递**：BI 用 BB 与 §1 的逐点固定（L55）；闭包性质用 BH（L61–63）。 | (c) |
| B22 | [UniversalTrace](../02_覆盖与正规理想分支/UniversalTrace.md) §1–§3 | 引理 BJ；定理 BK（同一检测表上的统一匹配） | **直接+传递**：L61：“固定有限多个 $u,y$ 足以逐点固定对应的 $W_{u,y}$，可与有限多个 $C_i$ 共用足够晚的 $Q_j$。故引理 BJ 适用”；引理 BJ 用 BB 框架（B17），BK 用 BI/AR/BC。 | (c) |
| B23 | [SeparatorLimits](../02_覆盖与正规理想分支/SeparatorLimits.md) §1 | 引理 BL（变化的标记可同时处理） | **传递**：证明使用 FixPar / BH（B20）；L20：“按 BI 的标记顺序”；L28：“用有限标记保护……”。 | (c) |
| B24 | SeparatorLimits §2–§6 | 引理 BM；定理 BN（$\mathcal B_*=\mathcal P(h)\cap\mathrm{OD}(V_h)$）；定理 BO；推论 BP；§6 求和表示 | **传递**：BM 用 BL/BH；BN/BO/BP 建立在 $\mathcal B(t)$、BN 的等式与 BL/BM 之上；§6 用 BN/BP。无新 $Q_i$ 直接句。 | (c) |

### 2.4　审计 / 形式化 / 元文档

| 编号 | 文档 | 性质 | 说明 | 分类 |
|---|---|---|---|---|
| M1 | [FixedHeightAudit](../04_审计/FixedHeightAudit.md) | 缺口审计 | 本身不提出依赖缺口的定理；§4 列出受影响结论 | 元文档（—） |
| M2 | [ReinhardtBridge](../04_审计/ReinhardtBridge.md) | 桥接审计 | 同上；§4 列三种修复方向 | 元文档（—） |
| M3 | `05_Lean形式化/` 12 个文件 | 抽象逻辑命题 | 读 `AdaptiveCover.lean` 头注：“Conditional logical checks only. Ordinal heights, elementary embeddings, the rank lemma, and existence of the transfinite recursion are external.” `FixedRanks.lean` 同。README（L26、L38…）与 HANDOFF（L49）、STATUS（L52）明确：**不验证** $\mathsf{ZF}$ 模型、类嵌入存在、HOD 计数、超滤子秩定义或 $Q_i$ 对 $h$ 的固定性。 | (a)（就本缺口而言）；同时**不能**当修复依据 |
| M4 | README / STATUS / HANDOFF / PROJECT_MAP | 汇总与导航 | 多处明确“没有证明不一致”；列“不能直接使用”的话（见 §5） | 元文档（—） |

### 2.5　快速结论

- **完全不受本缺口影响（(a)）的主干**：TestChain §1–§4；AdaptiveCover §2 的最小高度/封闭性/d,e 存在；Fibre 全篇；SeedGap §1–§2、§4；SeedBlocks；LocalWindow；Marginal §1、§4、§5–§6 的主不等式；Projection §2–§3；LimitOrder §1–§2；TraceAtoms §1；05_Lean 的抽象命题（但只是抽象，不验证缺口）。
- **只需 $h$ 是 $j$-固定点即可救（(b)）的已写断言**：CofinalityMerge §1 的 $j(h)=h$ → $j(\nu)=\nu$ 与 BA；§1 之外凡只引用“$Q_i(h)=h$”而无 $[\delta,h)$ 元素的部分，可随 `lead §2` 的论证一并过关（待核）。**注意：这不救任何要求逐点固定 $V_h$ 的 (c) 项。**
- **需要 $[\delta,h)\subseteq\operatorname{Fix}(j)$ / 逐点固定 $V_h$（(c)）**：上表绝大多数；尤其 T2、T4、T6、T13、T15、T17、T19、T23、T25、B4、B6、B10、B13、B16、B20、B22、B23 的直接句。
- **可改写为更弱假设（(d)）的典型**：把 $B\subset h$ 换成 $B\subset\operatorname{Fix}(j)\cap h$；把任意有限序数参数限到 $<\delta$；把 $\alpha\in I$ 限到 $<\delta$ 或 $j$-不动点；把“存在共同固定图”写成显式假设（CofinalityMerge §2 已经是这种写法，BoundedProfiles §1 已经避开逐点 $V_\xi$）。这些都会失去主张的“任意高参数”部分。
- **(e) 另账**：FixedHeightAudit §6（换更高固定点失去最小性）；OrbitCover §6 的转向量词缺口；以及 §3.4 列的其它独立未完成项。

---

## 3　最小重证集合（按依赖先后）

### 3.1　先补的共同前提（现在没有）

**CF（共同固定引理，暂名）——当前不存在，必须新增或替代。**

需要一个可以替代所有“充分晚的 $Q_i$ 固定 $h$ 及 $V_h$ 输入”的命题。审计 §3/§5/§6 与 ReinhardtBridge §4 给出的三条路线：

- **R1（强修复）**：证明**原来那个最小无界高度** $h$ 同时满足 $j(h)=h$ 且 $[\delta,h)\subseteq\operatorname{Fix}(j)$（或至少覆盖递归中需要的全部有限清单上的元素）。
  - 审计 §5 第 1 条、ReinhardtBridge §4 第 1 条。
  - 障碍：审计 §6 说明若改为“另外取一个更高的 $j$-固定点 $\beta>h$”，共同限制的最小性论证失效，需要**新的共同限制引理**。注意这与“证明原来的 $h$ 是 $j$-不动点”（lead §2）是两回事：前者会换高度，后者不换。
- **R2（逐次共同固定）**：不要求全 $[\delta,h)$ 固定，只要求“对每个实际用到的有限数据清单 $X$（含 $h$、反射高度、有限序数标记、有限 $B\subset h$、所涉秩层 $X_u$、定义参数等），存在某个初等 $p:V_\Gamma\to V_\Gamma$ 固定 $X$ 并逐点固定所需的小集合”。这本质上是把“充分晚的 $Q_i$”换成“对每个有限清单另选一张更高/更合适的图”，需要：
  - 对清单中的任意 $\alpha<h$，找到能固定它的 $p$（目前只有 $\alpha<\delta$ 或 $j$-不动的自动保证）；
  - 或证明这些 $\alpha$ 都可以取为 $j$-不动点（即参数规约）。
- **R3（限制参数到 $V_\delta$）**：把测试/递归的参数改到 $V_\delta$，不再需要固定 $h$、反射高度、$[\delta,h)$ 和一部分 $V_h$ 输入。审计 §3 说“当前递归必须固定 $h$、反射高度、秩图和一部分 $V_h$ 输入，不能直接这样改写”，所以这是**最重写**的路线；若成，则很多 (c) 项可转为 (d)。
- **R4（弱结论）**：把所有使用句改成“假设存在共同固定图 / 假设 $[\delta,h)\subseteq\operatorname{Fix}(j)$”，全篇结论变为条件句。这只是把缺口显式化，不是修复。

**优先核验**：lead §2 的 $j(h)=h$ 论证（若成立，CF 中的 (i) 部分全部消失，只剩 $[\delta,h)$ 及集合/秩层的 (iii)）；以及 $Q_i$ 的正确解释（§1.2）。这两个是“成本最低、影响面最大”的第一步。

### 3.2　直接依赖 CF 的引理（必须逐条补/改）

以下按“先决 → 后决”排列；`前置` 列写最低依赖。同一行可能由同一个 CF 实例统一解决，但文本引用必须改。

| 编号 | 必须补/改的对象 | 具体位置（直接句） | 前置 | 备注 |
|---|---|---|---|---|
| D0 | **CF**（新增/替代命题） | 无现有位置；替代所有“Q_i 固定 h/固定 $V_h$”句 | — | §3.1 的 R1/R2/R3 任一；**审计 §6 的换高度警示必须一并处理** |
| D1 | TestChain §5「见证确实存在」：$Z_m\ne\varnothing$ | L91（“充分晚的 $Q_i$ 固定 $h$……每个 $h$ 以下序数最终被固定……尾交论证”） | D0 | 若只证“每个 $E_l$ 含一个 $Q_i$ 不动点尾交”，仍需要每个 $\alpha<h$ 最终固定（$h=\bigcup_N\bigcap_{i\ge N}F_{Q_i}$），故仍是 **(c)**；这正是审计 §2 第 1 条。 |
| D2 | AdaptiveCover §3 可移动性引理 | L59（$Q_i$ ……“对 $h$ 以下各点最终固定……$E_l$ 包含不动点集尾交”） | D0、D1（尾交） | 还需固定 $R,a,B$ 各项（(iii)）；(d) 可把 $B$ 限到 $\operatorname{Fix}(j)\cap h$。 |
| D3 | FixedRanks §1 引理 1 | L30（Q_i 固定全部有限标记和 $R,h,\delta$） | D0 | 其结论 $\operatorname{otp}C(A)<\delta$ 是 D7–D8 与许多后续估计的源头。 |
| D4 | FixedRanks §4 定理 K | L115（Q_s 固定 $\tau$、定义参数及 $h,\delta,\alpha,i$） | D0、D3 | 可 (d) 限 $\alpha<\delta$ 或 $j$-不动点，但 K 的原陈述要全 $I$。 |
| D5 | FixedRanks §6 $\Theta(X_\alpha)<\delta$ | L146（固定 $\alpha,h$ 的 Q_i 固定 $X_\alpha$ 并逐点固定成员） | D0 | — |
| D6 | LimitOrder §3 定理 M、§5 推论 N | L61（Q_i 固定 $h,\delta$，定义 $N(\xi)$）；L121（$Q_{s'_n}$） | D0、D1 | $N$ 定义本身对 $h$ 需要 $Q_i(h)=h$，对 $\xi\ge\delta$ 需要 $\xi$ 的最终固定。 |
| D7 | RightMap §2 $\theta_B(A)<\delta$、定理 O | L42（“使用高处的 $Q_i$ 固定枚举”） | D0、D3 | 由引理 1 的 CF 版复用；但要固定 $C_B(A)$ 的枚举。 |
| D8 | RightMap §4 整列限制 | L105（$Q_i$ 固定 $u_0,h,\delta,A$） | D0、D3 | — |
| D9 | TestChain §6 短集逃逸 | L105（Q_i 固定所有参数和 $h$……逐点固定 $B$） | D0 | (d) 可把“参数”限到 $\delta$ 以下/不动点。 |
| D10 | TraceIdeal §5 引理 AE | L71（Q_i 固定 $\beta$、反射高度、全部有限序数参数） | D0 | 另有“反射高度/参数可任意”的 (iii)。 |
| D11 | MovingCells §1 的图族 $\mathcal P$ 非空 | L13（Q_i 固定 $R>\chi+\omega$ 及有限参数） | D0 | 需要固定 $\chi$、$\vec S$、$K$ 的定义参数；可 (d) 选这些为 $j$-不动点。 |
| D12 | FixedTests §1 引理 BH（FixedPar 候选非空） | L11、L39、L41（Q_i 固定 $R,a,\delta,h$；固定 $C_b$ 并逐点固定成员） | D0 | **这是 SeparatorLimits 全篇的上游**：BH 不修，BN/BO/BP 不能当作完成。 |
| D13 | AtomOracle §3 引理 AT | L47（Q_i 固定 $h,u$ 并逐点固定 $X_u$） | D0 | (d) 限 $u<\delta$ 或 $j$-不动点；但 AT 要服务 $u$ 遍及 $X_u$ 的所有秩层。 |
| D14 | BoundedProfiles §1 有界表计数 | L11（Q_i 固定 $h,u,\xi$） | D0 | 已显式**不要求**逐点固定 $V_\xi$，但仍要 $h,u,\xi$ 固定；这是可推广的弱型范式。 |
| D15 | CofinalityMerge §1 的 $j(h)=h$ | L9（“定义只用 $\delta$ 及纯集合语言，所以 $j(h)=h$”） | lead §2 的 $j(h)=h$（待核） | 这是 (b) 类断言；若 accepted，则本行及 $Q_i(h)=h$ 部分免修，但**不**免除下面 D16 的 $[\delta,h)$ 需求。 |
| D16 | CofinalityMerge §2 的逐点固定假设 | L27（对 $b<\delta$，Q_i 固定 $W_z,X_u$ 并逐点固定成员） | D0、D13 | 它已经是显式假设（可 (d) 条件化），但若要把 BB 用于真实对象，仍需证明该假设。 |
| D17 | UniversalTrace §2 的共用 Q_j | L61（固定有限个 $u,y$ 足以逐点固定 $W_{u,y}$） | D0、D13、D16 | 依赖 AT 与 BB。 |
| D18 | FixedTests §2 的 $C_b$ 固定与逐点固定 | L39–L41 | D0、D12 | 与 D12 同一引理实例。 |
| D19 | D1 的尾交“每个 $E_l$ 含一个不动点尾交” | 同上（TestChain §5；AdaptiveCover §3） | D0、D1 | 若改成“只固定测度一大集”需要重证；见 §3.5。 |

> 说明：D1–D19 中 D4–D11 多数是 D0 的实例；真正“不能从 D0 自动推出”的独立假设是 D12（任意标记/集合）、D13（任意秩层）、D14（任意 $\xi<h$）、D15（$j(h)=h$）、D16（$W_z,X_u$ 的逐点固定）与 D19（尾交形状）。这也解释了为什么审计同时点名 FixedRanks、CofinalityMerge、UniversalTrace 三处。

### 3.3　修好 D0 后自动恢复 / 只需复核的下游结论

以下不是“新的重证义务”，而是**验证它们引用的直接引理已修**即可；若 D0 只能给出受限版本，则这些也要相应改成条件句/弱化版：

1. TestChain §5 后半（T3）、§6 的其余（T4，若 D9 已修）。
2. AdaptiveCover §4–§6（T8–T9）、Branching 定理 B（A2）、Projection 定理 C（A4）、Marginal §2–§3（A8–A9）。
3. FixedRanks 定理 I、J、K 推论、§5（T14、T16）、§6 后续（T17）。
4. LimitOrder §3–§5（T19–T21）、RightMap §2–§5（T23–T26）。
5. OrbitCover 定理 Q–T（T27）→ RegularGaps（A12）→ TailCuts（A13）→ ClubCover（A14）。
6. LeastWidth（B1）→ TraceLimits（B2）→ TraceIdeal（B3，除 B4）→ IdealSplit（B5）→ TraceAtoms（B9）→ MovingCells §2–§7（B7）。
7. AtomOracle（B10–B11）→ AtomBranches（B12）→ BoundedProfiles（B13–B14）。
8. CofinalityMerge（B17）→ MatchedSuccessors（B18）→ ParentTrace（B19）。
9. FixedTests（B20–B21）→ UniversalTrace（B22）→ SeparatorLimits（B23–B24）。
10. 第 11、12 轮主结论（BB、BC、BF/BG、BH、BI、BJ、BK、BN、BO、BP）都按“前面已修”恢复；**目前它们只能视为条件推导**（README 第 13 轮“修复前……只能视为条件推导”）。

### 3.4　与本缺口无关、但仍需人判/未完成的点（不要混入重证集合）

这些是各文档自己标出的独立缺口（详见 §5.2），修好 D0 不会自动解决：

- **FixedRanks §5「缺口」**：定理 J/K 都没限制固定 $n,u_n$ 后 $w_n$ 的个数；需用“同一对 $d,e$ 同时实现无穷多步”。
- **RightMap §3 范围提醒**：只对有共同固定关系的有序对证了严格保序；没有证明 $\Phi$ 在全 $I_h$ 单调。
- **OrbitCover §6 的量词**：不能从固定 $k,d(\alpha)$ 推出固定 $d(\tau),d(a)$；“把这一项当成自动成立会使全局覆盖的论证失效”（L124）。
- **RegularGaps §5「尚未完成」**、**TraceLimits §5**、**TraceIdeal §6–§7**、**BoundedProfiles §4/§7**、**MatchedSuccessors §5**、**ParentTrace §4/§5**、**SeparatorLimits §6**：分别是新坐标的短覆盖、量词交换、分离集合的构造、求和表示等。
- **FixedHeightAudit §6**：换成更高的 $j$-固定点会失去最小性（这是“换高度”路线的独立障碍，不等同于 D15 的“原 $h$ 是 $j$-不动点”）。
- **ReinhardtBridge §3**：从“任意高处部分自嵌入来源”到“共同固定 $h$ 以下全部所需数据”仍需补；审计 §3 的三条路线没有一条完成。
- **读取 Lean 结论时**：抽象命题通过 ≠ 缺口被形式化或修复（M3）。

### 3.5　可改写的更弱假设（(d) 路线，档案）

- **参数限在 $<\delta$ / $\operatorname{Fix}(j)$**：
  - TestChain §6 的“$B$ 由有限序数参数与一个 $V_\delta$ 参数定义”：若把有限序数参数也限在 $\delta$ 以下（或 $j$-不动点），则 $Q_i$ 确实逐点固定 $B$，结论成立；但这只是弱版“短集逃逸”。
  - AdaptiveCover §5 的 $x\in V_\xi$（$\xi<h$）→ 若改为 $\xi<\delta$ 或 $\xi\in\operatorname{Fix}(j)$，可保留对应弱版定理 A。
  - FixedRanks §1 引理 1 的 $A,B$ 有限集，RightMap §2 的 $B$，TraceIdeal AE 的参数、FixedTests BH 的 $a$：同法。
  - AtomOracle AT 的 $u$：若 $u<\delta$ 或 $j$-不动点，结论成立（但 $u$ 遍历 $X_u$ 时不够）。
- **把“共同固定图存在”写成显式假设**：CofinalityMerge §2 已这样做；可仿此把 AdaptiveCover §3、FixedRanks 引理 1、FixedTests BH、AtomOracle AT 都条件化。代价：不再是“Reinhardt 假设下的定理”，而是条件命题。
- **只保留 $h$ 本身固定**：只修好 (i) 可救 CofinalityMerge §1 的 $\nu$、以及各证明中仅写“$Q_i$ 固定 $h$”的句子；**不救**任何出现 $B\subset h$、$\xi<h$、$\alpha\in I$ 任意、$X_u$ 逐点、反射高度等的地方。
- **改到 $V_\delta$**（审计 §3 第 3 条）：需要重写测试/递归（当前必须固定 $h$、反射高度、秩图和部分 $V_h$ 输入），属于 R3，不是小改；可能把大量 (c) 转成 (d)/新架构。

### 3.6　对 lead §3 设问的逐项回答：到底用到什么程度的固定

`work/00_lead_notes.md` §3 问：各证明到底用到“所有 $\alpha<h$ 最终固定”，还是只要“$\operatorname{Fix}(Q_i)\in E_l$ 式的测度一结论”？据本次逐句核对：

- **用到“所有 $\alpha<h$ 最终固定”（以尾交形式）**：TestChain §5 的尾交论证（D1/T2；它要 $h=\bigcup_N\bigcap_{i\ge N}F_{Q_i}\in$ 每个可数完备 $E_l$，因此需要每个 $\alpha<h$ 最终固定）；AdaptiveCover §3（D2/T6）同样以“每个可数完备 $E_l$ 包含一个不动点尾交”取得 $F_t\in E_l$。这两处**不是**单个 $Q_i$ 的“测度一不动点集”结论，而是“尾交属于 $E_l$”。
- **只用有限但任意的逐点固定（不是测度一）**：FixedRanks 引理 1 的有限 $A,B$（D3）、定理 K 的 $\tau,h,\alpha,i$ 与定义参数（D4）、§6 的 $\alpha,h$（D5）、RightMap §2 的 $A,B$（D7）、FixedTests BH 的任意有限标记与集合（D12）、AtomOracle AT 的 $u$（D13）、CofinalityMerge §2 的 $W_z,X_u$ 成员（D16）、UniversalTrace §2 的 $W_{u,y}$（D17）、TraceIdeal AE 的反射高度/有限参数（D10）、MovingCells 的 $R$ 与参数（D11）。这些证明都不使用测度，**测度一式的弱化不能自动救它们**。
- **只需固定个别有限参数、无需逐点 $V_\xi$** 的显式弱型：BoundedProfiles §1（D14；只固定 $h,u,\xi$，自己明确说“不能假设它逐点固定 $V_\xi$”）。这是全项目中最接近“弱化可行”的范例。
- **结论**：除 BoundedProfiles §1 这种已显式弱化的写法外，现有证明普遍需要“任意有限清单的逐点固定”；仅把目标改为“存在一张图使 $\operatorname{Fix}(Q_i)$ 测度一地属于某个 $E_l$”不足以覆盖 D1、D2、D3、D12、D13、D16 等。若要走测度一路线，需重新证明这些步骤（属 repair-low 的工作，而非本清单的“重证”）。

---

## 4　文本依赖图

### 4.1　节点分层

```
【层 0：不受本缺口影响】
  ZF(j)；κ, κ_i, δ=sup κ_i；j(δ)=δ
  TestChain §1–4（单图 V_κ）
  AdaptiveCover §2（最小无界高度 h>δ、h 封闭、d,e 存在）
  Fibre（定理 D）；SeedGap §1–2,§4（判据 E）
  SeedBlocks（单图 κ）；LocalWindow（定理 F）
  Marginal §1（引理 G）、§4（共同上界 P_i◁E_m）、§5–6 主不等式
  Projection §2–3；LimitOrder §1–2（定理 L）；TraceAtoms §1
  05_Lean 的 120 条抽象命题（抽象，不含 Q_i 固定性）

【层 1：本缺口（待补 CF）】
  Q_i 只自动固定 α<δ；h>δ；到 [δ,h) / V_h 的逐点固定未证
  (b) 候选：j(h)=h（lead §2 待核；CofinalityMerge §1 已直接用）

【层 2：直接使用（必须改引句或重证；见 §3.2）】
  TestChain §5（D1）、§6（D9）
  AdaptiveCover §3（D2）
  FixedRanks 引理1（D3）、定理K（D4）、§6（D5）
  LimitOrder 定理M、N（D6）
  RightMap §2（D7）、§4（D8）
  TraceIdeal 引理AE（D10）
  MovingCells §1（D11）
  FixedTests BH（D12）
  AtomOracle AT（D13）
  BoundedProfiles §1（D14）
  CofinalityMerge §1（D15）、§2（D16）
  UniversalTrace §2（D17）

【层 3：传递（若层 2 修好则自动恢复；否则同受影响）】
  AdaptiveCover §4–6 → Branching B → Projection C
  FixedRanks I,J → RightMap O,P → OrbitCover Q–T
  Marginal §2–3（定理 H）→ RegularGaps → TailCuts → ClubCover
  LeastWidth → TraceLimits → TraceIdeal → IdealSplit → TraceAtoms / MovingCells
  AtomOracle 其余 → AtomBranches → BoundedProfiles
  CofinalityMerge BB → MatchedSuccessors BC → ParentTrace BF/BG
  FixedTests BI → UniversalTrace BJ/BK → SeparatorLimits BL–BP
  第 11–12 轮最终结论（条件性）
```

### 4.2　关键依赖链（文本形式）

```
TestChain §5（D1）
   ├─ AdaptiveCover §3（D2）──┬─ AdaptiveCover §4–6（T8–T9）
   │                          ├─ Branching B（A2）── Projection C（A4）
   │                          └─ Marginal §2–3（A8–A9；定理 H）
   ├─ FixedRanks §2 定理 I（依赖 T2 的 Z_m 非空）
   └─ LimitOrder §3（T19，另依赖 Q_i 固定 h）── §5 推论 N（T21）
          
FixedRanks 引理1（D3）
   ├─ FixedRanks 定理 J（T14）
   ├─ FixedRanks 定理 K（D4）── 推论（T16）
   ├─ FixedRanks §6（D5）
   └─ RightMap §2 定理 O（D7/T23）── RightMap §3 定理 P（T24）
                                            └─ OrbitCover Q–T（T27）
                                                   ├─ RegularGaps V,W（A12）
                                                   │      └─ TailCuts X（A13）
                                                   │             └─ ClubCover Y（A14）
                                                   └─ LeastWidth（B1）
                                                          └─ TraceLimits（B2）
                                                                 └─ TraceIdeal（B3；B4 另直接）
                                                                        ├─ IdealSplit（B5）
                                                                        ├─ TraceAtoms（B9）
                                                                        └─ MovingCells（B6/B7）
AtomOracle AT（D13）──┬─ AtomOracle AS/AU（B11）
                      ├─ AtomBranches（B12）
                      ├─ BoundedProfiles（B13/B14）
                      └─ CofinalityMerge §2（D16）── BB（B17）
                                                       └─ MatchedSuccessors BC（B18）
                                                              └─ ParentTrace BF/BG（B19）
FixedTests BH（D12）──┬─ FixedTests BI（B21）
                      ├─ UniversalTrace BJ/BK（B22）
                      └─ SeparatorLimits BL（B23）── BM/BN/BO/BP（B24）
```

### 4.3　按轮次的依赖（文字版）

- **第 2 轮**：TestChain §1–4 是地基（a）；§5 是“每个有限初段有见证”的总闸（D1）；§6 独立用 D0。
- **第 3 轮**：AdaptiveCover §2 是地基（a）；§3 可移动性（D2）是“定理 A 的证明/§4–6”的总闸；Branching B、Projection C、Marginal §2–3 都依赖它或其后的定理 A。
- **第 4 轮**：Fibre、SeedGap、LocalWindow、Marginal §1/§4 不依赖本缺口（a）；Marginal §5–6 的“仍足以完成第三轮避开/分类删除”一句传递；Marginal §2–3 依赖第 3 轮。
- **第 5 轮**：FixedRanks 引理 1（D3）→ 定理 I、J（T14）、K（D4）、§6（D5）；LimitOrder 定理 M/N（D6）依赖 D0 与 TestChain §5。
- **第 6 轮**：RightMap §2 的 $\theta_B$（D7）用 D3；定理 O、P（T23–T24）传递；§4、§5（D8/T26）用 Q_i；OrbitCover §1–5 全部传递自第 6 轮及第 5 轮；§6 另有量词缺口（e）。
- **第 7 轮**：RegularGaps 依赖 OrbitCover 定理 T、Marginal H、RightMap（A12）；TailCuts、ClubCover 依次传递。
- **第 8 轮**：LeastWidth §1 的“全族正”明确用**第三轮定理 A + 第四轮定理 H**（B1）；此后 TraceLimits、TraceIdeal 全部架在这一上；TraceIdeal 的 AE 另有直接 Q_i（B4）。
- **第 9 轮**：IdealSplit、MovingCells、TraceAtoms 建立于第 8 轮的 $\mathcal J$、$\chi$、$A(v)$ 之上；MovingCells §1 另有直接 Q_i 固定 $R$（D11）。
- **第 10 轮**：AtomOracle 引理 AT（D13）是原子分支的计数枢纽；AtomBranches、BoundedProfiles 传递自它。
- **第 11 轮**：CofinalityMerge §1 直接断言 $j(h)=h$（D15）；§2 的“共同逐点固定”假设（D16）承接 AT；BB、BC、BF/BG 依次传递。
- **第 12 轮**：FixedTests BH（D12）把 FixedPar 建在 Q_i 上；BI、BJ、BK、BL–BP 依次传递；SeparatorLimits 的 BN/BO/BP 是当前“最终形态”，但上游是 BH/BL。
- **第 13 轮**：FixedHeightAudit、ReinhardtBridge 是审计（元）；README 第 13 轮明确“修复前……只能视为条件推导”。
- **Lean**：只做抽象逻辑检查（M3）；任何轮次的 Lean 文件通过都不等于该轮集合论/嵌入/计数部分被验证。

---

## 5　文档自列的“不能直接使用 / 不要过度解释”

### 5.1　与高度缺口直接相关（最关键）

| 来源 | 原句/意思（概引） |
|---|---|
| [PROJECT_MAP §6](../PROJECT_MAP.md) | 不能使用“充分晚的高次限制固定所有 $V_h$ 中的序数”；不能把正规理想分支当成已经推出矛盾；不能以为不同右秩自动存在可定义的求和表示。 |
| [HANDOFF](../HANDOFF.md) “不要重复的错误路线” | “不要把‘临界点趋近 $\delta$’当成‘固定所有 $h$ 以下序数’”；不要把右秩严格递增当成存在求和表示；不要把逐个 $V_\xi$ 截段有见证当成存在一对嵌入同时匹配全部截段；不要把 Berkeley 型局部结论未经复核写成 Reinhardt 的结论；不要声称已证明 $\mathsf{ZF}(j)$ 不一致。 |
| [FixedHeightAudit §2](../04_审计/FixedHeightAudit.md) | 上述四个受影响步骤（有限测试非空、§3 固定 $h$/低秩/有限参数、第五轮及后续逐点固定 $V_h$ 输入、第十二轮对所有 $V_h$ 截段与低参数取共同固定图）。 |
| FixedHeightAudit §4 | 修复前以下“不能作为完成的推导”：TestChain §5 的有限初段见证；AdaptiveCover §3 可移动性；FixedRanks/CofinalityMerge/UniversalTrace 依赖逐点固定 $V_h$ 的计数。并说最小无界高度本身可能成立但不能替代“同一高次限制最终固定 $h$”。 |
| FixedHeightAudit §3 | “要得到‘所有 $\alpha<h$ 最终固定’，还需 $h\le\delta$ 或 $[\delta,h)\subseteq\operatorname{Fix}(j)$”；当前两条现成路线（$\delta$ 以下参数、临界点任意高的嵌入）都不直接可用。 |
| FixedHeightAudit §6 | 把 $h$ 换成更高 $j$-固定点不是自动修复；需要新的共同限制引理；“先找无界高度，再取其上方的 $j$ 固定点”尚缺这一步。 |
| [ReinhardtBridge §2–§3](../04_审计/ReinhardtBridge.md) | $Q_i$ 只保证 $\alpha<\delta$；TestChain §5 写的“充分晚的 $Q_i$ 固定 $h$”目前未证；“部分自嵌入来源 $\Rightarrow$ 共同固定 $h$ 以下全部所需数据”仍需补证。 |
| [README 第 13 轮](../README.md) | 第 3–4 条：缺口影响有限测试非空、可移动性引理、后续逐点固定计数；修复前第 11、12 轮正规理想和统一比较结果只能视为条件推导；换更高 $j$ 固定点也失去最小性、需新共同限制引理。 |
| [STATUS §2–§3](../STATUS.md) | 同样列出四处受影响结论；并说“不是只差最后一两步，而是卡在一个根基性引理上”。 |
| [HANDOFF](../HANDOFF.md)、[STATUS §3](../STATUS.md) | Lean 只验证 120 条抽象命题（对象是任意抽象类型），不验证 ZF 模型、类嵌入存在、HOD 计数、超滤子秩定义或 $Q_i$ 对 $h$ 的固定性。 |

### 5.2　各文档自己列出的其它“不能过度解释/未完成”（按来源）

- **[TestChain §6](../01_主线/TestChain.md)（L107）**：“仅知 $\langle u_n\rangle$ 是集合、可数，或可用整张 $e$ 定义，都没有给出这样的覆盖”；“单靠可数性和有限段实现，不能完成反证”。
- **[AdaptiveCover §1](../01_主线/AdaptiveCover.md)（L22）**：“这里给首个种子增加了编码，不能自动对上一轮任意固定的两张图宣称 (1)。”；**§6**：“本段不主张存在 $V$ 的统一真值谓词。”；**§1** 还提醒量词顺序：“若在 $\vec E$ 之后选择参数，单个常值规则就可以猜对 $u_0$。”
- **[Fibre §3](../01_主线/Fibre.md)（L26）**：定理 D 只刻画所写的整个后继集合，“并未把它等同于第三轮真实序列的后继集合”；**§4（L79）**：“这组二重超滤子一般没有被证明来自原来的同一个 $e$。”
- **[SeedGap §5](../01_主线/SeedGap.md)（L99）**：“第 3、4 节并没有证明原族任何一个指定前缀有如此多的不可恢复后继”；“在原始递归中不能任意添加这些坐标。”
- **[FixedRanks §3](../01_主线/FixedRanks.md)（L83）**：“并未断言图固定函数 $q$”；**§4（L117）**：“$K$ 只对序数输出作枚举，避开了（不可良序化）问题”；**§6（L148–155）**：未给出超滤子本身的良序，不能把“小的可满射序数界”解释成“能用少于 $\delta$ 个序号列出全部对象”；**§5（L135）**：“缺口”。
- **[LimitOrder §3](../01_主线/LimitOrder.md)（L81）**：“$I$ 使用外部的 $j$。它不一定能由纯集合语言和序数参数定义。定理没有断言全部 $w_n$ 最终避开 $A$。”**§4（L102）**：“尚待解决”；**§5（L130）**：“不能把第二行的界直接换成 $V_\delta$……更不能从两行推出同一条序列对所有规则在 $V_h$ 范围内均最终避开。”
- **[RightMap §3](../01_主线/RightMap.md)（L88）**：“没有证明 $\Phi$ 在整个 $I_h$ 上单调”；“没有从 $F_t\in D_y$ 直接推出 $p(D_y)=D_y$”。
- **[OrbitCover §1](../01_主线/OrbitCover.md)（L42）**：“没有断言任意轨道按序数大小递增”；**§5（L106）**：“对每条真实序列分别取 $\sup_i w_i$ 作额外端点，不具备要求的统一性”；**§6（L124）**：“把这一项当成自动成立会使全局覆盖的论证失效。”
- **[Branching §4–§5](../03_辅助/Branching.md)（L49、L53）**：“不能从稠密性推出任一方是余稀的”；“仅证明任一节点有许多延伸，两条路都走不通”；“宽分支本身不保证不存在统一预测器”。
- **[Projection §2](../03_辅助/Projection.md)（L48）**：“当前没有证明这两点，尤其不能把左投影自动倒转。”
- **[Marginal §3](../03_辅助/Marginal.md)（L62）**：“不能因此在删除时直接把所有满足……的序列排除”；**§6（L111）**：“单纯压缩整个比较区间、只记右投影或只记它的公共投影，均不足以使上面的候选集合足够小。”
- **[LocalWindow §4](../03_辅助/LocalWindow.md)（L84）**：“它并未证明 $I(v)$ 自身很大，甚至没有保证 $I(v)$ 非空。”
- **[RegularGaps §5](../03_辅助/RegularGaps.md)（L98）**：“没有证明这些候选集的 HOD 大小上界。”
- **[TailCuts §4–§5](../03_辅助/TailCuts.md)（L81、L92）**：“这个结论没有保证选出的序列最终留在同一块……也没有构造一条对所有 $g$ 同时适用的序列”；“不能去掉避开条件”；“还缺对跨越情形的控制，以及对留在正则基数内的新坐标的统一上界。”
- **[ClubCover §2–§4](../03_辅助/ClubCover.md)（L52、L69、L77）**：“不从 HOD 内的正则性推出 $a_\infty<\lambda$”；“即使 $\operatorname{cf}^V\lambda>\omega$，也没有证明 $S$ 在 $V$ 中遇到所有非 HOD 的闭无界集”；“未能覆盖全部真实序列”；“对每个 $K$ 有不同的漏网序列”与“固定一条序列同时通过所有 $K$”不可交换。
- **[LeastWidth §1](../02_覆盖与正规理想分支/LeastWidth.md)（L15）**：“这个论证没有把单次命中规则自动升级为无穷次命中规则。”（“只证明正子族中的成员”的限定另见 [TraceLimits §3](../02_覆盖与正规理想分支/TraceLimits.md) L73：“没有证明全族的每条序列都在其中”。）
- **[TraceLimits §5](../02_覆盖与正规理想分支/TraceLimits.md)（L94）**：不能把 $A$ 自身当作规则初始参数逐条加入；**§4（L88）**：“只要第一种情形出现在某个正子族上，就不能仅靠 HOD 内的正则性排除它。”
- **[TraceIdeal §4](../02_覆盖与正规理想分支/TraceIdeal.md)（L63）**：“没有证明该理想是极大理想、饱和理想或可给出良基超幂的理想。”**§5（L71）**：“没有从基数不超过 $|\beta|$ 直接推出序型不超过 $\beta$。”**§6（L82）**：当前精确缺口；**§7（L97）**：“没有排除这种切换。”
- **[IdealSplit §1](../02_覆盖与正规理想分支/IdealSplit.md)（L29）**：“定理 AG 本身没有分割 $\chi$ 上的正集。”**§3（L73）**：“没有据此选出一整列同时相容的见证。”
- **[MovingCells §1](../02_覆盖与正规理想分支/MovingCells.md)（L21）**：固定 $\vec S$ 不等于每个分量固定；**§4（L83）**：未声称这些点在 $\mathcal J$ 意义下为正；**§5（L104）**：“这条充分条件针对同一张图，不能针对每条序列另选图”；**§6（L110）**：“真正依赖 $\mathcal J$ 正性的部分……会在这里遗漏关键前提。”
- **[TraceAtoms §4–§5](../02_覆盖与正规理想分支/TraceAtoms.md)（L60、L64）**：“没有证明某条指定无穷枝上的各个见证能合并为同一条序列”；“不能把 HOD 中的正规测度当成 $V$ 中的测度。”
- **[AtomOracle §3、§5](../02_覆盖与正规理想分支/AtomOracle.md)（L51、L79）**：“不能直接代入原序列的无穷多个递增秩”；“超滤子参数必须来自预先说明的少数秩层……不在结论内。”
- **[AtomBranches §3、§5](../02_覆盖与正规理想分支/AtomBranches.md)（L78、L115）**：“不能直接倒推”；“没有断言 $\chi$ 个表项能共用同一个测度一集合。”
- **[BoundedProfiles §4、§6、§7](../02_覆盖与正规理想分支/BoundedProfiles.md)（L81、L95、L123）**：“不能交换的量词”；“没有证明 $\operatorname{cf}^V h\ge\delta$。”；§6 的整张低限制编码条件。
- **[CofinalityMerge §1、§5](../02_覆盖与正规理想分支/CofinalityMerge.md)（L17、L75）**：“没有证明任意给定递减非空族都有非空交”；不能把 BB 改写成“各层表相同的两个指标其完整表相同”。
- **[MatchedSuccessors §5](../02_覆盖与正规理想分支/MatchedSuccessors.md)（L88）**：“尚不能把 $\exists\mathfrak w'$ 移到 $\forall\xi<h$ 之前。”
- **[ParentTrace §4–§5](../02_覆盖与正规理想分支/ParentTrace.md)（L69、L84）**：两个不同超滤子对真子代数给相同答案本身不矛盾；“没有排除任意函数投影或任意超滤子求和比较。”
- **[FixedTests §1、§3](../02_覆盖与正规理想分支/FixedTests.md)（L5、L57）**：“固定性均指纯集合语言的初等自嵌入，不给它们增加类谓词 $j$”；“不要求 $C_i$ 中的各个关系是 HOD 元素。”
- **[UniversalTrace §3](../02_覆盖与正规理想分支/UniversalTrace.md)（L82）**：“匹配两张图的结论仍是对每个截段存在见证，未把它们合并为一对图。”
- **[SeparatorLimits §5–§6](../02_覆盖与正规理想分支/SeparatorLimits.md)（L126、L138、L140）**：“不得对所有 $A$ 擅取测度一交”；“不同的比较秩不保证存在这两者之间的求和表示”；“当前没有把这一充分条件当成已证结论”。
- **[FixedHeightAudit §1](../04_审计/FixedHeightAudit.md)、[ReinhardtBridge §1–§3](../04_审计/ReinhardtBridge.md)**：固定点高度只给“任意高的部分自嵌入来源”，不给“共同固定 $h$ 以下全部数据”；$Q_i$ 的 $\alpha>\delta$ 行为没有保证。

### 5.3　证据范围 / 形式化（防止把 Lean 当已证）

- README 第一轮：上游仓库 39 个模块在 Lean 4.33.1 通过编译/声明/`leanchecker --fresh Verify`；不改上游源码；“下文第 3 节是依赖仓库纸面引理的推导，尚未在 Lean 中形式化”。
- README 各轮末尾与 [HANDOFF L49](../HANDOFF.md)：各轮 Lean 文件是**抽象条件命题**，只核查逻辑推论；集合论计数、反射、HOD、超滤子秩、类嵌入存在性等均为纸面推导。
- `AdaptiveCover.lean` 头注（L4–5）与 `FixedRanks.lean` 头注（L4–5）都写：“Conditional logical checks only. Ordinals, elementary maps, satisfaction, the rank protection lemma and the two-map construction are external.”
- 因此：**Lean 通过不覆盖 $Q_i$ 对 $h$ 的固定性，也不覆盖本清单 (c) 类任何一步的集合论前提。**

---

## 6　结论与建议的优先次序

1. **先校正文本**：按 lead §1–§2（待 audit-q 复核）把 $Q_i(\alpha)=j^{i+1}(\alpha)$ 改成 $Q_i=j^i(j)\restriction V_\Gamma$ 的正确解释，并核验“$j(h)=h$”的一阶可定义性论证。若成立：**(b) 类（CofinalityMerge §1 及所有仅需 $Q_i(h)=h$ 的地方）立即得救**；FixedHeightAudit §3 “除非另证 $j(h)=h$” 的那半句可补。**但这不是全部修复**。
2. **真正的剩余缺口**：$[\delta,h)$ 中非 $j$-不动点以及“逐点固定 $V_h$ 输入/任意有限序数标记/秩层”的 (c) 类。必须新增 **CF（共同固定引理）**，或在 R1（原 $h$ 同时为固定点且 $[\delta,h)$ 固定）/ R2（逐清单共同固定）/ R3（参数限制到 $V_\delta$ 重写测试）中选一条。审计 §6 的“换更高固定点”不是自动修复，必须单列。
3. **直接重证清单按 §3.2 的 D1–D19 执行**（其中 D1、D2、D3、D12、D13、D14、D15、D16 是独立枢纽）。修好这些之后，§3.3 列出的第 3–12 轮下游结论可恢复为（相对项目的）完成推导；在此之前它们**只能作为条件推导**。
4. **保留下来的不受影响部分**：TestChain §1–§4、AdaptiveCover §2、Fibre、SeedGap §1–2/§4、SeedBlocks、LocalWindow、Marginal §1/§4/§5–§6 主不等式、Projection §2–§3、LimitOrder §1–§2、TraceAtoms §1，以及 05_Lean 的抽象命题（仅抽象）。这些可以作为下一步工作的稳固地基。
5. **不要把下列当作已证**：任何形式的“$Q_i$ 固定所有 $V_h$ 序数”；“正规理想分支已推出矛盾”；“不同右秩自动有求和表示”；“换一个更高的 $j$ 固定点就自动修复共同限制”；“Lean 通过代表集合论部分已验证”；以及“$\mathsf{ZF}(j)$ 已矛盾”。
6. **（e）项另排**：审计 §6 的换高度障碍、OrbitCover §6 的量词、FixedRanks §5、RegularGaps §5、TraceLimits/TraceIdeal 的未完成、BoundedProfiles §4/§7、MatchedSuccessors §5、ParentTrace §4–§5、SeparatorLimits §6 等，修好 CF 后仍存在，需要各自处理；不要把“修好了高度缺口”误写成“反证完成了”。

---

### 附：本文件引用到的关键文件

- [FixedHeightAudit](../04_审计/FixedHeightAudit.md)（§1–§6，L1–89）
- [ReinhardtBridge](../04_审计/ReinhardtBridge.md)（§1–§4，L1–78）
- [README](../README.md)（第 13 轮进展，L5–13；各轮末）
- [TestChain](../01_主线/TestChain.md)（§1–§6，L1–116）
- [AdaptiveCover](../01_主线/AdaptiveCover.md)（§一–§六，L1–109）
- [FixedRanks](../01_主线/FixedRanks.md)（§1–§6，L1–156）
- [LimitOrder](../01_主线/LimitOrder.md)（§1–§5，L1–131）
- [RightMap](../01_主线/RightMap.md)（§1–§5，L1–125）
- [OrbitCover](../01_主线/OrbitCover.md)（§1–§6，L1–124）
- [CofinalityMerge](../02_覆盖与正规理想分支/CofinalityMerge.md)（§1–§5，L1–78）
- [UniversalTrace](../02_覆盖与正规理想分支/UniversalTrace.md)（§1–§3，L1–84）
- [FixedTests](../02_覆盖与正规理想分支/FixedTests.md)（§1–§4，L1–63）
- [SeparatorLimits](../02_覆盖与正规理想分支/SeparatorLimits.md)（§1–§6，L1–140）
- [work/00_lead_notes.md](00_lead_notes.md)（§1–§2，L12–38；待 audit-q 复核）
