# 子任务 R：第十七轮逐行深审（`CofinalPrediction.md` + `MarkedBounds.md`）

审计角色：DeepSeek 侧翼子代理 `ds-r-round17`
任务书：`work/23_deepseek_round3_tasks.md` §一、§二.R
被审文件：`01_主线/CofinalPrediction.md`（111 行）、`01_主线/MarkedBounds.md`（107 行）
上游参照（只读）：`ConeEscape.md`、`RankCones.md`、`SeedClosure.md`、`Fibre.md`、`RightMap.md`、`AdaptiveCover.md`、`TestChain.md`、`Branching.md`、`NoMarkedBound.md`、`HighTableEscape.md`、`STATUS.md`

---

## 0　元信息（纪律与边界）

- **skill 目录检查**：本会话 `<available_skills>` 共 20 项（`diagnose-windows-sandbox-acl`、`dsh-doc`、`game-client-to-server-reverse`、`kiant-hoi4-*`（11 项）、`minimax-h3-local-pipeline`、`nms-base-build`、`office`/`office-docx`/`office-pptx`/`office-xlsx`、`ppt-master`）。**无任何一项与 ZF 集合论纸面审计匹配**，故未加载任何 skill；会话内可用 MCP（blender / comfyui / davinci / godot / kiant_hoi4 / minecraft / quark / reaper / browser）与本任务无关，未调用。按任务书直接用 `read`/`grep` 与纸面推导。
- **任务板**：`team_task_get task-23` 得 rev 1；`claim` 返回 `stale ... current revision is 2`；按 rev 2 再 `claim` 返回 `not ready to claim`，`team_task_list` 显示 task-23 已是 `in_progress`、`owner = ds-r-round17`（即本代理，任务已预置并已占位）。本报告写完后以 rev 2 执行 `complete`。
- **只读承诺**：未修改 `STATUS.md`、`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/` 任何文件；未新建任何 Lean 文件；唯一写入为 `work/ds_R_round17_audit.md`。
- **禁撞车承诺**：本报告**不**涉及第十九轮开放缺口（最小 HOD 基数 $\alpha>h$ 的"$\alpha$ 在 HOD 内正则 / $\operatorname{cf}^{\mathrm{HOD}}\alpha\le h$"两情形），全文对 $\alpha$ 一字未提。
- **结论边界**：本报告只核"给定上游前提下的条件蕴含链"。**既不主张 $\mathsf{ZF}(j)$ 已被证伪，也不主张其相容**；所有"绿/黄"都是"该节写作在我们的核对下成立/需补丁"，不是对项目整体终局的判断。

---

## 1　结论总览

| 文件 | 节（行） | 命题 | 判定 | 一句话 |
|---|---|---|---|---|
| `CofinalPrediction` | §1 L11–16 | $D$ 有向；$\mu\ge\lambda$ | **黄（表述）** | 结论真，但"$\mu\ge\lambda$"的写法**跳掉了 $|P|^{\rm HOD}\ge|P|^V$ 这一行**（$P$ 为 OD 集不可省） |
| `CofinalPrediction` | §1 L26–31 | $\mathcal J$ 为集合上一阶条件；$\mathcal X\notin\mathcal J$ | **绿** | 正确承接 `ConeEscape` (5) 与 §9 的低标记加强 |
| `CofinalPrediction` | §2 L35–39 | 合并定理（$\mu$ 个一致 OD 小族） | **黄（表述）** | 结论真、无选择；但"一致 OD 族"未定义、标签替换需 $T\in\mathrm{HOD}$、合并规则的 OD 性依赖 $r\mapsto$ 首码可定义 |
| `CofinalPrediction` | §3 L48–63 | (2) 大分叉 + 删一小族 | **绿** | 两处（删除格的并、短枚举规则）都成立 |
| `CofinalPrediction` | §4 L65–77 | 有界可数样本判据 (3) | **绿** | 三处要素（$\operatorname{cf}^Vh>\omega$、码 $<h$、$v\in V_h$）都成立 |
| `CofinalPrediction` | §5 L79–99 | 可数保留定理 (4) | **绿** | 无 DC、无隐藏可数选择；删小族与正性闭合 |
| `CofinalPrediction` | §5 L94–99 | "对原问题的二分" | **绿（第二支已空）** | 第二支被第十八轮 `NoMarkedBound` (1) 排除，见 §2 |
| `CofinalPrediction` | §6 L101–105 | 有限超滤子打包、不可打包任意列 | **绿** | 打包靠 $A_t$ 的有限元组封闭 + $\le_*$ 单调 |
| `CofinalPrediction` | §7 L107–111 | $\ell_\Phi$ 分层 | **绿（R18 后只取有限值）** | 第一支（$\ell=\omega$）已被排除 |
| `MarkedBounds` | §1 L11–15 | $\mathfrak b$ 存在、$\omega\le\mathfrak b\le|P|^V$、$V$ 中正则基数 | **绿** | 取最小序数无选择 |
| `MarkedBounds` | §1 L17–23 | $\delta$-定义、$j(\mathfrak b)=\mathfrak b$、三分、严格递增改写 | **绿** | 固定点分析闭合 |
| `MarkedBounds` | §1 L25 | $\mathfrak b\le\mathfrak b_{\rm H}$；$\operatorname{cf}^V(\mathfrak b_{\rm H})=\omega\Rightarrow\mathfrak b=\omega$ | **绿** | 绝对性与外部共尾子列正确 |
| `MarkedBounds` | §2 L29–34 | 覆盖引理（$\alpha<\min(\mathfrak b,\nu)$） | **绿**（依赖 $\nu>\omega$） | $\nu>\omega$ 未在本节写出，属跨节隐含 |
| `MarkedBounds` | §2 L36–42 | 三条推出 $\mathfrak b=\omega$ 的充分条件 | **黄（表述）** | bullet 1–2 静默用 $\nu>\omega$；bullet 3 的 $|h^\omega|^{\rm HOD}=h$ **成立** |
| `MarkedBounds` | §3 L46–67 | $M$ 二分、$B^*$、$\delta\le\operatorname{otp}Y_{s,\gamma}<h$ | **绿（条件性）** | 现在 $M=\varnothing$，第二支空；条件链本身正确 |
| `MarkedBounds` | §4 L71–80 | 有界分支的额外必要条件 | **绿（条件性，现空）** | 依赖 `TestChain` §5 全交为空；结论正确但已无真值内容 |
| `MarkedBounds` | §5 L84 | 反证目标 | **绿（第一句空）** | $\mathfrak b=\omega$ 已证 |
| `MarkedBounds` | §6 L88–106 | 低参数覆盖等价式 (5)、附加条件 | **绿** | (5) 正确且被 `HighTableEscape` §4 使用；附加条件仍属假设（原文已声明） |

**红灯 0 条；黄灯 4 条（全部为"补一句"级别，无一条改变任何被用结论的真值）；其余逐行绿。**

---

## 2　状态分流（第十八轮之后）

### 2.1 已被第十八轮排除或取代

| 位置 | 原文 | 十八轮后的状态 |
|---|---|---|
| `CofinalPrediction` L3（头注） | "第十八轮的[低标记空交](NoMarkedBound.md)已排除 §5 中真实父秩历史有共同上界的情形，并证明 §7 的分层函数只取有限值。对一般有界样本的证明不变。" | **准确**。见下两行 |
| `CofinalPrediction` §5 L94–99 第二支 | "2. 存在这样的上界。固定该记录的**全部父秩及右秩序列**后，留下的见证格在共尾命中意义下仍正。" | **已空**。`NoMarkedBound` (1)（L16）：$\forall s\in I\,\exists N\,\forall x\in I\,\forall n\ge N\,\Phi^n(x)\notin L_s$。取 $x=u_0$ 得 $u_n=\Phi^n(u_0)\notin C^+(s)$ 对充分大 $n$，故任何记录的真实父秩历史都没有 $\le_*$ 上界。§5 第一支（无上界）对每条记录成立 |
| `CofinalPrediction` §7 L109 第一支 | "若某个 $t$ 使此值为 $\omega$，因为 $z_n\preceq z_{n+1}$，就有整个轨道的共同上界。" | **已空**。同 (1)，$\ell_\Phi(t)$ 处处有限 |
| `MarkedBounds` L3（头注） | "第十八轮已用[逐项重算标记](NoMarkedBound.md)证明 $\mathfrak b=\omega$，§3 中的 $M$ 为空。高源短表逃逸在额外高度条件下还排除了 §6 的短覆盖。" | **准确**。$M$ 空见 `NoMarkedBound` L65："前一篇 §3 的有界分支 $M$ 为空，任何一条可用记录都在无界分支" |
| `MarkedBounds` §3 L52–67 第二支 | "若 $M$ 正……"整段 | **空**（$M=\varnothing$）。其中的三段推理（覆盖 $M$、$|P\times h|^{\rm HOD}=\mu$、$\delta\le\operatorname{otp}Y<h$）仍作为**条件句**成立 |
| `MarkedBounds` §4 全节 | "在第二支中，不存在任何 $B^*$ 中的记录……" | **空**（$B^*\subseteq M=\varnothing$）。这一段的条件推理未被检查出漏洞，但已无真值内容 |
| `MarkedBounds` §5 L84 第一句 | "若 $\mathfrak b>\omega$，则 §3 的第二支对每个 OD 正族都成立。" | **前件假**（$\mathfrak b=\omega$ 已证）。第二句"若 $\mathfrak b=\omega$……"才是现行情形，仍正确 |
| `MarkedBounds` §6 L101–106 | "在这个附加条件下……于是有两种可能。" | **被高源结论绕开**（`HighTableEscape` L92："不必采用[低标记上界 §6]的附加覆盖数假设"）。附加条件本身仍**未建立**（原文 L106 已自述） |

### 2.2 依然有效、且本审计重点严审的部分

1. `CofinalPrediction` **§1（定义与 $\mu\ge\lambda$）**、**§2（合并定理）**、**§3（(2) 与删一小族）**、**§4（判据 (3)）**、**§5 的 (4)**、**§6**：`STATUS.md` L37–38、L42 明确列为存活；第 18 轮 §4、第 19 轮的外部可数列讨论都建立在"有界 $\Rightarrow$ 短表覆盖 $\Rightarrow$ 在 $\mathrm{OD}(V_h)$"这类接口上。
2. `MarkedBounds` **§6 的等价式 (5)**：被 `HighTableEscape` §4 L55 直接引用（"由[低参数覆盖等价式](MarkedBounds.md)，该列、原父秩列、原右秩列各自都不属于 $\mathrm{OD}(V_h)$"）。
3. `MarkedBounds` **§1 的一般事实**（$\mathfrak b$ 是 $V$ 中正则基数、$j(\mathfrak b)=\mathfrak b$、$\mathfrak b\le\mathfrak b_{\rm H}$ 等）：陈述仍真，只是主结论 $\mathfrak b=\omega$ 已被独立证明。
4. `MarkedBounds` **§2 的覆盖引理**（$\alpha<\min(\mathfrak b,\nu)$）与三条充分条件：条件蕴含仍真，但因 $\mathfrak b=\omega$ 已证而成为"结论先行"的旁注。

---

## 3　`CofinalPrediction.md` 逐节（含精确命题、量词、最易错环节）

### 3.1 §1（L9–31）

**精确命题（量词照原文）**

- L11–16：取 `ConeEscape` §§8–9 的固定底 $a\in P$，
  $$D=\{t\in P:a\le_*t\},\quad \mu=|P|^{\rm HOD},\quad \lambda=(h^+)^{\rm HOD},$$
  "任意有限个 $P$ 元素在 $D$ 中有共同上界，且可要求严格超过指定的有限组 $P$ 中的序数"；并断言 $\mu\ge\lambda$。
- L26–31："称 $B$ 小，若存在同一个 OD 规则 $G$ 使
  $$\forall b\in B\ \forall x\in D\ \exists t\in D\quad x\le_*t\ \land\ f_b(t)\in L_G(t).\tag{1}$$
  记小族系为 $\mathcal J$……$\mathcal X\notin\mathcal J$。若 $B$ 不小，则称正。"

**判定：$\mathcal J$ 一阶性、$\mathcal X\notin\mathcal J$ 为绿；$\mu\ge\lambda$ 为黄（表述级）。**

**已核对的最易错环节**

1. **$\mu\ge\lambda$ 的推导链是否闭合**。原文 L16 只引"该篇 §3 的截面构造及[定理 D §2](Fibre.md)，尾段超滤子的商序型超过 $\lambda$，全部截面推前仍有所有序数值良序商"。实际链条是：
   - `RankCones` §1 固定种子引理给定 $z\ge h$，存在延伸 $e$ 使 $D=U^e_z\in\mathcal W^\infty$ 且 $D$ 含全部尾段（`RankCones` L17–23、L51 的"两个因子都非主"段）。
   - `Fibre` 定理 D（L18–26）：$[q]_D\mapsto W_q\mapsto\rho_h(W_q)$ 是 $o(D)$ 到 $\mathcal R(D)$ 的双射、且严格保序映入 $o(D)$、像共尾，故 $\operatorname{otp}\{\rho_h(W_q):q\in h^h\}=o(D)$；L45–56（§2）给出 $D$ 含全部尾段时 $\lambda<o(D)$。
   - 每个 $W_q=(g_q)_*D$ 仍属 $\mathcal W^\infty$：对任意 $\eta$，拉回给出 $\eta^h/W_q\cong\eta^h/D$ 的保序同构（定理 D 证明 L30 已写出 $h^h$ 情形，逐字对任意 $\eta$ 有效），故 $\eta^h/W_q$ 良序。于是 $\{\rho_h(W_q)\}\subseteq P$。
   - 于是 $|P|^V\ge o(D)>\lambda$。
   - **原文漏掉的一步**：$\mu=|P|^{\rm HOD}$。由 $P$ 是 OD 集（$P=I\cap\rho_h[\mathcal W^\infty]$，$h,\delta$ 为序数、$\le_*$ 由 $h,\delta$ 定义，见 `MarkedBounds` L7 自述"$P$ 是 OD 序数集"），$|P|^{\rm HOD}\ge|P|^V$（HOD 中的双射同时是 $V$ 中的双射），故 $\mu\ge o(D)>\lambda$。**这一步原文完全没写**，只把两个引理并置；按字面读，从 $|P|^V>\lambda$ 推不出 $|P|^{\rm HOD}>\lambda$（内模型基数可比外部基数大，方向恰好相反）。结论真，但该行需要补。
   - 另一小点：L16 的"该篇"指 `RankCones`，而它 §3 只给"$P$ 的序型至少为 $h$……在两个宇宙中基数都大于 $\delta$"（L63），**不足以**给 $\lambda$；真正给 $\lambda$ 的是 `Fibre` §2。原文后半句已正确指明来源，属引用指代含混（补丁 Y1）。
2. **$D$ 有向且可严格增长**。$t\mapsto\rho_h(D\otimes W)$ 的乘积引理（`RankCones` §2 L34–51）给两两共同上界，且 $t>\max(a,x)$；$\le_*$ 的传递性由 `SeedClosure` §1 L23（$u'\in C^+(u)\Rightarrow C^+(u')\subseteq C^+(u)$）保证；"严格超过指定有限组序数"靠 `RankCones` §3 L57"以 $a\in P$ 为底的上锥在 $H$ 中无界"。"取最小"之处全部是序数最小（$P\subseteq\mathrm{Ord}$），无选择。
3. **$\mathcal J$ 的一阶性与 $\mathcal X\notin\mathcal J$**。
   - 一阶性：一个 OD 规则以 $(\tau,\text{公式号},\text{有限序数元组})$ 为码，码按最大序数—长度—字典序排成每个初段为集合的良序（`Branching` §1 L17）；"存在覆盖 $B$ 的 OD 规则"是集合上的一阶条件，故 $\mathcal J\subseteq\mathcal P(\mathcal X)$ 由分离得到。
   - $\mathcal X\notin\mathcal J$：取 `ConeEscape` (5) 的见证记录 $b=(\Phi,\vec E,\mathcal D)$（首秩 $a$，故 $b\in\mathcal X$）。若 $\mathcal X\in\mathcal J$ 以规则 $G$ 为证，取 $x=a\in D$（$a\le_*a$），得 $t\in D$ 使 $a\le_*t$ 且 $f_b(t)=\Phi(t)\in L_G(t)=\{G(t,A,v)\}$，与 `ConeEscape` (5)（$G(t,A,v)\downarrow\Rightarrow G(t,A,v)\ne\Phi(t)$）矛盾。**注意 (5) 的量化域是 $t\in\uparrow a$（无标记）**，这里需要 §9 的低标记提升 $a\le_*t$：`ConeEscape` L158 明确"若 $a\preceq^+t$，将见证此事的一组低标记加入 §3 的 $B$，求最小临界点时始终保留它们"，且 L160 声明"此处只断言逃逸和保留结论"。承接正确（低标记版的论证细节属子任务 Q 范围，本审计只核引用是否到位——到位）。

**依赖清单（是否用选择）**：`AdaptiveCover` §2（$h$ 的存在与封闭，纯 ZF 归谬，不用选择）→ `RankCones` §§1–3（替代取共同界、无选择）→ `Fibre` 定理 D §2（在 HOD 内用 AC，合法：HOD$\models$ZFC；未对 $V$ 用 AC）→ `SeedClosure` §1（规范编码单射，无选择）→ `ConeEscape` §§8–9。**无 AC/DC**。

---

### 3.2 §2 合并定理（L33–39）

**精确命题**

> 令 $B_r\subseteq\mathcal X$，$r\in P$，为一致 OD 族。若每个 $B_r$ 小，则 $\bigcup_r B_r$ 小。允许把标签集换成在 HOD 中大小至多 $\mu$ 的任意序数集。特别地 $\mathcal J$ 是真理想，且对这个范围内的一致定义并封闭。

**判定：结论绿；写法黄（3 处隐含）。**

**已核对的最易错环节**

1. **"对每个 $r$ 取首个有效 OD 预测器代码"是否无选择**。是。有效码集合
   $$\{(r,c):c\ \text{是覆盖}\ B_r\ \text{的 OD 规则码}\}$$
   是"给定族"（OD 均匀定义）+ 序数 $r$ 的一阶条件；码集按最大序数—长度—字典序为**每个初段皆集合的良序**（`Branching` §1 L17），故对固定 $r$ 取最小码。函数 $r\mapsto c_r$ 由 $r$ 唯一决定，不需要选择。**但**：这一步能定义出 $c_r$，靠的是"$B_r$ 关于 $r$ 一致 OD"，原文只说"一致 OD 族"而**未给定义**；实际需要"存在一条固定公式 $\varphi$ 与固定序数参数使 $b\in B_r\Leftrightarrow\varphi(b,r)$"。缺了这一条，$r\mapsto c_r$ 未必可定义，合并规则也就不 OD（补丁 Y2）。
2. **合并规则的 $L_{G^*}(t)$ 是否恰当地放大到包含各 $L_{G_r}(t)$**。$G^*$ 的输入记 $v\in V_h$，内部解包为 $(v_1,v_2)$；令 $r=\operatorname{dec}(t,v_1)$（要求 $v_1$ 是 $C^+(t)$ 中某点的低码），若 $r\in P$ 且 $B_r$ 小则运行 $c_r$ 所码规则于 $(t,A,v_2)$，否则填 0。于是对 $r\in C^+(t)\cap P$ 与 $A\in A_t$、$v_2\in V_h$ 有 $G^*(t,A,(v_1,v_2))=G_r(t,A,v_2)$，即
   $$L_{G^*}(t)\supseteq\bigcup_{r\in C^+(t)\cap P}L_{G_r}(t).$$
   对 $b\in B_r$ 与 $x\in D$：取 $u\in D$ 共同上界 $x,r$（§1 有向），由 (1) 得 $t\ge_*u$ 与 $A\in A_t,v_2$ 使 $G_r(t,A,v_2)=f_b(t)$；此时 $r\le_*t$ 故 $r\in C^+(t)$，故 $f_b(t)\in L_{G^*}(t)$。**打包无漏项**：低输入要带的是"读出 $r$ 的低码"和"内层 $v_2$"两项，都是 $V_h$ 元素（$h$ 极限，$V_h$ 对配对封闭）；**参数 $A$ 不需要打包**，直接原样传递到同一 $A\in A_t$；**$c_r$ 不作输入**，由 $r$ 内部计算，所以不受"码可能 $\ge h$"影响。这一条是原文 L37"把读出代码后所需的低输入一起打包，参数 $A$ 原样传递"的准确含义，核对通过。
3. **$\mathcal J$ 为真理想及"对 $\mu$ 个一致定义并封闭"**。有限并（L39："并行两条已给规则"）只需输入打标签，不需要两族可定义，正确；$\emptyset$ 小、向下封闭显然；$\mathcal X\notin\mathcal J$ 由 §1。但 L39 自述"**它没有证明 $\mathcal J$ 在 $V$ 中对任意 $\mu$ 个小族的并封闭**"——警示正确，且本审计确认：§2 的合并要求标签的可定义编号，任意 $\mu$ 个（非 OD 编号）小族的并**未**被证明。
4. **标签替换**。L35"允许把标签集换成在 HOD 中大小至多 $\mu$ 的任意序数集"：需要 $T\in\mathrm{HOD}$（否则"$|T|^{\rm HOD}$"无定义），再取 HOD 中 $T$ 与 $P$ 之间的注射（由 $|P|^{\rm HOD}=\mu$），且取 $\mathrm{HOD}$ 的最小编号即可保持定义是 OD 的。**原文未写 $T\in\mathrm{HOD}$**（补丁 Y3）。L37"$\mathrm{HOD}$ 中的编号可把其他标签集转回 $P$"即指此。

**依赖**：§1（小/正、$\mathcal X\notin\mathcal J$）、`Branching` §1（码良序）、`SeedClosure` §1（$\operatorname{dec}(t,\cdot)$ 一致编码）、`ConeEscape` §8（$A_t$ 定义与单调）。**无 AC/DC**（HOD 内的良序编号是 HOD 的定理，且因 $T\in\mathrm{HOD}$ 属于集合层面，不属 $V$ 的选择）。

---

### 3.3 §3（L48–63）

**精确命题**

- (2)：存在 $x\in D$ 使 $\forall t\in D\ (t\ge_*x\Rightarrow \operatorname{otp}S_B(t)\ge\lambda)$，其中 $S_B(t)=\{y\in P:B_{t,y}\ \text{正}\}$，$B$ 为 OD 正族。
- 同时："可从 $B$ 中一次删去一个小族，余下每条记录在**所有** $t\in D$ 处选的答案都属于 $S_B(t)$。"

**判定：绿。**

**已核对的最易错环节**

1. **删除格之并是小族**。格 $B_{t,y}=\{b\in B:f_b(t)=y\}$ 关于 $(t,y)$ 均匀 OD（$f_b$ 由 $b$ 给出）；"小"是 (1) 的一阶条件（见 3.1 第 3 点），故"$B_{t,y}$ 小"关于 $(t,y)$ 一阶。用 §2 合并：标签集 $\{(t,y)\in D\times P:B_{t,y}\text{ 小}\}$ 是 OD 子集，由 $|D|^{\rm HOD}=|P|^{\rm HOD}=\mu$（`RankCones` §3 L59–63 的 $|P\cap\uparrow a|^{\rm HOD}=|P|^{\rm HOD}$，且 $D\supseteq P\cap\uparrow a$）得 $|D\times P|^{\rm HOD}=\mu^2=\mu$（HOD 内 AC 乘法）。故并小。**这里"非小格以空集占位"的写法成立**（$\emptyset$ 小，替换后仍是均匀 OD 族）。
2. **短枚举规则是单一 OD 规则且量词次序正确**。反设坏位置集 $Z=\{t\in D:\operatorname{otp}S_B(t)<\lambda\}$ 在 $D$ 中共尾。对 $t\in Z$，因 $\operatorname{otp}S_B(t)<\lambda=(h^+)^{\rm HOD}$ 且 $S_B(t)$ 为 OD 序数集（故 $S_B(t)\in\mathrm{HOD}$，其序型在 HOD 内计算且绝对），HOD 中有满射 $h\twoheadrightarrow \operatorname{otp}S_B(t)$（取 HOD 最小编号即 OD），复合 $S_B(t)$ 的递增枚举得 OD 部分满射 $h\twoheadrightarrow S_B(t)$。定义 $G(t,A,\xi)$ 为该满射在 $\xi<h$ 处的值（仅当 $t\in Z$），$A\in A_t$ 忽略。于是对 $b$ 余族与任意 $x\in D$：取坏位置 $t\ge_*x$，则 $f_b(t)\in S_B(t)$ 即存在 $\xi<h$ 使 $G(t,A,\xi)=f_b(t)$，故 $f_b(t)\in L_G(t)$，得余族小，矛盾。$G$ 是单一 OD 规则（参数：$B$、$h,\delta$），低输入只需序数 $\xi<h\in V_h$；**量词次序**只有 $\forall x\exists t$（依赖 $x$），没有换成 $\exists t\forall x$。规则对 $A$ 全部忽略，故 $L_G(t)$ 与 $A_t$ 的非空性无关（$A_t\ni\delta$ 必非空）。
3. **"非共尾就给出 (2)"**。$D$ 有向（§1 L16），坏位置不共尾即存在 $x\in D$ 使 $\forall t\in D\ (t\ge_*x\Rightarrow t\notin Z)$，即 (2)。

**依赖**：§1、§2、`SeedClosure` §1（$\operatorname{dec}$）、HOD 内 AC（只用于 HOD 内部的满射编号）。**无 $V$ 上选择**。

---

### 3.4 §4 判据 (3)（L65–77）

**精确命题**

对 $r=\langle(x_i,y_i):i<\omega\rangle\in(P^2)^\omega$：$r$ 有界（$\exists s\in P\ \forall i\ x_i,y_i\le_*s$）当且仅当
$$\exists s\in P\ \exists v\in V_h\quad r=\big\langle(\operatorname{dec}(s,v(i,0)),\operatorname{dec}(s,v(i,1))):i<\omega\big\rangle.\tag{3}$$

**判定：绿。**

**已核对的最易错环节**

1. **$v\in V_h$ 是否真的成立（关键）**。正向：每项在 $\operatorname{dec}(s,\cdot)$ 下的最小码 $<h$（`SeedClosure` §1 L29：$\widehat C_B$ 的序型 $<\delta$，附位置后按有限 $B$ 的 $<h$ 规范编码，整条单射由 $h,\delta,u$ 定义）。因 $\operatorname{cf}^Vh>\omega$，可数个码有共同严格界 $\gamma<h$；则 $v$ 作为 $\{(i,j,\xi_{i,j})\}$ 的值域有界于 $\gamma$，$\operatorname{rank}(v)<\gamma+\omega<h$（$h$ 为极限基数），故 $v\in V_h$。**原文 L73 已把这条理由写出**（"共尾度界由 $d[h]\subseteq h<d(h)$ 对可数共尾列取像得到"）。核对：若 $\operatorname{cf}^Vh=\omega$ 取共尾 $\langle h_n\rangle$，则由 $d$ 初等且 $d(h_n)\in d[h]\subseteq h$ 得 $d(h)=\sup_nd(h_n)\le h$，与 $d(h)=k>h$ 矛盾。✓
2. **"最小码"是否真的唯一且 $<h$**。`SeedClosure` §1 的单射给每点唯一码；"最小"指最小可用（$\le h$ 的有限 $B$ 编码）+ 集合内位置，两者都由 $h,\delta,s$ 定义，无需选择。✓
3. **反向**。若 $r=\langle(\operatorname{dec}(s,v(i,0)),\operatorname{dec}(s,v(i,1)))\rangle$ 且 $v\in V_h$，则每个坐标 $\in C^+(s)$ 即 $\le_*s$（$\operatorname{dec}$ 的值域 $\subseteq C^+(s)$）。✓
4. **共尾度界是否被误用**。这里用的 $\operatorname{cf}^Vh>\omega$ 是上游已证事实：`CofinalityMerge` §1 L15"$d(h)>h$ 而 $d[h]\subseteq h$，因此 $\nu\ge\operatorname{crit}(d)$……特别地 $\nu>\omega$"（该行在第二轮审计中被记为"需补 $\operatorname{crit}(d)>\omega$ 一句"，见 `ds_P_round10_11_audit.md` L259；补后仍成立）。§4 自己另给了一行证明，自足。✓

**依赖**：`SeedClosure` §1、`AdaptiveCover` §3（$d(h)>h,d[h]\subseteq h$）、`CofinalityMerge` §1（或本文 L73 的一行证明）。**无 AC/DC**；$v$ 由穷举/替代得到（不是"选一列"）。

**"是否暗含 DC 或隐式编码了可数个标记"的回答**：不含 DC。$v\in V_h$ 的确"装下了可数个码"，但这在 ZF 中合法：$V_h$ 是集合，包含值域有界的可数函数；关键是 $\operatorname{cf}^Vh>\omega$ 使可数多码有**单一**界 $\gamma<h$。该 $v$ 由给定的 $r$ 经替代/分离构造（每个坐标取唯一最小码，再取 $v=\{(i,j,\xi_{i,j})\}$），不是逐项挑选一列元素。§5 使用 (3) 时也是"解包"而非"挑选"。

---

### 3.5 §5 可数保留定理 (4) 与二分（L79–99）

**精确命题 (4)**

存在 OD 正子族 $B'\subseteq B$，$B\setminus B'$ 小，且
$$b\in B',\ T(r,b),\ r\text{ 有界}\ \Longrightarrow\ B_r\text{ 正},\qquad B_r=\{b\in B:T(r,b)\}\ (\text{从原 }B\text{ 定义}).\tag{4}$$

**判定：绿。**

**已核对的最易错环节**

1. **"按 $r$ 统一取首个命中 $B_r$ 的 OD 规则代码"是无选择且是 OD 函数**。设 $\Delta$ 为"有界且 $B_r$ 小的 $r$ 的 $B_r$ 之并"所成族。对每个这样的 $r$，取最小码 $c_r$（码良序见 `Branching` §1）。因 $T$ 与 $B$ 均为固定参数，$r\mapsto c_r$ 是一阶可定义函数（无选择）。**关键点**：$c_r$ 不进入低输入——$G^*$ 由 $t$ 与低码 $v_1$ 算出 $r$，再内部算出 $c_r$，于是 $G^*$ 仍是单条 OD 规则（参数 $B,T,h,\delta$）。这一步是整节的支点，核对通过。
2. **合成规则确实共尾命中 $\Delta$（正性闭合）**。取 $b\in B_r$（$r$ 有界、$B_r$ 小）与任意 $x\in D$：设 $s\in P$ 界住 $r$，取 $u\in D$ 共同上界 $x,s$（注意 $B$ 的记录首秩为 $a$，故 $u\ge_*a$，在 $D$ 内可直接取）；由 $B_r$ 小得 $t\ge_*u$ 与 $A\in A_t,v_2\in V_h$ 使 $G_{c_r}(t,A,v_2)=f_b(t)$。因 $t\ge_*u\ge_*s$ 且 $r$ 各坐标 $\in C^+(s)\subseteq C^+(t)$（`SeedClosure` §1 L23 的传递性），(3) 以 $t$ 为界给出 $v_1\in V_h$ 使 $r=\langle(\operatorname{dec}(t,v_1(i,0)),\operatorname{dec}(t,v_1(i,1)))\rangle$。令 $v=(v_1,v_2)\in V_h$，则 $G^*(t,A,v)=G_{c_r}(t,A,v_2)=f_b(t)$。故 $b$ 被 $G^*$ 共尾命中，$\Delta$ 小。✓
3. **$B'$ 正、$B'\subseteq B$ 仍 OD**。$\Delta$ 为 OD 集（$r$ 上有界与小性皆一阶），$B'=B\setminus\Delta$ 为 OD；若 $B'$ 小则 $B\subseteq B'\cup\Delta$ 小（有限并），与 $B$ 正矛盾；故 $B'$ 正。**(4) 的蕴含**：若 $b\in B'$ 且 $T(r,b)$ 且 $r$ 有界而 $B_r$ 小，则 $b\in B_r\subseteq\Delta=B\setminus B'$，矛盾。✓ 逻辑链闭合，**没有对"同时正"作任何声称**（原文 L88 已声明"没有声称所有 $B'_r$ 同时正"）。
4. **相对参数那块是否偷换小族系**。L92 说"对单个有界 $r$，定义小族时允许规则使用 $r$ 本身，不改变小族系"。核对：若某规则 $G(\cdot;r)$（以 $r$ 与有限序数参数定义）覆盖 $B\subseteq\mathcal X$，则对任意 $x\in D$ 取 $u$ 与 $r$ 的界 $s$ 的共同上界，由 (3) 用 $t\ge_*u$ 的低码解出 $r$，再模拟 $G$——得到一条**不带参数 $r$** 的 OD 规则 $G'$ 覆盖 $B$（$t$ 到 $u$ 之间填 0）。反向显然。故两小族系相同。于是"$B_r$ 正"（OD 意义）与"$B_r$ 相对 $r$ 也正"一致，§2–§3 可在 $B_r$ 上以 $r$ 为参数重跑。✓

**二分（L94–99）的判定**：绿，但**第二支现空**。第一支（无共同 $\le_*$ 上界）由 `NoMarkedBound` (1) 对每条记录成立；这正是 `STATUS.md` L42"真实秩历史的共同上界分支已排除"的内容。第二支中"固定该记录的全部父秩及右秩序列后……至少 $\lambda$ 序型的答案各自保留正性"这句本身在 (4)+§3 下成立，但现在没有记录落入该支。

**依赖**：§2、§3、§4 的 (3)、`SeedClosure` §1、`Branching` §1、`NoMarkedBound` (1)（仅用于状态判定，不作为 (4) 的前提）。**无 AC/DC**。

---

### 3.6 §6（L101–105）

**精确命题**：可给定 $A_0\in\mathcal A_s$ 作样本额外参数，在所有 $t\ge_*s$ 上 $A_0$ 与规则所需 $A\in\mathcal A_t$ 打包；§5 可同时处理有限个实际超滤子与有界可数序数样本。

**判定：绿。**

- 打包成立：$A_0\in\mathcal A_s$、$s\le_*t\Rightarrow A_0\in\mathcal A_t$（`ConeEscape` §8 L127"若 $x\preceq t$ 则 $\mathcal A_x\subseteq\mathcal A_t$"的低标记版，`CofinalPrediction` L20"$t\le_*u$ 蕴涵 $\mathcal A_t\subseteq\mathcal A_u$"已声明）；$(A_0,A)\in\mathcal A_t$ 由 $\mathcal A_t$ 的成员定义（存在有限标记 $B$ 固定之）对有限并合并标记、$V_R$ 对配对封闭得。✓
- 有限个真实右超滤子：每个 $D_j\in\mathcal W^\infty$ 有 $\rho_h(D_j)\in P$，取有限共同上界 $s\in P$；由 `ConeEscape` §8 L127"$\rho_h(D)\in C(t)\Rightarrow D\in\mathcal A_t$"（低标记版同理由合并标记）得 $D_j\in\mathcal A_s$。✓
- 不可打包任意列：若 $\vec E\in\mathcal A_s$，取固定 $s$ 与相应有限标记的图 $p$；$p$ 固定 $\vec E$（整列）故逐项固定 $E_n$，从而 $F_p\in E_n$ 对一切 $n$（固定超滤子的对角论证），与 `TestChain` §5/`RightMap` §5 的**全交为空**矛盾。✓ 故 (4) 保留"整列秩"时仍须区别"实际超滤子列"。**无 AC**。

---

### 3.7 §7（L107–111）

**判定：绿（R18 后只取有限值）。**

- $\ell_\Phi(t)=\sup\{n<\omega:z_n\le_*t\}$，$z_0=h,z_{n+1}=\Phi(z_n)$；取空上确界为 0。$h$ 被基础图固定（`AdaptiveCover` §2；$h$ 由 $\delta$ 一阶定义）。
- 第一支（$\ell=\omega$）：$z_n\le_*t$ 全部成立，即整个轨道的共同 $\le_*$ 上界。**已由 `NoMarkedBound` (1) 排除**（取 $x=h$：充分大 $n$ 时 $z_n\notin C^+(t)$）。
- 第二支：$\ell$ 在 $P$ 上单调（$\le_*$ 传递）、无界（$\ell(z_n)\ge n-1$，因 $z_i\preceq z_j$ 对 $i<j$，`RightMap` §5 L115–117）；$\ell(\Phi(t))\ge\ell(t)+1$ 由定理 P：$z_m\in\widehat C_B(\{t\})$ 对某有限 $B$ 时 $\Phi(z_m)\in\widehat C_B(\{\Phi(t)\})$，即 $z_{m+1}\le_*\Phi(t)$（定理 P 的 $\widehat C$ 版本；`RightMap` L82–85 的证明只用到 $p\in\mathcal P_B(\Phi[A])$ 固定参数，对 $\widehat C$ 同样有效）。✓

**依赖**：定理 P、`NoMarkedBound` (1)。**无 AC**。

---

## 4　`MarkedBounds.md` 逐节

### 4.1 §1 最短无界列长度（L9–25）

**精确命题**

- $\mathfrak b=\min\{\theta:\exists f:\theta\to P\ \forall s\in P\ \exists\beta<\theta\ f(\beta)\nleq_*s\}$（"有无界 $P$ 序列的最小序数长度"），存在，且 $\omega\le\mathfrak b\le|P|^V$。
- $\mathfrak b$ 是 $V$ 中的正则基数。
- $\mathfrak b$ 由 $\delta$ 一阶定义，$j(\mathfrak b)=\mathfrak b$，且 $\mathfrak b=\omega$ 或 $\omega<\mathfrak b<\kappa$ 或 $\mathfrak b>\delta$。
- 给定最短无界列可改成 $\le_*$ 递增、乃至严格 $\le_*$ 增长的无界列（后者需固定任一可用 $\Phi$）。
- $\mathfrak b\le\mathfrak b_{\rm H}$；$\operatorname{cf}^V(\mathfrak b_{\rm H})=\omega\Rightarrow\mathfrak b=\omega$。

**判定：全绿。**

**已核对的最易错环节**

1. **存在性**。若没有无界 $P$ 列，则把 $P$ 按序数递增枚举（$P$ 是序数集，无需选择）得序列 $e$；$e$ 有上界 $t\in P$ 即 $P\subseteq C^+(t)$。但 $|C^+(t)|^{\rm HOD}\le h$（`SeedClosure` §1 L25、L29 的注射由 $h,\delta,t$ 定义，$t\in P\subseteq\mathrm{HOD}$），与 $\mu\ge\lambda>h$ 矛盾（$\lambda=(h^+)^{\rm HOD}>h$）。✓
2. **上界 $\omega\le\mathfrak b\le|P|^V$**。有限序列有共同 $\le_*$ 上界（§1 L16 有向 + $\le_*$ 传递），故 $\mathfrak b\ge\omega$。取 $P$ 与 $|P|^V$ 的双射并枚举，若无界则该长度已足够，故 $\mathfrak b\le|P|^V$。**两者都没用选择**：$P$ 是序数集，$|P|^V$ 是它的基数（良序基数比较不需要 AC）。
3. **正则性**。先证是基数：若有双射 $\theta\leftrightarrow\mathfrak b$ 且 $\theta<\mathfrak b$，复合给出长度 $\theta$ 的无界列，违背最小性。再证 $\operatorname{cf}(\mathfrak b)=\mathfrak b$：反设共尾 $c:\rho\to\mathfrak b$、$\rho<\mathfrak b$。对 $\xi<\rho$ 令 $g(\xi)=\min\{t\in P:\forall\beta<c(\xi),\ f(\beta)\le_*t\}$（非空因 $c(\xi)<\mathfrak b$；最小序数，无选择）。$g:\rho\to P$ 因 $\rho<\mathfrak b$ 有界于某 $t^*$。任 $\beta<\mathfrak b$ 有 $\beta<c(\xi)$ 某 $\xi$，故 $f(\beta)\le_*g(\xi)\le_*t^*$，矛盾。**"全部取最小序数"真的无选择**：所有最小都是在非空序数集（$P\subseteq\mathrm{Ord}$ 的子集；码集）中取最小。✓
4. **$j(\mathfrak b)=\mathfrak b$**。$\mathfrak b$ 的公式只含参数 $\delta$（$P$ 与 $\le_*$ 由 $h,\delta$ 一阶定义；$h$ 由 $\delta$ 一阶定义，`AdaptiveCover` §2 的 $H$ 归谬；该点已由子任务 I 核对，`STATUS.md` L75）。$j(\delta)=\delta$（$\delta=\sup_n j^n(\kappa)$）。$j$ 初等且公式唯一确定 $\mathfrak b$，故 $j(\mathfrak b)=\mathfrak b$。**"一阶"不能换成含类谓词 $j$**——原文只说 $h$ 由 $\delta$ 定义（纯集合语言），正是这一点使 $j(h)=h$（子任务 I 已核）。✓
5. **三分**。$j$-不动点在 $\delta$ 以下恰为 $<\kappa$：若 $\kappa_n\le\alpha<\kappa_{n+1}$，则 $j(\alpha)\ge j(\kappa_n)=\kappa_{n+1}>\alpha$；故 $[\kappa,\delta)$ 无不动点。$\delta$ 自身不动但 $\operatorname{cf}^V\delta=\omega$ 故非正则，$\mathfrak b$ 正则故 $\mathfrak b\ne\delta$。结合 $\mathfrak b\ge\omega$ 得三分。✓（$\omega<\mathfrak b<\kappa$ 这一格只是"$<\kappa$ 且 $>\omega$"，不主张任何进一步限制。）
6. **严格递增改写**。归纳：$g(0)$ 取界住 $\{f(0)\}$ 的最小元；$g(\alpha+1)$ 取界住 $\{f(\beta):\beta\le\alpha+1\}\cup\{g(\beta):\beta\le\alpha\}\cup\{\Phi(g(\alpha))\}$ 的最小元；极限步同。每步集合大小 $<𝔟$ 故有界（用 $\mathfrak b$ 的定义，非选择）；"严格"由定理 O：若 $g(\alpha+1)\le_*g(\alpha)$ 则 $\Phi(g(\alpha))\le_*g(\alpha)$，与 $\Phi(t)\notin C^+(t)$ 矛盾；$\Phi[P]\subseteq P$ 由 `ConeEscape` §1（$M$ 的值域 $\subseteq P$）与 $P\subseteq I$。固定一个可用 $\Phi$ 是存在性取一个，不需要选择。✓
7. **$\mathfrak b\le\mathfrak b_{\rm H}$ 与共尾度**。$\le_*$ 作为集合属于 HOD（OD 定义），HOD 的"无界"与 $V$ 的"无界"对同一 $P$ 绝对（$P\in\mathrm{HOD}$，$\forall t\in P$ 有界量化于 HOD 的元素）；故 HOD 的无界列是 $V$ 的无界列，$\mathfrak b\le\mathfrak b_{\rm H}$。若 $\operatorname{cf}^V(\mathfrak b_{\rm H})=\omega$：在 HOD 内"按前段方法"取长度 $\mathfrak b_{\rm H}$ 的非严格递增无界列（该递归在 HOD 内可执行，因为 $\mathfrak b_{\rm H}$ 的定义即"最短"，每个 $<\mathfrak b_{\rm H}$ 长的段有界），再取外部共尾子列 $\omega\to\mathfrak b_{\rm H}$ 复合，得 $V$ 中长度 $\omega$ 的无界列，故 $\mathfrak b\le\omega$ 即 $\omega$。✓

**依赖**：`AdaptiveCover` §2、`SeedClosure` §1、`RankCones` §§1–3、定理 O/P、`ConeEscape` §1。**无 AC/DC**（HOD 内用 AC 属 HOD 的定理）

---

### 4.2 §2 无需选择公理的覆盖检验（L27–42）

**精确命题**

- 覆盖引理：$\nu=\operatorname{cf}^Vh$；若 $\alpha<\min(\mathfrak b,\nu)$，则每个 $f:\alpha\to P$ 的值域含于某个 OD 的 $Y_{s,\gamma}=P\cap\{\operatorname{dec}(s,i):i<\gamma,\operatorname{dec}(s,i)\downarrow\}$（$\operatorname{otp}Y_{s,\gamma}<h$，且 $Y_{s,\gamma}$ 自身有 $\le_*$ 上界 $s$）。
- 三条充分条件（L38–40）：(i) $V$ 中存在可数 $P$ 列不被序型 $<h$ 的 OD 序数集覆盖；(ii) HOD 有正则基数 $\theta$，$h<\theta\le\mu$，$\operatorname{cf}^V\theta=\omega$；(iii) HOD 内 $\mu^{\aleph_0}>\mu$。

**判定：覆盖引理绿；三条充分条件为黄（bullet 1–2 静默用 $\nu>\omega$）；bullet 3 的 $|h^\omega|^{\rm HOD}=h$ 绿。**

**已核对的最易错环节**

1. **覆盖引理**。$\alpha<\mathfrak b$ 给 $s\in P$ 界住 $f$；$\alpha<\nu=\operatorname{cf}^Vh$ 给 $|\alpha|<\nu$（$\nu$ 正则基数），故最小码集 $\{\xi_\beta:\beta<\alpha\}\subseteq h$ 有严格界 $\gamma<h$；于是 $\operatorname{ran}f\subseteq Y_{s,\gamma}$。$Y_{s,\gamma}$ 的序型 $\le\gamma<h$（$|\gamma|<\nu\le h$），$Y$ 由序数 $s,\gamma,h,\delta$ 定义故 OD；$Y$ 有上界 $s$。✓
2. **bullet 1–2 的静默前提**。反设 $\mathfrak b>\omega$ 时要用到 $\alpha=\omega<\min(\mathfrak b,\nu)$，即**必须** $\nu>\omega$；原文只在 bullet 3 的证明里写了"$\nu>\omega$ 使每条可数列有界"，bullet 1、2 未提。$\nu>\omega$ 本身是上游已证的（`CofinalityMerge` §1 L15；`ProfileTests` §4 亦用；`CofinalPrediction` L73 自己给了一行证明）。**补一句引用即可**（补丁 Y4）。
3. **bullet 1**。若存在这样的可数 $P$ 列而 $\mathfrak b>\omega$ 且 $\nu>\omega$，则由覆盖引理（$\alpha=\omega$）它被某个 $Y_{s,\gamma}$ 覆盖，矛盾。$\nu>\omega$ 后成立。✓
4. **bullet 2**。$\theta$ HOD 正则、$h<\theta\le\mu$；取 HOD 中注射 $\theta\to P$（由 $|P|^{\rm HOD}=\mu\ge\theta$）；取 $V$ 中共尾 $c:\omega\to\theta$（存在，非选择）。若 $\mathfrak b>\omega$：$f=e\circ c$ 被 $Y$ 覆盖（$Y$ OD，$|Y|^{\rm HOD}=\operatorname{otp}Y<h$），则 $e^{-1}[Y]\in\mathrm{HOD}$，$|e^{-1}[Y]|^{\rm HOD}<h<\theta$，而 $\theta$ 在 HOD 内正则故 $e^{-1}[Y]$ 在 $\theta$ 内有界，与 $c$ 共尾矛盾。✓
5. **bullet 3 的 $|h^\omega|^{\rm HOD}=h$（重点）**。
   - HOD$\models$ZFC（内模型），$h$ 是 $V$ 的基数故也是 HOD 的基数（`Fibre` §2 L50 已给"$h$ 是 $V$ 中极限基数"的证明），且 HOD 中 $h$ 是极限基数（$V$ 的无双射性：任何 HOD 中双射也是 $V$ 中双射）。
   - 上界：对 $f\in\mathrm{HOD}$、$f:\omega\to h$，因$\nu>\omega$，$f$ 有界 $\gamma<h$（绝对值：$f$ 的元素关系在 $V$ 与 HOD 间一致）。对每个 $\gamma<h$，证明 HOD$\models|\gamma^\omega|<h$：若 HOD$\models|\gamma^\omega|\ge h$，则 HOD 内有注射 $h\to\gamma^\omega$（HOD 的 AC），其值域 $A\subseteq\gamma^\omega\subseteq V_\xi$（$\xi<\gamma+\omega<h$，因 $h$ 极限基数）。$A\in\mathrm{HOD}$ 大小 $\ge h$，HOD 中 AC 给 $A\twoheadrightarrow h$ 的满射——这是 $V$ 中从 $V_\xi$ 的子集到 $h$ 的满射，与 $h$ 封闭（$\Theta(V_\xi)<h$，`AdaptiveCover` §2 L32）矛盾。故 HOD$\models|\gamma^\omega|<h$。在 HOD 内（AC）对 $h$ 个 $\gamma<h$ 取并，$|h^\omega|^{\rm HOD}\le h\cdot h=h$；又常值函数给出 $\ge h$。✓
   - **ZF 绝对性检查**：此论证是"在 $V$ 中证明 HOD 的一个内部定理"，用到的 $V$ 事实（$\nu>\omega$、$h$ 封闭）都是 $V$ 的定理；HOD 内的选择只用于 HOD 自身（$\gamma^\omega$ 与 $A$ 均为 HOD 元素），**不**是 $V$ 上的 AC。对 $f\in\mathrm{HOD}$，"$f$ 有界"的绝对性：$\exists\gamma<h\,\forall n\,f(n)<\gamma$ 是有界量化于 $h\times\omega$ 的公式，$f,h$ 属于 HOD。故整条成立。✓
   - 结论：若所有可数列（$P$ 上）有界，则 $f\in\mathrm{HOD}$、$f:\omega\to P$ 的最小上界 $s_f\in P$ 与最小码列 $\langle\xi_n\rangle\in h^\omega$ 都在 HOD（最小界的集合 $\{s\in P:\forall n f(n)\le_*s\}$ 由定义从 $f$ 与 $P,\le_*$ 取出，最小元在 HOD），给出 HOD 中注射 $P^\omega\hookrightarrow P\times h^\omega$，其右端 HOD 大小 $\mu$，与 $\mu^{\aleph_0}>\mu$ 矛盾。故 $\mathfrak b=\omega$。✓
6. **第三句（L42）**。把 $\aleph_0$ 换成无限 $\alpha<\nu$ 时，$|\gamma^\alpha|^{\rm HOD}<h$ 与 $|h^\alpha|^{\rm HOD}=h$ 的证明逐字相同（只需 $\alpha<\nu$ 给 $\alpha$ 序列有界）；结论改为 $\mathfrak b\le\alpha$。✓

**依赖**：$\mu\ge\lambda$（CofinalPrediction §1）、`SeedClosure` §1、`AdaptiveCover` §2（$h$ 封闭）、`CofinalityMerge` §1（$\nu>\omega$）、HOD 内 AC。**无 $V$ 上 AC/DC**。

---

### 4.3 §3 把共同上界固定在一个正子族上（L44–67）

**精确命题**：对 OD 正族 $B\subseteq\mathcal X$，$M=\{b\in B:\exists s\in P\ \forall n<\omega\ u_n(b)\le_*s\}$（同界也支配 $w_n$）。若 $M$ 小，则 $B\setminus M$ 正且每条的父秩历史给可数上锥空交；若 $M$ 正，则存在 $(s,\gamma)\in D\times h$ 使 $B^*=\{b\in M:\forall n\ u_n(b),w_n(b)\in Y_{s,\gamma}\}$ 正，且 $\delta\le\operatorname{otp}Y_{s,\gamma}<h$。

**判定：绿（条件性；现 $M=\varnothing$）。**

- $w_n\le_*u_{n+1}\le_*s$ 由 `RightMap` L97 的 $w_n\in C(u_{n+1})$ 与 $\le_*$ 传递。✓
- 覆盖 $M$：对 $b\in M$，原界 $s_0$ 与锥底 $a$ 取共同 $\le_*$ 上界 $s\in D$，则 $u_n,w_n\le_*s$；由 §2 编码（$\alpha=\omega<\nu$ 与已有界）得 $\gamma<h$ 使全部 $u_n,w_n\in Y_{s,\gamma}$。$M\subseteq\bigcup_{(s,\gamma)\in D\times h}B^*_{s,\gamma}$；族均匀 OD；$|D\times h|^{\rm HOD}=\mu$（$h\le\mu$）。由合并定理（§2）不可能全小，故某格正。✓
- **$\delta\le\operatorname{otp}Y_{s,\gamma}<h$**：上界因 $Y_{s,\gamma}\subseteq C^+(s)\hookrightarrow h$ 且 $|\gamma|<h$；下界因取任意 $b\in B^*$ 有整列 $w_n\in Y_{s,\gamma}$，若 $\operatorname{otp}Y<\delta$ 则 $Y$ 属 `RightMap` §4 的短集（由序数定义、序型 $<\delta$），短集逃逸说 $\{n:w_n\in Y\}$ 有限，与全部 $n$ 矛盾。**这里只用到"非空"，不需要"正"**，原文写"非空格"正确。✓
- "在 $B^*$ 内再用可数保留定理"：由 §5 (4)（现在作用于 $B^*$）取 $B^*_r$ 正的完整历史 $r$；再用 §3 的 (2) 及"相对参数"段得 $\lambda$ 分叉。逻辑闭合。✓（此段现在空，因 $M=\varnothing$。）
- L67"原路径上全命中，不足以保证在 $D$ 上共尾命中"——与 `NoMarkedBound` §4 一致。

---

### 4.4 §4 有界分支的额外必要条件（L69–80）

**判定：绿（条件性），现空。**

- 若 $b\in B^*$ 被一张基础图 $p:V_{R(h)}\to V_{R(h)}$ 固定全部父秩，则 $p\restriction V_h$ 是固定 $\delta$、临界点 $<\delta$ 的 $V_h$ 自图，且固定全部 $u_n$；由 `TestChain` §5/§6 的"固定 $u_n$ 蕴涵固定 $E_n$，由对角论证 $p$ 通过第 $n$ 项"，$p$ 通过所有测试，与全交为空矛盾。✓
- "对每个有限组 $F\subset h$，有某 $n$ 使 $u_n\notin\widehat C_F(\{s\})$ 且从该处起不再进入"：若无穷多个 $n$ 满足 $u_n\in\widehat C_F(\{s\})$，则每个 $t\in\mathcal P_F(\{s\})$ 固定这些 $u_n$，由 $u_m\in C(u_n)$（$m<n$）固定一切 $u_m$，与上一条矛盾。✓
- 换成 $Z\in\mathrm{OD}(V_\delta)$、$\operatorname{otp}Z<\delta$ 的有限标记：取足够晚的 $Q_i$ 固定 $s,h,R(h),\delta$、定义 $Z$ 的有限标记与低参数，且 $\operatorname{crit}(Q_i)>\operatorname{otp}Z$，则 $Q_i(Z)=Z$ 且逐点固定 $Z$（$Z$ 的递增枚举长度 $<\operatorname{crit}$）。若 $\{n:\exists F\in[Z]^{<\omega}\ u_n\in\widehat C_F(\{s\})\}$ 无穷，则 $Q_i\restriction V_{R(h)}$ 固定任意多的 $u_n$，故全部；矛盾。✓
- "最小标记编码不能全落在 OD 短集里"的推理：若全部 $F_n$ 的码落在被 $Q_i$ 逐点固定的 $Z$ 里，则各 $F_n$ 亦被固定（解码由有限元组运算），$Q_i\in\mathcal P_{F_n}(\{s\})$ 固定 $u_n$，无穷多步矛盾。✓ 措辞稍简，但机制成立。

---

### 4.5 §5（L82–84）与 §6（L86–106）

- §5：绿（第一句空）。"两个问题分开"仍是正确的元观察：`NoMarkedBound` §4 明确"可数交为空本身与有限有向性相容"。
- §6 的 (5)：**绿**。逐点：
  - "左 $\Rightarrow$ 右"：$f\in\mathrm{OD}(V_h)$，把 $f$ 的定义的有限 $V_h$ 参数打包成 $v_0\in V_\eta$（$\eta<h$）；把定义**反射**到某个秩段（纯 ZF 反射，取足够高的 $\zeta$ 使定义在 $V_\zeta$ 正确）。对每个 $v'\in V_\eta$ 在 $V_\zeta$ 中检查同一公式是否唯一给出 $\omega\to P$ 函数，是则收集其全部取值；得 $Y$ 为 OD 序数集，且 $Y$ 是 $V_\eta\times\omega$ 的部分像（满射 $(v',n)\mapsto$ 值），由 $h$ 封闭 $\Theta(V_\eta)<h$ 得 $\operatorname{otp}Y<h$。$v_0$ 这一项给出 $f$ 的值全在 $Y$，故 $\operatorname{ran}f\subseteq Y$，$Y\in\mathrm{HOD}$。✓
  - "右 $\Rightarrow$ 左"：给定 $Y\in\mathrm{HOD}$、$Y\subseteq P$、$\operatorname{otp}Y<h$、$\operatorname{ran}f\subseteq Y$，$f$ 由 $Y$ 的递增枚举与"位置列"$\langle\nu_n:n<\omega\rangle$ 决定；$\nu_n<\operatorname{otp}Y<h$，由 $\operatorname{cf}^Vh>\omega$ 该可数列有界，故属 $V_h$；$Y$ 为 OD 序数集，解码只需低参数与序数。故 $f\in\mathrm{OD}(V_h)$。✓
  - 由此"有界 $\Rightarrow$ $\mathrm{OD}(V_h)$"正确；逆向只能对 $Y_{s,\gamma}$ 型覆盖使用（原文已明说）。
  - "短集逃逸还排除 $\mathrm{OD}(V_\delta)$"的论证：若 $f\in\mathrm{OD}(V_\delta)$（参数打包于 $V_\eta$，$\eta<\delta$），同法得 $Y$ 是 $V_\eta\times\omega$ 的像；取 $\eta+\omega<\kappa_i<\delta$，若 $V_\eta\times\omega$ 的子集满射到 $\kappa_i$ 则把该满射（$p\in V_{\kappa_i}$，被 $Q_i$ 逐点固定）沿 $Q_i$ 搬运，$Q_i(p)=p$ 却也被 $V$ 看作"到 $Q_i(\kappa_i)=\kappa_{i+1}$ 的满射"，矛盾（$p$ 的值域恰为 $\kappa_i$）。故 $\operatorname{otp}Y<\delta$，再用 `RightMap` §4 短集逃逸。原文"定义域逐点不动，输出值也逐点不动"正指 $p\subseteq V_{\kappa_i}$ 被 $Q_i$ 逐点固定，读法一致。✓
  - 附加条件（L97–99）：$\mathcal Y\subseteq[P]^{<h}$ 在 HOD 大小 $\le\mu$ 且对 $\subseteq$ 共尾；验证"$\mu=(h^+)^{\rm HOD}$ 且 HOD 中 $h$ 正则"时成立：HOD 中双射 $\mu\leftrightarrow P$，小集 $X$ 的逆像有 HOD 大小 $<h<\mu$ 故 $\subseteq\alpha<\mu$（$\mu$ 正则，$\mu=h^+$ 正则）；对每个 $\alpha$ 取 HOD 最小注射 $i_\alpha:\alpha\to h$（存在因 $|\alpha|\le h$），取 $i_\alpha^{-1}[\beta]$（$\beta<h$）的像；$X$ 的像在 $h$ 中大小 $<h$，$h$ 正则故有界于某 $\beta$；覆盖。族大小 $\le\mu\cdot h=\mu$。✓
  - L101–106 的两支：条件性成立（用的是对固定 $Y$ 的秩历史，无须共同上界，故 (4) 的相对参数形式够用）。**状态**：已被 `HighTableEscape` §4–§5、§7 的高源结论绕开。

---

## 5　精确缺口清单与补丁（全部为表述级）

**红灯：0 条。** 以下是本审计认为值得上报的 4 条黄灯（按优先级），**都不改变任何被第 18/19 轮使用的结论**，也没有找到任何反例。

**Y1（`CofinalPrediction.md` L16）**：$\mu\ge\lambda$ 的写法缺一步。
原文："
$\mu\ge\lambda$ 也见该篇 §3 的截面构造及[定理 D §2](Fibre.md)，尾段超滤子的商序型超过 $\lambda$，全部截面推前仍有所有序数值良序商。
"
补：在句末加——
"具体地，取 `RankCones` §1 的尾段 $D\in\mathcal W^\infty$；由定理 D 与 `Fibre` §2，$|P|^V\ge o(D)>\lambda$。又 $P$ 是 OD 序数集（$h,\delta$ 为序数），故 $|P|^{\rm HOD}\ge|P|^V$，得 $\mu>\lambda$。"
并把"该篇 §3"改为"`RankCones` §3"（该节只给 $|P|^V>h$，给 $\lambda$ 的是 `Fibre` §2，原文后半句已对）。

**Y2（`CofinalPrediction.md` L35、L37）**："一致 OD 族"未定义；合并规则的 OD 性依赖 $r\mapsto$ 首码可定义。
原文 L35："令 $B_r\subseteq\mathcal X$，$r\in P$，为一致 OD 族。"
补：给定义——"即存在固定公式 $\varphi$ 与固定序数参数 $\vec a$ 使 $b\in B_r\Leftrightarrow\varphi(b,r,\vec a)$"；并在 L37"先对每个 $r$ 取首个有效 OD 预测器代码"后加"该映射 $r\mapsto c_r$ 由 $\varphi,\vec a$ 一阶定义，故合并规则仍是 OD 的"。
另 L35"允许把标签集换成在 HOD 中大小至多 $\mu$ 的任意序数集"需加"$T\in\mathrm{HOD}$"（否则 $|T|^{\rm HOD}$ 无定义）。

**Y3（`CofinalPrediction.md` L41）**："任意给定的 OD 规则族 $\langle G_r:r\in P\rangle$"需读作"由一条固定 OD 公式一致给出的族（$r\mapsto$ 规则码可定义）"。
理由：L41 的"直接后果"用合并 + 正性得到 $G^*$，若族只是逐点 OD 而**不**一致，则 $G^*$ 不是 OD，,不能对其用 $\mathcal X\notin\mathcal J$。原文 L44 的证明依赖这一点。补一句即可。

**Y4（`MarkedBounds.md` L38–39）**：bullet 1–2 静默用 $\nu>\omega$。
补：在 L36"下面任意一条都足以推出 $\mathfrak b=\omega$"之后加"，以下用 $\nu=\operatorname{cf}^Vh>\omega$（由任一合格 $d$ 满足 $d[h]\subseteq h<d(h)$ 对可数共尾列取像得到，亦见 `CofinalityMerge` §1）"，并在 bullet 1、2 各标"在 $\mathfrak b>\omega$ 下，$\alpha=\omega<\min(\mathfrak b,\nu)$，由覆盖引理……"。

**（非补丁，仅记录）** 两处措辞可顺手完善、不影响结论：(a) `CofinalPrediction` L16"该篇 §3"应写明 `RankCones` §3；(b) `MarkedBounds` L25"在 HOD 中先按前段方法取一条非严格递增的无界列"可补半句"（该递归在 HOD 内执行，仅用 $\mathfrak b_{\rm H}$ 的最小性）"。

---

## 6　逐条依赖清单（含是否用选择）

| 结论 | 依赖的上游 | 是否用 AC/DC |
|---|---|---|
| `CofPred` §1 $D$ 有向、$\mu\ge\lambda$ | `AdaptiveCover` §2（$h$）；`RankCones` §1（固定种子→$\mathcal W^\infty$ 尾段 $D$）、§2（乘积）、§3（上锥无界、$|S\cap\uparrow a|=|S|$）；`Fibre` 定理 D §2；`SeedClosure` §1 | 否（HOD 内 AC 仅用于 HOD 定理） |
| `CofPred` §1 $\mathcal X\notin\mathcal J$ | `ConeEscape` §8 (5)、§9（低标记提升）；`Branching` §1（码良序） | 否 |
| `CofPred` §2 合并定理 | §1；`SeedClosure` §1（$\operatorname{dec}$）；`Branching` §1；`ConeEscape` §8（$\mathcal A_t$ 定义/单调） | 否 |
| `CofPred` §3 (2) | §1、§2；HOD 内满射编号 | 否 |
| `CofPred` §4 (3) | `SeedClosure` §1；`AdaptiveCover` §3（$d(h)>h,d[h]\subseteq h$）；`ConeEscape` §3（$\nu>\omega$，本文 L73 另给一行证明） | 否 |
| `CofPred` §5 (4) | §2、§3、§4；`SeedClosure` §1；`Branching` §1 | 否（无 DC；$v$ 为单元素，不作逐项选择） |
| `CofPred` §6 | §5；`ConeEscape` §8（$\mathcal A_t$ 单调、$\rho_h(D)\in C(t)\Rightarrow D\in\mathcal A_t$）；`TestChain` §5（全交为空） | 否 |
| `CofPred` §7 | 定理 P；`NoMarkedBound` (1) | 否 |
| `MarkedBounds` §1（存在、正则、$j$ 固定、三分、$\mathfrak b_{\rm H}$） | `AdaptiveCover` §2；`SeedClosure` §1；`ConeEscape` §1（$\Phi[P]\subseteq P$）；定理 O/P；$j(\delta)=\delta$ | 否 |
| `MarkedBounds` §2 覆盖引理 | §1；`SeedClosure` §1；`CofinalityMerge` §1（$\nu>\omega$） | 否 |
| `MarkedBounds` §2 bullet 1–3 | 覆盖引理；`Fibre` §2（$h$ 极限基数）；`AdaptiveCover` §2（$\Theta(V_\eta)<h$）；HOD 内 AC | 否（$V$ 上无选择） |
| `MarkedBounds` §3 | §2；`RightMap` §4（短集逃逸）；`CofPred` §2/§5；`RankCones` §3 | 否 |
| `MarkedBounds` §4 | `TestChain` §5（全交为空）；`RightMap` §4；尾固定性（第十四轮） | 否 |
| `MarkedBounds` §6 (5) | `AdaptiveCover` §2（$h$ 封闭）；`SeedClosure` §1（$\operatorname{dec}$）；`RightMap` §4；$Q_i$ 尾固定性 | 否 |

**全部无 $V$ 上的 AC/DC。** 全篇只出现三类"看似选择"的动作，均可摊平为序数最小：
(i) 码最小（`Branching` §1 的良序）；
(ii) $P\subseteq\mathrm{Ord}$ 中最小上界（$P$ 是序数集）；
(iii) 共尾/上界存在性取一个实例（存在性实例化不是选择，且都是"存在一个"而非"一族非空集取一个"）。
唯一用到 AC 的地方是 HOD 内部（$\gamma^\omega$ 的基数、$h^\omega$ 的并、$\theta$ 正则性的使用），HOD$\models$ZFC 是定理，不构成 $V$ 上的选择假设。

---

## 7　是否建议向 Gemini 申请升级汇报给 GPT

**建议：不按"红灯/紧急中止"升级；建议以"黄灯补丁清单"随本批汇总低优先级上报。**

理由：
1. 0 条红灯；本报告核到的 4 条黄灯全部是"补一句/加一个隐含条件"级别，**没有任何一条改变 `CofinalPrediction` §1–§3、§5 (4)、`MarkedBounds` §6 (5) 这些被第 18/19 轮实际引用的命题的真值**。
2. 第十八轮对第十七轮的排除（`CofinalPrediction` §5 第二支、§7 第一支、`MarkedBounds` §3 的 $M$）**与本审计的补丁无关**；`NoMarkedBound`/`HighTableEscape` 不依赖任何被本报告判黄的步骤。
3. 唯一"逻辑上需要新文字"的是 Y1（$\mu\ge\lambda$ 的 HOD 一步）。若不补，$\mu\ge\lambda$ 在文本中**不可从已引用的两条引理直接读出**（它们只给 $|P|^V>\lambda$），但因 $P$ 是 OD 集这一事实在同文件 `MarkedBounds` L7 已明说，补起来是一行。第 18 轮 `HighTableEscape` §5 用 $\mu$ 时也不依赖该步的具体证明（其 $\mu$ 来自既有 $\mu=|P|^{\rm HOD}$ 定义）。故不具阻断性。

若 Gemini 希望格式统一，可把 Y1–Y4 归入"第十七轮表述级补丁"，与 Q、S、T 三份报告的补丁一起由主代理汇总。

---

## 8　自检

- **只读**：本会话只 `read`/`grep` 了 `01_主线/`、`03_辅助/`、`work/`、`STATUS.md`；只写了 `work/ds_R_round17_audit.md`。未修改 `STATUS.md`、`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/`。
- **未撞车**：未对第十九轮开放缺口（$\alpha>h$ 的 HOD 正则性/共尾度）作任何推导或猜测；未新建 Lean 文件；未读取 `work/gpt_log/`。
- **未越界断言**：没有主张 $\mathsf{ZF}(j)$ 一致或不一致；所有判定都是"在某文件某一行的写作内、给定上游前提下，该推理成立/需补丁"。
- **无泛泛夸赞**：每条通过的命题都写了 2–3 个最易错环节及为何成立（§3、§4 各小节内）。
- **未使用 skill / MCP**：见 §0。
