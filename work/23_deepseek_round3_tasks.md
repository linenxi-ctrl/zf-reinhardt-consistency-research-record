# DeepSeek 第三批侧翼任务书（Q、R、S、T：第 16–18 轮纯数学独立审计）

编制日期：2026-12-28
编制角色：Gemini（副主理 / 审计防火墙）
执行角色：DeepSeek-V4.1 Flash（主代理拆分并行子代理）
任务性质：**纯数学纸面审计与跨轮接口核查（本批完全不包含 Lean 形式化任务）**

---

## 一、背景与硬性纪律（必读）

1. **项目最新进展**：GPT 主线已独立推进至**第十八轮**（见 `STATUS.md` 第 16–41 行），连续产出了第 16、17、18 轮共 7 篇核心纸面推导，目前尚未经过任何独立侧翼体检。此前第一、二批侧翼任务（I、K、P）已完成第 1–15 轮全链审计（0 红灯）。
2. **绝对禁止撞车（防碰撞红线）**：
   - GPT 当前正在主攻的**第十九轮开放缺口**是：`STATUS.md` 第 23 行所列的「对最小 HOD 基数 $\alpha > h$（$\operatorname{cf}^V\alpha = \omega$），分别检验 $\alpha$ 在 HOD 内正则及其 HOD 共尾度至多 $h$ 的情形」。
   - **禁止任何子代理去攻克或推导上述第十九轮开放缺口**，也不要编写新的 Lean 文件（专门的 Lean 侧翼流水线已停止）。
3. **只读主线文件**：严禁修改 `STATUS.md`、`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/` 中的任何文件。所有产出仅写入 `work/ds_*.md` 与 `work/24_deepseek_round3_summary.md`。
4. **反幻觉与严审底线**：
   - 本项目在无选择公理的 $\mathsf{ZF}(j)$ 中工作，任何隐式使用 $\mathsf{AC}$、$\mathsf{DC}$、未证明的可数并、或悄悄把 $\forall\xi\exists w$ 偷换为 $\exists w\forall\xi$ 的步骤，均属于**红灯（Red Flag）**候选，必须精确到「文件名 + 节号 + 行号 + 逐字引文 + 反例或缺口机制」。
   - 不允许泛泛夸赞“推导严密”；每条通过的定理也必须写出“已逐项核对哪 2–3 个最容易出错的环节及为何成立”。
   - 严禁宣称 $\mathsf{ZF}(j)$ 已被证伪或证相容。
5. **分级标准**：
   - **红灯（Red Flag）**：实质性逻辑漏洞、隐藏 AC/DC、量词交换、域/高度越界、或无法通过微小修补挽回的前提缺失（需要立即上报 GPT 中止或修正主线）。
   - **黄灯（Yellow Flag）**：论证实质可修补，但文中跳过关键引理、隐含条件未明说或跨轮记号不一致（需记录精确补丁）。
   - **绿灯（Green）**：逐行核查无实质漏洞。

---

## 二、并行子代理任务拆分（4 个独立子代理）

请主代理并行启动 4 个子代理（**Q、R、S、T**），各自独立输出报告，最后由主代理汇总至 `work/24_deepseek_round3_summary.md`。

---

### 子代理 Q：第十六轮逐行深审（`SeedClosure` + `RankCones` + `ConeEscape`）

- **输出文件**：`work/ds_Q_round16_audit.md`
- **必读目标文件**：
  - `01_主线/SeedClosure.md`
  - `01_主线/RankCones.md`
  - `01_主线/ConeEscape.md`
- **必查上游参照（按需核对引文）**：
  - `01_主线/AdaptiveCover.md`、`01_主线/FixedRanks.md`、`01_主线/RightMap.md`、`01_主线/OrbitCover.md`、`01_主线/SeedGap.md`、`03_辅助/Marginal.md`
- **重点核查清单（必须逐项给出明确结论与行号证据）**：
  1. **`SeedClosure.md`**：
     - §1「两个基本界」：$h \subseteq K(u)$ 对非主超滤子 $U_z$ 的证明中，$\operatorname{otp} Y_\beta < h$ 依赖“从 $\mathcal{P}(\mathcal{P}(\beta))$ 的子集可满射到 $h$”，请核对 `AdaptiveCover.md` §2 中 $h$ 的封闭性是否确实包含这一层次（不依赖 AC）。
     - §1 单射 $C^+(u) \hookrightarrow h$ 的规范编码是否完全无选择，且仅依赖 $h, \delta, u$。
     - §2「关键封闭性」：函数封闭（$e(f)(\vec z) \in K(u)$）是否严格满足 `Marginal.md` 引理 G 的有限元组条件；消去任意 $V_h$ 参数 $v \in V_\eta$ 时，集合 $T(\vec i)$ 的构造与序型界是否真的有界于 $h$ 且无隐藏 AC。
     - 后续各节中对 $K(u)$ 交集与未来右秩纤维的刻画是否有边界遗漏。
  2. **`RankCones.md`**：
     - §1「固定种子引理」：检查“超滤子元组的可能值构成一个集合，若每一值的延伸高度都有界，用替代取各自最小界就有共同界”是否完全只用替代公理、无 AC，以及为何同一超滤子对所有 $\eta \in \mathrm{Ord}$ 给出良序商而不需要选择一列延伸。
     - §2「乘积引理」：逐行核对 $[f] \mapsto [g_f]_D$ 将 $\eta^h / (D \otimes W)$ 保序嵌入 $\nu^h / D$ 是否真正无需从商类选代表，且当 $W \in \mathcal{W}^\infty$ 时 $D \otimes W \in \mathcal{W}^\infty$ 是否无条件成立。
     - §3 及后续：上锥共同上界及同时避开共享低限制 $s$ 的外图预测，核对是否有量词次序滑坡（同一上锥 vs. 逐点取锥）。
  3. **`ConeEscape.md`**：
     - §2「整表版固定种子引理」：同时固定 $\langle U^e_\xi : \xi < \sigma \rangle$ 时，所有 $\sigma$-长超滤子序列组成的族在 ZF 中是否为集合？替代取共同界是否成立？原递归的 $b_n$ 是否全部严格低于 $\sigma$？
     - §3「高标记下的严格不等式」：核对 $c \le \theta$ 及 $p \in \mathcal{P}^\tau_B(t)$ 固定 $\Phi(t)$ 时的推论，是否存在反射高度 $\tau$ 不足或定义绝对性问题。
     - §§4–9：逐行核对如何固定真实起点 $a$、读取当前秩 $t$ 与局部固定参数 $\mathcal{A}_t$、以及在共同上界处得到至少 $(h^+)^{\mathrm{HOD}}$ 序型答案的推导，重点查“保留同一实际超滤子前缀和有限组右超滤子样本”处有无隐式选择或高度冲突。

---

### 子代理 R：第十七轮逐行深审（`CofinalPrediction` + `MarkedBounds`）

- **输出文件**：`work/ds_R_round17_audit.md`
- **必读目标文件**：
  - `01_主线/CofinalPrediction.md`
  - `01_主线/MarkedBounds.md`
- **必查上游参照**：
  - `01_主线/ConeEscape.md`、`01_主线/RankCones.md`、`01_主线/SeedClosure.md`、`01_主线/Fibre.md`、`01_主线/NoMarkedBound.md`（仅用于区分哪些分支已被第十八轮排除）
- **重点核查清单**：
  1. **状态分流**：先明确列出这两篇中哪些节/命题已被第十八轮（`NoMarkedBound` / `HighTableEscape`）排除或取代，哪些命题**依然有效**（如 `STATUS.md` L32 所指的一般有界问答保留命题、`CofinalPrediction` §§1–3 的合并定理等）。**两者均需审计**，重点严审依然有效的部分。
  2. **`CofinalPrediction.md`**：
     - §1：$\mu = |P|^{\mathrm{HOD}} \ge \lambda = (h^+)^{\mathrm{HOD}}$ 的推导（引用截面构造与 `Fibre.md` 定理 D §2）是否严格成立；$\mathcal{J}$ 的一阶定义性与 $\mathcal{X} \notin \mathcal{J}$ 是否正确承接 `ConeEscape.md`。
     - §2「合并定理」：合并 $\mu$ 个一致 OD 小族 $B_r$ 时，“对每个 $r$ 取首个有效 OD 预测器代码”在 ZF 中是否无需选择？用 `SeedClosure.md` §1 编码读出 $r \in C^+(t) \cap P$ 时，所需低输入与参数 $A \in \mathcal{A}_t$ 的打包与传递是否无漏项？
     - §§3–7：严审「可数保留」与「一般有界问答保留」——对有共同低标记上界的可数秩样本，用单一低参数读回整列是否暗含 $\mathsf{DC}$ 或隐式编码了可数个标记？删去一个小族后固定样本仍保留正性的逻辑链是否闭合？
  3. **`MarkedBounds.md`**：
     - §1：验证 $\mathfrak{b}$ 在 $V$ 中是正则基数、由 $\delta$ 一阶定义从而 $j(\mathfrak{b}) = \mathfrak{b}$、且必落在 $\{\omega\} \cup (\omega, \kappa) \cup (\delta, \infty)$，全部“取最小序数”是否真的无选择。核对 $\mathfrak{b} \le \mathfrak{b}_{\mathrm{H}}$ 及 $\operatorname{cf}^V(\mathfrak{b}_{\mathrm{H}}) = \omega \implies \mathfrak{b} = \omega$。
     - §2「无须选择公理的覆盖检验」：逐条核对三条推出 $\mathfrak{b} = \omega$ 的充分条件，特别是第三条中「$\nu > \omega \implies |h^\omega|^{\mathrm{HOD}} = h$」的证明（对每个 $\gamma < h$ 用有界秩集合部分满射到 $h$）是否在 ZF 下绝对成立。
     - §§3–6：核对条件分析及短覆盖序型落在 $[\delta, h)$ 的推导有无隐性漏洞。

---

### 子代理 S：第十八轮最高优先级深审（`NoMarkedBound` + `HighTableEscape`）

> **重要提示**：第十八轮是 GPT 当前第十九轮推进的直接地基。本任务是本批最核心的防火墙，**请以“假设里面有隐藏致命漏洞，尽力击穿它”的对抗态度逐行审计**。

- **输出文件**：`work/ds_S_round18_audit.md`
- **必读目标文件**：
  - `01_主线/NoMarkedBound.md`
  - `01_主线/HighTableEscape.md`
- **必查上游参照**：
  - `01_主线/RightMap.md`（尤其是定理 O、定理 P §3、§5 全交为空）、`01_主线/AdaptiveCover.md`、`01_主线/SeedClosure.md`、`01_主线/ConeEscape.md`、`01_主线/MarkedBounds.md`、`04_审计/`（第十四轮固定性勘误与 $\Gamma$ 选取）
- **重点核查清单（对抗式逐行质询）**：
  1. **`NoMarkedBound.md` §2（单超滤子解码 $F(s, x, D_s) = D_x$）**：
     - **致命点核查 A（封闭序数定位）**：文中定义 $r = a(i)$ 为不大于 $i$ 的最大封闭序数，并断言 $a(d(s)) = k$（其中 $k = d(h)$）。请严格核对 `RightMap.md` 与 `AdaptiveCover.md`：$k$ 本身是封闭序数，但是否保证区间 $(k, d(s)]$（注意 $d(s) < H(k)$）内**绝对不存在**另一个封闭序数？如果存在，则 $a(d(s)) > k$，等式立即崩塌！请查明 `RightMap.md` §3 中对封闭序数和 $a(\cdot)$ 的精确定义并给出明确判决。
     - **致命点核查 B（$d$ 与 $e$ 的一致域）**：文中断言 $e(B) = d(B)$ 且 $e(\xi) = d(\xi)$（其中 $B \subset h$ 有限，$\xi < \delta$）。请核对 `RightMap.md` 与 `AdaptiveCover.md` 中两图 $d, e$ 共享低限制 $s$ 的精确定义域：$d$ 与 $e$ 是否在**整个 $h$** 上逐点相等（还是只在某个低于 $h$ 的截段上相等）？$B \subset h$ 的最大元素可能任意接近 $h$，$e(B) = d(B)$ 是否严格无条件成立？
     - **致命点核查 C（求值与推前）**：核对 $e(f_{B,\xi})(d(s)) = d(x)$ 与 $D_x = (f_{B,\xi})_* D_s$ 的每一步初等性与绝对性。
  2. **`NoMarkedBound.md` §3（可变标记空交与 $\mathfrak{b} = \omega$）**：
     - 核对仅用四个参数 $(s, h, \delta, D_s)$ 做普通递归算出整列 $D_{z_n}$ 的每一步是否完全不依赖外部标记序列。
     - **致命点核查 D（$Q_i$ 固定 $D_s$ 的秩条件）**：$D_s \subseteq \mathcal{P}(h)$ 不是序数，其秩高于 $h$（约为 $h+2$ 或 $h+3$）。请核对第十四轮尾固定性（$j(\Gamma) = \Gamma > h + \omega$）是否保证对充分大的 $i$，同一张 $Q_i$ 确实逐点固定集合 $D_s$（而不仅是序数）并固定整个递归，从而触发 `RightMap.md` §5 的全交为空矛盾。
     - 核对从式 (1)（对固定 $s$ 存在一致的 $N$ 使 $\forall x \in I, \forall n \ge N, \Phi^n(x) \notin L_s$）到 $\mathfrak{b} = \omega$ 的最后一步推导，尤其是为何 $N$ 可以对所有起点 $x \in I$ 一致（是否依赖 `RightMap.md` §5 的 $z_i \in C(\Phi^n(x))$）。
  3. **`HighTableEscape.md` §§1–2（高源单种子解码整张小表）**：
     - 核对 $\mathcal{G}$（所有从 $h$ 到 $I$ 的 OD 函数）在 ZF 中构成集合、每张表取首个 OD 代码 $c = \operatorname{code}(\zeta, m, \vec a)$ 无需选择、以及替代公理给出共同高度界 $T$。
     - **致命点核查 E（同 B：$\forall i < h, e(i) = d(i)$）**：式 (1) $D_{g(i)} = (f_i)_* W_c$ 关键依赖 $e(i) = d(i)$ 对**所有 $i < h$** 成立，且 $e(f_i)(d(c)) = d(g)(d(i))$。请结合 $d, e$ 共享低限制 $s$ 的定义域彻底核实！
     - **致命点核查 F（满足关系的反射与绝对性）**：$f_i$ 在输入 $b < h$ 处执行集合结构内的唯一性解码，沿 $e$ 搬运后在 $d(c)$ 处解出 $d(\zeta), m, d(\vec a)$。请核对：原代码 $c$ 在 $V_\zeta$ 中唯一定义 $g$，沿 $d$ 搬运后在 $V_{d(\zeta)}$ 中唯一定义 $d(g)$，这一事实在 $e$ 的靶结构中复算时（仅知 $d(\zeta) < L = e(h)$）是否绝对一致？有没有因为 $V_{d(\zeta)}$ 的真值在 $V_L$ 与外部 $V$ 之间出现偏差的风险？
  4. **`HighTableEscape.md` §§3–末尾（逃逸、局部限制与最小 HOD 基数 $\alpha > h$）**：
     - 核对 $Q_i$ 固定 $g, W_c, h, \delta$ 的秩边界（$g: h \to I \subset H(h)$，注意 $H(h)$ 的秩远高于 $h + \omega$！**重点检查**：`STATUS.md` 第 71 行写 $\Gamma > h + \omega$，而 $g$ 的秩高于 $H(h)$，文中“一张充分晚且足够高的 $Q_i$ 固定 $g, W_c, h, \delta$”中，是否需要重新取更大的 $\Gamma' > \operatorname{rank}(g) + \omega$ 满足 $j(\Gamma') = \Gamma'$？这样的 $\Gamma'$ 是否存在且与 `RightMap.md` §5 兼容？请彻底查清！）。
     - 核对 $Y^\downarrow = \bigcup_{y \in Y} (C^+(y) \cap I)$ 在 HOD 中大小至多 $h$ 的证明。
     - 核对最终结论：一致逃逸步数、真实秩历史 $\notin \mathrm{OD}(V_h)$、每个 HOD 小表上的右秩限制 $\in \mathrm{OD}(V_\delta)$、以及最小 HOD 基数 $\alpha > h$ 满足 $\operatorname{cf}^V \alpha = \omega$ 且存在不能被 HOD 中大小 $\le h$ 的集合覆盖的外部可数列。

---

### 子代理 T：第 16–18 轮跨轮接口一致性、弃用清理与最小依赖骨架（v3）

- **输出文件**：`work/ds_T_round16_18_cross_check.md`
- **必读目标文件**：
  - `STATUS.md`、`work/ds_J_dependency_v2.md`（参考结构，无需重复全库 31 篇正文）
  - 第 16–18 轮 7 篇文件（`SeedClosure`、`RankCones`、`ConeEscape`、`CofinalPrediction`、`MarkedBounds`、`NoMarkedBound`、`HighTableEscape`）
  - 必要时核对 `01_主线/` 中其他被引用文件（如 `MinimalEscape.md`、`GlobalCoverFailure.md`、`SeedGap.md`）
- **重点核查任务（三项具体产出）**：
  1. **跨轮记号与前提一致性总表**：
     - 核对第 16–18 轮中所有容易混淆的记号与前提是否完全自洽：
       - $C(t)$ vs $C^+(t)$ vs $L_s$；
       - $I$ vs $P$（$\mathcal{W}_h$ vs $\mathcal{W}^\infty$）；
       - 高度门槛阶梯：$R(h) \to \tau \to \sigma \to T \to d \to e \to \Gamma$（特别是 $d, e$ 的共同低限制 $s$ 的精确定义域，与 Q、S 交叉印证）；
       - “小族”（`CofinalPrediction` 理想 $\mathcal{J}$）vs“小集”（`HighTableEscape` 中 HOD 大小 $\le h$ 的 $I$ 子集）是否从未混用。
  2. **第 18 轮对第 16–17 轮的取代与存活清单**：
     - 精确列出第 16–17 轮中哪些节/结论已被第 18 轮淘汰（例如 `CofinalPrediction` §5 共同上界分支、`MarkedBounds` §3 的 $M$ 与 §6 短覆盖），哪些依然有效；核查第 18 轮自身是否不小心反向依赖了已被自己淘汰的命题（循环依赖检查）。
  3. **通往第 18 轮 $\alpha > h$ 结论的「最小依赖骨架（Dependency Delta v2 → v3）」**：
     - 画出这 7 篇新文件与上游文件的精确依赖图。
     - 回答一个关键架构问题：**要严格推出第 18 轮的核心结论（$\mathfrak{b} = \omega$、高源短表逃逸、以及最小 HOD 基数 $\alpha > h$ 的覆盖失败），最少只需要上游哪些文件？是否已经完全绕开了第 5–13 轮（包括第 8/9 轮的 `(U-OPEN)`、`SPLIT-OPEN` 以及第 12 轮的 `BK/BC/BP` 和 `L1`）与第 15 轮？** 给出精确的最小闭链清单。

---

## 三、主代理汇总要求（`work/24_deepseek_round3_summary.md`）

请主代理在 4 个子代理全部完成后，生成 `work/24_deepseek_round3_summary.md`，严格包含以下 5 节：

1. **红黄绿总览表**：按 Q / R / S / T 及 7 篇目标文件逐一列出红灯数、黄灯数与一句话总评。
2. **红灯速报（如有）**：若发现任何红灯（尤其是子代理 S 中的致命点核查 A–F），置顶列出完整证据链（文件名、行号、引文、漏洞机制、对第 18 轮结论的波及范围）；若为 0 条红灯，明确写出“**0 条红灯，无需打断 GPT 第十九轮推进**”，并逐一汇报致命点 A–F 的排查结果。
3. **高价值黄灯补丁清单**：按优先级列出最值得补全的 5–10 条表述/引用补丁（精确到文件与行号）。
4. **第 18 轮最小依赖骨架结论**：简明汇报子代理 T 的最小闭链结果（第 18 轮是否独立于第 5–13、15 轮）。
5. **自检声明**：确认全程未修改任何主线文件、未碰触第十九轮开放缺口、未新建 Lean 文件、未对 $\mathsf{ZF}(j)$ 做出越界断言。
