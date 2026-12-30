# NS7 一轮初筛：对称力迫、Prikry/Radin 与类力迫

- 日期：2026-12-28
- 执行：c3-ns7-forcing（task-42）
- 性质：**一轮可行性初筛（只筛不推）**
- 只写本文件。
  未改 `STATUS.md` / `HANDOFF.md` / `PROJECT_MAP.md` / `01_主线/` / `02_覆盖与正规理想分支/` /
  `03_辅助/` / `04_审计/` / `05_Lean形式化/`；未写 Lean；未读 `D:\CodexData\`、`work/gpt_log/`。
- skill 检查：本会话可用 skill 目录（office / hoi4 / nms / dsh 等）**无集合论、无力迫匹配项**，
  故未加载 skill，全程用项目文件 + web 参考直接推理。
- **结论先行：本方向 0 个存活，3 个变体全判【明确死胡同】。**
  死因不是「没想通」，而是三条彼此独立的硬障碍：

  (a) 力迫元定理本身在无 AC 下失败（极大原理 ↔ AC）；
  (b) 类嵌入 $j$ 不可定义，无法进入任何集合大小扩张，提升引理无对象；
  (c) 对称结构要制造的 $\neg\mathsf{AC}$ 已由 $\mathsf{ZF}(j)$ 自己证明，撞红线 3。

---

## 0　摘要表

| 变体 | 命题要点 | 裁决 | 死亡红线 / 机制 | 优先级 |
|---|---|---|---|---|
| **V1** | 对称力迫 / Feferman–Levy 型：造 $V[G]$ 或对称内模型 $N\subseteq V[G]$，使 $j$ 在 $N$ 中仍存在、但被塌缩/对称性破坏 | **DEAD END** | 红线 2：极大原理 $\Leftrightarrow$ AC（Miller, Thm 2），标准 $\Vdash\exists$ 步骤立法失败；且 $j$ 是类且不可定义（Suzuki 1999 / G–S Thm 1.1），任何集合大小扩张里无同一 $j$ 的对象 | 弃 |
| **V2** | Prikry / Radin：把 $\delta=\eta^+$ 奇异化为 $\operatorname{cf}(\delta)=\omega$（$\eta=\sup_n\eta_n$ 已知 $\operatorname{cf}=\omega$，无可改），与「$\delta$ 正则」或「$j(\delta)=\delta$」冲突 | **DEAD END** | 两层死因：(i) $j(\delta)=\delta$ 是序数等式，力迫改共尾度不改序数，直接不冲突；(ii) 把「$\mathsf{ZF}(j)\vdash\exists$ 正则 $\delta$」当全称定位到具体 $\delta$，是存在性定理误用；红线 1：lift 后的正则性矛盾在 $\mathsf{ZFC}+\mathrm{I1}$ 片段已有同构 | 弃 |
| **V3**（自拟） | $j$-不变 Levy 塌缩：因 $j(\eta)=\eta$、$j(\delta)=\delta$，$P=\mathrm{Coll}(\omega,\eta)$ 满足 $j(P)=P$；尝试 master condition 把 $j$ 提升成 $V[G]\to V[G]$ 自嵌入 | **DEAD END** | $j``G$ 非 $P$-泛型（常规事实）；$\bigcup j``G$ 对有限条件 $\mathrm{Fn}(\omega,\eta,<\omega)$ 不是条件；即使提升成功也只复述假设（$j$ 仍固定 $\eta,\delta$），**不产生任何矛盾**；红线 1：只用到「$j$ 固定 $\eta,\delta$」，$\mathsf{ZFC}+\mathrm{I1}$ 中同构可复现 | 弃 |

**三条独立死因（摘要）**：

1. **力迫元定理在 $\mathsf{ZF}$ 里对无界存在失效**（红线 2）。
2. **类 $j$ 不是集合也不可定义 ⟹ 扩张里没有「同一个 $j$」的候选对象**（红线 2 + 红线 3）。
3. **对称性渴求的 $\neg\mathsf{AC}$ 已经是 $\mathsf{ZF}(j)$ 的定理** ⟹ 对称模型在最关键的地方零收益（红线 3）。

**沿用记号**（第 33 轮第 5 节 / 第 37 轮第 1 节）：

- $\eta=\sup_n\eta_n$ 为固定的奇异极限基数，$\operatorname{cf}(\eta)=\omega$；
- $\delta=\eta^+$ 正则，$\Theta(V_\eta)=\delta$，$j(\eta)=\eta$、$j(\delta)=\delta$；
- $J=j\restriction V_\delta$。

---

## 1　逐个变体

### 1.1　V1　对称力迫 / Feferman–Levy 型（对称模型里保 $j$）

**精确命题（待检）**：

$$(\mathrm{T1})\qquad
\exists\,\mathbb P\in V\ \exists\,G\subseteq\mathbb P\ \exists\,N\subseteq V[G]\quad
\big[\,N\text{ 传递}\wedge N\models\mathsf{ZF}(j)\wedge N\models\neg\mathrm{AC}\big].$$

**(1) 红线 1（I0/I1 校准）**

$\eta,\delta$ 的构造只用到「$j$ 全局 + 无界多个 almost supercompact」。
在 $\mathsf{ZFC}+\mathrm{I1}$（$j:V_{\lambda+1}\to V_{\lambda+1}$）里，$\lambda$ 是 $\omega$-上确界；
本项目第 33 轮取 $\eta>\lambda$ 的固定点，这一步在 $\mathrm{I1}$ 里没有对应对象（$\lambda$ 之上无 $j$）。

所以：

- V1 的**陈述**不落在 I1 片段内；
- 但 V1 的**机械**（力迫／对称）全是 $\mathsf{ZFC}$ 里的标准技术。

若它产生「矛盾」，那个矛盾的每一个局部步骤都在 $\mathsf{ZFC}$ 里可复述。
于是我们得到的是「$\mathsf{ZFC}$ 中某命题矛盾」或「$\mathsf{ZFC}+\mathrm{I1}$ 不一致」，
与 $\mathsf{ZF}(j)$ 不一致是两回事。

**红线段 1 不是 V1 的死因，但限定了 V1 的最大收益：最多能出 $\mathsf{ZFC}+\mathrm{I1}$ 型的矛盾。**

**(2) 红线 2（无选择底线）——这是真实死因**

力迫扩张里做推理的第一步就是

$$p\Vdash\exists x\,\theta(x)\ \Longrightarrow\ \exists\tau\ \big(p\Vdash\theta(\tau)\big),$$

这就是极小／极大原理。
Miller（arXiv:1105.5324）证明：**极大原理 $\Leftrightarrow$ AC**（Thm 2）；
Thm 1 另外给出等价于 AC 的「每个偏序存在极大反链」。

$\mathsf{ZF}(j)\vdash\neg\mathsf{AC}$ 是已知事实（Kunen 1971 / BKW 2019；
见 `work/05_literature.md` L5、L6）。
故只要想让 $\Vdash\exists$ 通过，就必须先把「该偏序被 AC 约束」当条件 ——
于是我们同时要 AC 与 $\neg$AC。

Miller 也给了一个可用特例：**序数有界的俭性**（Prop 3）：
$p\Vdash\exists\alpha<\check\kappa$ 时可用最小见证、**不**用 AC。
V1 需要量词是「存在一个类嵌入 $j$」，不是存在一个序数；
即便把 $j$ 编码成序数集，编码的选取本身是「存在一个集合 $\tau$」，仍在极大原理范围内。

**注**：即使 $\mathbb P$ 本身可良序（例如 $\mathrm{Coll}(\omega,\eta)$ 在 $\mathsf{ZF}$ 里可良序：
$\eta$ 是序数，$P$ 是有限部分函数 $p:\omega\times\eta\rightharpoonup\eta$，
  即 $P\subseteq[\omega\times\eta\times\eta]^{<\omega}$ 的子集，可由有限序数元组的字典序写出显式良序），
所需的也不是「$P$ 可良序」，而是「在 $N$ 内部对 $P$ 的稠密集族做选择」；
这一点在无 AC 的 $N$ 里不成立。

**(3) 红线 3（已知文献边界）——这是第二死因**

若把 $j$ 当成一个要进入 $V[G]$ 的对象，必须有定义它的公式。但

- Suzuki 1999：$j:V\to V$ 不可由参数定义；
- Schlutzenberg / G–S 2006.01103 Thm 1.1：$j:V_\alpha\to V_\alpha$ 从 $V_\alpha$ 内参数可定义 $\Leftrightarrow \alpha$ 是奇数（偶数层有本质不可定义性）。

（见 `work/05_literature.md` L10 与 §3.1。）

故 $V[G]$ 里**没有一个可命名对象 = $j$**。
要论证「$j$ 在 $N$ 里存在」，必须先证明存在推理的可行：
$j$ 作为**类**是 $V$ 的类谓词，在 $N\subset V[G]$ 里怎么定义？没有回答。

文献边界的另一半：BKW–Cutolo 已记下「Berkeley ⇒ $\operatorname{cof}(\delta_0)$-DC 失败」。
若 V1 的结论是「对称模型 $N$ 满足 $\neg\mathsf{AC}_{\text{某}}$」，
那只是重证 $\mathsf{ZFC}$ 侧的已知边界（红线 3 命中）。

**(4) 红线 4（禁撞区）**

V1 不撞 NS1–NS5；不撞第 19–27 轮的读数外壳线（$R(t)$、$H_B$、`LagCancellation`）；
不撞方案一/三的 N1–N4（HOD amenability / 弱正规理想 / 全局分离 / 临界序列反射）。
**V1 是干净的新方向，但它是死路。**

**过不了的红线总结**：红线 2（极大原理 ↔ AC）为主；红线 3（$j$ 不可定义 + 对称性只重证已知的 $\neg$AC）为辅。

**一个必须说明的正面小点（备查，不足以推进）**：

对称模型路线的方向本身是「在无选择里作宇宙」，而 $\mathsf{ZF}(j)$ 已处在这样的宇宙里。
于是对称扩张的收益只能是**改变基数算术 / 共尾度**；
而这两者在第 33–37 轮里已被证明对 $j$ 的固定点操作不敏感（$j$ 只受序数约束）。
这一点直接延续到 V2。

---

### 1.2　V2　Prikry / Radin：改变 $\eta$ 或 $\delta$ 的共尾度

**精确命题（待检）**：

$$(\mathrm{T2})\qquad
\exists\,\mathbb P\in V\ \exists G\ \big(V[G]\models\mathsf{ZF}(j)\wedge\operatorname{cf}^{V[G]}(\delta)=\omega\big)
\ \Longrightarrow\ \bot.$$

**(1) 先回答「改得动吗」**

- $\eta=\sup_n\eta_n$ 已 $\operatorname{cf}(\eta)=\omega$（第 33 轮构造，`WellorderedBounds.md` §5）。
  **无共尾度可改。**
- $\delta=\eta^+$ 已知在 $V$ 中正则：

  由 Goldberg Cor 2.18 给 $\operatorname{cf}(\eta^+)\ge\eta_n$ 对各 $n$，
  取上确界得 $\operatorname{cf}(\eta^+)\ge\eta$；
  非零极限序数的共尾度是正则基数，不能等于奇异的 $\eta$，故 $\delta$ 正则。

所以目标是 $\delta$。

**(2) Prikry 用得上吗**

需要 $\delta$（或 $\eta$）上的**正规测度**。
项目只有 Goldberg 给「闭无界多个 $\kappa$ 使 $\kappa$ 或 $\kappa^+$ 可测」的接口
（`work/05_literature.md` L2、L10）。
这不指定任何特定 $\delta$。
即便知道某处可测，也拿不到 $\delta$ 上的测度。

即便拿到 $U$，无选择下的 Prikry 力迫理论**已有预印本**
（Adkisson–Ben Neria, arXiv:2511.07622, 2025-11；§4：Prikry property 可在不用 Dependent Choice 下验证）。
它的结论对 V2 不利：

- **强极限基数在 Prikry 扩张中不被塌缩**（Cor 6）；
- 共尾度能改，但改法受 indecomposability 控（§4）。

用它是一个已知框架，不是新矛盾源（红线 3）。

**(3) 最硬的一刀：$j(\delta)=\delta$ 与 $\operatorname{cf}$ 改变不冲突**

$j(\delta)=\delta$ 是**序数等式**，力迫不改变序数。
$\operatorname{cf}(\delta)$ 是外部性质（新序列存在与否）。
把它变成 $\omega$ 之后，$j(\delta)=\delta$ 仍然为真。
**正则 → 奇异只改了一个外部性质，不是任何 $j$-等式被破坏。**

**红线段 1 与红线 2 都压不死它，但这一步根本不产生矛盾。**

**(4) 「看似能突破」的陷阱（必须自检）**

可能想把第 33 轮的结果抽成一条定理：

$$\mathsf{ZF}(j)\vdash\text{「存在 }\eta,\delta\text{ 使 }\delta=\eta^+\text{ 正则」},$$

再在 $V[G]$ 中（若 $V[G]\models\mathsf{ZF}(j)$）用本定理，与 $\operatorname{cf}(\delta)=\omega$ 矛盾。

**这是存在性定理的误用。**

那条定理的唯一断言是「存在某个 $\eta$、某个 $\delta=\eta^+$ 正则」。
$V[G]$ 中 $\eta,\delta$ 是旧宇宙的序数；
$\mathsf{ZF}(j)$ 只保证在 $V[G]$ 里**存在**另一对
$(\eta',\delta')$（无界多个 almost supercompact 的极限），
并不保证**原有 $\delta$** 满足 $\delta=(\eta')^+$
或「是 almost supercompact 序列极限的后继」。

Prikry 扩张会改「哪些基数是什么性质」。
把存在性定理定位到具体 $\delta$，是无效推理。

**结论：V2 的死因是逻辑类型错误（存在性 ≢ 全称），不是技术困难。**

**(5) 红线复检**

- **红线 1**：即使「$\delta$ 正则性」路线跑通，其局部内容
  （力迫改 $\operatorname{cf}$ → 某性质破坏）在 $\mathsf{ZFC}$ 里是标准已知
  （Easton / Prikry / Radin），并不需要 $j$；
  能出矛盾的只能是 $j$ 的那一侧，而 $j$ 的那一侧已被 (4) 卡住。**判红。**
- **红线 2**：Prikry 力迫的正规测度在 $\mathsf{ZF}$ 中良基性要单列。
  Adkisson–Ben Neria §2：无 DC 时 $\sigma$-完备超滤子的良基性要 assume，
  或由 almost supercompact 提供（Theorem 12）。
  若用「ultrafilter 即良基」就是暗用 $\mathsf{DC}$。**判红。**
- **红线 3**：只重证「奇化共尾度」这一已知技术，且 Prikry in ZF 已在 arXiv:2511.07622 里做完。**判红。**
- **红线 4**：不撞 NS1–NS5、不撞 19–27 轮读数外壳。**干净但仍死。**

---

### 1.3　V3（自拟）：$j$-不变 Levy 塌缩与 master condition

**构造**：因第 33 轮已经证明 $j(\eta)=\eta$、$j(\delta)=\delta$，故取

$$P\ =\ \mathrm{Fn}(\omega\times\eta,\ \eta,\ <\omega)\quad(\text{有限部分函数}),\qquad j(P)=P.$$

于是通过「逐点作用在条件上」，$j$ 给出 $P$ 的一个**外部自同构**
（不是 $V$ 里的集合：$j$ 是类，$j(p)$ 对每个 $p$ 由父级约束确定）。
尝试 lift：

$$(\mathrm{T3})\qquad j\text{ 能否 extend 成 }V[G]\text{ 的类自嵌入，使 }V[G]\models\mathsf{ZF}(j)\text{？}$$

**检验三件必须同时做到的事**：

1. **$j``G$ 是 $P$ 上的滤子。**
   向下封闭 ✓（$G$ 向下封闭，$j$ 保相容性）。
   **向上封闭 ✗**：$j``G$ 的元素数 $\eta$，其上界条件 $\bigcup j``G$ 可能是大小为 $\eta$ 的偏函数，
   不是 $P$ 的条件（$P$ 是有限部分函数）。
   改让 $P$ 允许 $<\eta$-部分函数也无用：有限条件与主条件（master condition）的时延失配是标准的。
2. **$j``G$ 泛型。**
   它不与所有稠密集相交：**泛型是 $V$ 侧稠密集的性质，$j``G$ 并不由 $V$ 侧的对角化得到**。
   标准提升引理要求 $j``G\subseteq G'$ 对某 $V[G]$ 的泛型 $G'$；
   这需要「$j``G$ 能塞进 $G$」：不可能，因为 $G$ 是超滤且 $j$ 移动 $\eta$ 的坐标。
   若改取 $G'=G$，需 $j``G\subseteq G$；但 $j$ 非平凡，
   $\exists p\in G$ 使 $j(p)$ 借用了 $\eta$ 之上的坐标（实际上 $j``\eta$ 在 $\eta$ 中，$j$ 只把坐标放在 $\eta$ 之内），
   于是「$j(p)\subseteq\eta$」成立，但「$j(p)\in G$」不成立 —— 二者无蕴含。
3. **$V[G]$ 里 $j$ 还是对象吗？**
   同上 V1：$j$ 不可定义。
   **没有第 3 项，前面两项怎么做都不形成「$V[G]\models\mathsf{ZF}(j)$」这一断言。**
4. **即使 1–3 都过关，得什么？**
   得 $V[G]\models\mathsf{ZF}(j)$，且 $j$ 仍满足 $j(\eta)=\eta$、$j(\delta)=\delta$。
   **这与 $V$ 里本来的假设同型（同强度，甚至更弱）——并不产生任何矛盾**，
   也不提供 $V$ 里本来就没有的等式。

**红线复检**：

- **红线 1**：V3 全程只用到「$j$ 固定 $\eta,\delta$」+「$P$ 可良序」。
  这两条在 $\mathsf{ZFC}+\mathrm{I1}$ 的片段里一样成立
  （$V_{\lambda+1}$ 内的类嵌入也固定 $\lambda$，对 $V_\lambda$ 内的 Levy 塌缩同构）。
  **V3 完全落在红线段 1 内，无外推。**
- **红线 2**：$\mathrm{Coll}(\omega,\eta)$ 的泛型界定要用「对稠密集族的选取」；
  在 $\mathsf{ZF}(j)$ 里 $\neg$AC 已成立（$\eta$ 上稠密族的族可以是不可选择的），
  所以第 2 项的「$G$ 存在」本身在 $\mathsf{ZF}(j)$ 里是更强的声称
  （$\mathsf{ZF}$ 中力迫扩张的存在需 CTM / Boolean 值模型；后者用极大原理）。**判红。**
- **红线 3**：Levy–Solovay 型 lift 是标准结果；
  V3 的「新内容」全在「$P$ 是 $j$-不变的」这个 33 轮已经给的观察，零新增。**判红。**

**V3 只剩一条可复用的副产品**（备查，观察级，不入主线）：

**$P$ 是 $j$-不变的 $\Leftrightarrow$ $P$ 由 $j$-固定参数（如 $\eta,\delta$）定义。**

这是一条可复用的元事实，但方向与主线的需要相反
（主线要的是「$j$ 移动某物」，这里 $j$ 不动任何 $P$ 的内容）。

---

## 2　存活候选的最小试金石引理

**本方向无存活候选（0/3）。**

为后续可能的复核，写出**若有人要复活 NS7 必须先过的最小检验 T7**，以及它的判法。
这不是存活，而是判死模板。

$$(\mathrm{T7})\quad
\begin{aligned}
&\text{在 }\mathsf{ZF}(j)\text{ 内取 }\eta,\delta\text{（第 33 轮规格：}\operatorname{cf}(\eta)=\omega,\ \delta=\eta^+,\\
&\qquad \Theta(V_\eta)=\delta,\ j(\eta)=\eta,\ j(\delta)=\delta\text{）。}\\
&\text{若存在 }\mathbb P\in V\text{（}\mathbb P\text{ 可良序）与 }\mathbb P\text{-泛型 }G\text{，}\\
&\qquad \text{使 }V[G]\models\mathsf{ZF}(j_{\mathrm{ext}})\text{ 且 }j_{\mathrm{ext}}\text{ 固定 }\eta,\delta,\\
&\text{则 }\mathsf{ZFC}+\mathrm{I1}\vdash\bot\ \text{或 }\mathsf{ZF}(j)\vdash\text{一条尚缺的元定理。}
\end{aligned}$$

**判法（三步，任一步挂即判死）**：

1. **外推检查**：把 T7 里每一处「$j$ 的全局性」替换为
   「$j:V_{\lambda+1}\to V_{\lambda+1}$ 的 $\mathrm{I1}$ 版」。
   若论证照旧通过，则 T7 至多推出「$\mathrm{I1}$ 不一致或 $\mathsf{ZF}$ 缺元定理」——
   **按红线 1 直接判死**（本轮已证 3/3 都通过此检查）。
2. **极大原理检查**：把 T7 的论证里每一处 $\Vdash\exists$ 找出来，
   看是否都有序数上界（Miller Prop 3 适用）。
   有任意一处是「存在集合 / 存在类」，则该步立法失败（Miller Thm 2）。
   本轮 3/3 都失败于此。
3. **类不可定义检查**：把 T7 里的 $j_{\mathrm{ext}}$ 换成「任一集合参数 + 公式」。
   若公式必须参用 $j$ 自身，则该步违 Suzuki / G–S。
   本轮 3/3 都失败于此。

**T7 的精确 test 值**：

T7 在本轮**已被三步判死**（1✓ 3/3、2✓ 3/3、3✓ 3/3）。
因此**复活 NS7 需要每个变体同时破这三步，或收集三条外部结果**。
当前无已知候选。

**一轮内可证 / 可否的最小试金石引理（不列存活，只记问题）**：

- **Q7a（可否）**：在 $\mathsf{ZF}(j)$ 里，是否存在 $\mathbb P$、其 $\mathbb P$-泛型 $G$，
  与 $V$ 上可定义（不能用 $j$）的 $j_{\mathrm{ext}}$，使 $V[G]\models\mathsf{ZF}(j_{\mathrm{ext}})$？
  —— 若否，V1/V3 这一族**全部**关闭；
  这个问题的答案只需审查 Suzuki 式论证能否抬到扩张。
- **Q7b（可否）**：是否存在 $\mathsf{ZF}(j)$ 的模型 $V$ 与 $V$ 里可定义的扩张 $V[G]$，
  在 $V[G]$ 里 $\operatorname{cf}(\delta)=\omega$ 而 $j$ 固定 $\delta$？
  —— 若存在，只是「正则 → 共尾度」的自然改变，**不产生矛盾**，
  从而不许把它当候选。

---

## 3　死胡同墓碑

1. **墓碑 N7-1（力迫元定理 + 无 AC）**：
   $\mathsf{ZF}$ 上力迫的极大原理 $\Leftrightarrow$ AC（Miller, arXiv:1105.5324, Thm 2）。
   任何以 $\Vdash\exists\longrightarrow\exists\tau$ 为步子（对集合量词）的「$j$ 提升」都要先要 AC，
   而 $\mathsf{ZF}(j)$ 已证 $\neg$AC。
   **允许的特例**：量词只有序数上界（Prop 3）—— 这对「存在一个类嵌入」不够。
2. **墓碑 N7-2（类 $j$ 不可定义）**：
   Suzuki 1999；G–S 2006.01103 Thm 1.1（奇偶层的可定义性周期）。
   $j$ 不在 $V[G]$ 里可被直接命名；
   任何「$V[G]\models\mathsf{ZF}(j)$」的断言都需要一个新论证，
   而第 33 / 37 轮的所有 $j$-固定推理都在 $V$ 内部、无提升。
3. **墓碑 N7-3（对称模型的 $\neg$AC 是已知的）**：
   $\mathsf{ZF}(j)\vdash\neg\mathsf{AC}$（Kunen 1971，BKW 2019）。
   BKW 已算出「Berkeley 推出 $\operatorname{cof}(\delta_0)$-DC 失败」（Cutolo）。
   对称扩张能做的「造 $\neg$AC」不是新矛盾维度，**零收益**；
   若得到的是别的选择失效，也只是另一个已知方向的另一个例。**红线 3 命中。**
4. **墓碑 N7-4（$j$-不变力迫只能复述假设）**：
   $j(\eta)=\eta,j(\delta)=\delta$ 给了 $j(P)=P$，
   但 lift 出来的仍是 $j(\eta)=\eta,j(\delta)=\delta$，没有任何新等式；
   若 $j``G$ 与 $G$ 生成两个扩张，也只是「$j$ 不是 $V$-自同构」的日常。
   **观察级，不入主线。**
5. **墓碑 N7-5（Prikry 扩张不能定位原 $\delta$）**：
   **「$\mathsf{ZF}(j)\vdash$ 存在正则 $\delta$」是存在性定理，不是全称性质。**
   用它给具体 $\delta$ 加「正则」是无效推理（V2 的根本漏洞）。
   力迫会修「哪些基数是什么性质」，但不能把存在性变成对指定对象的断言。
6. **墓碑 N7-6（$\operatorname{cf}$ 改变不动序数）**：
   $j(\delta)=\delta$ 是序数等式，$\operatorname{cf}(\delta)$ 是外部性质；
   使其为 $\omega$ 不构成与任何 $j$-等式的冲突。
   **这一条解释了为什么 V2 的「直接冲突」路从一开始不成立。**
7. **墓碑 N7-7（Prikry in ZF 已有人做）**：
   Adkisson–Ben Neria（arXiv:2511.07622）已把无 DC 下的树-Prikry / 张量 Prikry 做出一遍，
   并给出「强极限基数不被塌缩」等限制。
   本方向的任何「在 ZF 里 Prikry 改共尾度」的精妙步骤都已在这个模型里被记录，属重复劳动（红线 3）。
8. **墓碑 N7-8（一阶量词误用）**：
   任何「$\mathsf{ZF}(j)\vdash\neg\mathrm{SCH}(\text{某})$ 之类」重证已由 NS3 自爆记下
   （`work/28_deepseek_screening_summary.md` §1 NS3-C1），本方向无新内容可叠。

---

## 4　自检声明

### 4.1　四项强制自检

- **I0/I1 校准**：
  V1 的**陈述**需要 $j$ 全局（不在 I1 内），但 V1 的**机械**（对称/力迫）全在 $\mathsf{ZFC}$ 里，
  因此产生的任何矛盾最多是 $\mathsf{ZFC}$ 内部或 $\mathsf{ZFC}+\mathrm{I1}$ 型；
  V2 的局部（改共尾度）在 $\mathsf{ZFC}$ 里是标准；
  V3 全程只用「$j$ 固定 $\eta,\delta$」+「$P$ 可良序」，在 $\mathsf{ZFC}+\mathrm{I1}$ 里同构成立。
  **3/3 未过关。**
- **无选择底线**：
  3/3 都要 AC 或代替品（极大原理、稠密集族选择、良基超滤子）。
  $\mathsf{ZF}(j)$ 已证 $\neg\mathsf{AC}$，**根因**在此。**3/3 未过关。**
- **已知文献边界**：
  对称 $\neg$AC 是 Kunen/BKW/Cutolo 已知方向；
  Prikry in ZF 已在 2511.07622 里；
  Levy–Solovay lift 是标准。**3/3 未过关。**
- **禁撞区**：
  不撞 NS1–NS5 判死路线（迭代 / 基数算术 / Berkeley 阶梯 / 内模型 / 超滤子代数）；
  不撞第 19–27 轮读数外壳（$R(t)$、$H_B$、`LagCancellation`）；
  不撞方案一/三的 N1–N4（HOD amenability / 弱正规理想 / 全局分离 / 临界序列反射）。
  **此项 3/3 通过**——这也是本方向唯一「合格」的一条，
  即它干净地来、干净地去。

### 4.2　三堵墙自检

- **不动点逃逸墙**：
  V1/V3 全在 $\eta,\delta$ 固定的区域；
  $\operatorname{Fix}(j)$ 在 $[\kappa,\lambda)$ 全无点（第 33 轮）。
  本方向不试图在此域上做新动作，**不撞**。
- **HOD amenability**：
  V1 的对称模型与 V3 的 Levy 塌缩都不构建 HOD 的类谓词，无 amenability 要求，
  **不撞**（但也无收益，红线 2 在别处挡）。
- **缺 AC/DC**：**撞墙**（本方向的根本死因）。

### 4.3　「看似能突破」的自检（必须被驳倒的那条）

- **假想方案**：
  在 $\mathsf{ZF}(j)$ 里取 $P=\mathrm{Coll}(\omega,\eta)$，
  用 $j(P)=P$ 把 $j$ 抬到 $V[G]$，
  在 $V[G]$ 里「$\delta$ 被改小，但同时 $\mathsf{ZF}(j)$ 证明了 $\delta=\eta^+$ 正则」→ 矛盾。
- **驳倒**：
  - **(a)** 这条推理需要 $V[G]\models\mathsf{ZF}(j)$ 先立得住，
    而立它就需要一个「$j$ 在扩张里的定义」——Suzuki 不许；
  - **(b)** 即便立住，$\mathsf{ZF}(j)$ 的「$\delta$ 正则」是全称于它自己的 $\delta$，
    在 $V[G]$ 里被改写的那个 $\delta$ 不一定是它自己的 $\delta$；
  - **(c)** 即便定位成功，这条矛盾在 $\mathrm{I1}$ 片段也成立 ⇒ 红线 1。
  
  三重驳回，**该思路不能过。**

### 4.4　I1 校准反例自检

取 $\mathsf{ZFC}+\mathrm{I1}$（$j:V_{\lambda+1}\to V_{\lambda+1}$）与
$\eta=\lambda$、$P=\mathrm{Fn}(\omega,\lambda,<\omega)$。
因 $\lambda$ 是固定点，$j(P)=P$。

$V[G]$ 里 $\operatorname{cf}(\lambda)=\omega$，$j$ 固定 $\lambda$。
**完全同构且 $\mathrm{I1}$ 并不产生矛盾**（它是标准一致强度）。
这确认了 V2/V3 的「$\operatorname{cf}$ 改变 vs $j$ 固定」不可能是矛盾源。

**校准反例成立，3/3 判死。**

### 4.5　未做与边界

- 未改成 $0^\#$ / Silver indiscernible 的力迫；
  未涉及 class forcing（类力迫的 tameness / replacement monotonicity 问题在 ZF 里更糟，
  见 Matthews arXiv:2009.01127，其 §7 指对称子模型可掉 Collection）。
- 未跑 Lean；未报「已证一致性 / 不一致性」；未把判死写成独立性定理。
- 未读 `work/gpt_log/`、`D:\CodexData\`；未改任何 canonical 文件。

### 4.6　引用清单

- Miller, *The maximum principle in forcing and the axiom of choice*,
  arXiv:1105.5324（Thm 1、Thm 2、Prop 3；极大原理 ↔ AC）。
- Adkisson–Ben Neria, *On the strength of ultrafilters above choiceless large cardinals
  and their Prikry forcings*, arXiv:2511.07622（§2、§4、Cor 6、Thm 7）。
- Matthews, *Taking Reinhardt's Power Away*, arXiv:2009.01127（§7 对称子模型掉 Collection）。
- Monro, *On generic extensions without the axiom of choice*, JSL 48 (1983) 39–52
  （$M\models\mathsf{ZF}$ 的 generic extension 仍是 ZF 模型）。
- 项目内：`work/05_literature.md`（L2、L5、L6、L10）、`01_主线/WellorderedBounds.md` §5、
  `01_主线/Round35Summary.md`、`01_主线/Round37Summary.md`、
  `work/28_deepseek_screening_summary.md`。

---

**一行总结**：

**NS7 三个变体全判【明确死胡同】。**
主因是力迫元定理在无 AC 下失效（极大原理 ⇔ AC）
+ 类 $j$ 不可定义使任何集合大小扩张里无 $j$ 的对象
+ 对称性要造的 $\neg$AC 已由 $\mathsf{ZF}(j)$ 自证（红线 3）。
