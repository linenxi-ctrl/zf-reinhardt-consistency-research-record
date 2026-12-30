# DeepSeek 转型第一批任务书（NS1–NS5）：新方向「一轮死胡同初筛」

编制日期：2026-12-28
编制角色：Gemini（副主理 / 路由与复核关口）
执行角色：DeepSeek-V4.1 Flash（主代理拆分 5 个并行子代理）
任务性质：**纯战略快检与死胡同初筛（不深推、不写完整长证明、不写 Lean、不审旧文档）**

---

## 一、任务定位与绝对纪律（必读）

从本批开始，**停止对第 1–27 轮旧文档的例行逐行审校**，将 DeepSeek 的并行算力全部投入**新方向的一轮可行性初筛**。

### 核心执行规则（严禁越界）
1. **只筛不推（1-Round Screening Only）**：
   - 每个子代理负责一个独立的大方向（可在该方向内部头脑风暴 2–3 个具体切入变体）。
   - **有明显阻碍 / 死胡同**：立刻判死，用最短、最锋利的数学语言写出精确的阻碍机制，**停止**。
   - **暂未发现明显阻碍**：写清楚「核心机制 + 动用了 $j:V\to V$ 的哪条新全局性质 + 一个 1 轮内可证或可否的最小试金石引理」，**立即停笔，绝对不要自行往下展开完整证明**（后续由 Gemini 复核完案后再决定是否批准推进或移交 GPT Max）。
2. **四大绝对禁区（禁止撞车与重复造轮子）**：
   - **禁区 1（GPT Max 正在主攻的方向二）**：严禁触碰「共同见证 / 相干超幂 / 种子级共同见证 / 可数测试同步 / 可数辅助行打包为 $j$-相容种子系统」（即 `MatchedSuccessors`、`BoundedProfiles`、`work/ds_D_common_witness.md` 一线）。
   - **禁区 2（已触及锐性天花板的第 19–27 轮读数与外壳线）**：严禁继续在两图 $(d,e)$ 的全序读数 $R(t)$、轨道外壳 $H_B$、步数消去 `LagCancellation` 上做小修小补。
   - **禁区 3（已被外部 AI 证否/卡死的方向一原表述）**：严禁重提“最小失败秩 $\rho^*\ge\kappa \implies j(\rho^*)>\rho^*$”（已被不动点逃逸墙与 $\mathrm{I1}$ 校准卡死，除非你能先独立给出把 $\rho^*$ 强行压入无不动点区间 $[\kappa_n,\kappa_{n+1})$ 的全新机制）。
   - **禁区 4（已被外部 AI 证否的方向三原表述）**：严禁重提“在 $V$ 侧把 $\mathcal J$ 扩成弱正规理想保 $S_c$ 为正”（定理 N2 已证否）、“在 $j$-不变理想中造 $S\in\mathcal I^+\land j(S)\in\mathcal I$”（定理 N3 重言式）、或“用局部 $Q_i$ 尾列证明 $j\restriction\mathrm{HOD}$ 的 $\omega$-可和性”（定理 N4 已锁死）。
3. **强制四道快检红线（每个候选子变体必须逐条过检）**：
   - **红线 1（$\mathrm{I0}/\mathrm{I1}$ 强度校准）**：这条论证如果只把 $j$ 限制在 $V_\lambda$ 或 $V_{\lambda+1}$ 或 $L(V_{\lambda+1})$ 上，是不是依然成立？如果是，那它在 $\mathsf{ZFC}+\mathrm{I1}$ 或 $\mathsf{ZF}+\mathrm{I0}$ 中就相容，**不可能**推出 $\mathsf{ZF}(j)$ 矛盾（直接判死！）。
   - **红线 2（无选择公理底线）**：有没有暗用 $\mathsf{AC}$、$\mathsf{DC}$、$\mathsf{AC}_\omega$、超滤子引理，或把 $\mathsf{ZFC}$ 才成立的良基性/基数算术直接搬进 $\mathsf{ZF}(j)$？
   - **红线 3（已知文献边界）**：是否只是重证了已知的“$\mathsf{ZF}(j)$ 推翻 $\mathsf{AC}$ / $\mathrm{DC}_\lambda$”（Kunen 1971 / BKW 2019 / Goldberg / Schlutzenberg），而并没有推翻纯 $\mathsf{ZF}(j)$？
   - **红线 4（只读纪律）**：严禁修改任何已有主线或评估文件，严禁新建 Lean 文件，严禁读取 `work/gpt_log/` 或 `D:\CodexData\`，严禁宣称 $\mathsf{ZF}(j)$ 已被证伪或证相容。

---

## 二、5 个并行子代理初筛任务（NS1–NS5）

请主代理并行启动 5 个子代理，各自独立产出简明精悍的初筛报告（每份控制在 300–500 行内，重密度、轻灌水），最后汇总至 `work/28_deepseek_screening_summary.md`。

---

### 子代理 NS1：方向 A — 超幂线性迭代与直接极限良基性（Linear Iterability & Direct Limits）

- **输出文件**：`work/ds_NS1_iterated_ultrapowers.md`
- **初筛方向**：
  - 跳出两图局部求值 $(d,e)$，直接考察全局嵌入 $j:V\to V$（或 $j$ 导出的长扩展子 $E_\alpha$ / 片段 $j\restriction V_\alpha$）的**线性迭代超幂** $(M_\alpha, j_{\alpha,\beta})$（包括到 $\omega$ 步、$\omega_1$ 步及更高序数步的直接极限）。
  - 头脑风暴并快检 2–3 个具体切入点，例如：
    1. 迭代 $j$ 本身（或 $j\restriction V_\Gamma$）形成的直接极限系统在某个极限步（如 $\omega$ 步或超过 $\lambda$ 的某正则步）能否导出非良基链？
    2. 在无选择 $\mathsf{ZF}(j)$ 中，线性迭代 $j$ 与 Goldberg/Schlutzenberg 已知的“嵌入唯一性/吸收性”结合，能否在某个高于 $\lambda$ 的层级导出两个不相容的直接极限？
    3. 你自行构想的 1 个该领域变体。
- **重点排雷**：
  - 形成第 $\omega$ 步迭代超幂并证明其良基性在无 $\mathsf{DC}$ 时本就会失效吗？还是说即便没有 $\mathsf{DC}$，由 $j:V\to V$ 自身的初等性反而能直接内嵌保证迭代良基（从而推不出矛盾）？
  - 过检 $\mathrm{I1}$/$\mathrm{I0}$ 校准：若该论证在 $j:V_{\lambda+1}\to V_{\lambda+1}$ 上就能跑通，立即判死。

---

### 子代理 NS2：方向 B — 无选择基数算术、$\Theta(V_\alpha)$ 跳变与共尾度/组合约束

- **输出文件**：`work/ds_NS2_cardinal_arithmetic_pcf.md`
- **初筛方向**：
  - 考察纯 $\mathsf{ZF}(j)$ 在 $\lambda = \sup_n \kappa_n$ 及其上方基数（$\lambda^+$、$\lambda^{++}$、$\Theta(V_\lambda)$、$\Theta(V_{\lambda+1})$ 等）上强加的**基数算术、共尾度与分割/Jónsson 组合约束**。
  - 头脑风暴并快检 2–3 个具体切入点，例如：
    1. 绕开 Kunen 定理依赖的 $\mathrm{AC}$/$\omega$-Jónsson 函数，在纯 $\mathsf{ZF}(j)$ 下考察 $\Theta(V_\lambda)$ 与 $\lambda^+$ 的共尾度、强分割性质或 club-guessing 变体，是否能制造无选择组合冲突？
    2. 利用 $j$ 在整个 $\mathrm{Ord}$ 上都满足初等性（不仅仅是 $V_{\lambda+1}$），考察真类长序列 $\langle \Theta(V_\alpha) : \alpha \in \mathrm{Ord} \rangle$ 或 Hartogs 函数 $\aleph(\cdot)$ 在 $j$-不动点与非不动点间的跳变，能否导出矛盾？
    3. 你自行构想的 1 个该领域变体。
- **重点排雷**：
  - 严查是否只是重证了“$\mathrm{DC}_\lambda$ 失败”或“$\lambda^+$ 上无 $\omega$-Jónsson 函数”（已知在 $\mathsf{ZF}(j)$ 下合法，不构成矛盾）。
  - 严查是否暗用了 $\mathsf{AC}_\omega$ 或“可数个正则基数的并”这类无选择禁区。

---

### 子代理 NS3：方向 C — $\mathsf{ZF}(j)$ 全 $j$-替代公理与 Reinhardt → Berkeley 无选择阶梯张力

- **输出文件**：`work/ds_NS3_berkeley_hierarchy_gap.md`
- **初筛方向**：
  - 专门挖掘**“$j$ 允许出现在分离与替代公理模式中”（即真正的 $\mathsf{ZF}(j)$，强于仅在 $\mathsf{ZF}$ 中存在 $j$）**所带来的全局反射与阶梯效应（参考 BKW 2019、Schlutzenberg 2020、Goldberg 关于 Reinhardt / total Reinhardt / super-Reinhardt / Berkeley 的已知工作）。
  - 头脑风暴并快检 2–3 个具体切入点，例如：
    1. 利用完整的 $j$-替代公理（$j$-Replacement），能否从单一 Reinhardt 嵌入推出某种过强的反射/不可定义性冲突（例如构造某种带 $j$ 谓词的全局秩函数与 $j$-初等性冲突）？
    2. 考察 Reinhardt 到 Berkeley / Club Berkeley 阶梯上的已知障碍：有哪些在 $\mathsf{ZF}(j)$ 中已经逼近上限的结构定理，是否存在尚未被封死的“上限撞击点”？
    3. 你自行构想的 1 个该领域变体。
- **重点排雷**：
  - 严查不要陷入“$j$-可定义类违反 Suzuki 不可定义性”的误区（Suzuki 说的是在 $\mathsf{ZF}$ 语言中 $j$ 不可由参数定义，并不矛盾于在扩张语言 $\mathsf{ZF}(j)$ 中把 $j$ 作为原始谓词加入！）。
  - 明确区分“把 Reinhardt 推向更强的大基数（如 super-Reinhardt / Berkeley，在文献中目前仍未证矛盾）”与“真正导出 $\bot$”。

---

### 子代理 NS4：方向 D — 参数内模型 $L(V_{\lambda+1})$、$L(V_\Gamma)$、$L[j]$ 的刚性与高阶延拓冲突

- **输出文件**：`work/ds_NS4_inner_models_L_V_lambda.md`
- **初筛方向**：
  - 既然方向三已证明 $\mathrm{HOD}$ 会被尾列 $Q_i$ 冻结，转向**非 $\mathrm{HOD}$ 的规范内模型**：如 $L(V_\lambda)$、$L(V_{\lambda+1})$、$L(V_\Gamma)$（$\Gamma > \lambda$ 为 $j$-不动点），或带 $j$-片段的内模型 $L(V_\lambda, j\restriction V_\lambda)$。
  - 头脑风暴并快检 2–3 个具体切入点，例如：
    1. 在 $L(V_{\lambda+1})$ 中，由 $\mathrm{I0}$ 理论已知具有极强的类似 $\mathrm{AD}$ 的精细结构（Woodin / Cramer / Shi）。当 $j$ 不仅是 $L(V_{\lambda+1})$ 的嵌入，而是整个 $V \to V$ 的全局嵌入（从而把任意高的 $L(V_\Gamma)$ 也初等映入自身，并移动远高于 $\Theta^{L(V_{\lambda+1})}$ 的序数）时，这种“高阶全局延拓”是否与 $L(V_{\lambda+1})$ 或 $L(V_\Gamma)$ 的内模型刚性/可定义性冲突？
    2. 考察 $j$ 在多个不同高度的内模型链 $L(V_{\Gamma_0}) \subseteq L(V_{\Gamma_1}) \subseteq \cdots$ 上的作用，能否迫使某个可定义序数落入无不动点区间 $[\kappa_n, \kappa_{n+1})$（即绕过方向一的不动点逃逸墙）？
    3. 你自行构想的 1 个该领域变体。
- **重点排雷**：
  - **第一杀手是 $\mathrm{I0}$ 校准**：任何只用 $j\restriction L(V_{\lambda+1})$ 就能跑通的论证一律判死！必须明确指出论证在哪里**实质动用了 $V_{\lambda+1}$ 之上的全局 $j$**。

---

### 子代理 NS5：方向 E — 无选择超滤子代数、Ketonen/Mitchell 序与全局良基性

- **输出文件**：`work/ds_NS5_ultrafilter_algebra_ketonen.md`
- **初筛方向**：
  - 跳出单点 $h$ 的两图递归，直接考察纯 $\mathsf{ZF}(j)$ 中由 $j$ 在全体序数上导出的**可数完备超滤子 / 扩展子代数**，以及它们上的全局偏序（Ketonen 序、Mitchell 序、Rudin-Keisler 序、超幂比较序）。
  - 头脑风暴并快检 2–3 个具体切入点，例如：
    1. Goldberg 的 Ketonen 序 / 超幂公理（UA）在无选择 $\mathsf{ZF}(j)$ 下有多少能幸存？在纯 $\mathsf{ZF}(j)$ 中，能否绕开 $\mathsf{DC}$ 直接把某条由 $j$ 构造的下降超滤子链映入 $\mathrm{Ord}$ 触发良基性矛盾？
    2. 考察 $j$ 自身导出测度的 Mitchell 序（如 Schlutzenberg 论文中对 Reinhardt 测度 Mitchell 序的分析）：在纯 $\mathsf{ZF}(j)$ 中，由 $j$ 构造的自包含测度链（$U \in j(U)$ 或更高阶）能否触发真正的良基性冲突，还是仅推出更强的反射？
    3. 你自行构想的 1 个该领域变体。
- **重点排雷**：
  - **第一杀手是无 $\mathsf{DC}$ 良基性**：在无 $\mathsf{DC}$ 的 $\mathsf{ZF}$ 中，构造出超滤子或超幂上的“无限下降链”**本身并不自动推出矛盾**，除非能无选择地把它映射成一条真正的序数严格递减列，或者证明对应的单个超幂本身非良基！请把这一点作为第一道测试死死卡住。

---

## 三、主代理汇总要求（`work/28_deepseek_screening_summary.md`）

请主代理在 5 个子代理全部完成后，输出一份高密度的决策总表 `work/28_deepseek_screening_summary.md`，严格包含以下 4 节：

1. **五方向初筛总表**：按 NS1–NS5 及其内部各子变体，逐一列出：`变体名 | 裁决（DEAD END / SURVIVED） | 死亡红线（如判死）或 动用的新 j 性质（如存活） | 推荐优先级（高/中/低/弃）`。
2. **存活候选清单（如有）**：把所有 `SURVIVED`（暂未发现明显阻碍）的候选按含金量排序，每条用不超过 15 行写清：
   - 核心思路；
   - 为什么躲开了 $\mathrm{I0}/\mathrm{I1}$、无 AC/DC、N1–N4 与 T2 读数壁垒；
   - **最小 1 轮试金石引理**（留给 Gemini 复核，决定是否批准推进或移交 GPT Max）。
   *(注：如果 5 个方向全部判死，如实汇报“0 个存活”，绝不为了交差硬凑假活路！)*
3. **高价值死胡同墓碑清单**：把判死变体中最有价值的“通用红线/障碍机制”提炼成 5–8 条短句，供后续排雷复用。
4. **自检声明**：确认全程只做了一轮初筛（未深推长证明）、未触碰四大禁区（特别是 GPT Max 方向二）、未修改主线文件、未新建 Lean 文件、未读 `work/gpt_log/` 或 `D:\CodexData\`、未对 $\mathsf{ZF}(j)$ 做越界断言。
