# work/ds_F_lean_new_lemmas.md — 子任务 F：Lean 4 形式化新引理（QiTail / CommonWitnessCriteria）

日期：2026-12-27　｜　执行：ds-f-lean（子任务 F）　｜　任务书：`work/18_deepseek_side_tasks.md` §1 子任务 F

**唯一写入的文件**（共 3 个，均新建）：

- `work/lean_drafts/QiTail.lean`（343 行，13 条 `#print axioms`）
- `work/lean_drafts/CommonWitnessCriteria.lean`（327 行，8 条 `#print axioms`）
- 本报告 `work/ds_F_lean_new_lemmas.md`

未修改 `01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/`、`README.md`、`STATUS.md`、`HANDOFF.md`、`PROJECT_MAP.md`，也没有改动任何已有 `.lean` / `.log`（项目根目录不是 git 仓库，故无法给出 `git status` 证明；可核对 `work/lean_drafts/` 下只有上述两个 `.lean`；本会话对 `05_Lean形式化/` 只做了只读阅读，未写入任何文件）。

> **skill 检查（铁律 6）**：本会话 `<available_skills>` 列出的为
> `diagnose-windows-sandbox-acl`、`dsh-doc`、`game-client-to-server-reverse`、`kiant-hoi4-*`（12 个）、`minimax-h3-local-pipeline`、`nms-base-build`、`office*`、`ppt-master`。
> **没有 Lean / 依赖类型论 / 证明审计相关 skill**（与 `work/06_lean_audit.md` §1.2 的检查一致）。故未加载任何 skill，直接用 `lean.exe` 复跑 + 文本判读完成。

---

## 0　一句话结论与边界

**结论（机器验证的抽象层）**：两条新文件均以 `lean -DwarningAsError=true` 零警告通过（退出码 0，stdout 只有 21 条 `#print axioms`，stderr 0 字节）；文件中零 `sorry`、零 `admit`、零 `axiom`、仅 `import Init`。它们证明了：

1. **尾序列最小反例引理的抽象版**：在任意类型 `O` 上，给定序列 `s : Nat → O → O`、映射 `j : O → O`、受控类 `K`、三分线性、最小反例原则，以及「尾不变 + 最小性沿 `j` 搬运 + 正确求值公式 `s i (j^i x) = j^{i+1}(x)`」这几条**假设**，有
   $$\forall x,\ K(x)\ \Longrightarrow\ \exists N\ \forall i\ge N,\ s_i(x)=x .$$
   这是 `work/01_Qi_audit.md` 定理 T / `work/02_repair_direction1.md` 引理 F 的抽象同型，**不是**对 $j,Q_i,\Gamma$ 的验证。另有：`j` 不动点被所有 `s_i` 固定的抽象引理、尾不变性、以及一个**锐性模型**：点态最终固定成立，但不成立统一阈值 $\exists N\forall x$。
2. **D1 的抽象判据**：若索引族是线性序、最小原则可用、族递减且非空，并且**任何**从底集 $W$ 到指标集的映射都有上界（这是 $\Theta(W)\le\operatorname{cf}(\theta)$ 的「无界映射」抽象形式），则交非空。
3. **D2′ 的显式反例（$\omega$ 版）**：在 `Nat → Bool` 上，有限非空支撑的函数族满足「每层有匹配见证」但「无共同见证」，相应的层集递减、非空、交为空；并给出原族上的无界「首个真值指标」映射，说明 D1 的 bounded 假设对该反例确实失败。
4. **DeepSeek B 定理 5.1 的抽象版**：对固定 $A$，若 $N$ 是由外延性 + 补对偶刻画的「超滤子代数」对象、$m_A\le\mathrm{id}$、且 BP 式 $A\in\mathcal B_*\iff E_A\notin N$ 成立（作为假设），则
   $$A\in\mathcal B_*\iff N(S_A)\iff \neg N(E_A),\qquad N(S_A)\iff \neg N(E_A).$$
   另加推论 5.2 的抽象版：若 $P,Q$ 在 $\mathcal B_*$ 上一致而 $A$ 分离它们，则 $A\notin\mathcal B_*$，从而 $N(E_A)$ 且 $N(S_A)$ 不成立。
5. **数量对账**：`#print axioms` 共 21 条；其中 4 条不依赖任何公理，其余只依赖 Lean 内核的 `propext` / `Classical.choice` / `Quot.sound`（分项计数：propext 15、Classical.choice 9、Quot.sound 16；同一条可含多个）。这些是 **Lean 元理论**公理，不是对象理论 $\mathsf{ZF}(j)$ 中加入了选择公理。

**边界（必须一起读）**：以上**全部是条件命题**（`∀ 类型 ∀ 函数 ∀ 谓词, 假设 ⇒ 结论`）。文件里没有 `V`、`ZF(j)`、`j : V → V`、`Q_i`、`F = j↾V_Γ`、`Γ`、`δ`、`h`、`V_h`、`HOD`、超滤子、`\Theta`、`cf`、`m_A`、`\mathcal B_*` 的任何定义；所有集合论内容都在**假设**里。**本报告不声称 $\mathsf{ZF}(j)$ 不一致，也不声称它一致**；Lean 通过不代表对 $j,Q_i,h,HOD,$ 超滤子的验证（铁律 2）。

---

## 1　结论（已证／条件成立／已否／未决）

### 1.1 分条裁决表

| # | 命题（抽象层） | 状态 | 说明 |
|---|---|---|---|
| F1 | 尾不变性：`Moved (Tail s) x ↔ Moved s x` | **已证**（Lean） | `tail_moved`；对应 `work/01_Qi_audit.md` (3.3) |
| F2 | `j` 把 `s` 送到尾序列：`(fun i => sm (s i)) = Tail s` | **已证**（Lean） | `tail_transport`，以 `hsm : ∀i, sm (s i) = s (i+1)` 为假设 |
| F3 | `j` 不动点被所有 `s i` 固定（用正确求值公式） | **已证**（Lean） | `fixed_of_j_fixed`，对应 (1.2)/(1.5)；不依赖任何公理 |
| F4 | **主定理（尾序列最小反例）**：`∀x∈K, ∃N∀i≥N, s i x = x` | **已证（条件于抽象假设）** | `controlled_eventuallyFixed`；见 §2.1 的 6 条假设 |
| F5 | 以「最小反例被 `j` 固定」为直接假设的版本 | **已证（条件于抽象假设）** | `controlled_eventuallyFixed_of_min_fixed`；不依赖任何公理（构造性） |
| F6 | 最小性搬运 + 三分 ⇒ 最小反例被 `j` 固定 | **已证**（Lean） | `min_fixed_of_transport` |
| F7 | 量词次序不可加强：存在点态成立但无统一阈值的模型 | **已证**（Lean） | `Model.sharpness` + `Model.model_hypotheses` |
| F8 | D1（递减非空族 + bounded ⇒ 交非空） | **已证（条件于抽象假设）** | `decreasing_intersection_nonempty`；`bounded` 的接口见 §4.3 |
| F9 | D2′（每层有见证、交为空；$\omega$ 版） | **已证**（Lean） | `d2_stage_matching`, `d2_family` |
| F10 | D2′ 的族上 `bounded` 假设失败（无界「首个真值指标」映射） | **已证**（Lean） | `d1_boundedness_fails` |
| F11 | 定理 5.1 的抽象版（BP 假设下） | **已证（条件于 BP 等假设）** | `weakNormal_equivalence`（只用 `propext`） |
| F12 | 推论 5.2(1)：分离集合不在 $\mathcal B_*$ | **已证**（Lean） | `not_Bstar_of_separated`；不依赖任何公理 |
| F13 | 推论 5.2(2)：分离集合 `N(E_A)` 且 `¬N(S_A)` | **已证（条件于 BP 等假设）** | `separated_E_mem`, `separated_strict_descent_not_large` |
| U1 | $\mathsf{ZF}(j)$ 不一致性／一致性 | **未决**（本任务无进展） | 抽象 Lean 不触及对象层 |
| U2 | `hiter`、`hmin`、`hK`、`hP`、`hminfix` 在 $\mathsf{ZF}(j)$ 中的兑现 | **未决**（未形式化） | 它们是假设；来源见 §3 |
| U3 | $\Theta(W)\le\operatorname{cf}(\theta)$ 的集合论实现（D1 的接口） | **未决**（未形式化） | Lean 用 `bounded` 直接假设，见 §4.3 |
| U4 | D2 的一般锐性、D3、D4 | **未形式化**（任务未要求） | 见 §4.7 |
| U5 | D2′ 对任意无限序数 $h$ 的版本 | **未形式化**（Lean 只做 $\omega$ 版） | 见 §4.4 |
| U6 | BP、弱正规性、$\mathcal B_*$、$m_A$ 的集合论内容 | **未形式化**（假设） | 见 §4.5 |

### 1.2 文件与验收（对照任务书）

- 验收命令（在 `work/lean_drafts` 目录内，逐文件）：

```powershell
& 'D:\lean4331\lean-4.33.1-windows\bin\lean.exe' -DwarningAsError=true QiTail.lean
& 'D:\lean4331\lean-4.33.1-windows\bin\lean.exe' -DwarningAsError=true CommonWitnessCriteria.lean
```

- 实际结果（见附录 A 的逐字输出）：

| 文件 | 退出码 | stderr | stdout | `#print axioms` 条数 |
|---|---:|---:|---:|---:|
| `QiTail.lean` | 0 | 0 字节 | 13 行 | 13 |
| `CommonWitnessCriteria.lean` | 0 | 0 字节 | 8 行 | 8 |
| 合计 | — | — | 21 行 | **21** |

- `lean --version`：`Lean (version 4.33.1, x86_64-w64-windows-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`。
- 两文件第 2 行均为 `set_option autoImplicit false`；仅 `import Init`（每文件仅 1 行 import，已 grep 核对）。
- 禁用项自检：`sorry`/`admit`/`native_decide` 零匹配；`^\s*(axiom|constant|opaque|unsafe|partial)` 零匹配。唯一 `noncomputable` 是 `CommonWitnessCriteria.firstTrue`（一个 `Classical.choose` 定义，不是公理）。
- 未在任何 `.lean` 留下 `.olean`/`.ilean`（使用单文件 `lean.exe` 编译，无 `-o`；且只在 `work/lean_drafts` 运行）。

---

## 2　精确命题与量词

记号：`s : Nat → O → O`；`Tail s i := s (i+1)`；`iterate j 0 x = x`，`iterate j (n+1) x = j (iterate j n x)`；`Moved s x := ∀ N, ∃ i, N ≤ i ∧ s i x ≠ x`；`EventuallyFixed s x := ∃ N, ∀ i, N ≤ i → s i x = x`；`LeRel lt a b := lt a b ∨ a = b`。

### 2.1 `QiTail.lean`

逐条（括号内是 Lean 名与所在行）：

1. **T1 尾不变**（`tail_moved`，:53）
   $$\forall s\,x,\quad \mathrm{Moved}(\mathrm{Tail}\,s)(x)\iff \mathrm{Moved}(s)(x).$$
2. **T2 搬运即尾序列**（`tail_transport`，:67）
   $$\forall sm\,s,\quad (\forall i,\ sm(s_i)=s_{i+1})\ \Longrightarrow\ (i\mapsto sm(s_i))=\mathrm{Tail}\,s.$$
3. **T3 搬运转到尾序列**（`moved_transport_to_tail`，:76）
   $$\forall sm\,s\,j,\ (\forall i, sm(s_i)=s_{i+1})\to
   (\forall x,\ \mathrm{Moved}(s)(x)\to \mathrm{Moved}(i\mapsto sm(s_i))(j\,x))
   \to \forall x,\ \mathrm{Moved}(s)(x)\to \mathrm{Moved}(\mathrm{Tail}\,s)(j\,x).$$
4. **T4 迭代固定**（`iterate_fixed`，:86）
   $$\forall j\,x,\ j\,x=x\ \Longrightarrow\ \forall n,\ \mathrm{iterate}\,j\,n\,x=x.$$
5. **T5 正确公式 ⇒ `j`-不动点被全体 `s_i` 固定**（`fixed_of_j_fixed`，:98）
   $$\forall j\,s,\ (\forall i\,x,\ s_i(j^i x)=j^i(j x))\ \Longrightarrow\
   \forall x,\ j x=x\ \Longrightarrow\ \forall i,\ s_i x=x.$$
   其中 $j^i x := \mathrm{iterate}\,j\,i\,x$，$j^i(j x)=j^{i+1}x$。这是第 14 轮勘误后的**正确公式** $Q_i(j^i(x))=j^{i+1}(x)$ 的抽象形式；**没有**使用错误公式 $Q_i(\alpha)=j^{i+1}(\alpha)$。
6. **T6 经典桥**（`eventuallyFixed_of_not_moved`，:111）
   $$\forall s\,x,\ \neg\mathrm{Moved}(s)(x)\ \Longrightarrow\ \mathrm{EventuallyFixed}(s)(x).$$
7. **T7 主定理（抽象版定理 T）**（`controlled_eventuallyFixed`，:127）
   假设（全部是 Lean 参数）：
   - `hlin : ∀ a b, lt a b ∨ a = b ∨ lt b a`（线性三分）
   - `minp : ∀ p : O → Prop, (∃ x, K x ∧ p x) → ∃ x, K x ∧ p x ∧ ∀ y, K y → lt y x → ¬ p y`（受控类上的最小原则）
   - `hK : ∀ x, K x → K (j x)`（$j$ 把受控类送入自身；对应 $j(\Gamma)=\Gamma$）
   - `htrans : ∀ x, Moved s x → Moved (Tail s) (j x)`（P 沿 $j$ 搬运；原文中由初等性 + $j(s)=\mathrm{Tail}\,s$ + 尾不变给出）
   - `hmin : ∀ x, K x → Moved s x → (∀ y, K y → lt y x → ¬ Moved s y) → ∀ y, K y → lt y (j x) → ¬ Moved s y`（最小性沿 $j$ 搬运）
   - `hiter : ∀ i x, s i (iterate j i x) = iterate j i (j x)`（正确求值公式）

   结论：
   $$\forall x,\ K(x)\ \Longrightarrow\ \exists N\ \forall i\ge N,\ s_i(x)=x.$$
   等价写法：$\forall x\in K,\ \neg\mathrm{Moved}(s)(x)$ 经 T6 得到上述。
   **量词次序**：`∀x ∈ K ∃N ∀i ≥ N`（逐点 $N=N(x)$）；**不是** `∃N ∀x ∀i≥N`（见 §4.6 的 F7 反例）。

8. **T8 打包搬运版**（`controlled_eventuallyFixed_transport`，:157）：与 T7 相同结论，把 `htrans` 换成 `sm : (O→O)→(O→O)`、`hsm : ∀ i, sm (s i) = s (i+1)`（即「`j` 把 `s` 送到尾序列」的显式搬运）与 `hP : ∀x, Moved s x → Moved (i ↦ sm (s i)) (j x)`。T8 由 T7 + T2 + T3 立即得到（`moved_transport_to_tail`）。
9. **T9 最小反例被 `j` 固定**（`min_fixed_of_transport`，:178）
   $$\forall lt\,j\,s\,K,\ \text{hlin}\to \text{hK}\to \text{htrans}\to \text{hmin}\to
   \forall m,\ K m\to Moved(s)(m)\to (\forall y, K y\to lt y m\to \neg Moved(s)(y))\to j m=m.$$
10. **T10 以 `h_min` 为假设的版本**（`controlled_eventuallyFixed_of_min_fixed`，:199）
    假设 `minp`、`hminfix : ∀ x, K x → Moved s x → (∀ y, K y → lt y x → ¬ Moved s y) → j x = x`、`hiter`；结论
    $$\forall x,\ K(x)\to \neg Moved(s)(x).$$
    对应任务书所说的 `h_min : 最小反例被 j 固定` 的直接抽象。该定理**不依赖任何公理**（Lean 核验为 "does not depend on any axioms"），即 T6 的经典桥都不需要；结论以 `¬Moved`（无 ∃N）呈现，故不经过排中/选择。
11. **锐性模型**（`Model` 段，:225–322）：
    - `s i y := if i ≤ y then y+1 else y`，`j y := y+1`。
    - `Model.no_uniform`（:297）：$\neg\exists N\,\forall x\,\forall i\ge N,\ s_i(x)=x$。
    - `Model.sharpness`（:306）：$(\forall x,\ \mathrm{EventuallyFixed}\,s\,x)\wedge\neg(\exists N\,\forall x\,\forall i\ge N,\ s_i x=x)$。
    - `Model.model_hypotheses`（:316）：上面 6 条假设在该模型上（取 `K = True`、`lt = Nat.lt`）逐条成立（以合取式给出）。
    结论：T7 的逐点量词次序是**可达的最强形式**；不能加强为统一阈值。

### 2.2 `CommonWitnessCriteria.lean`

1. **U1 D1 抽象版**（`decreasing_intersection_nonempty`，:50）
   假设：
   - `hlin : ∀ a b : I, lt a b ∨ a = b ∨ lt b a`（三分）
   - `hirr : ∀ a, ¬ lt a a`
   - `htrans : ∀ a b c, lt a b → lt b c → lt a c`
   - `minI : ∀ p : I → Prop, (∃ a, p a) → ∃ a, p a ∧ ∀ b, lt b a → ¬ p b`
   - `A : I → W → Prop`
   - `dec : ∀ a b, LeRel lt a b → ∀ w, A b w → A a w`（递减）
   - `nonempty : ∀ a, ∃ w, A a w`
   - `bounded : ∀ f : W → I, ∃ a : I, ∀ w : W, LeRel lt (f w) a`（任何 $W\to I$ 的映射有上界）

   结论：
   $$\exists w : W,\ \forall a : I,\ A(a)(w).$$
   这是 `work/ds_D_common_witness.md` 引理 D1（$\Theta(W)\le\operatorname{cf}(\theta)\Rightarrow\bigcap_{\xi<\theta}A_\xi\ne\varnothing$）的抽象形式，其中原假设被换成 `bounded`；两者在 $\mathsf{ZF}$ 中的对应未在 Lean 里验证（§4.3）。
2. **U2 D2′：每层有见证、无共同见证**（`d2_stage_matching`，:145）
   $$(\forall n,\ \exists f:\mathrm{Nat}\to\mathrm{Bool},\ S f\wedge \mathrm{Stage}\,f\,n)\ \wedge\
   \neg(\exists f,\ S f\wedge \forall k,\ f k=s_0 k),$$
   其中 $S f := \mathrm{FinSupp}(f)\wedge\mathrm{NonemptySupp}(f)$，`FinSupp f := ∃N∀n≥N, f n = false`，`NonemptySupp f := ∃n, f n = true`，`Stage f n := ∀k<n, f k = s0 k`，`s0 := fun _ => false`。见证用 `indicator n := fun k => decide (k = n)`；`indicator_S`、`indicator_stage` 给出每层的见证。
3. **U3 D2′：层集递减非空交空**（`d2_family`，:161）
   `A n f := S f ∧ Stage f n`；结论
   $$\bigl(\forall n,\exists f, A(n)(f)\bigr)\ \wedge\
   \bigl(\forall n\,m, n\le m\to\forall f, A(m)(f)\to A(n)(f)\bigr)\ \wedge\
   \neg(\exists f,\forall n, A(n)(f)).$$
4. **U4 D2′ 上 D1 的 bounded 失败**（`d1_boundedness_fails`，:212）
   记 `SType := {f : Nat → Bool // S f}`，`firstTrue f :=` 最小的真值指标（由 `nat_min` + `Classical.choose` 定义）；则
   $$\exists g : \mathrm{SType}\to\mathrm{Nat},\ \forall N,\ \exists f,\ N<g(f).$$
   这只说明 D2′ 的族**不满足** U1 的 `bounded` 假设，故不构成对 D1 的反例（它正是 D1 判据被违反时的现象）。
5. **U5 定理 5.1 抽象版**（`weakNormal_equivalence`，:238）
   假设：`lt : I → I → Prop`；`irrefl : ∀ a, ¬ lt a a`；`m : I → I`；`hle : ∀ a, lt (m a) a ∨ m a = a`；`N : (I → Prop) → Prop` 满足 `IsUltrafilter N`（只含两条：外延性 `N A ↔ N B` 当 `A ↔ B`；补对偶 `N A ↔ ¬ N (¬A)`）；`Bstar : Prop`；`BP : Bstar ↔ ¬ N (fun a => m a = a)`。

   结论：
   $$\bigl(B_*\iff N(S)\bigr)\ \wedge\ \bigl(B_*\iff \neg N(E)\bigr)\ \wedge\ \bigl(N(S)\iff\neg N(E)\bigr),$$
   其中 $E := \{a : I \mid m(a)=a\}$（`fun a => m a = a`），$S := \{a : I \mid m(a)<a\}$（`fun a => lt (m a) a`）。
6. **U6 推论 5.2(1)**（`not_Bstar_of_separated`，:269）
   $$\forall B_* : (I\to\mathrm{Prop})\to\mathrm{Prop},\ \forall P\,Q\,A,\
   (\forall B,\ B_*(B)\to (P B\iff Q B))\ \to\
   \bigl((P A\wedge\neg Q A)\vee(Q A\wedge\neg P A)\bigr)\ \to\ \neg B_*(A).$$
7. **U7 推论 5.2(2) 的 $E_A$ 部分**（`separated_E_mem`，:283）
   在 U6 的假设 + `BP : Bstar A ↔ ¬ N (m a = a)` 下，得 $N(E)$。
8. **U8 推论 5.2(2) 的 $S_A$ 部分**（`separated_strict_descent_not_large`，:299）
   在 U6 + U5 的全部假设下，结论
   $$N(E)\ \wedge\ \neg N(S).$$
   抽象含义：对分离集合，不存在弱正规 $N$ 使「$m_A(\xi)<\xi$」在 $N$-大集上成立。

### 2.3 与原文公式的逐字对应

| 原文 | Lean |
|---|---|
| (T) $\forall\alpha<\Gamma\,\exists N\,\forall i\ge N\,Q_i(\alpha)=\alpha$ | T7：`∀ x, K x → ∃ N, ∀ i, N ≤ i → s i x = x`（`K` 取 $x<\Gamma$ 时即 T） |
| (3.3) $P(\beta,\langle Q_{i+1}\rangle)\iff P(\beta,\langle Q_i\rangle)$ | T1 `tail_moved` |
| (3.1) $j(s)(i)=Q_{i+1}$ | T2（取 `sm = j` 的点态作用）；T8 的 `hsm` |
| (1.2) $Q_i(j^i(x))=j^{i+1}(x)$ | T7 的 `hiter`（`iterate j i (j x)`） |
| (1.5) $j(\alpha)=\alpha\Rightarrow\forall i\,Q_i(\alpha)=\alpha$ | T5 `fixed_of_j_fixed` |
| D1：$\Theta(W)\le\nu\Rightarrow\bigcap_\xi A_\xi\ne\varnothing$ | U1（`bounded` 为 $\Theta\le\nu$ 的抽象接口） |
| D2′：每层 $\chi_{\{\xi\}}$ 匹配 $s_0\equiv0$ 但 $s_0\notin S$ | U2/U3（$\omega$ 版） |
| 定理 5.1：$A\in\mathcal B_*\iff\{m_A<\xi\}\in N\iff\{m_A=\xi\}\notin N$ | U5 (U6–U8 为推论 5.2) |
| 推论 5.2：BK 分离集合的 $N$-测度 | U6–U8 |

---

## 3　逐条依赖清单（含是否用选择）

### 3.1 `QiTail` 的假设 → 原文来源

| Lean 假设 | 在原文对应 | 原文状态 | 是否在 Lean 中证明/验证 |
|---|---|---|---|
| `lt`、`hlin` | 序数 $< \Gamma$ 的线性序 | ZF 定理 | **否**（抽象参数） |
| `minp` | 序数良序的最小原则 | ZF 定理 | **否**（抽象参数；以 `p` 任意谓词形式给出） |
| `hK : K x → K (j x)` | $j(\Gamma)=\Gamma$，故 $x<\Gamma\Rightarrow j(x)<\Gamma$ | 项目设定（第 14 轮口径） | **否** |
| `htrans` | 沿 $j$ 搬运「$P(\alpha,s)$」：用到 $j$ 初等、$j(s)$ 是尾列、$P$ 尾不变、$j(\Gamma)=\Gamma$ | 原文由这些事实推出 | **部分**：尾不变（T1）与 $j(s)=\mathrm{Tail}s$（T2）已形式化；**初等性搬运本身未形式化**，作为假设 |
| `hmin` | 沿 $j$ 搬运「$\alpha$ 是最小反例」 | 原文由初等性 + 尾不变 + $j(\Gamma)=\Gamma$ 丢推 | **否**（作为假设；见 §4.2） |
| `hiter` | $Q_i(j^i x)=j^{i+1}(x)$（第 14 轮勘误后的正确公式） | 原文已证（定义 + 元素性） | **否**（作为假设；它是正确公式，不是错误公式） |
| `hsm : ∀i, sm (s i) = s (i+1)` | $j(Q_i)=Q_{i+1}$ | 原文已证（$Q_i$ 的取值迭代） | **否**（作为假设） |
| `hminfix` | 最小反例被 $j$ 固定（任务书的 `h_min`） | 由 `hmin`+`hK`+`htrans`+三分得到（T9 已抽象形式化） | T9 给出这条推导 |
| `Model.s`、`Model.j`、`hiter` 等 | 无（用于反例的示意模型，不是 ZF 对象） | — | 模型自身由 Lean 定义与验证 |

### 3.2 `CommonWitnessCriteria` 的假设 → 原文来源

| Lean 假设 | 在原文对应 | 原文状态 | 是否在 Lean 中证明/验证 |
|---|---|---|---|
| U1 `dec`, `nonempty` | $A_\xi$ 递减、非空 | 引理 D1 前提 | 前提假设 |
| U1 `bounded` | 「$\Theta(W)\le\operatorname{cf}(\theta)$」 | 引理 D1 前提 | **接口未验证**（§4.3） |
| U1 `hlin/hirr/htrans/minI` | $I=\theta$ 是线性序/良序 | ZF 定理 | 前提假设 |
| U5 `IsUltrafilter`（外延 + 补对偶） | $N$ 是超滤子 | 项目对象 | 只取了证明所需的两条；未验证它由项目对象实现 |
| U5 `hle` | $m_A(\xi)\le\xi$ | `ds_B` 引理 2.1(1)（已证，纯 ZF） | 作为假设 |
| U5 `BP` | [BP]：$A\notin\mathcal B_*\iff E_A\in N$ | 条件于 [BO]（`ds_B` §5、`ds_C`） | **作为假设**，未形式化 |
| U6–U8 `agree`、`sep` | $P,Q$ 在 $\mathcal B_*$ 上一致；$A\in P\triangle Q$ | BK/BF 的产物 | 作为假设 |
| U5–U8 `Bstar` | $A\in\mathcal B_*$（取 $A$ 固定后的一个 Prop） | 项目对象 | 抽象参数 |

### 3.3 Lean 公理依赖（逐条 `#print axioms`，完整原文见附录 A）

**`QiTail.lean`（13 条）**

| 定理 | 依赖 |
|---|---|
| `tail_moved` | propext, Quot.sound |
| `tail_transport` | Quot.sound |
| `moved_transport_to_tail` | Quot.sound |
| `iterate_fixed` | 无 |
| `fixed_of_j_fixed` | 无 |
| `eventuallyFixed_of_not_moved` | propext, Classical.choice, Quot.sound |
| `controlled_eventuallyFixed` | propext, Classical.choice, Quot.sound |
| `controlled_eventuallyFixed_transport` | propext, Classical.choice, Quot.sound |
| `min_fixed_of_transport` | propext, Quot.sound |
| `controlled_eventuallyFixed_of_min_fixed` | **无** |
| `Model.sharpness` | propext, Classical.choice, Quot.sound |
| `Model.no_uniform` | propext, Quot.sound |
| `Model.model_hypotheses` | propext, Classical.choice, Quot.sound |

**`CommonWitnessCriteria.lean`（8 条）**

| 定理 | 依赖 |
|---|---|
| `decreasing_intersection_nonempty` | propext, Classical.choice, Quot.sound |
| `d2_stage_matching` | propext, Quot.sound |
| `d2_family` | propext, Quot.sound |
| `d1_boundedness_fails` | propext, Classical.choice, Quot.sound |
| `weakNormal_equivalence` | propext |
| `not_Bstar_of_separated` | **无** |
| `separated_E_mem` | propext, Classical.choice, Quot.sound |
| `separated_strict_descent_not_large` | propext, Classical.choice, Quot.sound |

**统计**：2 个文件、21 条 `#print axioms`；4 条「does not depend on any axioms」；依赖条数中 propext 15、Classical.choice 9、Quot.sound 16（同一条可同时含多个公理）。**关于「是否用选择」的准确口径**：

- `Classical.choice` / `propext` / `Quot.sound` 是 Lean 内核的元理论公理（类型论层面的经典/外延/商公理），**不是**在对象理论 $\mathsf{ZF}(j)$ 中加入选择公理。这与 `work/06_lean_audit.md` §4.3 及 `work/11_deepseek_summary.md` 的口径一致。
- 在需要它的地方（`eventuallyFixed_of_not_moved` 的 $\neg\forall\exists\Rightarrow\exists\forall$ 转换、`decreasing_intersection_nonempty` 的反证与从存在中取见证、`d1_boundedness_fails` 的 `firstTrue` 取值、`separated_E_mem` 的 $\neg\neg$ 消除），Lean 使用经典逻辑（排中/双重否定）与「存在 ⇒ 取一个」。**$\mathsf{ZF}$ 本身是经典一阶理论**，上述经典推理在 ZF 中合法；原文 D1 的「不用选择」指的是不用集合论的选择公理，两个层面的「choice」不能混淆。
- 若只关心构造性强度：`fixed_of_j_fixed`、`iterate_fixed` 与 `not_Bstar_of_separated` 在 Lean 中无任何公理依赖；`controlled_eventuallyFixed_of_min_fixed`（T10）也无公理依赖（因为它不用 $\neg\mathrm{Moved}\to\exists N$）；`min_fixed_of_transport`（T9）不依赖 `Classical.choice`，只依赖 `propext` 与 `Quot.sound`。

---

## 4　精确缺口或反例

### 4.1 抽象化的精确内容（没有验证的东西）

1. **没有序数/集合论基础**：`O` 是任意类型；没有 $\mathrm{Ord}$、$V_\alpha$、秩、$j$ 的初等性、$V_\Gamma$、$\Gamma$、$h$。
2. **初等性完全在假设里**：`htrans` 与 `hmin` 是「$j$ 的初等性搬运 P 与最小性」的抽象；Lean 没有 `Elementary` 定义，也没有结构 $(V,\in)$ 的满足关系。
3. **$Q_i$ 的取值迭代定义未形式化**：`s : Nat → O → O` 是任意序列；`hsm : sm (s i) = s (i+1)` 与 `hiter` 取代了 $Q_i=j^i(F)$ 的实际定义。
4. **`hiter` 不是自动的**：只有给定了正确公式（T5/T7 的 `hiter`）才能推出「$j$ 不动点被固定」；Lean 没有从 $Q_i$ 的定义推出它（因为没有 $Q_i$）。
5. **`hK` 是 $j(\Gamma)=\Gamma$ 对 $K$ 的封闭性，未形式化 $j(\Gamma)=\Gamma$ 的证明**（原文由 $\delta$ 的上确界得到）。
6. 没有 `h`、$\mathcal B_*$、$m_A$、超滤子的具体模型；`N` 只是一个 `(I → Prop) → Prop` 参数。

### 4.2 `hmin` 与原文「最小反例」的强度审计（反例优先）

- **`hmin` 的形式**：`∀ x, K x → Moved s x → (∀ y, K y → lt y x → ¬ Moved s y) → ∀ y, K y → lt y (j x) → ¬ Moved s y`。
- **原文能推出的**（`work/01_Qi_audit.md` §3.1）：若 $\alpha$ 是最小反例，则 $j(\alpha)$ 也是满足 $P(\cdot,s)$ 的最小序数；特别地 $\forall\beta<j(\alpha),\ \neg P(\beta)$（并且 $j(\alpha)\in\Gamma$）。
- **对比**：`hmin` 正是「$j(m)$ 是反例（由 `htrans` 给）且其下所有受控元素不是反例」，它不额外要求 $j(m)$ 的最小性形式之外的东西；而 `hminimal : ∀y∈K, y<m → ¬Moved y` 是 $m$ 自身的最小性。两者都在 Lean 中作为参数出现。
- **T9 证明**了「在三分下，`hmin` + `htrans` + 最小性 ⇒ $j m = m$」，即 `hmin` 足以得到任务书的 `h_min`；所以 T10（以 `hminfix` 为直接假设）与 T7（以 `hmin` 为假设）是同一件事的两个包装，**没有使用比原文更强的假设**（`hmin` 是原文由初等性 + $j(\Gamma)=\Gamma$ 推出的结论的抽象形式；T9 证明这一点）。
- **仍然未验证的**：`hmin` 在 $\mathsf{ZF}(j)$ 中真的成立吗？它来自初等性对公式 $C(\alpha,s,\Gamma)$ 的搬运。Lean 没有验证它，也没有验证 $\mathsf{ZF}(j)$ 的初等性本身。**这是对象层的缺口 U2，而不是 Lean 层的缺口。**

**一个潜在的误读需要排除**：`hmin` 里的 `lt y (j x)` 使用 `j x` 而不是 `x`；这与原文「$j(\alpha)$ 是最小反例」的搬运一致（`j(s)` 是尾序列，故公式的参数变成 $j(\alpha)$）。若有人把 `hmin` 写成 `lt y x`，那反而是过强的，不能从原文推出。

### 4.3 D1 的接口缺口：`bounded` vs $\Theta(W)\le\operatorname{cf}(\theta)$

- 原文 D1 的假设：$W$ 是集合、$\theta$ 是极限序数、$\langle A_\xi\rangle$ 递减非空、$\nu=\operatorname{cf}(\theta)$、$\Theta(W)\le\nu$。
- Lean U1 的假设：$I$ 是任意线性序、`minI`、`dec`、`nonempty`、并且
  `bounded : ∀ f : W → I, ∃ a : I, ∀ w, LeRel lt (f w) a`。
- **两者的对应在 ZF 中应为**：$\Theta(W)\le\nu$ ⟺ 不存在从 $W$ 到 $\theta$ 的**无界**映射。其证明需要：把无界映射的像做序型（$\operatorname{otp}(\operatorname{ran}f)$），从 $W$ 满射到这个序数 $\ge\nu$，再复合满射到 $\nu$。原文 D1 的证明正走了这条路线（见 `ds_D_common_witness.md` §2.4）。
- **Lean 的 `bounded` 直接就是「无无界映射」**，因此它省掉了 $\operatorname{otp}$/$\operatorname{cf}$/$W$ 子集的满射这一段。**结论**：U1 证明的是「bounded（任意 $W\to I$ 有界）⇒ 交非空」；把原假设 $\Theta(W)\le\nu$ 翻译成 `bounded` 的那一步**没有**在 Lean 中形式化（需要序数、$V$、$\operatorname{otp}$、$\operatorname{cf}$ 理论，本任务未做）。
- **这不算「为了过编译引入与原文不符的强假设」**：`bounded` 是原假设的等价表述的抽象形式（不是加强）。**但必须如实标示**：这是「抽象接口」而不是已证等价；若有人声称「Lean 已证 D1」，严格说法只能是「Lean 已证 bounded-版 D1」。若需要消除这一层，需要把序数与 $\Theta/\operatorname{cf}$ 的基础设施形式化（本任务范围外）。
- 另外，Lean 的 $I$ 不是序数，$W$ 也不是集合（类型）。这属于把集合论对象类型化。

### 4.4 D2′ 的 $\omega$ 版与原文任意 $h$ 版

- 原文 D2′（`ds_D_common_witness.md` §2.5）：对**任意无限序数** $h$，$S=\{f\in{}^h2:\operatorname{supp}f\ne\varnothing\text{ 有限}\}$、$s_0\equiv0$；并证 $\Theta(S)=\Theta(h)\ge h^+>\operatorname{cf}(h)$。
- Lean 的版本：$h$ 取 $\omega$（类型 `Nat`），函数为 `Nat → Bool`。`d2_stage_matching` 给「每层 `indicator n` 匹配、零函数不在 S、每层匹配」。`d2_family` 给层集递减非空交空。**没有**一般的 $h$ 版（需要序数类型 $h$、$^h2$、有限支撑的序数集等，超出 `Init` 与本次范围）。
- 原文的 $\Theta(S)=\Theta(h)\ge h^+$ 与 $\operatorname{cf}(h)$ 的比较**没有**在 Lean 中形式化；`d1_boundedness_fails` 只形式化了「存在无界映射 $\mathrm{SType}\to\mathrm{Nat}$」（即 `bounded` 假设的反面），这是 $\Theta$ 下界的一个离散对应，不是等号。
- **因此 D2′ 在 Lean 中是「$\omega$-反例模型」**：它证明「单靠每层有见证不能推出共同见证」（在 $\omega$ 层上），而不是对任意 $h$ 的完整反例。这是**可证的、诚实降级**，不是声称完成了原文全称命题。

### 4.5 定理 5.1 的 BP 假设位置

- U5 的形式是：`BP : Bstar ↔ ¬ N (fun a => m a = a)` 作为**假设**。原文的 BP（`ds_B` §5、`ds_C`）断言 $A\notin\mathcal B_*\iff E_A\in N$（对弱正规 $N$，条件于 BO）。Lean 没有证明 BP，也没有验证其条件（BO/弱正规性/端点）。
- `IsUltrafilter N` 只包含**外延性**与**补对偶**两条。这足以推导 U5，但意味着 Lean 的「超滤子」比集合论超滤子弱得多（没有非空性、向上封闭、有限交闭、非主性等）。**这不是错误**：定理 5.1 的证明本来只用这两条；但报告不能声称「Lean 验证了超滤子理论」，只能说「在极简超滤子代数下」。
- U6–U8 把「BK 匹配对」「$P,Q$ 在 $\mathcal B_*$ 上一致」「$A$ 分离」作为假设；Lean 不知道 BK/BF 是否真的产出这样的对象。这些与 $j,h,\mathcal B_*$ 的集合论构造无关（对象层）。
- `Bstar : Prop` 是固定 $A$ 后的一个命题；要写「对所有 $A\subseteq h$」的版本，可以在 Lean 里把 $A$ 作为参数、`Bstar` 换成 `Bstar A`，但本文件选择了固定 $A$ 的表述；这是抽象化的选择，不影响定理实质，但注意它不是「对所有 $A$ 的全称形式」。

### 4.6 反例：量词次序不可加强（F7）

`Model` 段给出一个**显式反例**：

- `s i y = if i ≤ y then y+1 else y`，`j y = y+1`；对每个 $y$，取 $N = y+1$ 即得 $\forall i\ge N,\ s_i(y)=y$（`Model.not_moved`），所以 T7 的点态结论成立；
- 但对任意 $N$，取 $x = N$、$i = N$：$s_N(N)=N+1\ne N$，所以 $\neg\exists N\,\forall x\,\forall i\ge N,\ s_i(x)=x$（`Model.no_uniform`）。
- `Model.model_hypotheses` 用 Lean 验证了该模型满足 T7 的全部假设（`K=True`、`lt=Nat.lt`、`hK` 平凡、`htrans` 与 `hmin` 因 `Moved` 恒假而真空成立、`hiter` 直接计算）。故 T7 的结论**不能**加强为统一阈值；这与 `work/01_Qi_audit.md` §3.2(b)（$Q_i(\kappa_i)=\kappa_{i+1}\ne\kappa_i$，不存在统一界）的**具体**反例在抽象层同型（Lean 的模型是另一个更简单的模型，不声称等同于 ZF(j) 的那个反例）。

### 4.7 未形式化/未做清单（避免误读为已完成）

1. D2 的一般锐性（$\nu<\Theta(W)$ 时对任意 $\operatorname{cf}(\theta)=\nu$ 造反例族）未形式化。
2. D3（$\Theta(S_\beta)\le\nu\Rightarrow$ 共同见证）与 D4（单层决定）未形式化。任务只要求 D1、D2′、定理 5.1。
3. 把 $\Theta(W)\le\operatorname{cf}(\theta)$ 与 U1 的 `bounded` 等同的引理未形式化（§4.3）。
4. D2′ 对任意无限序数 $h$ 的版本、$\Theta(h)$ 界、$h^+$ 未形式化（§4.4）。
5. 「$Q_i$ 的**错误**读法 $Q_i(\alpha)=j^{i+1}(\alpha)$ 会给出 $\kappa$ 永不被固定的反例」未形式化；Lean 只形式化了**正确**公式 `hiter`（T5/T7）。错误读法的反例只在 `work/01_Qi_audit.md` §1.4/§3.2(d) 有纸面记录。
6. 没有形式化 `work/01_Qi_audit.md` 的 (1.3)/(1.4)（即 $Q_i$ 固定 $\alpha<\kappa_i$、$Q_i(\kappa_i)=\kappa_{i+1}$）——它们不在本任务书要求的清单里；若要，需要 $\kappa_i$ 与 $j$ 的迭代序数，属于对象层。
7. 没有形式化 $\mathcal B_*$、$h$、$V_h$、HOD、超滤子的存在性/性质；没有形式化任何 $\mathsf{ZF}(j)$ 公理或模型。
8. `IsUltrafilter` 只取两条代数性质（§4.5）；未验证它与集合论超滤子定义的等价。
9. 未做 `work/18` 任务书之外的工作（F 以外子任务由其他代理负责）；未改任何主线/canonical 文档。

### 4.8 不是缺口（以免重复劳动）

- 不需要「逆极限/紧致性」引理：U1 的结论就是交本身非空，证明只用到反证、最小性、递减。
- 不需要 AC、DC、HOD 良序（U1 的 `bounded` 假设正是原文 $\Theta$ 条件的抽象，而不是 AC 的替代）。
- 不需要 $\operatorname{cf}$ 正则性等额外假设（U1 的 $I$ 只是线性序 + 最小原则）。
- Lean 的 `Classical.choice` 不是对象理论中的选择公理（§3.3）。
- `Model` 的反例不是对 T7 的反例（它满足 T7 前提，结论也成立，只是排除统一加强）；`d2_family` 不是对 U1 的反例（它恰好使 `bounded` 失败）。

---

## 5　建议：是否需要向 Gemini 申请升级汇报给 GPT

**建议：不需要申请升级汇报。** 理由：

1. 本次产出是**抽象逻辑的机器核验（条件命题）**，不是新的数学定理，也没有触及 $\mathsf{ZF}(j)$ 的对象层（$j,Q_i,h,HOD,$ 超滤子）。它不改变任何主线结论——**仍未证明 $\mathsf{ZF}(j)$ 不一致，也未证明其一致**——因此没有需要 GPT 立即复核的数学风险。
2. 它的位置是「确定性资产（工具层）」，适合按 `work/18` §2 第 3 栏**归档**，供 Gemini 抽查：两文件确实零警告、零 `sorry`、`#print axioms` 与编译日志可复现；可以作为将来正式形式化的回归基线（spec 清单见 §2）。
3. 若 Gemini 认为需要对外公布「项目新增两条机器验证的抽象引理」，那只需要在汇总里列为确定性资产，**不需要**升级到 GPT 的 `(CW_α)` 主线。

**可选的后续（不申请升级也能做，供 Gemini 决定）**：

- 把 §4.3 的 `bounded ↔ Θ(W) ≤ cf(θ)` 形式化（需要序数/`otp`/`cf` 基础库；当前 `Init` 里没有 `Nat.find`，也没有 `Ordinal` 基础设施；需要 Mathlib 或自建）；
- 把 D2′ 推广到任意序数 $h$（需要 $^h2$、有限支撑）；
- 把 §4.7.5 的错误读法反例形式化（给定 `s i = j^{i+1}` 且 `j` 无不动点，检查 `hiter` 失败）；
- 若主线最终需要，把 $Q_i$ 的取值迭代定义、$\operatorname{crit}(Q_i)=\kappa_i$ 等对象层事实形式化——这需要比 `Init` 更多的集合论基础，属于**新任务**，不是本轮范围。

---

## 6　复现命令与输出（完整）

```powershell
Set-Location 'D:\SHU\ReinhardtStudy\work\lean_drafts'
$lean = 'D:\lean4331\lean-4.33.1-windows\bin\lean.exe'
& $lean --version
& $lean -DwarningAsError=true QiTail.lean
"EXITCODE=$LASTEXITCODE"
& $lean -DwarningAsError=true CommonWitnessCriteria.lean
"EXITCODE=$LASTEXITCODE"
```

版本：`Lean (version 4.33.1, x86_64-w64-windows-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`。

### 附录 A：完整编译输出（stdout + `#print axioms`）

**`QiTail.lean`**（stderr 0 字节，exit 0）：

```text
'QiTail.tail_moved' depends on axioms: [propext, Quot.sound]
'QiTail.tail_transport' depends on axioms: [Quot.sound]
'QiTail.moved_transport_to_tail' depends on axioms: [Quot.sound]
'QiTail.iterate_fixed' does not depend on any axioms
'QiTail.fixed_of_j_fixed' does not depend on any axioms
'QiTail.eventuallyFixed_of_not_moved' depends on axioms: [propext, Classical.choice, Quot.sound]
'QiTail.controlled_eventuallyFixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'QiTail.controlled_eventuallyFixed_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'QiTail.min_fixed_of_transport' depends on axioms: [propext, Quot.sound]
'QiTail.controlled_eventuallyFixed_of_min_fixed' does not depend on any axioms
'QiTail.Model.sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
'QiTail.Model.no_uniform' depends on axioms: [propext, Quot.sound]
'QiTail.Model.model_hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**`CommonWitnessCriteria.lean`**（stderr 0 字节，exit 0）：

```text
'CommonWitnessCriteria.decreasing_intersection_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonWitnessCriteria.d2_stage_matching' depends on axioms: [propext, Quot.sound]
'CommonWitnessCriteria.d2_family' depends on axioms: [propext, Quot.sound]
'CommonWitnessCriteria.d1_boundedness_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonWitnessCriteria.weakNormal_equivalence' depends on axioms: [propext]
'CommonWitnessCriteria.not_Bstar_of_separated' does not depend on any axioms
'CommonWitnessCriteria.separated_E_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonWitnessCriteria.separated_strict_descent_not_large' depends on axioms: [propext, Classical.choice, Quot.sound]
```

补充核对（本次实测）：两文件分别 `EXITCODE=0`；stderr 字节数均为 0；stdout 行数分别为 13、8；`-DwarningAsError=true` 下无任何 warning/error 输出（除了上述 `#print axioms` 的正常打印）。

### 附录 B：Lean 文件内的定义、定理与行号（供核对）

**`work/lean_drafts/QiTail.lean`（343 行）**

| 行 | 名称 |
|---:|---|
| 36 | `def Tail` |
| 39 | `def Moved` |
| 43 | `def EventuallyFixed` |
| 47 | `def iterate` |
| 53 | `theorem tail_moved` |
| 67 | `theorem tail_transport` |
| 76 | `theorem moved_transport_to_tail` |
| 86 | `theorem iterate_fixed` |
| 98 | `theorem fixed_of_j_fixed` |
| 111 | `theorem eventuallyFixed_of_not_moved` |
| 127 | `theorem controlled_eventuallyFixed` |
| 157 | `theorem controlled_eventuallyFixed_transport` |
| 178 | `theorem min_fixed_of_transport` |
| 199 | `theorem controlled_eventuallyFixed_of_min_fixed` |
| 225 | `def Model.s` |
| 228 | `def Model.j` |
| 230–281 | `s_of_le`, `s_of_not_le`, `not_moved`, `iterate_j`, `hiter`, `hlin`, `hK`, `htrans`, `hmin`, `nat_min`, `minp` |
| 297 | `theorem Model.no_uniform` |
| 306 | `theorem Model.sharpness` |
| 316 | `theorem Model.model_hypotheses` |
| 330–342 | `#print axioms`（13 条） |
| 343 | `end QiTail` |

**`work/lean_drafts/CommonWitnessCriteria.lean`（327 行）**

| 行 | 名称 |
|---:|---|
| 42 | `def LeRel` |
| 50 | `theorem decreasing_intersection_nonempty` |
| 110–159 | `s0`、`FinSupp`、`NonemptySupp`、`S`、`Stage`、`indicator`、`indicator_S`、`indicator_stage` |
| 145 | `theorem d2_stage_matching` |
| 161 | `theorem d2_family` |
| 184 | `abbrev SType` |
| 188 | `theorem nat_min` |
| 200–206 | `firstTrue`、`firstTrue_spec`、`firstTrue_indicator` |
| 212 | `theorem d1_boundedness_fails` |
| 227 | `def IsUltrafilter` |
| 238 | `theorem weakNormal_equivalence` |
| 269 | `theorem not_Bstar_of_separated` |
| 283 | `theorem separated_E_mem` |
| 299 | `theorem separated_strict_descent_not_large` |
| 319–326 | `#print axioms`（8 条） |
| 327 | `end CommonWitnessCriteria` |

### 附录 C：本次工作的自查

- [x] 只写 `work/lean_drafts/QiTail.lean`、`work/lean_drafts/CommonWitnessCriteria.lean`、`work/ds_F_lean_new_lemmas.md`。
- [x] 未改 `01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/`、`README.md`、`STATUS.md`、`HANDOFF.md`、`PROJECT_MAP.md`。
- [x] 未改任何已有 `.lean` / `.log`（`05_Lean形式化/` 全程只读）。
- [x] 两个 `.lean` 都只有 `import Init`，第 2 行 `set_option autoImplicit false`，与 `05_Lean形式化/` 的风格（`import Init` + `set_option autoImplicit false` + `namespace` + `theorem` + `#print axioms`）一致。
- [x] `lean -DwarningAsError=true` 两文件均 exit 0、stderr 0 字节（§6、附录 A）。
- [x] 零 `sorry`、零 `admit`、零 `axiom`/`constant`/`opaque`/`unsafe`/`partial`（grep 核对）；`#print axioms` 无 `sorryAx`。
- [x] 附完整 `#print axioms` 输出与编译日志（附录 A）。
- [x] 明确标注边界：只验证抽象命题，不验证 `ZF(j)` 对象（§0、§4.1）。
- [x] 报告含统一结构五项：§1 结论、§2 精确命题与量词、§3 依赖清单（含是否用选择）、§4 精确缺口或反例、§5 是否申请升级汇报。
- [x] skill 检查已写明（§0 之前）。

---

### 一句话总结

两个新 Lean 4 文件（21 条 `#print axioms` 的抽象命题）以 `-DwarningAsError=true` 零警告通过，机器核验了「尾序列最小反例固定性引理的抽象版」「D1、D2′（$\omega$ 版）」「定理 5.1 及推论 5.2 的抽象版」；所有 $\mathsf{ZF}(j)$ 对象（$j,Q_i,h,HOD,$ 超滤子）都只以假设形式出现。**本任务不改变项目现状：既未证明 $\mathsf{ZF}(j)$ 不一致，也未证明其一致。**
