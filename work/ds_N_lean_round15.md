# 子任务 N：Lean 4 编译器护航（第十五轮）

执行：ds-n-lean（DeepSeek 侧翼子代理）  
日期：2026-12-27（本地 23:2x）  
范围：只读复核 `05_Lean形式化/ProfileOrbits.lean`；新建 `work/lean_drafts/LocalProfileEscape.lean`。  
铁律：未修改 `01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/`、`README.md`、`STATUS.md`、`HANDOFF.md`、`PROJECT_MAP.md` 中任何文件；**未读取 `work/gpt_log/`**；未触碰 GPT 第十六轮方向（“统一短表 / 辅助种子加入父项 / 固定外图推到尾列”）；未作任何关于 `ZF(j)` 一致性或不一致性的声称。

**Skill 检查（rule §0.6）**：会话 `available_skills` 中无 Lean 4 / 定理证明 / 形式化方向 skill（最接近的 `office`、`kiant-hoi4-*`、`nms-base-build` 等均不匹配），故**未加载任何 skill**，直接在本地命令行用 Lean 4.33.1 完成。缺口的 skill 类型：Lean 4 项目构建/形式化审计。

---

## 0. 复现记录（命令、退出码、stdout/stderr、副产物）

Lean：`Lean (version 4.33.1, x86_64-w64-windows-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`。

### 0.1 只读复跑 `05_Lean形式化/ProfileOrbits.lean`

```
cd D:\SHU\ReinhardtStudy\05_Lean形式化
& 'D:\lean4331\lean-4.33.1-windows\bin\lean.exe' -DwarningAsError=true ProfileOrbits.lean
```

* exit code：**0**
* stdout：467 字节（8 行），stderr：**0 字节**
* 与已有 `05_Lean形式化/profile-orbits.log` 逐字节一致（对两端空白 trim 后 `True`；文件未改）
* 该目录运行前后 `Get-ChildItem -Force` 对比：**无任何新增/改动文件**；未产生 `.olean`/`.ilean`
* 原文件哈希（运行前后同一）：`ProfileOrbits.lean` SHA256 `4036AAF3F5BFF5423E9BE391E5577CDC08A52DE08EE12E2007266EB52947386C`，mtime `2026-12-27 14:40:40 UTC`（未变）
* `profile-orbits.log` SHA256 `8DADB941DE4520AF8F3CB01ADE914535144B0EF48BF4F10270908EB28638A7E4`（未变）

stdout（即完整 `#print axioms` 输出）：

```
'ProfileOrbits.sameAnswers' does not depend on any axioms
'ProfileOrbits.seedInduction' does not depend on any axioms
'ProfileOrbits.orbitCover' does not depend on any axioms
'ProfileOrbits.recover' does not depend on any axioms
'ProfileOrbits.movedCell' does not depend on any axioms
'ProfileOrbits.neighborhoodCover' does not depend on any axioms
'ProfileOrbits.differentAction' does not depend on any axioms
'ProfileOrbits.exactTest' does not depend on any axioms
```

### 0.2 新建 `work/lean_drafts/LocalProfileEscape.lean`

```
cd D:\SHU\ReinhardtStudy\work\lean_drafts
& 'D:\lean4331\lean-4.33.1-windows\bin\lean.exe' -DwarningAsError=true LocalProfileEscape.lean
```

* exit code：**0**；stdout 735 字节（10 行），stderr：**0 字节**（`-DwarningAsError=true` 下无警告）
* 文件：310 行 / 13091 字节；SHA256 `FEACE358D217EB3259E4253CFA92A522F31C9CBCA3F85279571CD236BCADD440`
* 仅 `import Init`，`set_option autoImplicit false`；全文无 `sorry` / `admit`（唯一的 `axiom` 字样来自 `#print axioms` 命令）；无 `native_decide`；未定义任何 `axiom`
* 该目录运行前后对比：只多了本文件；未产生 `.olean`/`.ilean`；目录内仅 3 个 `.lean`（QiTail / CommonWitnessCriteria / 本文件）

stdout（完整 `#print axioms` 输出，10 条）：

```
'LocalProfileEscape.escape_contradiction' does not depend on any axioms
'LocalProfileEscape.escape_no_uniform_bound' does not depend on any axioms
'LocalProfileEscape.escape_not_uniform_bound' does not depend on any axioms
'LocalProfileEscape.recover_unique' does not depend on any axioms
'LocalProfileEscape.recover_value' does not depend on any axioms
'LocalProfileEscape.recovers_mem_class' does not depend on any axioms
'LocalProfileEscape.recover_mem_of_recovers' does not depend on any axioms
'LocalProfileEscape.cofinal_image_contradiction' does not depend on any axioms
'LocalProfileEscape.cofinal_mono_contradiction' does not depend on any axioms
'LocalProfileEscape.cofinal_fixed_contradiction' does not depend on any axioms
```

（即连 `propext / Classical.choice / Quot.sound` 都未使用；对比 `05_Lean形式化` 早期 `TraceSplit.lean`/`TestChain.lean` 的部分定理确实依赖三者。）

---

## 1. 结论

1. **`05_Lean形式化/ProfileOrbits.lean`：复核通过（只读）。** exit 0、stderr 空、8 条 `#print axioms` 全部“does not depend on any axioms”，与仓库已有 `profile-orbits.log` 一致。逐条比对 `ProfileOrbits.md`：**未发现逻辑错误、量词倒置或结论强于原文的地方**；8 条定理都是原文相应段落的“纯蕴含骨架”，可在 md 中逐条找到出处（对应表见 §2.1）。**但** md 的集合论内容（BH/BN、HOD 平稳分割、$p$ 的存在性、源高度余量、序型计数）全部在 Lean 之外，是未形式化边界（§4.1）。
2. **`work/lean_drafts/LocalProfileEscape.lean`：新建并通过。** 10 条定理 + 2 个 sharpness `example`，零 `sorry`、零警告、零公理。它形式化第十五轮另外三条抽象骨架：逃逸引理（`LocalProfileWidth.md §2`）、编码反推引理（`ProfileTests.md §4`）、共尾度下界（`work/18_high_critical_external_height.md §2`），并附可去性的反例检查。
3. **忠实度小结：**
   * 逃逸引理：忠实。原文对 `G` 的 OD 性、$\theta$、$Y_a$、$g\in\mathrm{HOD}$、平稳集上的 $g$-闭点、$\operatorname{cf}^V(\rho)=\omega$、$d$ 的初等性全部**显式写成假设**；文件真正做的推导是“$\forall x<\rho,\ d(x)<\rho$ ⇒ $d(\rho)=\rho$ ⇒ 与不交性矛盾”。
   * 编码反推：忠实（`t₁` 单射性与“$\mathcal C$ 对唯一逆复合封闭”作为假设；后者对应原文“由 BH 和 BN 得 $p\restriction h\in\mathrm{OD}(V_h)$”）。
   * 共尾度下界：给两个版本——**忠实版**是“$q$ 保共尾列的上确界”（原文由 $q$ 初等 + $q$ 固定列长 $\nu<\operatorname{crit}(q)$ 得来）；**逐点固定版**照任务书字面写（$q(f(i))=f(i)$），比原文强，另附并验证。
4. **无越界结论**：本报告的全部 Lean 结果只是抽象命题；未验证 `j`、`Q_i`、`h`、`HOD`、超滤子；项目仍**既未证明 `ZF(j)` 不一致，也未证明其一致**。
5. **建议：常规归档（绿灯）**，无红灯、无支线突破（§5）。

---

## 2. 精确命题与量词

### 2.1 对 `05_Lean形式化/ProfileOrbits.lean` 的逐条审计

md 行号指 `02_覆盖与正规理想分支/ProfileOrbits.md`；Lean 行号指 `05_Lean形式化/ProfileOrbits.lean`。

| # | Lean 定理（行） | 表述（化简） | md 出处（行） | 对应判定 |
|---|---|---|---|---|
| 1 | `sameAnswers`（11–14） | `mem : I → A → Prop`、`p : I → I`、`q : A → A`；若 `∀ i B, mem (p i) (q B) ↔ mem i B`，则 `mem (p b) ((q∘e) B) ↔ mem b (e B)` | §2 行 43–45：`b²_m ∈ e₂(B) ⟺ p(b_m) ∈ p(e(B)) ⟺ b_m ∈ e(B)` | **无误**。把 $B\subseteq h$ 换成任意谓词 `mem i B`，是“$B$ 是 $h$ 的子集、成员关系”的抽象。 |
| 2 | `seedInduction`（16–26） | `pair` 对 `p` 自然（`pair (p i) (p j) = p (pair i j)`）、两列递推、`b' 0 = p (b 0)`、`agree : b' n = p (b n) → input' n = p (input n)` ⇒ `∀ n, b' n = p (b n)` | §2 行 46–48：`E²_m=E_m ⇒ u²_m=u_m`，故 `b²_{m+1}=π(p(b_m), p(d(u_m)))=p(b_{m+1})` | **无误但链条断在文件外**：`agree` 把“$u_m$ 也按 $p$ 走”直接当假设，没有从 `sameAnswers` 的 `E²=E` 推出 `u²=u`；“$E²_m=E_m$”本身在该 Lean 文件里也没有一条定理推出（`sameAnswers` 是单步，且未与 `seedInduction` 合成）。 |
| 3 | `orbitCover`（31–38） | `S : (I→I)→Prop`；`im, p : P → I→I`；`S(im i)`、`S(p i ∘ t)`、`im i (p i a) = p i (t a)`；若 `p i a = x` 则 `∃ b, forward S a b ∧ reverseAt S b x` | §4 行 76–81 式 (2)：`U_a ⊆ ⋃_{b∈Y_a(X)} Z_b(X)` | **无误、覆盖逐点版**：`forward S a b` 即 $b\in Y_a$，`reverseAt S b x` 即 $x\in Z_b$；只给“每个 $x\in U_a$ 有一个 $b$”，没写整条包含（两者等价）。`S(im i)`=`t₁∈S_F`、`S(p i ∘ t)`=`t₂∈S_F` 是原文 §2 的结论，这里作**假设**。 |
| 4 | `recover`（40–44） | `im` 单射、`∀a, im (p a) = p (t a)` ⇒ `∀ a x, im x = (p∘t) a ↔ x = p a` | §2 行 54/56 式 (1) 与“$t_1$ 单射，从 $a,t_1,t_2$ 可以唯一读回 $p(a)$” | **无误**。即 $t_1(p(a))=t_2(a)$ 的唯一解。 |
| 5 | `movedCell`（47–56） | `T c b`（$\beta\in T_c$）、`∀x, T c x → T (p c) (p x)`、`T c` 与 `T (p c)` 不交、`closed: x<b ⇒ g x<b`、`dom: g x<b ⇒ p x<b`、`cont: (∀x<b, p x<b) → p b=b` ⇒ False | §3 行 70：`p[β]⊆β` 且 $\operatorname{cf}^{\mathrm{HOD}}(\beta)=\omega$ ⇒ $p(\beta)=\beta$，与 $p(\beta)\in T_{p(c)}$ 矛盾 | **无误**。`dom` 把原文“$p(a)\le g(a)=\sup U_a$”压成假设（$g$ 的构造未形式化）；`moves`/`apart` 是 $p(\vec T)=\vec T$ 与两两不交的外部事实；$c=\operatorname{crit}(p)<\delta$ 未进入类型。 |
| 6 | `neighborhoodCover`（59–66） | `cut : I → (I→I) → Prop`；`enlarge : ∀ i a, ∃ j, ∀ r, cut j r → cut i r ∧ r a = t a`；`approx : ∀ j, ∃ r, S r ∧ cut j r` ⇒ `forward (fun r => S r ∧ cut i r) a (t a)` | §5 行 77（孤立点段）“对任意 $\xi<h$，由反向记录相等可取 $t''\in X$ 匹配 $t'$ 的 $V_{\max(\eta,\xi)}$ 截断” | **对应较弱（工具性）**：是“加细层把坐标值钉住 ⇒ 每一层、每一坐标都有相匹配的成员”的抽象；md 没有一条逐字对应的引理。作为工具引理正确。 |
| 7 | `differentAction`（68–76） | 若 `forward S a b`、`forward S a c`、`b≠c`（并给 `b = t a ∨ b ≠ t a` 的可判定式）⇒ `∃ r, S r ∧ r a ≠ t a` | §4 行 84（ProfileOrbits.md）与 `LocalProfileWidth.md §3` 行 67（“必有至少一个成员的序数作用与 $t_0$ 不同”） | **无误（工具性）**。 |
| 8 | `exactTest`（78–82） | `same : ∀ i, X (code i) ↔ Y (code i)`；`X a`；`∃ i, code i = a` ⇒ `Y a` | `ProfileTests.md` §2 行 41 “只须用图的任一代码查询 $J$，并反向查询”；同文件 §4 行 84–90 的代码查询机制 | **无误、单向**（只给 $X\Rightarrow Y$，合取两次可得到双向）；“每个元素有代码”是覆盖假设（原文的 $\mathcal L$ 代码枚举）。 |

**总评**：8 条均能在 md 找到出处、均无逻辑错误、均未把原文结论加强。两条（`neighborhoodCover`、`differentAction`）是工具性抽象，与 md 的逐字对应最弱。没有发现需要“红灯”的实质漏洞。

### 2.2 `work/lean_drafts/LocalProfileEscape.lean` 的精确命题

记号：`lt` 为抽象序关系（仅对其作假设，不要求线性/良序/自反），`le`、`Strict`、`IsSup` 见文件定义（`Strict le a b := le a b ∧ ¬ le b a`）。

#### A. 抽象逃逸引理（`LocalProfileWidth.md §2` 行 30–38）

**A1 `escape_contradiction`**（行 55–78）
$$\begin{aligned}
&\forall X\ (lt: X\to X\to\operatorname{Prop}),\ \texttt{trans}:\forall a\,b\,c,\ lt\,a\,b\to lt\,b\,c\to lt\,a\,c,\\
&\quad G:X\times X\to\operatorname{Prop},\ d,g:X\to X,\ \rho:X,\ T:X\times X\to\operatorname{Prop},\ c:X,\\
&\quad \text{(H1)}\ \forall a,\ G\,a\,(d\,a),\qquad
\text{(H2)}\ \forall a\,b,\ G\,a\,b\to lt\,b\,(g\,a)\lor b=g\,a,\\
&\quad \text{(H3)}\ \forall x,\ lt\,x\,\rho\to lt\,(g\,x)\,\rho,\quad
\text{(H4)}\ (\forall x,\ lt\,x\,\rho\to lt\,(d\,x)\,\rho)\to d\,\rho=\rho,\\
&\quad \text{(H5)}\ T\,c\,\rho,\qquad
\text{(H6)}\ \forall x,\ T\,c\,x\to T\,(d\,c)\,(d\,x),\qquad
\text{(H7)}\ \forall x,\ T\,c\,x\to T\,(d\,c)\,x\to\operatorname{False}\\
&\Longrightarrow \operatorname{False}.
\end{aligned}$$
证明（12 行）：(H1)(H2) 给 $d(a)\le g(a)$；(H3) 与 `trans` 给 $d[\rho]\subseteq\rho$；(H4) 得 $d\rho=\rho$；(H5)(H6) 得 $d\rho\in T_{d(c)}$，即 $\rho\in T_{d(c)}$；与 (H7) 矛盾。
对应 md 行 38：“在 $T_c$ 中取一个 $g$ 闭点 $\rho$，则 $d[\rho]\subseteq\rho$，而 $\operatorname{cf}^V(\rho)=\omega$，所以 $d(\rho)=\rho$。但 $d(T_c)=T_{d(c)}$ 与 $T_c$ 不交，矛盾。”

**A2 `escape_no_uniform_bound`**（行 82–93）：同上，把 (H3)(H5) 打包成 `point : ∃ ρ, T c ρ ∧ ∀ x, lt x ρ → lt (g x) ρ`；结论 `False`。

**A3 `escape_not_uniform_bound`**（行 99–109）：在 `cont` 与 `point` 成立的前提下，
$$\neg\bigl(\forall a\,b,\ G\,a\,b\to lt\,b\,(g\,a)\lor b=g\,a\bigr),$$
即“覆盖 $d$ 的 $G$ 不可能被同一个控制函数 $g$ 逐行界住”。对应 md 行 75 的“反证标准”（原文另要求 $G$ 属于 $\mathrm{OD}(V_h)$ 且有共同严格上界 $<h$；Lean 版把 $\mathrm{OD}$ 与序型界都留给了假设 $g$/`point`）。

#### B. 抽象编码反推引理（`ProfileTests.md §4` 行 86–90）

`Recovers t1 t2 q := ∀ a, t1 (q a) = t2 a`（即 $t_1\circ q=t_2$）。

**B1 `recover_unique`**：`inj : ∀ x y, t1 x = t1 y → x = y`，`Recovers t1 t2 q`，`Recovers t1 t2 r` ⇒ `∀ a, q a = r a`。
**B2 `recover_value`**：`inj`、`Recovers t1 t2 p` ⇒ `∀ a x, t1 x = t2 a ↔ x = p a`。（“$p(a)$ 是唯一的 $x$ 使 $t_1(x)=t_2(a)$”。）
**B3 `recovers_mem_class`**：`C : (X→X)→Prop`（封闭类）；`inj`；`hp : Recovers t1 t2 p`；
`closed : ∀ q, C t1 → C t2 → Recovers t1 t2 q → (∀ r, Recovers t1 t2 r → ∀ a, r a = q a) → C q`；
`ct1 : C t1`；`ct2 : C t2` ⇒ `C p`。
**B4 `recover_mem_of_recovers`**：同上，对任意满足 `Recovers t1 t2 q` 的 `q` 得 `C q`。

对应：$t_1=p(t)$、$t_2=p\circ t$、式 (1) $t_1(p(a))=t_2(a)$；$C$ 取 $\mathrm{OD}(V_h)$ 类（或 $\mathcal L$）；`closed` 对应 md 行 90 “由 BH 和 BN 得 $p\restriction h\in\mathrm{OD}(V_h)$”。**忠实**：集合论内容全部留在 `closed` 与 `inj` 两个假设里。

#### C. 共尾度下界（`work/18_high_critical_external_height.md §2` 行 21–27）

**C1 `cofinal_image_contradiction`**（行 180–195）：
$$\begin{aligned}
&\text{（H1）}\ \texttt{IsSup}\ le\ f\ h,\quad \text{（H2）}\ \forall i,\ f\,i\neq h,\quad
\text{（H3）}\ \texttt{IsSup}\ le\ (q\circ f)\ (q\,h),\\
&\text{（H4）}\ \forall x,\ \texttt{Strict}\ le\ x\ h\to le\ (q\,x)\ h,\quad
\text{（H5）}\ \texttt{Strict}\ le\ h\ (q\,h)\ \Longrightarrow\ \operatorname{False},
\end{aligned}$$
`anti : ∀ a b, le a b → le b a → a = b`。
证明：由 (H1)(H2) 与 `anti` 得每个 $f(i)<_\text{le}h$；由 (H4) 得 $q(f(i))\le h$；由 (H3) 的最小上界性得 $q(h)\le h$，与 (H5) 的 $\neg(q(h)\le h)$ 矛盾。
对应 md 行 21–25：“若 $q$ 是实际外移见证，$q[h_\gamma]\subseteq h_\gamma$ 且 $h_\gamma<q(h_\gamma)$，则 $\gamma<\operatorname{crit}(q)\le\nu_\gamma$；否则对长度 $\nu_\gamma$ 的共尾列逐项取像，得到 $q(h_\gamma)$ 的共尾列全在 $h_\gamma$ 以下”。

**C2 `cofinal_mono_contradiction`**（行 202–213）：把 (H3) 拆成 `mono`（$q$ 保序，初等映射的序数作用）＋ `least`（$q(h)$ 是像列的最小上界那一半）；其余同 C1。
**C3 `cofinal_fixed_contradiction`**（行 219–238）：任务书字面版：`fixes : ∀ i, q (f i) = f i`、`moved : h ≠ q h`，配 (H1)(H3) ⇒ `False`。（**外加的强假设**：`fixes` 比原文只需 $q(\nu)=\nu$（$\nu$ 为列长、$\nu<\operatorname{crit}(q)$）强得多；故这只是顺带的强版本，不是原文的忠实形式。）

#### D. Sharpness（行 242–297）

* `example`（行 248–258）：**单射性不可去**——存在 $t_1,t_2,q,r:\mathbb N\to\mathbb N$ 使 $t_1\circ q=t_2=t_1\circ r$ 而 $q\neq r$。
* `example`（行 264–295）：**`cont` 不可去**——取 $X=\mathbb N$、$lt$ 取 $<$、$G\,a\,b := b=a+1$、$d=\operatorname{succ}$、$g\,a=a+2$、$\rho=0$、$T\,c\,x := c=x$、$c=0$：(A1) 的 `trans`、`cover`、`row`、`closed`、`inCell`、`moves`、`apart` 全成立，`cont`（`(∀x<0, x+1<0) → 1=0`）为假。说明连续性是证明中真需要的外部输入。

---

## 3. 逐条依赖清单（含是否用选择）

**公理依赖**：全部定理 `#print axioms` 输出均为 “does not depend on any axioms”。即：**既不用 `Classical.choice`，也不用 `propext` / `Quot.sound`**（本文件连 `Classical.byContradiction` 都没用）。证明中没有任何“从 ∃ 里挑东西”的步骤——所有存在性都以定理前提的形式显式给定；本文件没有用 `choose`，也没有用排中律（`example` 里对具体 `Nat` 断言只用 `decide`/`omega`/`absurd`）。

| 定理 | 显式假设 | 对应原文的什么 | 选择公理 |
|---|---|---|---|
| `escape_contradiction` | `trans`（$lt$ 传递）；(H1) `cover` | $G$ 覆盖 $t_0=d\restriction V_h$（md 行 32） | 否 |
| | (H2) `row` | $g(a)=\sup Y_a$ 逐行界住 $G$（md 行 38；$Y_a$ 的构造是集合论） | 否 |
| | (H3) `closed` | 平稳集 $T_c$ 内取到 $g$-闭点 $\rho$（md 行 38；用 HOD 正则性 + 平稳性） | 否 |
| | (H4) `cont` | $d$ 初等 + $\operatorname{cf}^V(\rho)=\omega$ ⇒ $d(\rho)=\rho$（md 行 38） | 否 |
| | (H5)(H6)(H7) | $\rho\in T_c$；$d(T_c)=T_{d(c)}$；$T_c\cap T_{d(c)}=\emptyset$（`LocalProfileWidth.md` 行 38；分量的两两不交另见同文件行 16） | 否 |
| | `T`/`c` 类型 | $c=\operatorname{crit}(d)<\delta$ 未在类型里体现（$c$ 任意） | 否 |
| `recover_unique`/`recover_value` | `inj` | $t_1=p(t)$ 单射（$p$ 初等、$t$ 单射；md 行 56） | 否 |
| `recovers_mem_class`/`recover_mem_of_recovers` | `inj`、`closed`、`ct1`、`ct2`、`hp` | $t_1,t_2\in\mathcal C$；$\mathcal C$ 对唯一逆复合封闭（md 行 90，由 BH/BN）；式 (1) | 否 |
| `cofinal_image_contradiction` | `anti`、`cofinal` (H1)、`notTop` (H2)、`qsup` (H3)、`into` (H4)、`moved` (H5) | (H1) 共尾列；`notTop` 即 $f(i)<h$；`qsup` 由 $q$ 初等 + $q(\nu)=\nu$（$\nu<\operatorname{crit}(q)$）得（md 行 23–25）；`into` 是 $q[h_\gamma]\subseteq h_\gamma$（md 行 21）；`moved` 是 $h_\gamma<q(h_\gamma)$ | 否 |
| `cofinal_mono_contradiction` | 同上，`qsup` 用 `mono`+`least` 替代 | `mono` = 初等映射保序；`least` = $q(h)$ 是像列上确界 | 否 |
| `cofinal_fixed_contradiction` | 另加 `fixes : ∀ i, q(f i)=f i` | **强于原文**（原文只固定列长 $\nu$）；见 §4.2 | 否 |

---

## 4. 精确缺口或反例

### 4.1 `ProfileOrbits.lean` 的未形式化边界（不是错误，是覆盖范围）

1. **没有任何集合论对象**：无 $V$、$V_\alpha$、$I_h$、$\delta$、$h$、$\tau_d$、$\tau_e$、秩函数、基数、平稳集、$\Theta(X)$、otp、HOD、OD、超滤子、$j$、$Q_i$。
2. **没有 BH/BN/反射/固定**：$p$（固定有限标记与 $S_F$ 整体、$\gamma<\operatorname{crit}(p)<\delta$、源高度余量 $p(k),p(L)$ 仍合格）的存在性、$\tau_d,\tau_e$ 的选取、“取够高的 $V_R$ 并保留旧高度为标记”都未形式化。
3. **§3 的平稳分割 $\vec T$**：HOD 内 $\delta$ 个两两不交平稳子集的存在、$p(\vec T)=\vec T$、$T_c\cap T_{p(c)}=\emptyset$、HOD 内正则性（据以取 $g$-闭点）均未形式化；`movedCell` 中只有 `moves`/`apart` 两个抽象假设。
4. **§4 的计数与满射**：$Y_a,Z_b$ 的序型、$\Theta(X)>h$、$h$ 正则与奇异两路、$f:\nu\to h$ 共尾列的装配、满射 $X\twoheadrightarrow h$ 等全部未形式化。
5. **§5 的局部结论**：BC 的双向截断记录（”反向记录相等可取 $t''$ 匹配 $t'$ 的截断”）、孤立点在 $X$ 中的唯一性、$t_0\in Y$ 都未形式化。
6. **`t_2∈S_F` 的整链**：md 行 41–50 综合了 `E²_m=E_m`（→$u²_m=u_m$→输入按 $p$ 走→$b²_m=p(b_m)$→$t_2\in S_F$）。Lean 只分别给了 `sameAnswers` 与 `seedInduction`（后者把“输入按 $p$ 走”当 `agree` 假设），**没有一条定理把两步连起来**，也没有“从 $(d_2,e_2,b^2_0)$ 的定义推出 $t_2\in S_F$”的定理；`orbitCover` 直接把 $t_1,t_2$ 属于 $S$ 作为假设。
7. **`movedCell` 的 `dom`**：原文 $p(a)\le g(a)$ 由 $g(a)=\sup U_a$ 得到，于是 $g(a)<b\Rightarrow p(a)<b$；Lean 把 $g$ 的构造省掉，直接把这一步的结论 `dom : lt (g x) b → lt (p x) b` 作为假设。这不产生错误，但“$g$ 是什么、为何 $\ge p$”没有进入 Lean。
8. **`exactTest` 只给单向**（$X\Rightarrow Y$）。

### 4.2 `LocalProfileEscape.lean` 引入的额外假设与忠实度

1. **`cont`（连续/固定点）是假设，不是证明的**。原文的 $d(\rho)=\rho$ 来自 $d$ 初等（固定 $\omega$，保共尾列的上确界）＋$\operatorname{cf}^V(\rho)=\omega$。Lean 版把它压成 (H4)。§2.2-D 的反例证明它不可去：若删去 (H4)（在有限 $X=\mathbb N$ 的类比里）其余假设可同时成立。
2. **`lt` 取得了比原文更弱的性质**：未要求线性、自反、良基，也未要求 `le` 是序数序。因此抽象命题比原文**更具一般性**（用更少假设），反过来并不表示原文成立。共尾版只需 `anti`。
3. **共尾度版的选择**：任务书写“$q$ 逐点固定长度 $\nu$ 的共尾列 $f:\nu\to h$”。若“逐点固定”指 $q(f(i))=f(i)$，那是**比原文强的假设**（原文只需 $q(\nu)=\nu$，$\nu=\operatorname{dom}f<\operatorname{crit}(q)$；此时 $q$ 保 $\sup$ 而不是固定每个值）。我按字面也算了一版 C3，并另给忠实的 C1（`qsup`）。**对原文的忠实版本是 C1**；C3 不得当作原文的“已证”使用。
4. **`notTop`（$f(i)\neq h$）**：是把“$f:\nu\to h$”的严格性（$f(i)<h$）写出来的假设；若允许 $f(i)=h$，`into` 无法施用。用来推 $f(i)<_\text{le}h$ 还需要 `anti`。
5. **逃逸引理的结论形式**：原文结论是“对每个 $\lambda<h$ 有 $a<h$ 使 $\operatorname{otp}G_a\ge\lambda$”。Lean 只形式化了其核心矛盾形式（“若所有行被同一 $g$ 界住、且有 $g$-闭点等，则矛盾”）。**我没有把“$\forall\lambda$”降级成“$\forall n\in\mathbb N$”以免把超限断言伪装成有限断言**：`otp`、$\lambda<h$ 的内容均未进入 Lean（本环境只有 `Init`，无 Ordinal）。
6. **编码反推版对原文的依赖**：`closed`（唯一逆复合封闭）正是原文用 BH/BN 得到的那句话，原文的“集合论输入”在 Lean 里是假设；`inj` 也是（原文 $t_1$ 单射来自 $p$ 初等且 $t$ 单射）。
7. **全部三条只是“若原文中各对象满足所示性质则矛盾”的骨架**；它们**不**验证这些性质（如 $d$ 的存在性、高源见证存在性、OD 性、平稳分割存在性）能否在 $\mathrm{ZF}(j)$ 中导出。
8. **任何 Lean 结果都不改变**：当前项目既未证明 $\mathrm{ZF}(j)$ 不一致，也未证明其一致。

### 4.3 探索/死胡同记录（诚实标注）

* 试过把 (A1) 的 `row` 换成“每行各自有界”（无统一 $g$）：此时抽象层面无法推出矛盾——因为 (H3) 的“$g$-闭点”本身要相对于具体的 $g$ 才有意义；换成“每行各自有界”后没有对象可供取闭点。**结论**：不是“抽象版错了”，而是原文的共同界确实必要（与 `LocalProfileWidth.md §4` 行 75 的提醒一致）；在有限 $X$ 上无法造出“每行各自有界而不统一”的像样反例（有限类型上格点界总是统一的），故本条只做说明，不发行 Lean “反例”。
* 考虑过把 (C1) 的 `moved` 换成 $h\le q(h)$：结论不真（$q=\mathrm{id}$ 满足除 `moved` 外的全部假设）。说明严格性 `<` 必要。
* 考虑过不用 `anti` 证 (C1)：推 $f(i)<_\text{le}h$ 时若 $h\le f(i)$ 而 $f(i)\le h$，无反对称性就无法排除 $f(i)\le_\text{le}h$ 的另一个方向；故保留 `anti`（序数序本来有）。
* 没有发现 ProfileOrbits.lean 的定理有“过强结论”或“量词倒置”；3 条“边界注意”已写在 §2.1 表中（第 2、3、5 行的备注）。

---

## 5. 是否建议 Gemini 升级汇报给 GPT

**建议：常规归档（绿灯），无需红灯预警，也无支线突破。**

理由：

1. `05_Lean形式化/ProfileOrbits.lean` 只读复跑 exit 0、零警告、8 条 `#print axioms` 全为“无公理”；与 md 逐条比对**没有发现实质漏洞或过强断言**，不需要 GPT 回头修改。
2. `LocalProfileEscape.lean` 的新增通过（exit 0、零警告、零 sorry、零公理）；三条骨架均是对第十五轮已落盘结论的抽象复核，不是新数学结果。
3. 只有“边界/诚实性”备注（§4.2），其中第 3 条（C3 的逐点固定版强于原文、忠实版是 C1）建议若汇总进 `21_deepseek_round2_summary.md` 时保留——避免以后被误引成“原文给了逐点固定”。其余都是本批任务书已说明的“仅抽象”的边界。
4. 无任何关于 $\mathrm{ZF}(j)$ 一致性的结论，也未触及第八/九轮分支、第十六轮方向。

（若 Gemini 需要把它放进汇总：建议归入“确定性资产（可直接验收）”一栏。）

---

## 附录：关键文件路径

* 只读复核对象：`05_Lean形式化/ProfileOrbits.lean`（未改）
* 对应文档：`02_覆盖与正规理想分支/ProfileOrbits.md`
* 新文件：`work/lean_drafts/LocalProfileEscape.lean`
* 本报告：`work/ds_N_lean_round15.md`
