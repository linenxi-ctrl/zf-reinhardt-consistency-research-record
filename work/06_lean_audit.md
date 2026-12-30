# Lean 层审计：120 条抽象命题与「$Q_i$ 固定 $h$」缺口

审计人：lean-audit（团队子代理）｜日期：2026-12-27｜范围：`05_Lean形式化` 下 12 个 `.lean` 与对应 `.log`

> 本文件只记录 Lean 层的事实与判读。**本审计没有、也不主张证明或反驳 $\mathsf{ZF}(j)$ 的不一致性**；12 个文件全部通过编译与「120 条命题」这个数字，都不能当作不一致性证据。

---

## 0　结论速览

| 问题 | 结论 | 依据 |
|---|---|---|
| 12 个 `.lean` 能否按 README 命令复跑通过？ | **能**：12/12 退出码 0，`-DwarningAsError=true` 下无警告 | §4.1 |
| 有没有 `axiom` / `constant` / `opaque` / `sorry` / `admit`？ | **没有**；12 个文件都只 `import Init` | §2、§4.1 |
| 某个 Lean 定理是否编码了「$Q_i$ 固定 $h$」或「逐点固定 $V_h$ 输入」？ | **没有**。文件里根本没有 $Q_i$、$j$、$V$、$\Gamma$、$\delta$、$h$、$V_h$、HOD、超滤子 | §2、§3 |
| 是否把缺口前提当公理？ | **没有 `axiom`**；但有若干**定理假设**正是缺口结论的抽象同型，其中有些就是论文明确说「尚未取得」的结论 | §3.2、§3.3 |
| 缺口在 Lean 层可见吗？ | **不可见**。把 $Q_i$ 的定义、$h$ 的固定性整个改掉，12 个文件一行都不用改、仍然全部通过 | §3.1 |
| #print axioms 共多少条？ | **120 条**（12 个文件分别 2/9/8/11/10/12/10/11/12/12/11/12） | §4.2 |
| 公理依赖分布 | 92 条不依赖任何公理；28 条依赖 Lean 内核公理：`propext` 27 条、`Classical.choice` 12 条、`Quot.sound` 19 条 | §4.3 |
| README 各轮的数字与文件数对得上吗？ | **全部对得上**（新增数、累计数、文件数、120 总数） | §5.1 |
| 有无过度声称/遗漏？ | 数字无误；但 6–12 轮的逐轮描述把「在假设下的逻辑推论」写得像「已核查该结论」，且 `Classical.choice` 只在第 8 轮提过一次 | §5.2、§5.3 |

---

## 1　审计方法、边界与规则遵守

### 1.1 读过的材料

- 必读四项：[README.md](../README.md)、[HANDOFF.md](../HANDOFF.md)、[STATUS.md](../STATUS.md)、[04_审计/FixedHeightAudit.md](../04_审计/FixedHeightAudit.md)。
- 12 个 `.lean` 全文；`universal-trace.log` 全文；逐文件 `.log` 计数。
- 为核对「定理 ↔ 论文」的对应，抽读了 [TestChain.md](../01_主线/TestChain.md)、[AdaptiveCover.md](../01_主线/AdaptiveCover.md)、[Fibre.md](../01_主线/Fibre.md)、[CofinalityMerge.md](../02_覆盖与正规理想分支/CofinalityMerge.md)、[UniversalTrace.md](../02_覆盖与正规理想分支/UniversalTrace.md) 的相关章节。
- 参考了 [work/00_lead_notes.md](00_lead_notes.md)（lead 的草稿；其中对 $Q_i$ 定义式与 $h$ 是否 $j$ 不动点有不同意见，本审计不裁决，只在 §8 说明它与 Lean 层无关）。

### 1.2 skill 检查

本会话提供的 skill 为：`diagnose-windows-sandbox-acl`、`dsh-doc`、`game-client-to-server-reverse`、`kiant-hoi4-*`（12 个）、`minimax-h3-local-pipeline`、`nms-base-build`、`office`、`office-docx`、`office-pptx`、`office-xlsx`、`ppt-master`。**没有 Lean / 证明审计 / 形式化相关 skill**，故未加载任何 skill，直接用 `lean.exe` 复跑 + 文本判读完成。

### 1.3 写入范围

只写了本文件 `work/06_lean_audit.md`。没有修改任何 `.lean`、`.log`、README 或其它文件；复跑也没有在 `05_Lean形式化` 留下 `.olean`/`.ilean`（§4.1 有目录条目数核对）。

### 1.4 「已验证」与「推测」的用法

- **【已验证】**：我实际复跑过、或能从文件内容逐字核对的事实。
- **【判读】**：读完文本后的解释性结论，可由文本复核，但不涉及集合论真假。
- **【推测】**：取决于论文层尚未完成的集合论论证，Lean 层不提供证据。

---

## 2　结构性事实：这 12 个文件到底形式化了什么

【已验证】

1. 12 个文件都只有一条 import：`import Init`。没有任何对数学库（Mathlib）或项目内其它文件的依赖。
2. 全文检索（正则 `^\s*(axiom|constant|opaque|unsafe|partial|noncomputable)|sorry|admit`）在 12 个 `.lean` 中**零匹配**。即：没有自定义公理、没有 `sorry`/`admit`、没有 `opaque` 常量。
3. 12 个文件里**没有**以下任何集合论对象：`Q_i`、`V`、`V_Γ`、`V_h`、`V_δ`、`HOD`、`Ultrafilter`、`Elementary`、`j : V → V`。`crit` 只作为 `TestChain.exactSpectrum` 中的一个抽象函数参数 `crit : X → A` 出现（不是 `crit(j)`）。出现过的只有抽象类型变量上的函数名，例如 `r : O → O`、`s : O → O`、`rank : U → O`、`push`、`fixes : X → A → Prop`、`Large`、`small : (X → Prop) → Prop`。
4. 因而 Lean 陈述里的一切「固定」「大」「小」「秩」「投影」「解码」「见证」，都只是**任意类型上的抽象谓词/函数**，与 $V$、$j$、$Q_i$ 没有任何定义上的联系。CofinalityMerge、UniversalTrace、AtomOracle、LeastWidth 等文件虽然名字与论文同名，但内容是纯序/滤子/理想逻辑的骨架。

**独立核验的 grep 结果**（供复核）：

```
# Lean 文件
Get-ChildItem 05_Lean形式化\*.lean | Select-String -Pattern '^\s*(axiom|constant|opaque|unsafe|partial)|sorry|admit'
→ No matches
```

---

## 3　缺口在 Lean 层的可见性与「被当假设」的位置

### 3.1 缺口是否可见：不可见

【已验证】12 个文件的定理陈述与证明中，没有任何一处提到「$Q_i$ 固定 $h$」或「逐点固定 $V_h$ 中的元素」。形式上的原因是：

- 「固定」在 Lean 中只以抽象等式出现，如 `r W = W`、`s eta = eta`、`q len = len`、`fixes x a`；
- 「$V_h$ 中的输入」被压缩成对抽象类型变量的全称量词，如 `∀ x, J i x ↔ J (i+1) x`；
- 没有「$h$」这个对象，因而没有「$Q_i(h)=h$」这样的命题可写。

【判读】所以：**Lean 的 120 条检查不可能发现这个缺口，也不可能为它提供支持或反驳**。即使把 $Q_i$ 换成任一满足假设的抽象映射，全部定理仍然成立（它们本来就是条件式的）。

### 3.2 哪些 Lean 假设是缺口前提的抽象同型

下面按「假设的类型」分组。括号里是「文件.定理 → 具体假设」。

**(A) 固定性类：假设某个抽象映射固定某个参数/集合/谓词**

| Lean 位置 | 被假设的固定性 | 论文层对应 |
|---|---|---|
| `Fibre.tailRange` → `same : ∀ i, m ≤ i → ∀ x, J i x ↔ J (i+1) x` | 尾部对**所有 x** 逐点稳定（最接近「逐点固定 $V_h$ 输入」的抽象形式） | 逐点固定 $V_h$ 输入 / 秩保护后的尾部范围 |
| `TestChain.blockTest` → `position : r W = W → s eta = eta`；`base : r W = W → s (b 0) = b 0` | 「固定 $W$ 就蕴含固定 $\eta$、$b_0$」 | $Q_i$ 固定 $h$ 与 $h$ 以下参数的步骤 |
| `TestChain.readPrefix` → `hw : r W = W`（以及 `base`、`decode`） | 存在固定 $W$ 的映射 $r$；由固定 $W$ 推出固定 $b_{n+1}$ | 高次限制 $Q_i$ 固定某对象 |
| `AdaptiveCover.lastMoves` → `readBack : ∀ i, i < n → r (rank (D i)) = rank (D i)` | 前面各步的秩被 $r$ 固定 | 用 $Q_i$ 固定此前各步的秩 |
| `AdaptiveCover.propagate` → `moves : r (rank (D n)) ≠ rank (D n)`（前提） | 已有一步移动 | 可移动性引理给出的移动 |
| `Fibre.jointFixed` → `left : push W' l F`、`right : push W' r F` | 两个投影都把不动点集 $F$ 推到 $W'$ | 「同时固定两个投影」的固定性 |
| `FixedRanks.lengthBound` → `stable : q len = len` | 长度被 $q$ 固定 | 枚举长度固定（论文层由固定参数得出） |
| `FixedRanks.strictLower` → `fixA : q a = a` | 某点被固定 | 低点固定 |
| `CofinalityMerge.oneSuccessor` → `stable : ∀ i, good i → ∀ x d, actual i x d ↔ common x d` | 测度一多个指标上「实际表 = 共同表」 | 「同一个 $W'$ 适用于一组测度一的极限点」的结论 |
| `Fibre.jointFixed` → `transport : ∀ A, W A ↔ W' (img A)`、`agree : ∀ A i, F i → (img A i ↔ A i)` | 像滤子与原名的一致性、固定点上的成员关系不变 | 集合论中的一致性/绝对性步骤 |

**(B) 见证存在类：假设「每个有限初段/每列/同时匹配」有见证**

| Lean 位置 | 被假设的见证 | 论文层对应 |
|---|---|---|
| `TestChain.Chain.exactSpectrum` → `attain : ∀ n, ∃ x, Prefix C.pass x n ∧ crit x = c n` | 每个 $n$ 都有通过前 $n$ 项的 $x$ | **「每个有限初段都有见证」**（FixedHeightAudit 第 4 节第 1 项） |
| `AdaptiveCover.notRealized` → `finite : ∀ n, ∃ x, ∀ i < n, value x i = b i` | 每个有限初段可实现 | 同上 |
| `TraceSplit.noCommonMap` → `finite : ∀ m, ∃ p, ∀ i ≤ m, ok p i` | 每个有限初段可实现 | 同上 |
| `AdaptiveCover.Pruning.survivors` → `escape : ∃ x, ∀ n, ¬ T.rule (T.hist x n) (T.value x n)` | 存在整条逃逸序列 | 序列构造的存在性 |
| `AdaptiveCover.noCover` → `move : ∀ i b, ∃ p : O → O, p target ≠ target ∧ ∀ a, atPos i b a → atPos i b (p a)` | 每个格子都有移动映射 | **可移动性引理**的结论 |
| `CofinalityMerge.shortCode` → `matchA : ∀ i, ∃ x, code cut ref a x i` | 每列非空 | 逐截段有见证 |
| `CofinalityMerge.oneSuccessor` → `row : ∃ x, eligible x ∧ ∀ d, common x d ↔ old d` | 存在一个行 $x$ 与旧表一致 | 先固定下一超滤子的余量 |
| `CofinalityMerge.matchRestrictions` → `rows : ∃ x, valid x ∧ ∀ i, K i → ∀ d, (∃ y, realize x i d y) ↔ old d` | **存在单个 $x$ 同时匹配所有 $i ∈ K$** | **「一对图同时匹配全部截段」——论文明确说尚未取得的结论** |
| `UniversalTrace.jointMatch` → `tables : ∀ d row, (∃ x, p x = d ∧ a x = row) → ∃ y, q y = d ∧ b y = row` | **整行匹配**：$a$ 侧的每个 $(d,row)$ 在 $b$ 侧都有同 $d$ 同行的 $y$ | 比论文的「逐截段有见证」更强 |
| `AtomOracle.matchingWitness` → `eq : ∀ b, targets b → ∀ d i, (∃ x, W a d i x) ↔ (∃ x, W b d i x)` | 两行可实现性逐项等价 | 共同见证的存在性 |
| `TraceSplit.manyWitnesses` → `img : ∀ i a, S i a → ∃ x, E i x ∧ A x = a` | 每个 $(i,a)$ 有见证 | 逐格见证存在 |
| `UniversalTrace.rowCode` → `covered : ∀ i, ∃ x, a i = ref x` | 行中每项都被 ref 的像覆盖 | 行码覆盖假设 |
| `CofinalityMerge.matchRestrictions` → `allOld : ∀ d, old d` | 旧表处处成立 | 旧表为真 |

**(C) 接口/结构律类：抽象框架的交换律与解码律**

这些不是缺口前提，但同样是对「具体实例化」的假设，若要在 $\mathsf{ZF}(j)$ 中兑现，也需要逐条验证：

- `TestChain.blockTest` / `readPrefix`：`commRank`、`commPush`、`step : b (i+1) = rank (D i)`、`decode : push W (b i) = D i`、`reverseRead`；
- `AdaptiveCover.lastMoves` / `propagate`：`protect : r (rank d) = rank d → act d = d`（秩保护）、`leastFixed`（最小临界点）、`links`、`comm`、`rankComm`；
- `Fibre.jointFixed`：`combine`（$W'$ 上的交闭/上闭）；
- `FixedRanks.eliminatePrefix`：`slice`、`pack` 的左右投影；
- `UniversalTrace.limitOfCuts`：`tail`、`up`、`meet`、`correct`；
- `UniversalTrace.normalize/globalBound/maximalCost/boundedNotMaximal`：`minimal`、`hits`、`mono`、`split`、`unbounded`；
- `AtomOracle.profileCode`：`sep`（同码 ⇒ 同层）；
- `AtomOracle.wideOften`：`cof`、`treeBound`；
- `TraceSplit.commonBound`：`cof`、`ample`；
- `LeastWidth.*`：`small` 是抽象理想谓词，`cof`、`initial`、`combine` 等是抽象性质。

### 3.3 「是否把缺口前提当公理」

【已验证】

- 没有任何 `axiom` 声明。Lean 的 `#print axioms` 只报告内核公理（`propext`、`Classical.choice`、`Quot.sound`）或「无」。
- 因此严格说：**缺口没有被写成 Lean 公理**。

【判读】

- 它是以**定理参数（hypothesis）**的形式出现的。例如 `attain`、`finite`、`matchA`、`rows`、`tables`、`escape`、`readBack`、`position`、`stable`、`same`、`left/right`、`hw`、`move`。
- 对 Lean 来说，这些假设与任何其它假设地位相同：假设为假时定理依然成立（作为蕴含）。所以：
  1. 编译通过 ≠ 假设在 $\mathsf{ZF}(j)$ 中可兑现；
  2. 缺口（若成立为真缺口）不会导致 Lean 报错；
  3. 反过来，把假设换成一个**更强的、甚至矛盾的**命题，定理依然「通过」——这正说明 Lean 层不承担集合论责任。

**最需要向 lead 点名的三处**（因为假设的正是论文自认没证的结论）：

1. `CofinalityMerge.matchRestrictions` 的 `rows`：单个 $x$ 同时匹配所有 $i\in K$。论文第十一轮结尾与第十二轮都强调「尚未取得一对同时匹配全部截段的嵌入」。
2. `UniversalTrace.jointMatch` 的 `tables`：整行匹配（对每个完整的 $row$ 存在同 $d$ 的 $y$），比「逐截段有见证」强。
3. `CofinalityMerge.oneSuccessor` 的 `stable`：同一个 $W'$ 在测度一多个 $i$ 上成立。

---

## 4　复跑结果（2026-12-27，本机）

### 4.1 命令与结果

在 `D:\SHU\ReinhardtStudy\05_Lean形式化` 目录内执行（与 HANDOFF 的复查命令一致）：

```powershell
$lean = 'D:\lean4331\lean-4.33.1-windows\bin\lean.exe'
Set-Location 'D:\SHU\ReinhardtStudy\05_Lean形式化'
$files = 'AdaptiveCover','AtomOracle','Audit','CofinalityMerge','Fibre','FixedRanks',
         'LeastWidth','RegularGaps','RightMap','TestChain','TraceSplit','UniversalTrace'
foreach ($f in $files) {
  & $lean -DwarningAsError=true "$f.lean"
  "EXITCODE=$LASTEXITCODE"
}
```

**结果（【已验证】）：**

- `lean --version`：`Lean (version 4.33.1, x86_64-w64-windows-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`。
- 12 个文件 **全部退出码 0**，无任何 warning/error 输出（`-DwarningAsError=true`）。
- 复跑得到的 120 行公理输出与 `universal-trace.log` 中的 120 行**逐行一致**（按行排序后比较，`Compare-Object` 无差异）。
- 复跑后目录条目数仍为 25（12 个 `.lean` + 12 个当轮日志 + `lean.log`），**没有生成 `.olean`/`.ilean`/`.trace`**，即没有改动项目目录。

### 4.2 每条 #print axioms 的数量

【已验证】12 个文件共 **120 条** `#print axioms`：

| 文件 | 条数 | 与 README 声称的「新增」对照 |
|---|---:|---|
| Audit.lean | 2 | 第 1 轮未给数字（2 条：noContinuousTest、finiteTests） |
| TestChain.lean | 9 | README 第 2 轮「九个抽象声明」✓ |
| AdaptiveCover.lean | 8 | 第 3 轮「八个条件命题」✓ |
| Fibre.lean | 11 | 第 4 轮「11 个条件命题」✓ |
| FixedRanks.lean | 10 | 第 5 轮「10 条条件命题」✓ |
| RightMap.lean | 12 | 第 6 轮「12 条条件命题」✓ |
| RegularGaps.lean | 10 | 第 7 轮「10 条新增检查」✓ |
| LeastWidth.lean | 11 | 第 8 轮「11 条」✓ |
| TraceSplit.lean | 12 | 第 9 轮「12 条条件命题」✓ |
| AtomOracle.lean | 12 | 第 10 轮「12 条条件命题」✓ |
| CofinalityMerge.lean | 11 | 第 11 轮「11 条条件命题」✓ |
| UniversalTrace.lean | 12 | 第 12 轮「12 条抽象命题」✓ |
| **合计** | **120** | 与 README「共 120 条」、HANDOFF/STATUS「120 条」✓ |

### 4.3 公理依赖统计（来自本次复跑输出，与 universal-trace.log 一致）

【已验证】

| 文件 | #print axioms | 依赖任意公理 | propext | Classical.choice | Quot.sound | 无公理 |
|---|---:|---:|---:|---:|---:|---:|
| AdaptiveCover | 8 | 1 | 1 | 1 | 1 | 7 |
| AtomOracle | 12 | 2 | 2 | 1 | 1 | 10 |
| Audit | 2 | 0 | 0 | 0 | 0 | 2 |
| CofinalityMerge | 11 | 0 | 0 | 0 | 0 | 11 |
| Fibre | 11 | 3 | 3 | 0 | 3 | 8 |
| FixedRanks | 10 | 3 | 3 | 0 | 2 | 7 |
| LeastWidth | 11 | 9 | 9 | 5 | 5 | 2 |
| RegularGaps | 10 | 0 | 0 | 0 | 0 | 10 |
| RightMap | 12 | 2 | 2 | 0 | 0 | 10 |
| TestChain | 9 | 4 | 4 | 3 | 3 | 5 |
| TraceSplit | 12 | 2 | 2 | 2 | 2 | 10 |
| UniversalTrace | 12 | 2 | 1 | 0 | 2 | 10 |
| **合计** | **120** | **28** | **27** | **12** | **19** | **92** |

- **依赖 `Classical.choice` 的 12 条**：`Adaptive.Pruning.survivors`；`AtomOracle.wideOften`；`LeastWidth.tailOfNotOften`、`eventualAbove`、`singular`、`positiveFiber`、`diagonal`（5 条）；`TestChain.fixedSetLarge`、`Chain.cut`、`Chain.avoidance`（3 条）；`TraceSplit.badFiber`、`firstMoving`（2 条）。
- **依赖 `Quot.sound` 的 19 条**（含与 propext 同时出现）：`Adaptive.Pruning.survivors`；`AtomOracle.wideOften`；`Fibre.sectionLeft/sectionUnique/sectionRetraction`；`FixedRanks.laterRecord/escape`；`LeastWidth.tailOfNotOften/eventualAbove/singular/positiveFiber/diagonal`；`TestChain.fixedSetLarge/Chain.cut/Chain.avoidance`；`TraceSplit.badFiber/firstMoving`；`UniversalTrace.rowCode/diagonalSum`。
- 说明：这些是 **Lean 元理论**的公理（经典逻辑/函数外延/命题外延/商类型），不是对象理论 $\mathsf{ZF}(j)$ 中加入了选择公理。项目在 README 第 1 轮已经对上游仓库作过同样的说明；本审计沿用该区分。

---

## 5　逐文件：定理、实际假设、与缺口的关系

标签：【无关】= 纯逻辑/序论，不涉及固定性或见证存在；【固定】= 假设了某映射固定某参数/集合；【见证】= 假设了见证/每列非空/同时匹配；【移动】= 假设了移动存在；【接口】= 抽象框架的交换/解码/结构律（要在具体实例中兑现，但不是缺口本身）。

### 5.1 Audit.lean（2 条）

- `noContinuousTest`：给定类型 $A$、层可见关系 `visible : Nat → A → Prop`（每层都有不可见的元素 `unseen`）、以及精确判定非空的 `f : (A → Prop) → Bool`（`spec`），证明 `f` 不可能在空输入处被某一层可见信息决定（`LocalAtEmpty` 不成立）。【无关】——这是 McCallum 连续性反例的有限层版本。
- `finiteTests`：`(∀ n, ∃ t, ∀ i ≤ n, i ≤ t) ∧ ¬(∃ t, ∀ i, i ≤ t)`，量词交换障碍。【无关】

### 5.2 TestChain.lean（9 条）

- `tails`：若每项测试各自「最终成立」（`event : ∀ n, Eventually …`），则前 $m$ 项有限合取最终成立。【无关】（假设逐项最终成立）
- `Chain.down`：`pass x n` 对 $n$ 下闭。【无关】
- `Chain.last`：`Prefix x (n+1) ↔ pass x n`。【无关】
- `Chain.cut`：结合 `blocked`（没有元素通过所有测试），每个 $x$ 的通过集是初始段 `{i | i < m}`。用 classical。【无关】
- `Chain.unboundedFails`：若 `indices` 无界，则不可能所有无界多个指标都通过。【无关】
- `Chain.exactSpectrum`：在 `attain`（每个 $n$ 有 $x$ 通过前 $n$ 项且 `crit x = c n`）与 `above`（通过 $n$ 项者临界点 $> c n$）下，得 $c n < c(n+1)$ 且每个有限初段恰由某张图实现。【见证】**`attain` 正是「每个有限初段都有见证」**。
- `Chain.avoidance`：若 `pass x i ↔ fixes x (seed i)`，且 $x$ 固定 $B$ 中所有点，则 $B$ 只含有限多个 `seed i`。【无关】（`test` 刻画与 `held` 是抽象假设）
- `blockTest`：给定 `commRank`/`commPush`/`step`、`protect`（$r$ 固定 `rank d` ⇒ 作用于 $d$ 不变）、`base`/`position`（$r$ 固定 $W$ ⇒ $s$ 固定 $b_0$、$\eta$）、`decode`、`reverseRead`，得
  `s (rank W) = rank W ↔ s eta = eta ∧ s (b (n+1)) = b (n+1)`。【固定】**`position`/`base`/`decode` 是「固定 $W$ 就固定 $\eta$、$b_0$」的固定性假设**，论文层由 $Q_i$ 的固定性兑现。
- `fixedSetLarge`：给定 `large` 的二分（$A$ 或 $\neg A$ 大）、交闭、$A,B$ 大同值、以及 `disagree`，得 `large F`。【无关】——对角集合构造完成后的超滤子逻辑（`decideSide` 等本身就是假设）。
- `readPrefix`：给定交换律、`step`、`base`、`hw : r W = W`、`decode`，得 $s(b(n+1)) = b(n+1)$。【固定】**假设了 $r$ 固定 $W$**。

### 5.3 AdaptiveCover.lean（8 条）

- `lastMoves`：给定 `protect`（秩保护）、`readBack`（$i<n$ 时 $r$ 固定 `rank (D i)`）、`leastFixed`（若所有 `act (D i)` 固定则 $r c=c$）、`moves`（$r c ≠ c$），得 $r$ 不固定 `rank (D n)`。【固定】**`readBack` 是「此前各步的秩已被固定」的假设**。
- `propagate`：给定 `links`（投影链）、`comm`、`rankComm`、`protect`、`moves`，得所有 $m ≥ n$ 的秩都被移动。【固定】——以 `moves` 与 `protect` 为前提。
- `noCover`：给定 `index`（预测值可编码为 $(i,b)$）、`unique`（同格唯一）、`move`（每格有把目标移走的映射），得没有 $x$ 能预测目标。【移动】**`move` 是可移动性引理的存在性结论**。
- `Pruning.recorded`：给定 `alive`、`noEarlier`、`narrow`，得 `rule (hist x n) (value x n)`。【无关】
- `Pruning.survivors`：给定 `history`、`removed`、`stable`、`escape`（存在 $x$ 对所有 $n$ 逃过 `rule`），得 `terminal` 非空且其上无 `thin`。【见证】**`escape` 是整条逃逸序列的存在性**。
- `notRealized`：给定 `finite`（每个 $n$ 有 $x$ 实现前 $n$ 项）与 `avoid`，得有限可满足但整列不可实现。【见证】**`finite` 是「每个有限初段有见证」**。
- `rightInverse`：给定 `push W l = D`、`push D g = W`、`colour`（$W$ 上的固定点染色性质），得 $W\{i | g(l i)=i\}$。【无关】
- `recoveryUnique`：给定投影、两个恢复映射、`colour`、`combine`，得 $D\{i | g i = f i\}$。【无关】

### 5.4 Fibre.lean（11 条）

- `jointFixed`：给定 `combine`、`left/right`（两个投影都把不动点集 $F$ 推到 $W'$）、`paired`、`transport`（$W A ↔ W'(\mathrm{img}\,A)$）、`agree`（$F$ 上成员关系不变），得 $∀A, W A ↔ W' A$。【固定】**`left/right` 是「两投影固定 $F$」的固定性假设**。
- `moveRight`：纯命题逻辑。【无关】
- `tailRange`：给定 `same`（$i ≥ m$ 时 $J_i$ 与 $J_{i+1}$ 对所有 $x$ 逐点等价）与 `read`（$y_i ∈ J_{i+1}$），得 $y_i ∈ J_m$。【固定】**`same` 是全称逐点稳定，最接近「逐点固定 $V_h$ 输入」的 Lean 形状**。
- `sectionLeft` / `sectionUnique` / `sectionRetraction`：配对与截面运算；`sectionRetraction` 另用 `lt` 单调、$D$ 上闭。【无关】
- `factorRange` / `sameRange`：范围/命中计算。【无关】
- `missingCoordinate`：$J$ 对 `pair` 解码封闭，$m∉J$ ⇒ $(u,m)∉J$。【无关】
- `gapIncreases`：三分序、$J⊆K$、$m$ 以下全在 $J$、$K m$、$\neg K n$ ⇒ $m<n$。【无关】
- `liftScale`：给定 `combine`、`valid/good`、`coords`，得 $D\{i | lt(F i)(G i)\}$。【无关】

### 5.5 FixedRanks.lean（10 条）

- `lengthBound`：给定三分、`q c ≠ c`、`stable : q len = len`、`image`、`comm`、`point`、`inj`，得 $len < c$。【固定】——假设「长度被固定」。
- `strictLower`：$a ≤ c$、$q a = a$、$q c ≠ c$ ⇒ $a<c$。【固定】
- `commonJoint`：共同固定谓词的分解。【无关】
- `newRight`：由 $z$ 共同固定推出 $a,b$ 不共同固定。【无关】
- `eliminatePrefix`：给定 `slice` 与配对投影，得前缀枚举等价。【接口】
- `boundedGeneration`：给定 `stage` 递增、`step`（$t_n ∈ \text{stage}_n$ 时后续层被压回）、`all`、`seen : ∀ i ≥ k, stage k (t i)`，得 `stage k` 覆盖全部。【固定】**`seen` 是「第 $k$ 步已能读取所有后来步的标记」**，对应「用当前秩列出此前各步的秩」。
- `thresholdMax`：给定 `threshold`（$N x ≤ s ↔ \text{Tail }F\,x\,s$）与逐点 `joint`，得 $N z = \max(N a)(N b)$。【接口】
- `unboundedThreshold`：给定 `threshold`、`fails`，得存在 $n$ 使 $s < N(a n)$。【接口】
- `laterRecord`：$a(n+1)=\max(a n)(b n)$、$a$ 无界 ⇒ 存在 $n≥k$ 使 $a_n < a_{n+1}$ 且 $b_n=a_{n+1}$。【无关】
- `escape`：同式递推、`small` 值有界、$a_k$ 超界 ⇒ 后续上升都不 `small`。【无关】

### 5.6 RightMap.lean（12 条）

- `single` / `imHolds`：单点与像上的 `Holds` 改写。【无关】
- `transportSame`：给定 `liftA`/`liftB`，由 `Same F A B` 得 `Same F (Im f A)(Im f B)`。【接口】
- `blockFix`：`Block` 的分解。【无关】
- `orbitStep`：给定 `prev` 与 `liftLeft/liftRight`，得下一项 `Same`。【接口】
- `orbit`：给定 `start`、`hr`、`joint : F p (a (n+1)) ↔ F p (a n) ∧ F p (f (a n))`、`liftLeft/liftRight`，得 `Same F (Single (a n)) (Block r n)`。【接口】**`joint` 是「固定关系传递」的假设**。
- `orbitFresh`：给定 `noInclusion`，得 `Cl F (Block r n) (r (n+1))` 不成立。【接口】
- `earlierRight`：给定 `old` 与 `lift`，得 $F p (f b) → F p (f a)$。【接口】
- `allEscape`：给定 `start`、`back`、`step`、`fails`，得存在 $k$ 使之后 $w$ 全失败。【无关】
- `expandPrediction`：给定 `hit`、`inside`，得展开预测的编码。【无关】
- `futureHit`：给定 `down` 与 `hit`，得某未来目标被闭包固定。【无关】
- `noClosedImage`：给定 `small`（某 $p$ 使 `Holds F p A` 且 $c p ≤ \text{bound}$）与 `large`，得 `¬∀p, Holds F p A → Holds F p (Im f A)`。【无关】

### 5.7 RegularGaps.lean（10 条）

- `appendPath`、`finiteDecomposition`（良基递归：`split` 把任务拆成 $x=y$ / 单步 / 两个更低 $b$ 的任务）、`missingIndex`、`noSmallCofinality`、`tailMiss`、`stableCeiling`（下降序列有最小元 ⇒ 最终恒定）、`cutInterlace`、`sameBlock`、`clubCofinal`、`clubPrediction`。
- 全部是序/良基/俱乐部逻辑。【无关】——没有固定性假设，也没有 $Q_i$。

### 5.8 LeastWidth.lean（11 条）

- `merge`、`past`、`tailOfNotOften`、`eventualAbove`、`singular`、`laterAbove`、`traceGrowth`、`clubHit`、`positiveFiber`、`diagonal`、`cofinalUnion`。
- `small : (X → Prop) → Prop` 是抽象理想谓词；`Often`/`AlwaysLater` 是抽象「反复命中/最终成立」。
- 【无关】——`positiveFiber` 假设 `bounds`/`initial`/`union`，`cofinalUnion` 假设 `cof`/`initial`/`combine`，都是抽象理想性质，不是 $Q_i$ 固定性。

### 5.9 TraceSplit.lean（12 条）

- `badFiber`（`empty`、`press`、`down` ⇒ `small`）、`commonBound`（`cof`、`ample`）、`movedCell`（`disjoint`、`image`、$q i ≠ i$ ⇒ $f a ≠ a$）、`noBound`、`firstMoving`（`compose`、`mono`、`large`、`before`）、`noCommonFixedAbove`、`signature`、`atomDecision`、`manyWitnesses`、`delay`、`straddle`、`noCommonMap`。
- 【见证】`manyWitnesses` 的 `img`（每个 $(i,a)$ 有见证）、`noCommonMap` 的 `finite`（有限初段都可实现）。
- 其余【无关】。

### 5.10 AtomOracle.lean（12 条）

- `readException`、`oracleSingle`、`oracleHit`、`transferOften`、`tableConstant`、`reducedRow`、`diagonalColumn`、`profileCode`、`profileEqual`、`matchingWitness`、`wideOften`、`quantifierCheck`。
- 【见证】`matchingWitness` 的 `eq`（两行可实现性逐项等价）。
- 【接口】`tableConstant`（`code`）、`diagonalColumn`（`contains`）、`profileCode`（`sep`）、`wideOften`（`cof`、`treeBound`）。
- 其余【无关】。

### 5.11 CofinalityMerge.lean（11 条）

- `fixedGap`、`noEarlyDiscontinuity`、`longIntersection`、`shortCode`、`cutSeparates`、`decodeRow`、`oneSuccessor`、`matchRestrictions`、`noConflict`、`noColorPush`、`graphUnique`。
- 【见证】`shortCode` 的 `matchA`（每列非空）；`oneSuccessor` 的 `row` 与 `stable`（同一后继对全部好指标成立）；`matchRestrictions` 的 `rows`（**单个 $x$ 同时匹配所有 $i∈K$**）。
- 其余【无关】。

### 5.12 UniversalTrace.lean（12 条）

- `rowCode`：给定 `covered`（$a$ 的每项都被 ref 的像覆盖）与 `same`，得 $a=b$。【见证】`covered`。
- `jointMatch`：给定 `tables`（$a$ 侧每张 $(d,row)$ 在 $b$ 侧有同 $d$ 同行的 $y$），得对每个 $x$ 有 $y$ 使 $q y = p x$ 且 $b y$ 与 $a x$ 同表。【见证】**`tables` 是「整行匹配」的覆盖假设**。
- `sectionTrace`：给定 `represented`，得 $P A ↔ Q A$。【无关】
- `singleDifferenceCode`：给定 `detect`（不同 $x,y$ 必在某索引的某 $v$ 上不同）与 `same`，得 $x=y$。【分离】——`detect` 是分离性假设；结论是「行相同 ⇒ $x=y$」的逆否。
- `unionOfAnswers`：给定 `nonempty` 与 `correct`，得答案并集。【无关】
- `limitOfCuts`：给定 `tail`、`up`、`meet`、`correct`，得 `D {x | cut x i} ↔ A i`。【接口】
- `normalize`、`globalBound`、`maximalCost`、`boundedNotMaximal`：给定 `minimal`、`hits`、`mono`、`weak`、`split`、`unbounded` 等（弱正规化与有界性）。【接口】
- `diagonalSum`、`noTestDiagonal`：给定 `sum`、`opposite`、`compl`、`trace`、`diagonal`。【无关】

---

## 6　对照 README：数字、措辞与遗漏

### 6.1 对得上的部分（【已验证】）

1. **每轮新增条数**：第 2–12 轮 README 声称的 9/8/11/10/12/10/11/12/12/11/12 与文件 `#print axioms` 条数逐一相符；第 1 轮 Audit.lean 2 条（README 未给数字）；合计 120，与 README 第 12 轮、HANDOFF、STATUS 的「120 条」相符。
2. **累计日志条数**：`universal-trace.log` 120 条；`cofinality-merge.log` 108、`atom-oracle.log` 97、`trace-split.log` 85、`least-width.log` 73、`regular-gaps.log` 62、`right-map.log` 52、`fixed-ranks.log` 40、`fibre.log` 30、`adaptive-cover.log` 19、`test-chain.log` 11、`audit.log` 2，与 README 各轮「全部 k 个文件的复查日志列出 … 条」的累计数一致。
3. **文件数**：第 2–12 轮分别为 1–11 个新增文件（Audit 为第 1 轮）+ 当前共 12 个，和 README 各轮「k 个文件」的表述一致。
4. **复现命令**：README 的 12 条 `lean -DwarningAsError=true …` 与 HANDOFF 的循环命令都能复跑，结果一致。
5. **第 1 轮上游声明**：`lean.log` 显示 `[1/39] … [39/39]`、21 条 `#print axioms`、`replaying Verify with --fresh`、`All checks passed.`，与 README 第 1 轮「39 个模块通过、见完整日志 lean.log」的记录一致（本次未复跑上游仓库，只核对了日志）。

### 6.2 过度声称/措辞问题（【判读】）

1. **6–12 轮把条件式写得像已核查结论。** 例如：
   - 第 12 轮「Lean 检查了整行匹配、首个差异编码的单射性、截段极限、弱正规化和对角递归中的逻辑推论」——`jointMatch` 必须假设 `tables`（整行覆盖），`limitOfCuts` 必须假设 `tail/up/meet/correct`，`singleDifferenceCode` 必须假设 `detect`。它们检查的是「给定这些前提，逻辑推论成立」，不是「整行匹配/截段极限成立」。
   - 第 11 轮「Lean 核查了共同参照编码的单射性、固定后继的量词、投影冲突等逻辑」——`shortCode` 的「单射性」以 `matchA`（每列非空）为假设；`oneSuccessor` 以 `row/stable` 为假设。
   - 第 9、10 轮同样只说「12 条条件命题」，未再提「在假设下」。
   - 第 2–5 轮用了「给定……」「在给定染色推论后」等限定语，问题较小。
2. **`Classical.choice` 只在第 8 轮披露一次。** 实际有 12 条、分布在 5 个文件：TestChain（3）、AdaptiveCover（1）、LeastWidth（5）、TraceSplit（2）、AtomOracle（1）。README 第 8 轮说「其中部分使用 Lean 的经典逻辑」本身不假，但读者容易以为只有第 8 轮如此。建议统一写明「28 条依赖 Lean 内核公理，其中 12 条用 `Classical.choice`，这是 Lean 元理论，不是对象理论加 AC」。
3. **「120 条命题的公理依赖」表述易误读。** 日志是 120 行 `#print axioms`，其中 92 行是「does not depend on any axioms」。建议改写为「120 条命题的 `#print axioms` 输出（28 条依赖 Kernel 公理：propext 27、Classical.choice 12、Quot.sound 19；其余 92 条无公理依赖）」。
4. **「抽象命题」一词的覆盖范围**：120 条是 `#print axioms` 的声明数，不含文件中若干定义/结构（如 `Chain`、`Pruning`、`push`、`Prefix`、`Block`、`Large` 等）。README 的「120 条命题」按此解释准确，但不是「120 个定理在 ZF(j) 里成立」。
5. **第 13 轮 README 没有声称新的 Lean 文件**（正确）；HANDOFF 与 STATUS 重申「Lean 不验证 $Q_i$ 对 $h$ 的固定性」——这两处与事实相符，是本项目目前最准确的口径。

### 6.3 遗漏（建议补一句的地方）

- README 第 12 轮提到「反射、集合论计数、初等嵌入和测度原子分支的完整推导尚未形式化」——建议同时注明「第 11 轮的 `matchRestrictions`/`oneSuccessor` 已把『同时匹配』作为假设」。
- README 第 8 轮说「部分使用 Lean 的经典逻辑」——建议把 5 个文件、12 条列出来或给个总数。
- README 第 2 轮说「给定读取与秩保护条件后的区间等价式」——建议补一句「`attain`（每个有限初段有见证）也是假设」，因为那是 FixedHeightAudit 点名的地方。

---

## 7　缺口修复后 Lean 层的保留/改述建议

> 以下是【推测】性建议：取决于论文层最终走「$h$ 取 $j$ 不动点」还是「只用 $\delta$ 以下参数」。Lean 层本身已经全部编译通过，这里谈的是「哪些陈述该改、哪些假设该换成可证的引理、README 该怎么写」。

### 7.1 可原样保留的定理（99 条，均与缺口无关）

- Audit.lean 全部 2 条。
- TestChain：`tails`、`Chain.down`、`Chain.last`、`Chain.cut`、`Chain.unboundedFails`、`Chain.avoidance`、`fixedSetLarge`（其中 `fixedSetLarge`/`cut`/`avoidance` 用 classical 但不涉固定性）。
- AdaptiveCover：`Pruning.recorded`、`rightInverse`、`recoveryUnique`。
- Fibre：`sectionLeft/Unique/Retraction`、`factorRange`、`sameRange`、`missingCoordinate`、`gapIncreases`、`liftScale`、`moveRight`。
- FixedRanks：`commonJoint`、`newRight`、`eliminatePrefix`、`thresholdMax`、`unboundedThreshold`、`laterRecord`、`escape`。
- RightMap 全部 12 条（它们以 `joint`/`lift` 等为假设；这些假设是「固定关系传递」的抽象版，缺口修好也不需改）。
- RegularGaps 全部 10 条。
- LeastWidth 全部 11 条。
- AtomOracle 除 `matchingWitness` 外的 11 条。
- TraceSplit 除 `manyWitnesses`、`noCommonMap` 外的 10 条。
- CofinalityMerge：`fixedGap`、`noEarlyDiscontinuity`、`longIntersection`、`cutSeparates`、`decodeRow`、`noConflict`、`noColorPush`、`graphUnique`。
- UniversalTrace：`sectionTrace`、`singleDifferenceCode`、`unionOfAnswers`、`normalize`、`globalBound`、`maximalCost`、`boundedNotMaximal`、`diagonalSum`、`noTestDiagonal`。

### 7.2 需要由缺口修复「兑现」或改述的定理假设（21 条相关定理）

按假设类型列出建议的处理方式：

| 定理 | 现状假设 | 修复后的建议 |
|---|---|---|
| `TestChain.Chain.exactSpectrum` | `attain`（每 $n$ 有见证） | 由新的「有限测试非空」引理兑现；否则保留并加注「GAP」 |
| `TestChain.blockTest` | `position`、`base`、`decode` | 换成「$Q_i$ 固定 $h$ 及 $h$ 以下参数」的具名谓词推出的引理；`decode` 单独保留 |
| `TestChain.readPrefix` | `hw : r W = W` | 由「充分晚的 $Q_i$ 固定 $W$」兑现；或保留为条件式 |
| `AdaptiveCover.lastMoves` | `readBack` | 由「$r$ 固定此前各步秩」的引理兑现；若改为 δ 以下参数，把 `h` 换成 $\delta$ 的版本 |
| `AdaptiveCover.noCover` | `move` | 由可移动性引理的结论兑现（这条正是缺口影响的地方） |
| `AdaptiveCover.Pruning.survivors` | `escape` | 由序列构造的存在性兑现 |
| `AdaptiveCover.notRealized` | `finite` | 由「有限初段有见证」兑现 |
| `Fibre.jointFixed` | `left/right` | 由「两投影固定 $F$」的引理兑现；或保留为条件式 |
| `Fibre.tailRange` | `same`（逐点尾部稳定） | 由「逐点最终固定」兑现；若是「只在 $V_\delta$」则把量词范围改为 $\delta$ |
| `FixedRanks.lengthBound` | `stable : q len = len` | 由枚举长度固定引理兑现 |
| `FixedRanks.strictLower` | `fixA` | 同上 |
| `FixedRanks.boundedGeneration` | `seen` | 由「当前秩可读取此前各步标记」的引理兑现 |
| `TraceSplit.manyWitnesses` | `img` | 由逐格见证存在兑现 |
| `TraceSplit.noCommonMap` | `finite` | 由有限初段有见证兑现 |
| `CofinalityMerge.shortCode` | `matchA` | 由「每列非空」引理兑现 |
| `CofinalityMerge.oneSuccessor` | `row`、`stable` | 由「同一后继适用于测度一多个极限点」的引理兑现 |
| `CofinalityMerge.matchRestrictions` | `rows`（同时匹配） | **不要当作已证**；论文已说这是缺的「一对图同时匹配全部截段」。若修复不了，README 必须明说「该定理以同时匹配为假设」 |
| `AtomOracle.matchingWitness` | `eq` | 由行可实现性等价引理兑现 |
| `UniversalTrace.jointMatch` | `tables`（整行覆盖） | **不要当作已证**；论文只有逐截段见证。若修复不了，改述为「在整行覆盖假设下」 |
| `UniversalTrace.rowCode` | `covered` | 由行覆盖引理兑现 |
| `AdaptiveCover.propagate` | `moves` | 由可移动性结果兑现（保留 `protect` 等接口） |

### 7.3 具体改写建议（供 lead 决策）

1. **把缺口前提具名化**。建议在有对应假设的文件里统一引入一个 `def/Prop`（例如 `FixedHeight (r) (h) : Prop` 或 `HeightFixed`），把「$r$ 固定 $h$、$h$ 以下序数、以及必要输入」收拢成一个参数，这样 grep 一处即可看到所有依赖；比现在散落在 `readBack`/`position`/`stable`/`same` 里更容易审计。
2. **补两个桥接引理（若方向一成功）**：
   - `height_fixed_implies_Q_fixed`：若 $h$ 是 $j$ 的不动点，则 $Q_i(h)=h$（按 lead 笔记的 $Q_i=j^i(j)\restriction V_\Gamma$ 记法），且对 $\alpha<h$ 最终固定（在 $\alpha<\delta$ 时由临界点，$[\delta,h)$ 时由 $j$ 固定性）；
   - `finite_stage_nonempty`：由 $E_l$ 的可数完备性与 $\mathrm{Fix}(Q_i)\in E_l$ 的尾交，得到每个有限初段有见证（即 `attain`/`finite`/`matchA` 的兑现）。
3. **若走方向二（只用 $\delta$ 以下参数）**：把 `readBack`/`position`/`decode`/`same` 等假设中的「$h$」全部换成「$\delta$」的版本；Lean 的类型签名不变，只改谓词的作用范围（例如 `lt a δ` 代替「$a<h$」），并把「所有 $\alpha<h$」的全称量词改写成「所有 $\alpha<δ$」。这样 Lean 陈述正好对上新论证。
4. **保留条件式而不是加 `axiom`**。若最终无法补齐，就把这些定理保持为以缺口前提为假设的条件式；**不要**为了「补上」而加 `axiom` 或 `sorry`（当前没有，务必保持）。
5. **README 改写模板**：
   - 「第 k 轮新增 m 条条件命题；它们共同假设了（列出：`attain`/`finite`/`matchA`/...），这些假设在 $\mathsf{ZF}(j)$ 中的兑现仍是纸面工作。」
   - 「120 条中 92 条无公理依赖；28 条依赖 Lean 内核公理（propext 27 / Classical.choice 12 / Quot.sound 19），不是对象理论加 AC。」
6. **重跑与记录**：改完任何 Lean 后重新执行 §4.1 的命令，并更新 `universal-trace.log` 或新开日志；本审计的 §4 可作为基线。

### 7.4 不建议做的事

- 不建议把 120 条通过检查表述为「已经验证了 ZF(j) 中的 120 个定理」。正确说法是「验证了 120 个抽象逻辑条件命题」。
- 不建议把 `matchRestrictions`、`oneSuccessor`、`jointMatch` 当作对「同时匹配/整行匹配」的验证。

---

## 8　附注：与 $Q_i$ 定义争议的关系（不裁决，只说明边界）

【已验证】Lean 文件没有定义 $Q_i$，也没有「$Q_i(h)=h$」这一命题。

【判读】

- `work/00_lead_notes.md` 提出 $Q_i=j^i(j)\restriction V_\Gamma$（而非 $j^{i+1}\restriction V_\Gamma$），并猜测 $h$ 由 $\delta$ 一阶可定义、因而 $j(h)=h$。这两点都在 Lean 层之外：无论哪种解释成立，12 个文件都不需要改动，也都不受它们影响。
- 若 lead 的判断（$h$ 为 $j$ 不动点）被严格证明，则 §7.2 中「固定」类假设在论文层可被兑现，Lean 文件**可原样保留**（只需在 README 里更新「这些假设现在已由……证明」的说明）；若不能，则 §7.2 的假设仍是条件，README 不能写成已完成。
- 本审计没有能力、也没有声称裁决 $Q_i$ 的定义式或 $h$ 的固定性；那属于集合论审计。

---

## 9　复现清单（供他人核对）

```powershell
# 1) 版本
& 'D:\lean4331\lean-4.33.1-windows\bin\lean.exe' --version

# 2) 12 个文件复跑（在 05_Lean形式化 目录内）
Set-Location 'D:\SHU\ReinhardtStudy\05_Lean形式化'
$files = 'AdaptiveCover','AtomOracle','Audit','CofinalityMerge','Fibre','FixedRanks',
         'LeastWidth','RegularGaps','RightMap','TestChain','TraceSplit','UniversalTrace'
foreach ($f in $files) { & 'D:\lean4331\lean-4.33.1-windows\bin\lean.exe' -DwarningAsError=true "$f.lean"; "exit=$LASTEXITCODE" }

# 3) 计数与公理分布
Select-String -Path *.lean -Pattern '^#print axioms' | Group-Object Filename | Select-Object Name,Count
Get-Content universal-trace.log | Where-Object { $_ -match 'depends on axioms|does not depend' } |
  ForEach-Object { if ($_ -match 'Classical\.choice') {'choice'} elseif ($_ -match 'Quot\.sound') {'quot'} elseif ($_ -match 'propext') {'propext'} else {'none'} } |
  Group-Object | Select-Object Name,Count
```

**本次结果**：12/12 退出码 0；120 条 `#print axioms`；`none=92, propext=27, choice=12, quot=19`（同一条可同时含多个公理，故分项计数之和大于 28）。

---

## 10　一句话总结

**Lean 层是「抽象条件逻辑」的正确检查：12 个文件全部通过、120 条 `#print axioms`、无 `axiom`/`sorry`，但其中至少 20 余条定理把「有限初段有见证」「两投影固定不动点集」「逐点尾部稳定」「同一后继适用于全部好指标」「整行匹配/同时匹配」等前提写成了假设——这些正是第 13 轮缺口（$Q_i$ 固定 $h$ 与逐点固定 $V_h$ 输入）所影响的东西。因此缺口在 Lean 层不可见，120 条通过检查不构成对它的任何弥补，也不构成不一致性证明。**
