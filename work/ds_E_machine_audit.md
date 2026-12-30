# E 机器与引用审计（task-11）

执行：ds-e-machine（DeepSeek 子代理）｜日期：2026-12-27｜审计时点：21:32–21:42（Asia/Shanghai）

- 任务来源：`work/10_deepseek_parallel_tasks.md` §2.E 与 §3；任务板 `task-11`。
- **唯一写入**：本文件 `work/ds_E_machine_audit.md`。未修改任何 `.lean`、`.log`、README/STATUS/HANDOFF、PROJECT_MAP 或其它文件。
- 机器复跑的输出写在系统临时目录 `%TEMP%\ds_e_lean_audit\`（仓库外），仓库内未留下 `.olean`/`.ilean` 或其它新文件（`05_Lean形式化/` 前后均为 25 个文件 = 12 `.lean` + 13 `.log`）。
- 审计基点：`README.md`（mtime 21:27:30）、`STATUS.md`（21:37:29）、`HANDOFF.md`（21:37:37）。**STATUS/HANDOFF 在本次审计开始后被其他代理更新过（21:37）**，本报告按更新后版本判定；`work/11_main_core_audit.md`、`work/12_BK_BC_BP_audit.md` 为审计期间其他代理新增，我未改动，也不对其内容负责。
- 参考：`work/01_Qi_audit.md`（第 14 轮读法的唯一权威来源）、`work/06_lean_audit.md`（第 13 轮 Lean 审计，仅作数字交叉核对）、`work/08_briefing_for_gpt.md`。

---

## 0 结论

**已核验（文本）**

1. 错误公式 `Q_i(\alpha)=j^{i+1}(\alpha)` 在**当前状态文件**（非 `work/` 的 37 个 `.md`）中**没有未标注的残留**。该精确串共出现 6 次，全部属于：(a) 否定/更正句 2 次（`TestChain.md:120`、`STATUS.md:36`）；(b) 勘误横幅的引用 1 次（`FixedHeightAudit.md:3`）；(c) 带撤回标记的历史正文 3 次（`TestChain.md:114`、`FixedHeightAudit.md:31`、`ReinhardtBridge.md:40`）。变体 `Q_i(h)=j^{i+1}(h)` 另有 2 次，都在带撤回横幅的历史正文内（`FixedHeightAudit.md:45`、`ReinhardtBridge.md:44`）。
2. `README.md`、`STATUS.md`、`HANDOFF.md` 在第十四轮勘误方向、正确公式、当前主线（第十二轮测度原子分支）、Lean 边界、"未证明 ZF(j) 不一致"上**一致**。但存在三处口径缺口：**(i)** 由定理 T 推 "`Q_i(h)=h` 未证是假缺口" 所需的两个条件——Γ 为 j 的不动点、且 h<Γ——只有 HANDOFF 写了 `j(Γ)=Γ`，没写 h<Γ；README 与 STATUS 两个都没写；**(ii)** 固定性强弱措辞不一致（"障碍已解除"/"只解除固定性障碍"/"可以重新检查和使用"）；**(iii)** README 第 13 轮一节与 `AdaptiveCover.md:106–108` 没有就地（inline）标注"已撤回"，只在别处（README 顶部 L7、紧随的勘误节）说明。
3. `PROJECT_MAP.md`（额外发现，不在三文件清单内，但被 README:3 列为"项目导航"）**与第十四轮直接冲突**：仍写"高度固定审计——当前最关键缺口"、仍把"充分晚的高次限制固定所有 V_h 中的序数"列为"不能直接使用"的说法。详见 §1.2 D5。
4. 12 个 Lean 文件在 Lean 4.33.1 上**全部通过**（12/12 退出码 0，stderr 为空）。现有 11 份带命令头的累计日志（`test-chain.log` 到 `universal-trace.log`）与本次重跑输出**逐行完全一致**；`audit.log` 只有 2 行正文（无版本/命令行头），内容一致。
5. `#print axioms` 共 120 条：**92 条不依赖任何公理**，28 条依赖 Lean 内核公理（`propext` 27、`Classical.choice` 12、`Quot.sound` 19；三者可重叠）。**无 `axiom` 声明、无 `sorry`/`admit`、无 `native_decide`、无 `unsafe`/`opaque`、`import` 仅 `Init`。**
6. Lean 层**不定义、也不以对象形式提及** `V`、`ZF(j)`、`j:V→V`、`Q_i`、`F`、`δ`、`κ_i`、`h`、`E_n`、HOD、超滤子（这些词只在英文注释里出现）。因此**不能**把 120 条通过解释成对 `j`、`h`、`E_n` 的验证；它们只是"给定抽象假设 ⇒ 结论"的命题。

**条件成立**

7. （文本）"120 条命题"指 120 条 `#print axioms` 输出；实际 `.lean` 中 `theorem` 声明为 **121** 个，未打印的是 `TestChain.Chain.down`（被 `Chain.last`/`Chain.cut`/`Chain.unboundedFails` 使用，公理依赖被这些已打印定理间接覆盖）。
8. （文本）`(T)` 的证明（`work/01_Qi_audit.md` §3.1，L150–169）显式使用 `j(Γ)=Γ`；`(T)` 的表述在缺该条件时不能照搬证明。本审计不重新证明 (T)。

**未解决**

9. 本报告**没有**证明 `ZF(j)` 不一致，也不对 (T) 的数学正确性作独立裁定；第 12 轮主线接口（分离集合 + 参数秩严格退缩）仍未闭合（与 `work/11_main_core_audit.md`、`work/12_BK_BC_BP_audit.md` 一致）。

---

## 1 检查项与精确结果

### 1.1 检查项 E-1：错误公式残留（全文扫描）

**被扫串（精确、区分大小写）**

- `E1` = `Q_i(\alpha)=j^{i+1}(\alpha)`（错误公式本体）
- `E2` = `Q_i(h)=j^{i+1}(h)`（错误公式在 h 处的变体）
- `E3` = `j^{i+1}\restriction V_\Gamma`（把 Q_i 误识别为复合的表述）

**范围（时点 21:38）**：仓库内 50 个 `.md` = 非 `work/` 37 个（`01_主线` 8、`02_覆盖与正规理想分支` 15、`03_辅助` 8、`04_审计` 2、顶层 4）+ `work/` 13 个。逐文件 UTF-8 行扫描，并用 ripgrep 交叉验证。

#### 表 1.1a 非 `work/` 中 `E1` 的 6 处出现（全部分类）

| # | 位置 | 原文（节选） | 归类 |
|---|---|---|---|
| 1 | `01_主线/TestChain.md:114` | "则 $Q_i(\alpha)=j^{i+1}(\alpha)$。因此高次限制最终固定所有 $\alpha<\delta$，但……只有另证 $j(h)=h$ 时才会被固定。" | **已标注历史正文**：所在小节标题 `:109` 为"固定性审计注记（第十四轮已撤回，保留历史）"；同文件 `:116–122` 有"第十四轮固定性勘误"节 |
| 2 | `01_主线/TestChain.md:120` | "而一般不成立 $Q_i(\alpha)=j^{i+1}(\alpha)$。" | **否定句**（勘误） |
| 3 | `04_审计/FixedHeightAudit.md:3` | "本篇第 1–5 节关于……‘$Q_i(\alpha)=j^{i+1}(\alpha)$’以及由此推出的高度固定性缺口，已被第十四轮复核撤回。" | **勘误横幅引用**（用于指认被撤回的公式） |
| 4 | `04_审计/FixedHeightAudit.md:31` | 公式原句 | **已标注历史正文**：文件 `:1–9` 为撤回横幅 |
| 5 | `04_审计/ReinhardtBridge.md:40` | 公式原句 | **已标注历史正文**：文件 `:1–3` 为撤回横幅 |
| 6 | `STATUS.md:36` | "而不是 $Q_i(\alpha)=j^{i+1}(\alpha)$。" | **否定句**（勘误） |

判定：**无"未标注残留"**。严格地说，3 处（#1、#4、#5）原文仍在文件里，只是被撤回标记覆盖（banner 或小节标题）；任何摘录工具若丢掉标题/横幅，这三句读起来仍像断言——这是**编辑风险**，不是公式残留错误。

#### 表 1.1b 变体 `E2`（2 处，均在带横幅的历史正文）

| 位置 | 原文 | 归类 |
|---|---|---|
| `04_审计/FixedHeightAudit.md:45` | `Q_i(h)=j^{i+1}(h)` | 历史正文（横幅 `:1–9` 覆盖） |
| `04_审计/ReinhardtBridge.md:44` | `Q_i(h)=j^{i+1}(h)` | 历史正文（横幅 `:1–3` 覆盖） |

#### 表 1.1c 误识别表述 `E3`（3 处，全部正确用法）

| 位置 | 原文（节选） | 归类 |
|---|---|---|
| `README.md:9` | "应读作……不是 $j^{i+1}\restriction V_\Gamma$" | 否定/说明 |
| `04_审计/FixedHeightAudit.md:5` | "误读为 $j^{i+1}\restriction V_\Gamma$。正确读法是……" | 勘误横幅 |
| `01_主线/TestChain.md:118` | "而非把 $Q_i$ 识别为 $j^{i+1}\restriction V_\Gamma$" | 勘误节 |

#### 表 1.1d `work/` 历史档中的 `E1`（32 处，按文件计数）

| 文件 | 次数 | 性质（我的判定） |
|---|---|---|
| `work/00_lead_notes.md` | 1 | 第 13 轮 interim 更正建议，写作 `$Q_i(\alpha)=j^i(j)(\alpha)$`；**第 14 轮已不采用此读法**（见 §1.1 注） |
| `work/01_Qi_audit.md` | 12 | 第 14 轮审计：引用错误/给更正 |
| `work/02_repair_direction1.md` | 5 | 引用错误/给更正 |
| `work/03_repair_direction2.md` | 5 | 引用错误/给更正，但用第 13 轮 interim 记法 `Q_i=j^i(j)\restriction V_\Gamma` |
| `work/04_dependency.md` | 3 | 第 13 轮依赖清单，第 13 轮记法 |
| `work/05_literature.md` | 3 | 第 13 轮文献报告，引用错误 |
| `work/08_briefing_for_gpt.md` | 3 | 第 14 轮简报，引用错误作为"错误" |
| 合计 | 32 | — |

注：`work/` 的 00–08 属第 13 轮/第 14 轮早段**历史稿**，其中至少三份仍使用被第 14 轮否定的"$j^i(j)\restriction V_\Gamma$"记法（`00_lead_notes.md:16,20`、`03_repair_direction2.md:42`、`04_dependency.md:59`）。它们不是当前结论来源；当前读法以 `work/01_Qi_audit.md` §1.1 与 `README.md` §14 为准：$F=j\restriction V_\Gamma$，$Q_0=F$，$Q_{i+1}=j(Q_i)$，即 $Q_i=j^i(F)$。

#### 补充 1.1e：不是公式命中但同类的"未就地标注撤回"

| 位置 | 内容 | 问题 |
|---|---|---|
| `01_主线/AdaptiveCover.md:106–108` | 旧"高度固定审计注记"，:108 末句"在此补充完成前，本篇后续分支结论保持条件性。" | 该小节标题**不含**"已撤回"；撤回仅在紧随的 `:110–112` 说明。摘录 :108 会与第 14 轮结论冲突。对照：`TestChain.md:109` 的对应小节在标题上标了"（第十四轮已撤回，保留历史）" |
| `README.md:15–23` | 第 13 轮一节，:17 "本轮发现一个影响两图路线的具体固定性缺口" | 同上：只在顶部 `:7` 的横幅里撤回；该节自身无 inline 标记 |

#### 补充 1.1f：两处排版缺陷（导致撤回标记可能显示异常）

| 位置 | 缺陷（精确字节已核对） | 影响 |
|---|---|---|
| `01_主线/TestChain.md:109` | 行尾有**字面** `\n`（字节 `5C 6E`） | 标题显示为"……保留历史）\n"；撤指标记仍在，但渲染坏掉 |
| `01_主线/TestChain.md:121` | 显示公式写成 `$$\\forall\alpha<\Gamma\ \exists N\ \\forall i\ge N\quad Q_i(\alpha)=\alpha.$$`（`\forall`、`\exists` 前有**双反斜杠**） | KaTeX/MathJax 会把 `\\` 当换行，`\forall` 丢失；公式渲染异常（内容仍是 (T)） |

（`STATUS.md:18` 在 21:33 时曾有字面 `\n\n`；21:37 被其他代理修好，现无此问题。此处仅存证。）

---

### 1.2 检查项 E-2：README / STATUS / HANDOFF 状态一致性

#### 表 1.2a 逐项比对（TRUE = 三者一致）

| 检查项 | README.md | STATUS.md | HANDOFF.md | 一致？ |
|---|---|---|---|---|
| 第十四轮勘误存在 | `:5–13` | `:3`、`:5`、`:10`、`:32–40` | `:13–17` | ✔ |
| 读作取值迭代 $Q_i=j^i(F)$，$F=j\restriction V_\Gamma$ | `:8–9` | `:10` | `:14` | ✔ |
| 正确公式 $Q_i(j^i(x))=j^{i+1}(x)$ | `:10` | `:35`、`:39` | `:16` | ✔ |
| (T) $\forall\alpha<\Gamma\;\exists N\;\forall i\ge N\;Q_i(\alpha)=\alpha$ | `:11` | `:34–37` | `:17` | ✔（字面一致） |
| **(T) 的假设 $j(\Gamma)=\Gamma$** | **未写** | **未写** | `:15` 写了 | ✘ 缺 |
| **应用若要用到 h：需 h<Γ** | 未写 | 未写 | 未写 | ✘ 三份都缺（只有 `TestChain.md:91` 写"取 $j$ 固定的极限高度 $\Gamma>h+\omega$"） |
| 不声称已证 $\mathsf{ZF}(j)$ 不一致 | `:13`（"不构成……证明"） | `:11`（"仍未证明"） | `:9`、`:35` | ✔ |
| 当前主线 = 第十二轮测度原子分支（分离集合 + 参数秩严格退缩） | `:13` | `:16–22` | `:21–31` | ✔ |
| 未决清单：第 8 轮、第 9 轮、其它独立缺口 | `:13` | `:24–30`（5 条） | `:36` | ✔（详略不同，不冲突） |
| Lean 边界 | `:36`（"反射……尚未形式化"） | `:12`（"只验证抽象命题"） | `:37`（"不验证 j、Q_i、h、超滤子或模型论主张"） | ✔ |
| 日期 2026-12-27 | `:3`（区段日期） | `:3` | —（无日期） | ✔（HANDOFF 未写日期，仅缺失） |
| 第 13 轮审计"已撤回"的事实 | `:7` | `:5` | `:13`、`:19` | ✔ |

#### 差异清单（D）

- **D1（缺 $j(\Gamma)=\Gamma$）**：`README.md:8–11` 与 `STATUS.md:10,34–37` 给出 (T) 的结论却没有写 $\Gamma$ 是 $j$ 的不动点。该假设不是装饰：(T) 的证明 `work/01_Qi_audit.md` §3.1（L150–169）在 L165 明确用 $j(\Gamma)=\Gamma$ 才能把"最小反例"沿 $j$ 搬运回同一个 $\Gamma$。HANDOFF `:15` 写了。建议 README/STATUS 补。
- **D2（缺 $h<\Gamma$）**：三份顶层文档都没有把 $h<\Gamma$ 写进 (T) 的应用。`TestChain.md:91` 取 $\Gamma>h+\omega$；`work/01_Qi_audit.md` §3.2(a) 写"对任何取好的 $\Gamma>h+\omega$"。缺此条件时，README:11 的推论"'$Q_i(h)=h$ 未证'属于错误公式导致的假缺口"没有依据（T 只覆盖 $\alpha<\Gamma$）。
- **D3（措辞强弱）**：`STATUS.md:11` "固定性障碍已解除"；`README.md:13` "只解除固定性障碍"；`HANDOFF.md:17` "依赖这一固定性的有限测试和可移动性步骤**可以重新检查和使用**"。三者不矛盾，但 HANDOFF 最保守、STATUS 最强。建议统一为"在 (T) 的条件下，依赖 $Q_i$-最终固定的步骤恢复；其它缺口不变"。
- **D4（inline 撤回标记缺失）**：见 §1.1e（README §13、AdaptiveCover `:106–108`）。三份 top-level 文档中只有 README 在顶部有总横幅；HANDOFF 与 STATUS 均把"已撤回"写在显眼位置，无歧义。
- **D5（额外，PROJECT_MAP.md 过期，非三文件）**：
  - `PROJECT_MAP.md:11` "README.md —— 十三轮进展总记录（时间倒序）……"（实际已有第 14 轮）
  - `PROJECT_MAP.md:12` "高度固定审计 …… **当前最关键缺口**：高度 $h$ 的固定性审计"
  - `PROJECT_MAP.md:72` "FixedHeightAudit.md　第 13 轮：高度 $h$ 固定性缺口（**当前最重要**）"
  - `PROJECT_MAP.md:91` 轮次表第 13 行"审计：发现高度固定性缺口"（无第 14 轮行）
  - `PROJECT_MAP.md:114` "当前最重要的未解决问题在 FixedHeightAudit.md"
  - `PROJECT_MAP.md:116–120` "不能直接使用以下说法：'充分晚的高次限制固定所有 $V_h$ 中的序数'……"——与第 14 轮（T）**直接冲突**（(T) 恰好给出对 $\alpha<h$ 的最终固定）。
  - 另：`PROJECT_MAP.md:23` "04_审计/　第十三轮的两个审计（2 篇）" 仍正确。
  - 由于 `README.md:3` 把 PROJECT_MAP 列为"项目导航"，这是**读者入口处最可能造成误读的一处**。
- **D6（快照语句）**：`STATUS.md:22` "当前尚未收到 `work/ds_*` 并行报告……"——21:37 写入时为真；本报告落盘后即过期，合并时需更新。

---

### 1.3 检查项 E-3：Lean 复跑与日志比对

**命令（在 `05_Lean形式化` 内逐个文件跑，未改原文）**

```powershell
Set-Location 'D:\SHU\ReinhardtStudy\05_Lean形式化'
$lean = 'D:\lean4331\lean-4.33.1-windows\bin\lean.exe'
& $lean -DwarningAsError=true <每个文件>.lean
```

环境：`Lean (version 4.33.1, x86_64-w64-windows-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`；输出重定向到 `%TEMP%\ds_e_lean_audit\<Name>.out.txt`（stderr 另存）。12 个 `.lean` 的 mtime 最晚为 19:30:42，13 个 `.log` 最晚 19:45:17，均早于本次复跑（21:40 左右）。

#### 表 1.3a 逐文件结果

| 文件 | `#print axioms` 条数 | 退出码 | 用时(s) | stderr | 与既有日志比对 |
|---|---|---|---|---|---|
| Audit.lean | 2 | 0 | 3.98* | 空 | `audit.log` 正文 2 行一致（该 log 无头） |
| TestChain.lean | 9 | 0 | 0.87 | 空 | `test-chain.log` 一致 |
| AdaptiveCover.lean | 8 | 0 | 0.83 | 空 | `adaptive-cover.log` 一致 |
| Fibre.lean | 11 | 0 | 0.77 | 空 | `fibre.log` 一致 |
| FixedRanks.lean | 10 | 0 | 0.82 | 空 | `fixed-ranks.log` 一致 |
| RightMap.lean | 12 | 0 | 0.68 | 空 | `right-map.log` 一致 |
| RegularGaps.lean | 10 | 0 | 0.71 | 空 | `regular-gaps.log` 一致 |
| LeastWidth.lean | 11 | 0 | 0.83 | 空 | `least-width.log` 一致 |
| TraceSplit.lean | 12 | 0 | 0.73 | 空 | `trace-split.log` 一致 |
| AtomOracle.lean | 12 | 0 | 0.80 | 空 | `atom-oracle.log` 一致 |
| CofinalityMerge.lean | 11 | 0 | 0.76 | 空 | `cofinality-merge.log` 一致 |
| UniversalTrace.lean | 12 | 0 | 0.73 | 空 | `universal-trace.log` 一致 |

† Audit.lean 是冷启动（含加载 Lean 的时间），耗时与其余 11 个不可比。

**小计**：12/12 退出码 0；0 行 stderr；`#print axioms` 行数 120。

#### 表 1.3b 日志一致性（逐份）

| 日志 | 覆盖文件数（按日志命令头） | 行数 | 与重跑一致 |
|---|---|---|---|
| `test-chain.log` | 2 | 11 | ✔ |
| `adaptive-cover.log` | 3 | 19 | ✔ |
| `fibre.log` | 4 | 30 | ✔ |
| `fixed-ranks.log` | 5 | 40 | ✔ |
| `right-map.log` | 6 | 52 | ✔ |
| `regular-gaps.log` | 7 | 62 | ✔ |
| `least-width.log` | 8 | 73 | ✔ |
| `trace-split.log` | 9 | 85 | ✔ |
| `atom-oracle.log` | 10 | 97 | ✔ |
| `cofinality-merge.log` | 11 | 108 | ✔ |
| `universal-trace.log` | 12 | 120 | ✔ |
| `audit.log` | —（无命令头/版本头） | 2 | ✔（正文与 Audit.lean 输出一致） |
| `lean.log` | 上游 39 个模块（未复跑） | 66 | 仅格式核对：`[1/39]…[39/39]`、结尾 `replaying Verify with --fresh` / `All checks passed.`（`lean.log:65–66`），与 README:147 的叙述一致 |

比对方法：从每份日志剔除首行 `Lean (version ...)` 与 `lean -DwarningAsError=true ...` 命令行行；把命令头里列出的文件按序取本次重跑的输出拼接；比较字符串相等。11 份累计日志 + audit.log 全部相等。

#### 表 1.3c 公理依赖分布（`universal-trace.log` 的 120 条）

| 公理集合 | 计数 |
|---|---|
| 不依赖任何公理 | 92 |
| `[propext]` | 9 |
| `[propext, Quot.sound]` | 6 |
| `[Quot.sound]` | 1 |
| `[propext, Classical.choice, Quot.sound]` | 12 |
| 合计 | 120 |

交叉核对：`propext` 27 条、`Classical.choice` 12 条、`Quot.sound` 19 条，28 条依赖公理；与 `work/06_lean_audit.md:19` 的数字一致。

#### 表 1.3d 声明数 vs 打印数

| 口径 | 数量 |
|---|---|
| `.lean` 中 `theorem` 声明 | 121 |
| `#print axioms` 输出 | 120 |
| 未打印 | `TestChain.Chain.down`（1 个；被 `Chain.last`/`Chain.cut`/`Chain.unboundedFails` 引用） |

因此 README:36 / HANDOFF:37 的"120 条抽象命题"应理解为"120 条 `#print axioms` 记录"，不是"121 个 theorem"。差异不影响结论。

#### 表 1.3e 无危险构造（grep）

对 12 个 `.lean` grep `\b(axiom|sorry|admit|admit_|native_decide|unsafe|opaque|implemented_by|extern|partial def|macro|elab|syntax)\b`：**0 命中**。`import` 语句只有 `import Init`（12 个文件各 1 行）；`set_option` 只有 `autoImplicit false`。

#### 表 1.3f 未改动确认

- 复跑前/后 `05_Lean形式化/` 均为 25 个文件（12 `.lean` + 13 `.log`），无新增 `.olean`/`.ilean`。
- 12 个 `.lean`、13 个 `.log` 的 mtime 均未被本次会话改动（最晚 19:45:17）。
- 本次会话只写 `work/ds_E_machine_audit.md`；临时输出在 `%TEMP%\ds_e_lean_audit\`。

---

### 1.4 检查项 E-4：Lean 层与集合论的边界

#### 表 1.4a 形式化覆盖对照

| 对象/概念 | Lean 文件里的状态 | 证据 |
|---|---|---|
| 类型 | 任意 `Type u/v/w/z`（`variable {X : Type u}` 等） | 12 个文件头部 |
| 集合论宇宙 $V$ / 序数 `Ord` | 无定义、无提及（仅注释提到 "Ordinal heights ... are external"） | `AdaptiveCover.lean:4`、`Fibre.lean:4–5` 等 |
| `ZF` / 分离 / 替代 / 反射 | 未形式化 | `import Init`；无 ZF 公理 |
| $j:V\to V$ 初等嵌入 | **无**；标识符 `j` 只在 `CofinalityMerge.fixedGap`/`noEarlyDiscontinuity` 作任意型 `X → X` 的变量 | `CofinalityMerge.lean:10,15` |
| $Q_i$、$F=j\restriction V_\Gamma$、$\Gamma$、$\delta$、$\kappa_i$ | **无** | 全文 grep 无 `Q_i`/`F`/`Γ` 等对象（注释除外） |
| $h$、$E_n$ | **无**；`h` 只在 `CofinalityMerge.noEarlyDiscontinuity` 作任意元素 `X` | `CofinalityMerge.lean:15` |
| 超滤子 | 只有抽象谓词 `(X → Prop) → Prop`；无正规性/完备性/底集 | `AdaptiveCover.lean:123`（`push`）、`TestChain.lean:157`（`fixedSetLarge`） |
| 测度 / HOD / 比较秩 | **无** | 12 文件 grep |
| 目标形状 | 全部是 `∀（参数）（假设）→（结论）` 的蕴涵 | 例：`AdaptiveCover.lean:11–16`（`protect/readBack/leastFixed/moves` 为前提） |
| Lean 元公理 | 92 条无；28 条依赖 `propext`/`Classical.choice`/`Quot.sound` | §1.3c |

#### 表 1.4b 不得跨越的解释边界

1. **不能**写"Lean 验证了 $j$ / $Q_i$ / $h$ / $E_n$"：这些对象在 Lean 文件里没有定义，出现同名记号时也只是任意类型的变量。`README.md:36` 自己写"反射、集合论计数、初等嵌入和测度原子分支的完整推导尚未形式化"，`HANDOFF.md:37` 写"不验证 $j$、$Q_i$、$h$、超滤子或模型论主张"；两句与事实相符。
2. **不能**把"给定假设 ⇒ 结论"读成"假设成立"：没有任何 Lean 定理断言前提可满足。把假设换成更强的、甚至矛盾的命题，定理仍"通过"。
3. **不能**把 `#print axioms` 里的 `Classical.choice` 读成对象理论加了 AC：那是 Lean 元理论的选择原理（用于 `Classical.byContradiction` 等），不是 ZF(j) 的公理。`README.md:153` 已作同样区分（"不能由此推断对象模型有选择公理"）。
4. **不能**把 120 条通过的数目当作证据强度：它们检查的是抽象逻辑骨架；第 13 轮固定性缺口在这 120 条里"不可见"（把 $Q_i$ 的定义整个改掉，12 文件一行都不用改仍全过）。
5. `#print axioms` 只覆盖被点名打印的声明（120/121）；未打印的 `Chain.down` 无独立打印，但其公理依赖被使用它的已打印定理包含。

#### 补充 1.4c 措辞复核（README 各轮对 Lean 的描述）

- `README.md:36`（第 12 轮）："Lean 检查了整行匹配、首个差异编码的单射性、截段极限、弱正规化和对角递归中的逻辑推论。"——技术上对，但每项都以特定假设为前提：`jointMatch` 假设 `tables`（整行覆盖）、`singleDifferenceCode` 假设 `detect`、`limitOfCuts` 假设 `tail/up/meet/correct`、`normalize` 假设 `minimal`、`diagonalSum` 假设 `sum/opposite/compl`。建议统一加"以……为假设"。
- `README.md:131`（第 3 轮）已用"给定秩保护和最小化等前提，验证……"的正确句式。
- `README.md:79`（第 8 轮）已经披露"其中部分使用 Lean 的经典逻辑"；建议统一成"28 条依赖 Lean 内核公理，其中 12 条用 `Classical.choice`"（`work/06_lean_audit.md:19,358` 也提了同样建议）。

---

## 2 精确命题（本报告断言的形式化重述）

**（文本事实，已核验）** 命题 E1：在 2026-12-27 21:38 的仓库状态下，对非 `work/` 的 37 个 `.md`，精确串 `Q_i(\alpha)=j^{i+1}(\alpha)` 的出现集合恰为
`{01_主线/TestChain.md:114, :120; 04_审计/FixedHeightAudit.md:3, :31; 04_审计/ReinhardtBridge.md:40; STATUS.md:36}`，
其中每个出现都能被所在文件 banner、所在小节标题或所在句的否定词（"不成立"/"而不是"）归入"勘误说明/否定/已标注历史"三类之一。

**（机器事实，已核验）** 命题 E2：对 12 个 `.lean` 文件中每个 $f$，`lean -DwarningAsError=true f`（Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6）退出码 0，stderr 为空；其 stdout 与对应累计日志的正文逐行相同（`audit.log` 无头，内容相同）。

**（结构事实，已核验）** 命题 E3：12 个 `.lean` 中不出现 `axiom`、`sorry`、`admit`、`opaque`、`unsafe`、`native_decide`、`implemented_by`；`import` 仅 `Init`；`#print axioms` 总计 120 条（92 条无公理，28 条依赖 `propext`/`Classical.choice`/`Quot.sound`）。

**（边界，已核验）** 命题 E4：12 个 `.lean` 中没有 `V`、`Ord`、`ZF`、`j:V→V`、`Q_i`、`F`、`Γ`、`δ`、`κ_i`、`E_n`、`HOD`、超滤子的定义或公理；所有定理形如"对任意类型与任意函数/谓词，若满足假设，则结论"。

**（条件）** 命题 E5：设 $j:V\to V$ 非平凡初等，$\Gamma$ 为 $j$ 的不动点且为极限序数，$F=j\restriction V_\Gamma$，$Q_0=F$，$Q_{i+1}=j(Q_i)$。则对 $x\in V_\Gamma$ 有 $Q_i(j^i(x))=j^{i+1}(x)$；$\operatorname{crit}(Q_i)=\kappa_i$；$Q_i(\kappa_i)=\kappa_{i+1}$；$\alpha<\kappa_i\Rightarrow Q_i(\alpha)=\alpha$。并且
$$\forall\alpha<\Gamma\ \exists N<\omega\ \forall i\ge N\quad Q_i(\alpha)=\alpha .\tag{T}$$
若还要用 (T) 得 $Q_i(h)$ 最终固定，需 $h<\Gamma$（例如 `TestChain.md:91` 的 $\Gamma>h+\omega$）。**缺 $\Gamma$ 为 $j$ 不动点时，上述 (T) 的证明不能照搬**（`work/01_Qi_audit.md:165` 用了 $j(\Gamma)=\Gamma$）；本审计不复核 (T) 本身的证明，只在文档层面核对假设是否写全。

**（未解决）** 命题 E6：上述任何一条都不蕴含 $\mathsf{ZF}(j)$ 不一致；第 12 轮主线（分离集合 + 参数秩严格退缩）仍未闭合。

---

## 3 依赖清单

| 文件（相对项目根） | 本报告用它做什么 | 是否用选择公理 |
|---|---|---|
| `README.md`（`:3, :5–13, :36, :48, :59, :69, :79, :87, :99, :111, :122, :131, :143, :147, :153, :192, :204–221`） | 第 14 轮叙述、各轮 Lean 数字、复现命令 | 否 |
| `STATUS.md`（21:37 版：`:5, :10–12, :16–22, :32–40`） | 一致性比对 | 否 |
| `HANDOFF.md`（21:37 版：`:13–17, :21–37`） | 一致性比对、边界、`j(Γ)=Γ` 的出处 | 否 |
| `PROJECT_MAP.md`（`:11–12, :72, :91, :114–121`） | 额外一致性（D5） | 否 |
| `04_审计/FixedHeightAudit.md`（`:1–9, :25–47`） | 残留分类（横幅 + 历史正文） | 否 |
| `04_审计/ReinhardtBridge.md`（`:1–3, :36–46`） | 残留分类 | 否 |
| `01_主线/TestChain.md`（`:91, :109–122`） | 残留分类、$\Gamma>h+\omega$ 与两个排版缺陷 | 否 |
| `01_主线/AdaptiveCover.md`（`:106–112`） | 未就地撤回标记 | 否 |
| `05_Lean形式化/*.lean`（12 个） | 复跑 | Lean 元理论：12 条用 `Classical.choice`；**不是**对象理论 AC |
| `05_Lean形式化/*.log`（13 个） | 逐行比对（11 份累计 + `audit.log` + 上游 `lean.log`） | 否 |
| `work/01_Qi_audit.md`（`:38–98, :150–200`） | (T) 的假设与反例来源（只引用，不复核证明） | 否 |
| `work/06_lean_audit.md`（`:19`） | 公理统计交叉核对 | 否 |
| `work/10_deepseek_parallel_tasks.md`（§2.E、§3） | 任务范围与交付格式 | 否 |
| `D:\lean4331\lean-4.33.1-windows\bin\lean.exe`（4.33.1，commit 819816b…） | 编译/公理检查 | Lean 元理论 |
| PowerShell（pwsh） | 文本扫描、行数统计、日志比对 | — |

---

## 4 缺口

- **G1** 本审计不重新证明 (T)；(T) 的证明（`work/01_Qi_audit.md` §3.1）没有被 Lean 形式化。本审计只能核对"文档里有没有写全它的假设"。
- **G2** `README.md:8–11`、`STATUS.md:10,34–37` 缺 $j(\Gamma)=\Gamma$；三份顶层文件都没写 $h<\Gamma$（只有 `TestChain.md:91` 与 `work/01_Qi_audit.md` §3.2(a) 写了 $\Gamma>h+\omega$）。
- **G3** `PROJECT_MAP.md` 仍停在第十三轮（D5）。它不在我可写范围，需 lead 处理。
- **G4** `work/00`–`08` 仍保留第 13 轮 interim 记法（`Q_i=j^i(j)`）与错误公式的引用；它们是有价值的历史档，但不能当当前依据引用。本次审计未修改它们。
- **G5** "120 条"是 `#print axioms` 记录数，不是 theorem 声明数（121）；`Chain.down` 未打印，只被间接覆盖。
- **G6** `audit.log` 无版本/命令行头（单独看无法确定文件与 Lean 版本，虽内容与 `Audit.lean` 一致）；`lean.log`（上游 39 模块）未复跑（需要上游 `check.py --replay` 管线，`README.md:207–208`），只核对了格式与结论行。
- **G7** `README.md:36/48/59` 等处 "Lean 检查了 X" 没有每处重复"以假设为前提"；虽有"条件命题"前缀，转述仍可能过度解读（与 `work/06_lean_audit.md:354–355` 的提醒同）。
- **G8** `work/01_Qi_audit.md` 等对主线文件的行号引用已经漂移（例：它引 `FixedHeightAudit.md` "第 19–21 行"，现为 `:29–31`；引 `TestChain.md:115`，现为 `:114`；因勘误节/横幅插入而移位）。建议改用节号（"§1"、"'固定性审计注记'"）引用。
- **G9** `STATUS.md:22` 的 "尚未收到 `work/ds_*`" 为写时快照，本报告落盘后即过期。

---

## 5 下一步（最多 3 条）

1. **（文档，lead 执行；我无权写这些文件）** 更新 `PROJECT_MAP.md` 的 §一/§四/§六到第十四轮（删掉"当前最关键缺口"与"不能使用：充分晚的高次限制固定所有 V_h 中的序数"两条）；在 `README.md` §14 与 `STATUS.md` §14 的 (T) 处补"$\Gamma$ 为 $j$ 的不动点，且应用时取 $\Gamma>h$"；统一三份文件的固定性措辞；给 README §13 与 `AdaptiveCover.md:106–108` 加 inline "已撤回" 标记。
2. **（文档修正）** 修 `01_主线/TestChain.md:109` 行尾字面 `\n` 与 `:121` 的 `\\forall`/`\\exists`；给 `work/00`–`08` 顶部加一行"第 14 轮读法以 `work/01_Qi_audit.md` §1.1 为准"，并把 work/ 内的行号引用换成节号。
3. **（机器，可选）** 给 `TestChain.Chain.down` 补一条 `#print axioms`、给 `audit.log` 补版本与命令行头；若要把机器检查真正推进到主线，唯一有意义的下一步是把 (T) 的抽象序列引理（"若 $j$ 把序列送到尾序列，则最终固定"）形式化——否则再增加同类 120 条不增加任何集合论证据。

---

## 6 反例优先

- **R1（对错误公式 E1 的最小反例）**：取 $i=1,\ \alpha=\kappa$。$Q_1=j(F)$，由元素性 $\operatorname{crit}(Q_1)=j(\operatorname{crit}F)=j(\kappa)=\kappa_1>\kappa$，故 $Q_1(\kappa)=\kappa$；而 $j^2(\kappa)=\kappa_2\ne\kappa$。因此 $Q_1(\kappa)\ne j^2(\kappa)$。来源 `work/01_Qi_audit.md` §1.4（本审计只复述，不重证）。
- **R2（读法 B 的失败模型）**：若取 $Q_i=j^{i+1}\restriction V_\Gamma$，则 $\operatorname{crit}(Q_i)=\kappa$ 对所有 $i$，$Q_i(\kappa)=\kappa_{i+1}\ne\kappa$，$\kappa$ 永不被固定；与项目多处使用的 $\operatorname{crit}(Q_i)=\kappa_i$、$\alpha<\delta$ 最终固定直接冲突。⇒ 第 14 轮读法 A 是唯一自洽读法。
- **R3（对"Lean 通过 ⇒ 验证了 j/h/E_n"）**：把 §1.4 的抽象类型全取 `Unit`、函数取恒等，则 `Adaptive.lastMoves` 的假设 `moves : r c ≠ c` 取 `()` 时不可满足（`r c = c`）；该定理仍编译通过（空真）。说明 120 条通过不含"存在这样的 j"或"h 被固定"的任何断言。
- **R4（对 README/STATUS 的 (T) 表述）**：若 $\Gamma$ 不满足 $j(\Gamma)=\Gamma$，则 (T) 的证明（`work/01_Qi_audit.md:165` 的搬运步骤）不成立；若还要得 $Q_i(h)$ 最终固定而没有 $h<\Gamma$，结论也推不出。故 D1、D2 是**可被具体假设缺省击破**的表述缺口（不是对 (T) 的反驳）。
- **R5（状态一致性的反例）**：`PROJECT_MAP.md:116–120` 的"不能直接使用：'充分晚的高次限制固定所有 $V_h$ 中的序数'" 与 `README.md:11` 的 (T)（"对每个 $\alpha<\Gamma$ … $Q_i(\alpha)=\alpha$"）互相冲突——这是本次找到的**实际矛盾点**，位于三份指定文件之外。

---

## 7 复现与本次审计的临时产物

```powershell
# 1) 文本扫描（在 D:\SHU\ReinhardtStudy 下）
$enc=[System.Text.Encoding]::UTF8
$E1='Q_i(\alpha)=j^{i+1}(\alpha)'
Get-ChildItem -Recurse -Filter *.md -File | ForEach-Object {
  $t=[System.IO.File]::ReadAllText($_.FullName,$enc)
  $n=([regex]::Matches($t,[regex]::Escape($E1))).Count
  if($n -gt 0){ "{0}`t{1}" -f $_.FullName.Replace((Get-Location).Path+'\',''),$n }
}

# 2) Lean 复跑（在 05_Lean形式化 内）
Set-Location 'D:\SHU\ReinhardtStudy\05_Lean形式化'
$lean='D:\lean4331\lean-4.33.1-windows\bin\lean.exe'
Get-ChildItem *.lean | ForEach-Object { & $lean -DwarningAsError=true $_.Name }

# 3) 日志比对：把每份日志去掉首行版本行和 'lean -DwarningAsError...' 行，
#    与按命令头顺序拼接的本次重跑 stdout 比较（结果见 §1.3b）。
```

- 本次重跑输出目录（仓库外）：`%TEMP%\ds_e_lean_audit\`，文件为 `<Name>.out.txt` 与 `<Name>.err.txt`（12 个 `.lean` 各一对，共 24 个文件）。
- 相对本次审计开始时，除其他代理造成的变更（STATUS/HANDOFF 21:37 更新、新增 `work/11_main_core_audit.md` 与 `work/12_BK_BC_BP_audit.md`）外，我的写入只有 `work/ds_E_machine_audit.md`（本文件）。
- 未运行、也未改动上游 `../large-cardinal-research/` 的 Lean 仓库。

---

## 8 一句话

**错误公式没有未标注的残留；三份顶层状态文件方向一致但缺两个假设（$j(\Gamma)=\Gamma$、$h<\Gamma$）与一处 inline 标记；真正的状态冲突在 `PROJECT_MAP.md`；12 个 Lean 文件 12/12 复跑通过、120 条 `#print axioms` 与日志逐行一致，但它们只是抽象逻辑，不验证 $j$、$h$、$E_n$，更不能作为 $\mathsf{ZF}(j)$ 不一致的证据。**
