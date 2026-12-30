# 21　DeepSeek 侧翼任务汇总（第二批 K–P）：交 Gemini 审计

日期：2026-12-27 晚（任务书署 2026-12-28）
任务书：`work/20_deepseek_round2_tasks.md`
执行：DeepSeek V4.1 Flash 1214（主控）+ 5 个并行子代理（ds-k-round15 / ds-l-branch8 / ds-m-branch9 / ds-n-lean / ds-p-bridge）
隔离声明：本次 **未修改任何 canonical 文档**；**未读取 `work/gpt_log/`**；**未触碰 GPT 第十六轮方向**（统一短表 / 辅助种子加入父项 / 固定外图推到尾列；原 O 已取消，未做）。所有产出只写在 `work/` 与 `work/lean_drafts/`。未向 GPT 推送任何中间报告。项目仍未证明 `ZF(j)` 不一致，也未证明其一致。

> 注：23:09 之后 canonical 目录里被改的文件（`RankCones.md/.lean`、`ConeEscape.md`、`CofinalPrediction.md/.lean`、`NoMarkedBound.md`、`TableEscape.lean`、`HighTableEscape.md`、`MarkedBounds.md`、`STATUS.md`）是 **GPT 第十六轮自己** 写的，不是本次 F–J/K–P 侧翼任务所为。Signed: 本轮 5 个子代理只写了自己的 5 份报告 + 1 个 Lean 草稿 + 本汇总。

---

## 一、红灯预警

### 1.0 结论：**0 条红灯**

- **子任务 K**（GPT 第十五轮 4 篇文档逐行体检）：**未发现实质漏洞，未发现反例**。四篇主结论在已接受上游（第 14 轮尾列最终固定性、第 3 轮 $h$ 封闭性与 $\Theta(V_\xi)<h$、No-Berkeley 比较秩保护、测度原子分支给出 $\chi$ 在 HOD 正则且强极限）下**条件成立**；逐条判为"无误"或"需 10 条小补丁"，无"已否"、无"未决"。
- **子任务 P**（第 10–11 轮 6 篇桥梁文档逐行体检）：**未发现实质漏洞或反例**；逐条全在"无误"或"需小补丁"两档；无选择 ZF 核查通过，量词无偷换，计数/完备性接口对齐。

### 1.1 但请 Gemini 复核后转给 GPT：**3 条"可引用性补丁"（非漏洞，是防踩坑）**

| 编号 | 出处 | 内容 | 为什么值得转 |
|---|---|---|---|
| **K-P1** | `ProfileOrbits.md` §4（L90–96） | 对子格 $X_i$ 须**重新取标记**（$F_i=F\cup\{(a,y_i)\}$ 之类），否则 $p(t),p\circ t\notin X_i$、式 (2) 不成立 | 最具误导性的一条；第十六轮若重推此段可能误判成循环 |
| **K-P2** | `ProfileTests.md` §2（L32） | 计数 $\tau^{|\theta+1|}<\chi$ **漏引**"$\chi$ 在 HOD 中可测 ⇒ 强不可达"（出自 `TraceAtoms` L32；$\tau<\chi$ 出自 `BoundedProfiles` L23、`ParentTrace` L5） | 纯引用缺失，补一句即可 |
| **P-P10** | `ProfileTests.md` §2 接口 | 补引强极限 $2^\tau<\chi$ 与逐列向量计数/取交的显式引理链 | 与 K-P2 同源 |

### 1.2 其余小补丁（全在 K/P 报告内，不改任何结论）

- **K 的 P-3–P-10**：`ProfileOrbits` §2 的 $E_m^2=E_m$、$u_m^2=u_m$ 等记号的显写；`LocalProfileWidth` §1 需补 3 句说明"与每个 OD club 相交在 $V_\tau$ 内计算"的绝对性（$\zeta<\tau$ 使 $\mathrm{Sat}(V_\zeta)$ 正确、$\operatorname{cf}^V(\beta)=\omega$ 绝对）；§4 的 $i\ge N_0$ 与 $d[h]\subseteq h$ 用途写出；等等。
- **P 的 P1–P14**：`AtomBranches` L46／`BoundedProfiles` L63／`MS` L70 的树大小归纳省了"统一 $\zeta$ 上界 $<\alpha$"一行；`BoundedProfiles` L35 的"照定理 AU"引用错位（应改"§1 计数 + $U$ 的 $\chi$-完备性取唯一共同类"）；`CofinalityMerge` L15 补 $\nu\ge\operatorname{crit}(d)$ 与 $\nu>\omega$ 两行；`BF` 类命名与 $\alpha$ vs $\chi$；`BG` 补 $Z$ 定义；等。

### 1.3 另外两处"对 H 报告的措辞更正"（请 Gemini 记入）

- **L 的 L-2**：`U_cof` 与 `U_ev` **模一个小族等价**（$U_{cof}\setminus U_{ev}=U\cap\bigcup_{t<\chi}B_t$ 由 AF 是小族），故 `(U-OPEN)` 可用 `(U_cof)` 等价表述；H §4.1-2 对"单序列强弱"的判断是对的，但正族层面的差是一个小族。
- **M 的纠正**：H 报告 H9-7 已判定 (9-BOUND) 已否；任务书 §1-M 与 H §5.2 仍把它列为"待攻入口"，**M 已证 (9-BOUND) 就是定理 AP 的直接否定**，在 SPLIT 内不能当入口——请把措辞统一。

---

## 二、独立分支战报（报 Gemini 复核）

### 2.1 第九轮可分割分支：**★ (9-ODP) 已否**（M）

**定理 M1（在 SPLIT 假设内可证；"根本不可能"而非"还没找到"）**
$$\mathrm{SPLIT}\ \vdash\ \forall p\in\mathcal P\ \bigl(p\restriction\chi\notin\mathrm{HOD}\bigr),\quad\text{故 }\mathcal P\cap\mathrm{OD}=\varnothing,\ \mathcal P_c\cap\mathrm{OD}=\varnothing .$$
一行证明：若 $p$ 序数可定义，则其图 $p\restriction\chi$ 是只含序数与序数对的 OD 集合，故 $p\restriction\chi\in\mathrm{HOD}\cap\{\chi\to\chi\}$；在定理 AK（`MovingCells.md` §2）中取 $g=p\restriction\chi$，则 $\{\xi<\chi:p(\xi)>g(\xi)\}=\varnothing$，与 AK 断言该集在 $\chi$ 中无界矛盾。∎

**直接推论**
- **$Q_i\restriction V_R$**：由第 14 轮定理 T，充分大的 $i$ 给出 $Q_i\restriction V_R\in\mathcal P_{\kappa_i}$（$\mathcal P\ne\varnothing$ 的既有来源），但由 M1 这些成员在 SPLIT 内**不是 OD**；SPLIT 之外不作此声称。
- **(9-BOUND) 亦已被否**：即定理 AP 的直接否定；在 SPLIT 内不能被当作"待证入口"。
- **一致统计量全部失败**：$\inf_p N_p$ 下界方向不对（最小抽象反例：两个 $p$ 的 $N$ 值 1 与 0，$\inf=0$ 却不界 1）；$\sup_p N_p=\omega$（由 AQ）；任何序数可定义的 $g$（含 $Z_m(v)$ 的序数投影）都被 AP 排除；$\mathcal P_c$ 也不可能有 OD 良序（否则最小元是 OD 元素，撞 M1）。
- **AP 隐含前提核对无误**：AP 的 $r(v)=\max_{i\le g(v)}b_i(v)$ 必须在 AD 中可调用，故 $g$ 须序数可定义；若 $g$ 用非 OD 的 $p$ 的图作参数，AP 不适用。若 $p$ 是 OD，则 $g=N_p$ 合格并立刻与 AP 矛盾——这正是 9-ODP 必须为假的原因。
- **SPLIT-OPEN 仍未决**；AP 是锐的。报告未证明 SPLIT 或反例。
- 边界：若把 OD 放宽为 $\mathrm{OD}(V_h)$（允许 $V_h$ 参数），M1 不适用且该变体未决；但 AP 的 $g$ 也不允许这种参数，故对 AP 路线无帮助。

**建议**：支线战报（已否型负结果），不是红灯、不是主线突破；建议 Gemini 复核后记入汇总，把 (9-ODP)/(9-BOUND) 从"最优先入口"移入"已否的充分条件"，并按需以一短句转告 GPT（不必打断第十六轮）。

### 2.2 第八轮无界分支 `(U-OPEN)`：三条入口均未闭合；但获得 6 条新引理 + 1 条精确缺口（L）

**总判定**：三条入口（(8-WIDTH)/(8-cover)、$\operatorname{cf}^V(h)>\omega$ 与 $h_\gamma$ 联动、短枚举 AE）**均未闭合** `(U-OPEN)`；升级级别为「常规归档」（非红灯、非突破）。

**入口 1：`(8-WIDTH)` / `(8-cover)` —— 两个目标本身被现有定理否掉**
- `(8-WIDTH)` 若成立，$B_G$ 含正族 $U_{ev}$ 且宽度 $<\chi$，与 $\chi$ 最小性直接矛盾 ⇒ $\neg$(8-WIDTH)。
- `(8-cover)` 若成立，AF 得 $U_{ev}=U_{ev}\cap\bigcup E_i$ 小，矛盾 ⇒ $\neg$(8-cover)。
- 两者**不可能是 $U_{ev}$ 的推论**，只能作为"直接证明即反证"的转写。
- 分层结果："增长速度"分层被**定理 Z** 的一次应用否掉；"首次跨界步数"$N_v(t)$ 对固定 $t$ 有正纤维（新引理 L-1），但无共同界。
- 规范替代是**尾下确界塔**（L-3/L-4）：$q_j(v)=\min\{p_n:n\ge j\}$，$\xi_j$ 逐层取最小正纤维，$\xi_j\uparrow\alpha\le\chi$；$\alpha=\chi\Rightarrow\operatorname{cf}^{\mathrm{HOD}}(\chi)=\omega$；$\operatorname{cf}^{\mathrm{HOD}}(\chi)>\omega$（含 $\chi$ 在 HOD 正则）时 $\alpha<\chi$，并留下**交为空的下降 OD 正族 $\omega$-塔**。
- **精确缺口**：**正族可数交（塔非空交）** 与 **OD 共尾 $\omega$-列**。**L-5**：若塔有非空交（或 OD 正族对可数交封闭），则 $\alpha=\chi$，于是 **`U_ev` + $\chi$ 在 HOD 正则 矛盾**——这把 H §4.1-4 的可数交缺口搬到 `U_ev` 侧，并成为 HOD 正则情形下的**唯一缺口**。

**入口 2：$\operatorname{cf}^V(h)>\omega$ 与 $h_\gamma$ 分层 —— 无新约束**
- $h,h_\gamma$ 是**高度**（$>\delta$）的共尾度，$\chi$ 是**宽度**（HOD 基数）的共尾度；文档中没有 $\chi$ 与 $h_\gamma$ 的比较定理。共尾度不随序数单调，纯序数层面无冲突（§4.3 的 ZFC 类比）。
- 唯一能产生冲突的桥是 $\chi=h_\gamma$（某 $\gamma<\delta$），既未证也未否；若成立立即否定 `U_ev`。
- 顺带登记：$U_{ev}\cap D=\varnothing$（`U_ev` 与 TraceLimits 的有界正族 D 必不相交，只能在不同子族上并存）。

**入口 3：短枚举 AE —— 正族层面被直接否（L-6）**
- 任一 OD 正子族 $U'\subseteq U_{ev}$ 的命中对集合不可能落入"有限序数参数 + 一个 $V_\delta$ 参数、$\beta<\delta$ 枚举"的集合（AE 直接否定，且不要求参数 OD）。
- 单条序列的 $\omega$-枚举当然有，但它必须用 $v$（秩 $>\delta$）作参数；裸序型 $<\delta$ 是平凡的，实质在定义参数。

**本轮相对 H 报告的增量（纸面/条件性）**
1. **L-1**：定理 AD 免费推广到共尾侧——$U_{cof}$ 上任意 OD $r(v)<\chi$ 都有正纤维。
2. **L-2**：$U_{cof}\setminus U_{ev}=U\cap\bigcup_{t<\chi}B_t$ 由 AF 是小族；故 `(U-OPEN)` 可用 `(U_cof)` 等价表述（修正 H §4.1-2 的强度判断）。
3. **L-3/L-4/L-5**：尾下确界塔 + $\alpha=\chi\Rightarrow\operatorname{cf}^{\mathrm{HOD}}\chi=\omega$ + 可数交条件闭合 HOD 正则情形。
4. **L-6**：短枚举不可能。
5. **L-7**：`U_ev` 下 $\neg$(8-WIDTH) $\land\ \neg$(8-cover)。
6. **T-1（纯组合反例，ZFC 内，非 ZF(j)）**：$\chi=\omega_\omega$、$X=\omega$、小族=有限的模型满足"逐层正纤维塔 + 逐点共尾 $q_j\to\chi$"但 $\sup\xi_j=\omega<\chi$——说明**仅凭塔结构推不出 $\alpha=\chi$**；同时展示可数交保正失效的最小玩具（不是真实小族的反例）。

**建议**：常规归档；可登记两条对 H 报告的修正/细化：**L-2（$U_{cof}\equiv U_{ev}$ 模小族）** 与 **L-1+L-3–L-5（$U_{ev}$ + $\chi$ HOD 正则 的唯一缺口 = 正族可数交）**；不建议将其作为 $(CW_\alpha)$ 的输入；`(U-OPEN)` 仍属独立必需分支。

---

## 三、确定性资产（可直接验收）

### 3.1 子任务 N：Lean 4 护航

**（a）只读复跑 `05_Lean形式化/ProfileOrbits.lean`（原文件未改）**
```
cd D:\SHU\ReinhardtStudy\05_Lean形式化
lean.exe -DwarningAsError=true ProfileOrbits.lean
```
exit **0**；stdout 467 B（8 行 `#print axioms`）；stderr **0 B**；运行前后目录与 mtime 未变、无 `.olean/.ilean` 残留；输出与 `profile-orbits.log` trim 后逐字相等。8 条 axioms **全部"does not depend on any axioms"**：
`sameAnswers / seedInduction / orbitCover / recover / movedCell / neighborhoodCover / differentAction / exactTest`。

**审计结论**：无逻辑错误、无量词倒置、无结论强于原文。8 条都能在 `ProfileOrbits.md` 找到直接出处（映射：`sameAnswers`→§2 L43–45；`seedInduction`→§2 L46–48；`orbitCover`→§4 L76–81 式(2)；`recover`→§2 L54/56 式(1)；`movedCell`→§3 L70；`neighborhoodCover`→§5 L77（工具性、仅弱对应）；`differentAction`→§4 L84（工具性）；`exactTest`→`ProfileTests.md` §2 L41（仅单向））。已标注未形式化边界：`seedInduction` 的 `agree` 是假设（未从 `sameAnswers` 的 $E^2=E$ 推 $u^2=u$）；`orbitCover` 直接把 $t_1,t_2\in S$ 当假设；`movedCell` 省掉 $g=\sup U[a]$ 的构造；所有 BH/BN、HOD 平稳分割、$p$ 的存在、序型计数都未形式化。

**（b）新建 `work/lean_drafts/LocalProfileEscape.lean`（310 行，仅 `import Init`，`set_option autoImplicit false`，零 `sorry`/`admit`，无自定义 `axiom`）**
```
cd D:\SHU\ReinhardtStudy\work\lean_drafts
lean.exe -DwarningAsError=true LocalProfileEscape.lean
```
exit **0**；stdout 735 B（10 行 `#print axioms`）；stderr **0 B**；**10 条 axioms 全部"does not depend on any axioms"**（连 propext / Classical.choice / Quot.sound 都未使用）：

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

- **逃逸引理**（对应 `LocalProfileWidth.md` §2 L30–38；另对应 L75 反证标准）：`escape_contradiction`（H1 $G$ 覆盖 $d$；(H2) 单 $g$ 逐行界；(H3) $\rho$ 为 $g$-闭点；(H4) $(\forall x<\rho,\ d\,x<\rho)\to d\rho=\rho$；(H5–H7) $\rho\in T_c$、$d(T_c)\subseteq T_{d(c)}$、两集不交 ⇒ False），包得 `escape_no_uniform_bound`、`escape_not_uniform_bound`。忠实；$d\rho=\rho$ 由 cont 导出。
- **编码反推**（对应 `ProfileTests.md` §4 L86–90）：`recover_unique`、`recover_value`（$t_1 x=t_2 a\leftrightarrow x=p\,a$）、`recovers_mem_class`、`recover_mem_of_recovers`（$\mathcal C$ 对唯一逆复合封闭，$t_1,t_2\in\mathcal C\Rightarrow p\in\mathcal C$）。忠实，`closed` 即原文"由 BH 和 BN 得 $p\restriction h\in\mathrm{OD}(V_h)$"。
- **共尾度下界**（对应 `18_high_critical_external_height.md` §2 L21–27）：**忠实版 C1** `cofinal_image_contradiction`（IsSup f h、q∘f 的 sup 为 q h、$q[h]\subseteq h$、$\mathrm{Strict}\ h\ (q\,h)$ ⇒ False）；C2 拆成 `mono+least`；**C3 `cofinal_fixed_contradiction` 是任务书字面的"逐点固定共尾列"版，强于原文，不要把它当原文已证**。
- Sharpness 例：无 $t_1$ 单射性则唯一性失败；cont 不可去（$X=\mathbb N$、$G\,a\,b:=b=a+1$、$d=\mathrm{succ}$、$g\,a=a+2$、$\rho=0$、$T\,c\,x:=c=x$、$c=0$：其余假设全成立而 cont 为假）。
- **缺口**：只验证抽象命题，不验证 $j,Q_i,h,\mathrm{HOD},$超滤子、OD、源高度余量、平稳分割存在性；原文的"$\forall\lambda<h\,\exists a\ \mathrm{otp}\,G_a\ge\lambda$"只以矛盾核形式化；crit($q$)$\le\nu_\gamma$ / $\gamma<$crit($q$) 那一半未形式化。
- **升级建议**：常规归档（绿灯）；汇总时保留备注：任务书"逐点固定共尾列"的强版本不等于原文（忠实版为 C1）。

**验收建议**：不需要向 Gemini 申请升级给 GPT；按 §2 第 3 栏"确定性资产"归档。

### 3.2 子任务 K：第十五轮四篇文档体检报告

- 产出 `work/ds_K_round15_audit.md`（35 KB）。逐条给出"无误/需小补丁/实质漏洞"及行号证据：**0 红灯；无"已否"、无"未决"**；主结论均**条件成立**。
- 关键点：`ProfileOrbits` §2 复合见证 $d_2,e_2$ 保持初等、固定 $\delta$、crit$<\delta$、在 $V_h$ 相同且映入自身；§3 平稳分割用 HOD 规范良序、Fodor + HOD 正则给共同界、$p(\beta)=\beta$ 用 $T_c$ 元素的 HOD 可数共尾列 + 初等性，无 $V$ 正则性套非 HOD 子集；`ProfileTests` §3 的 $H_i$ 由公式定义无选择；§4 cf$^V(h)>\omega$ 与 $p_i$ 无误；`LocalProfileWidth` §1 $R_*$ 存在与"与每个 OD club 相交"在 $V_\tau$ 内算对；§2 逃逸引理 $\theta>\max\{\delta,\Theta(V_{\max(\eta,\lambda)+\omega})\}$ 足够、$Y_a$ 序型 $<\theta$；§3 $\Theta(X_\eta)>\operatorname{cf}^V(h)$ 成立；`work/18` §1/§2 无误。

### 3.3 子任务 P：第十至十一轮桥梁体检报告

- 产出 `work/ds_P_round10_11_audit.md`（43 KB）。**0 红灯**；全在"无误/需小补丁"两档。无选择 ZF 核查通过（AR 用首个有效规则代码、AT/AU 用 $l(\alpha)$/$\beta_*$ 唯一性、BE 首个有效定义代码、BG 的 HOD 内递增取下一项；`CofinalityMerge` 的共尾列是单次实例化且不入定义，无隐藏 V-AC/DC）。
- 量词无偷换：BC §5 $\forall\beta\in K_{s,z}\forall\xi<h\exists\mathfrak w'$（L78，L88 明写不能换位）；AZ §4 $\forall\nu<\alpha\forall\xi<h\exists\mathfrak w'$（L71，L81 明写）；BF $\forall z\exists W'$（$W'$ 不随 $(\beta,\xi)$ 变、见证可随）；BG 只选右秩。全六篇未把 $\forall\xi\exists\mathfrak w$ 写成 $\exists\mathfrak w\forall\xi$。
- 计数/完备性接口对齐：`BoundedProfiles` §1 的"每列不同截段 $\le\tau$"与 `ProfileTests` §2 的 $\tau^{|\theta+1|}<\chi$：$\tau<\chi$ 已证（BP L23），"$\chi$ 在 HOD 中可测"不是额外缺口（本分支已有 HOD 内正规测度 $U$）；但需补引强极限 $2^\tau<\chi$（回引 `ParentTrace` L5）与逐列向量计数/$\theta+1$ 列稳定集取交。AR 删例外对 BC/BF 的"无穷多个好步骤"**严格闭合**（标签族全 $U$-大且 OD；删小族保正性；树论证限长版成立），唯一省步是树大小归纳。

---

## 四、未决与失败记录（严禁包装成正面进展）

| 项 | 状态 | 来源 |
|---|---|---|
| **$(CW_\alpha)$** | 未决（GPT 主线独立推进中，本侧翼未触碰） | work/17 / work/20 |
| **(9-ODP)** | **已否**（在 SPLIT 假设内可证 $P_c\cap\mathrm{OD}=\varnothing$） | M |
| **(9-BOUND)** | **已否**（即 AP 的直接否定；H9-7 已如此判定，任务书 §1-M / H §5.2 措辞需更正） | M |
| **SPLIT-OPEN** | 仍未决；AP 已否；OD 放宽到 $\mathrm{OD}(V_h)$ 的变体未决 | M |
| **`(U-OPEN)`** | 仍未决；但三条入口被探测出精确缺口：**正族可数交** 与 **OD 共尾 $\omega$-列** | L |
| **L1**（BK/BF 候选取和表示） | 未决（上一轮 G 裁决：新的实质缺口） | G |
| **BK/BC → BP 的 $\mathcal B_*$ 分离** | 未决 | work/12 |

**失败记录（尝试后未成功之处）**
- L 的三条入口 1/2/3 均未闭合 `(U-OPEN)`；入口 1 的两个目标被现有定理直接否掉，入口 2 无新约束（$\chi=h_\gamma$ 桥未证未否），入口 3 正族层面被 AE 否。
- L 的纯组合反例 T-1：$\chi=\omega_\omega$、$X=\omega$、小族=有限的模型，逐层正纤维塔 + 逐点共尾 $q_j\to\chi$ 但 $\sup\xi_j=\omega<\chi$——**仅凭塔结构推不出 $\alpha=\chi$**。
- M 的一致统计量全部失败：$\inf_p N_p$ 下界方向不对（最小抽象反例：$N$ 值 1 与 0，$\inf=0$ 却不界 1）；$\sup_p N_p=\omega$；$Z_m(v)$ 的序数投影被 AP 排除；$P_c$ 也不可能有 OD 良序。
- K/P 未发现实质漏洞（不构成红灯）；K 的 10 条小补丁、P 的 14 条小补丁均不改变定理真值。

---

## 五、给 Gemini 的合并建议

1. **红灯**：0 条。可放心让 GPT 继续第十六轮。
2. **支线战报**：
   - M —— (9-ODP) 与 (9-BOUND) 已在 SPLIT 内被证否（$P_c\cap\mathrm{OD}=\varnothing$）；SPLIT-OPEN 仍未决；建议把这两个入口从"最优先入口"移入"已否的充分条件"，并纠正任务书/H 报告中的措辞（H9-7 已判定，任务书 §1-M 与 H §5.2 仍列为入口）。
   - L —— `(U-OPEN)` 仍未决；三条入口均未闭合，但获得 L-1/L-2/L-3/L-4/L-5/L-6/L-7 七条新引理与 T-1 反例；精确缺口落在"正族可数交"与"OD 共尾 $\omega$-列"。建议登记 `(U-OPEN)` 仍属独立必需分支，不并入 $(CW_\alpha)$。
3. **确定性资产**：`work/lean_drafts/LocalProfileEscape.lean`（零警告、10 条 axioms 全部无公理）+ 只读复跑 `ProfileOrbits.lean`（8 条 axioms 全部无公理）+ K/P 两份体检报告（0 红灯，10+14 条小补丁）。
4. **是否升级给 GPT**：建议升级（非紧急、非红灯），内容为：① (9-ODP)/(9-BOUND) 已否（M）；② (U-OPEN) 三条入口未闭合 + 新引理 L-1..L-7、T-1（L）；③ K 的 P-1/P-2 + P 的 P-10 三条可引用性补丁；④ Lean 新资产可归档。不包含任何"已证 ZF(j) 不一致"。

---

## 六、本轮新增文件路径

- `work/ds_K_round15_audit.md`
- `work/ds_L_branch8_attack.md`
- `work/ds_M_branch9_attack.md`
- `work/ds_N_lean_round15.md`
- `work/ds_P_round10_11_audit.md`
- `work/lean_drafts/LocalProfileEscape.lean`
- `work/21_deepseek_round2_summary.md`（本文件）

未新增/未修改其他文件。未读取 `work/gpt_log/`；未触碰 GPT 第十六轮方向。
