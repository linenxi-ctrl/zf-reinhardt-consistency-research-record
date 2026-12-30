# 子任务 M：第九轮可分割分支 `SPLIT-OPEN` 实弹试攻（(9-ODP) 的判定与 (9-BOUND)/\(Z_m\) 检验门）

日期：2026-12-27  
执行：ds-m-branch9  
输入：`work/20_deepseek_round2_tasks.md` §1-M；`work/ds_H_branch8_branch9_audit.md`；`02_覆盖与正规理想分支/MovingCells.md`、`IdealSplit.md`、`TraceAtoms.md`、`ProfileTests.md` §4、`SeparatorLimits.md`、`FixedTests.md`、`LocalProfileWidth.md`、`ProfileOrbits.md`

**开工前 skill 检查**：已查看本会话的 `<available_skills>` 目录（内容为 DSH 文档、Windows 沙箱 ACL、游戏客户端逆向、HOI4 模组、视频生成、Office 等），**没有与本项目（ZF(j)、Reinhardt、HOD/OD 数学证明）匹配的 skill**；未加载任何 skill。本报告全程只读上述项目文档并作纸面推导。

---

## ★ 结论速报（请先看）

1. **（9-ODP）已否（在 SPLIT 假设内可证）**，而且不是“尚未找到这种 \(p\)”而是“在 SPLIT 内可证根本不存在”：
   \[
   \boxed{\ \mathrm{SPLIT}\ \vdash\ \forall p\in\mathcal P\ \bigl(p\restriction\chi\notin\mathrm{HOD}\bigr)\ }
   \]
   从而 \(\mathcal P\cap\mathrm{OD}=\varnothing\)，\(\mathcal P_c\cap\mathrm{OD}=\varnothing\)（\(\mathrm{OD}\) = 纯集合语言 \(+\) 有限个序数参数）。证明是定理 AK 的一行推论：若 \(p\restriction\chi\in\mathrm{HOD}\)，在 AK 中取 \(g=p\restriction\chi\)，则 \(\{\xi<\chi:p(\xi)>g(\xi)\}=\varnothing\)，与 AK 矛盾。
2. **（9-BOUND）亦已被否**：它就是定理 AP 的直接否定（H 报告 H9-7 已标“已否”），在 SPLIT 内不能作为“待证入口”。
3. **`SPLIT-OPEN` 仍未决**：本报告没有给出 SPLIT 的证明或反例，没有声称 \(\mathsf{ZF}(j)\) 一致或不一致。本报告是**支线战报（负结果、已否型）**，**不是红灯**（未推翻既有定理），**不是支线闭合**。
4. 余下的确切障碍是 **AP 的锐性**：任何序数可定义的 \(g\) 都会被 AP 推出“正子族上 \(N_p>g\)”；若允许 \(g\) 读 \(p\) 的图（\(p\) 非 OD），AP 前提失效，但也得不到任何矛盾。详见 §4。

---

## 1. 结论（已证 / 条件成立 / 已否 / 未决）

| 编号 | 内容 | 状态 |
|---|---|---|
| **M1** | 在 SPLIT 下，对每个 \(p\in\mathcal P\) 有 \(p\restriction\chi\notin\mathrm{HOD}\)；若 \(p\) 序数可定义则 \(p\restriction\chi\in\mathrm{HOD}\)，故矛盾。于是 \(\mathcal P\cap\mathrm{OD}=\varnothing\)、\(\mathcal P_c\cap\mathrm{OD}=\varnothing\) | **已证**（定理 AK 的一行推论） |
| **M2** | \((9\text{-ODP})\equiv\exists p\in\mathcal P_c\ (p\text{ 序数可定义})\) 为假 | **已否**（M1） |
| **M3** | \((9\text{-BOUND})\) 为假（与 AP 直接矛盾；与 H9-7 一致） | **已否**（AP；见 §4.2） |
| **M4** | 以全体 \(p\in\mathcal P_c\) 取“一致统计量”（如 \(\inf_p N_p\)、\(\sup_p N_p\)、\(Z_m(v)\) 的任何序数投影）不能给出所需方向的序数可定义上界 | **已证（否定性的）**（§2.4、§4.3） |
| **M5** | 对充分大的 \(i\)，\(Q_i\restriction V_R\in\mathcal P_{\kappa_i}\)（\(\mathcal P\ne\varnothing\) 的既有来源），但这些成员**不是** OD；这不是“尚未找到”，而是 SPLIT 内已证不可能 | **已证**（SPLIT + M1；§2.5） |
| **M6** | 定理 AP 的隐含前提核对：AP 只允许 \(g\) 为序数参数定义（可读序列），不得以非 OD 的 \(p\) 的图作参数；若 \(p\) 为 OD 则 \(g=N_p\) 合格并与 AP 矛盾——这正是 (9-ODP) 必须为假的原因 | **核对无误**（§4.1） |
| **M7** | `SPLIT-OPEN`（在 SPLIT 下能否推出矛盾） | **未决**（本报告未推进） |

**一句话结论**：在 SPLIT 内，(9-ODP) 与 (9-BOUND) 都是**已否命题**；AP 已锐到不能再用“OD 的 \(p\)”或“OD 的 \(g\)”加强；第九轮可分割分支没有因此闭合，也没有被推翻。

---

## 2. 精确命题与量词

### 2.0 本报告使用的精确设定

沿 `MovingCells.md` 与 H 报告 §2.3 的记号与假设：

- \(\mathsf{ZF}(j)\)：\(j:V\to V\) 非平凡初等，\(\kappa=\operatorname{crit}(j)\)，\(\kappa_i=j^i(\kappa)\)，\(\delta=\sup_{i<\omega}\kappa_i\)，\(h>\delta\)。
- 第八轮有界正则分支：\(\chi>h>\delta\) 在 HOD 中为正则基数；\(\mathcal D\) 是序数可定义正族；对 \(v\in\mathcal D\)，\(b_m(v)\)（\(m<\omega\)）为有定义的实际命中下标，\(A(v)=\sup_m b_m(v)<\chi\)，\(\operatorname{cf}^V A(v)=\omega\)；\(S=\operatorname{ran}A\in\mathrm{HOD}\)，\(\chi\setminus S\in\mathcal J\)；\(\mathcal J\) 是 HOD 中 \(\chi\) 上的真正规 \(\chi\)-完备理想（含非平稳理想）。
- **SPLIT**：
  \[
  \exists\vec S=\langle S_\xi:\xi<\delta\rangle\in\mathrm{HOD}\quad
  \bigl[\forall\xi<\delta\ (S_\xi\subseteq S\land S_\xi\notin\mathcal J)\ \land\
  \forall\xi\ne\eta<\delta\ (S_\xi\cap S_\eta=\varnothing)\bigr].
  \]
  取 HOD 规范良序中首个这样的 \(\vec S\)；由 \(\mathcal J\) 正规性，每个 \(S_c\) 在 HOD 中平稳（因 \(\mathcal J\) 含非平稳理想）。
- 固定 \(\gamma<\delta\)、\(\beta<\chi\)、HOD club \(K\subseteq\chi\)、\(R>\chi+\omega\) 足够高：
  \[
  \mathcal P=\mathcal P(R;\delta,h,\chi,\beta,\vec S,K,\gamma)
  \]
  为所有初等自嵌入 \(p:V_R\to V_R\)，满足
  \[
  p(\delta)=\delta,\ p(h)=h,\ p(\chi)=\chi,\ p(\beta)=\beta,\ p(\vec S)=\vec S,\ p(K)=K,\quad \gamma<\operatorname{crit}(p)<\delta .
  \]
  \(\mathcal P\) 是序数可定义的非空集合（`MovingCells.md` §1）；对可实现的 \(c\),
  \[
  \mathcal P_c=\{p\in\mathcal P:\operatorname{crit}(p)=c\}.
  \]
- **OD 约定**：本报告中的“序数可定义 / OD”指由纯集合语言（\(\in\)）公式 + 有限个序数参数定义；**不含类谓词 \(j\)，不含 \(V_h\) 元素等非序数参数**。这与 `FixedTests.md` 开头“纯集合语言”、H 报告 §2.3 的 OD/HOD 区分一致。（把“OD”放宽成 \(\mathrm{OD}(V_h)\) 的情形见 §4.4，本报告不覆盖。）
- 已知定理均直接引用，不在此重证：引理 AJ（\(p(S_c)=S_{p(c)}\)，\(\forall\alpha\in S_c\ p(\alpha)>\alpha\)）、定理 AK、AL、AM、AP、AQ，见 `MovingCells.md` §1–§7。

### 2.1 定理 M1（HOD 排除）

**定理 M1.** 在上述 SPLIT 假设下，
\[
\forall p\in\mathcal P\quad p\restriction\chi\notin\mathrm{HOD}.
\]
因而
\[
\mathcal P\cap\mathrm{OD}=\varnothing,\qquad
\forall c\ \mathcal P_c\cap\mathrm{OD}=\varnothing .
\]

证明。

1. 引用定理 AK（`MovingCells.md` §2）：对任意 \(p\in\mathcal P\) 和任意 \(g:\chi\to\chi\)（\(g\in\mathrm{HOD}\)），
   \[
   \{\xi<\chi:p(\xi)>g(\xi)\}\quad\text{在 }\chi\text{ 中无界}.
   \tag{AK}
   \]
   其证明只用：\(S_c\) 在 HOD 中平稳（由 SPLIT 与 \(\mathcal J\) 含非平稳理想）、HOD 内 \(g\) 闭点 club、\(\operatorname{cf}^V\alpha=\omega\)（\(\alpha\in S_c\)）以及引理 AJ。下面不复述。
2. 若 \(p\in\mathcal P\)，则 \(p(\chi)=\chi\) 且 \(p\) 严格保序，故对 \(\xi<\chi\) 有 \(p(\xi)<p(\chi)=\chi\)；于是 \(p\restriction\chi:\chi\to\chi\) 是定义在 \(\chi\) 上的函数。
3. 记 \(g=p\restriction\chi\)，假设 \(g\in\mathrm{HOD}\)。则 \(g\) 是 AK 所量化的类型（\(\chi\to\chi\)，属于 HOD）。但
   \[
   \{\xi<\chi:p(\xi)>g(\xi)\}=\{\xi<\chi:p(\xi)>p(\xi)\}=\varnothing,
   \]
   与 AK 的“无界”矛盾。故 \(p\restriction\chi\notin\mathrm{HOD}\)。
4. 最后说明“\(p\) 序数可定义 \(\Rightarrow\) \(p\restriction\chi\in\mathrm{HOD}\)”：
   - 若 \(p\) 由公式 \(\varphi(y,\vec a)\)（\(\vec a\) 为有限序数）和 \(\vec a\) 本身唯一定义，则 \(p\restriction\chi\) 的图由
     \[
     \langle\xi,\eta\rangle\in p\restriction\chi\iff \xi<\chi\ \land\ \exists y\,(\varphi(y,\vec a)\land \langle\xi,\eta\rangle\in y)
     \]
     由 \(\vec a\) 与序数 \(\chi\) 定义，是 OD；其传递闭包只含序数与序数对，均为 OD，故 \(p\restriction\chi\in\mathrm{HOD}\)。
   - 矛盾。∎

**注 1.** 证明不依赖 (9-ODP) 与 AP 的论证，也不依赖第 14 轮的 \(Q_i\) 尾列（T14）；只依赖 SPLIT 下已证的 AK。  
**注 2.** \(\mathcal P_c\cap\mathrm{OD}=\varnothing\) 直接推出 (9-ODP) 假——这比 H 报告“没有来源给出这样的 \(p\)”强：不是“未找到”，而是“在 SPLIT 内可证不存在”。\(\mathcal P_c\) 是 OD 集合但无 OD 元素并不矛盾（见 §4.4）。

### 2.2 定理 M2（(9-ODP) 的判定）

\[
(9\text{-ODP})\ :\quad
\exists p\in\mathcal P_c\quad(p\ \text{序数可定义，或}\ p\in\mathrm{HOD}).
\]
由 M1：若 \(p\in\mathrm{HOD}\)，则 \(p\) 是 OD（HOD 中元素都 OD），与 \(\mathcal P\cap\mathrm{OD}=\varnothing\) 矛盾；若 \(p\) 序数可定义，同样矛盾。于是
\[
\mathrm{SPLIT}\ \vdash\ \neg(9\text{-ODP}).
\]
**判定：(9-ODP) 已否（在 SPLIT 假设内）。**

### 2.3 定理 M3（(9-BOUND) 的判定）

写出精确形式：
\[
(9\text{-BOUND})\quad
\exists p\in\mathcal P_c\ \exists E\subseteq\mathcal D_{S_c}\ \exists g:\ E\to\omega\quad
\bigl[E\in\mathrm{OD}\text{ 且正},\ g\ \text{由序数参数定义（可读序列）},\
\forall v\in E\ N_p(v)\le g(v)\bigr].
\tag{9-BOUND}
\]

**定理 M3.** \(\mathrm{SPLIT}\vdash\neg(9\text{-BOUND})\)。

证明。设 (9-BOUND) 成立，取 \(p,E,g\)。在 SPLIT 下 AP 恰好适用于该 \(p,E,g\)：存在 OD 正子族 \(E'\subseteq E\)，使
\[
\forall v\in E'\quad N_p(v)>g(v).
\tag{AP}
\]
因为“正族”非空，取 \(v\in E'\)；由 \(E'\subseteq E\) 又有 \(N_p(v)\le g(v)\)，矛盾。∎

**注.** 这正是 H 报告 §1.2 的 H9-7 条目（“已否”）。任务书 §1-M 的“备选入口”把 (9-BOUND) 列为候选，与 H9-7 的结论冲突；见 §4.2 的措辞提醒。  
**注.** 若把 (9-BOUND) 里的“\(g\) 序数可定义”删掉、允许 \(g\) 使用 \(p\) 的图，则 \(g:=N_p\) 使 (9-BOUND) 变成平凡真命题，但 AP 的前提不成立，**不能**再用它产生矛盾（§4.1）。所以“把 \(p\) 放进/不放进参数”的两种读法都不会给出新矛盾：(9-BOUND) 的非平凡版本已被否，平凡版本无用。

### 2.4 定理 M4（一致统计量：精确检查）

在 SPLIT 下修一个可实现的 \(c\)（\(\mathcal P_c\ne\varnothing\)）。对 \(v\in\mathcal D_{S_c}\) 令
\[
N_{\min}(v):=\min\{N_p(v):p\in\mathcal P_c\},\qquad
N_{\sup}(v):=\sup\{N_p(v):p\in\mathcal P_c\}.
\]
二者都是序数（集合上可定义）。

1. **\(\inf\) 统计量。** \(\mathcal P_c\) 是 OD 集合（由序数参数定义），而下式只用序数参数、\(v\) 以及“\(\mathcal P_c\) 的定义”来书写，故
   \[
   N_{\min}(v)=\min\{m<\omega:\exists p\in\mathcal P_c\ (p(b_m(v))>A(v))\}
   \]
   是由有限序数参数（加上可读的真实序列 \(v\)）可定义的函数，正是 AP 所量化的 \(g\) 的类型。但
   \[
   N_{\min}(v)\le N_p(v)\quad(\forall p\in\mathcal P_c),
   \]
   即 \(\inf\) 是 \(N_p\) 的**下界**，而 AP 与 (9-BOUND) 相撞所需的是上界 \(N_p\le g\)。对 \(g:=N_{\min}\)，AP 只给出“正子族上 \(N_p>N_{\min}\)”，这与 \(N_p\ge N_{\min}\) 完全相容，不产生矛盾。见 §4.3 的最小反例。
2. **\(\sup\) 统计量。** 在 AQ 的正集部分 \(Y\subseteq S_c\)（\(S_c\setminus Y\in\mathcal J\)，\(Y\in\mathrm{HOD}\)），AQ 断言：对每个 \(v\in\mathcal D_Y\) 与每个充分大的 \(m\)，存在 \(p\in\mathcal P_c\) 使 \(N_p(v)>m\)。故
   \[
   N_{\sup}(v)=\omega\quad\text{（每个 }v\in\mathcal D_Y\text{ 上）}.
   \]
   它不是 \(\omega\)-值函数，不能充当 (9-BOUND) 的 \(g\)。
3. **一般原则（抓住全部“OD 投影”）。** 任何以 \((v,\text{有限序数参数})\) 定义的 \(g:E\to\omega\) 都落在 AP 的假设里；SPLIT 内 AP 对每个固定 \(p\) 给出正子族 \(E'\subseteq E\) 使 \(N_p>g\) 于 \(E'\)。因此若一个“OD 统计量”要拿来与 AP 相撞（即 \(N_p\le g\) 于某个 OD 正族），它本身就已经被 AP 排除。这覆盖了 \(Z_m(v)\) 的任何把结果化成序数函数的投影。

### 2.5 定理 M5（\(Q_i\restriction V_R\) 的核查）

**命题 M5.** 取 \(\Gamma>R\) 为 \(j\) 不动点极限（第 14 轮口径），\(Q_i=j^i(j\restriction V_\Gamma)\)。则对充分大的 \(i\)：
\[
Q_i\restriction V_R\in\mathcal P_{\kappa_i}\subseteq\mathcal P,
\qquad \operatorname{crit}(Q_i\restriction V_R)=\kappa_i\in(\gamma,\delta).
\]
若 SPLIT 成立，这些成员都**不是**序数可定义（由 M1）。  
证明。由第 14 轮定理 T，\(\forall\alpha<\Gamma\ \exists N\ \forall i\ge N\ Q_i(\alpha)=\alpha\)，故充分大的 \(i\) 同时固定 \(R,\delta,h,\chi,\beta\) 以及定义 \(\vec S,K\) 所需的有限序数参数。由初等性，\(Q_i\) 固定由这些参数（及集合结构）定义的 \(\vec S,K\)；\(\operatorname{crit}(Q_i)=\kappa_i\to\delta\)，故最终 \(\kappa_i\in(\gamma,\delta)\)，且 \(\kappa_i<\delta\)。限制到 \(V_R\) 得到成员。∎

**注（\(Q_i\restriction V_R\) 是否 OD）**：不能从字面说“因为 \(j\) 非纯集合语言可定义，所以 \(Q_i\restriction V_R\) 非 OD”——\(Q_i\) 是由 \(j\) 定义的，而“由 \(j\) 定义”不是“序数可定义”。本报告在 SPLIT 内用 M1 得到它的非 OD；**在 SPLIT 之外**，本文不声称 \(Q_i\restriction V_R\) 非 OD（这需要额外论证，见 §4.4）。因此“用 \(Q_i\) 构造 OD 成员”的路线是断的：构造出的成员是 \(\mathcal P\) 的外部成员，不是 OD 成员。

---

## 3. 逐条依赖清单（含是否用选择）

| 编号 | 步骤 / 结论 | 上游依赖 | 是否用选择 | 备注 |
|---|---|---|---|---|
| D1 | 定理 AK：\(\{p>g\}\) 无界 | `MovingCells.md` §2 的证明；\(S_c\) 在 HOD 中平稳（SPLIT + \(\mathcal J\) 含非平稳理想）；HOD 内 \(g\)-闭点 club；引理 AJ | 否 | 闭点 club 在 HOD 内构造（HOD\(\models\)ZFC，ZF 定理）；无 V-选择 |
| D2 | 序数图 OD \(\Rightarrow\) 属于 HOD | ZF 中 HOD 定义、HOD\(\models\)ZFC | 否 | 图只含序数与序数对，传递闭包全 OD |
| D3 | 定理 M1：\(p\restriction\chi\notin\mathrm{HOD}\)，\(\mathcal P\cap\mathrm{OD}=\varnothing\) | D1、D2 | 否 | 取 \(g=p\restriction\chi\)；不使用 AP、T14 |
| D4 | 定理 M2：(9-ODP) 假 | M1（D3） | 否 | 直接翻译 |
| D5 | 定理 AP（引用） | `MovingCells.md` §5；定理 AD；\(\mathcal J\) 正/小族；\(D_{S_c}\) | 否 | 原文：只用序数最小值、有限批最大、不含 \(p\) |
| D6 | 定理 M3：(9-BOUND) 假 | D5 | 否 | 与 H9-7 一致 |
| D7 | 定理 AQ（引用）：\(Z_m\) 非空、交空、有限批不覆盖 | `MovingCells.md` §7；\(g_*(\xi)=\min_{p\in\mathcal P_c}p(\xi)\) | 否 | 只取序数最小；每个 \(m\) 单次存在实例化，不选共同 \(p\) |
| D8 | \(N_{\min}\)、\(N_{\sup}\) 的合法性 | \(\mathcal P_c\ne\varnothing\)（SPLIT/可实现 \(c\)）；序数最小/上确界存在 | 否 | \(\sup=\omega\) 用 AQ（D7） |
| D9 | 命题 M5：\(Q_i\restriction V_R\in\mathcal P_{\kappa_i}\) | 第 14 轮定理 T（\(Q_i\) 尾列固定）；初等性 | 否 | 取有限多个参数的 \(\max N\)；无统一 \(N\) 需要 |
| D10 | “\(\mathcal P_c\) 的 OD 良序会给出 OD 最小元” | 序数良序最小元、OD 定义 | 否 | 用于排除“OD 选代表”的想法（§4.3） |
| D11 | SPLIT 本身 | `TraceAtoms.md` §2：若 \(\chi\) HOD 不可测则每正集可分 \(\delta\) 份 | 否 | 本报告没有解决 SPLIT，仅在其假设下工作 |

**选择审计结论**：本报告只用 (i) 单个存在实例化（如取 \(v\in E'\)、取已有的 \(p\in\mathcal P_c\)）；(ii) 序数的最小/上确界（ZF 中集合上可定义）；(iii) HOD 内部的规范良序/ZFC（ZF 定理，不是 V 的 AC）；(iv) 引用定理自身的无选择证明。**没有使用 AC、DC、可数选择或任何外部良序**。

---

## 4. 精确缺口或反例

### 4.1 定理 AP 的隐含前提核对（H 指出的那一条）

`MovingCells.md` §5 的证明结构：设 \(E\subseteq\mathcal D_{S_c}\) 为序数可定义正族，\(g:E\to\omega\) 由序数参数定义、可读整条真实序列。定义
\[
r(v)=\max_{i\le g(v)} b_i(v)<A(v),
\]
它是**序数可定义**的函数（因为 \(g\) 是）。由定理 AD，在某个正子族上 \(r(v)\) 固定为某个 \(\xi<\chi\)。对有限批 \(p_1,\dots,p_k\in\mathcal P_c\) 取
\[
z=\max_{j\le k} p_j(\xi)<\chi ,
\]
再丢掉 \(A(v)\le z\) 的部分（\(A\) 的有界集属于 \(\mathcal J\)，故小）。剩余部分由单个序数参数 \(z\) 与 \(E,g\) 的序数参数定义，仍正；并且对所有 \(i\le g(v)\)，\(p_j(b_i(v))\le z<A(v)\)，即 \(N_{p_j}(v)>g(v)\)。

**核对结论**：
- AP 中唯一用到 \(g\) 的“可定义性”的地方，是把 \(r(v)\) 交给定理 AD（AD 要求序数可定义函数）。若 \(g\) 的公式中出现 \(p\) 的图（而 \(p\) 非 OD），\(r\) 不再序数可定义，AD 不能调用，AP 的证明断掉。H 的隐含前提**成立**。
- AP 的证明**不**把 \(p\) 的图作为参数：它只把有限个序数 \(z=\max_j p_j(\xi)\) 带入定义。这一点保证 \(E'\) 仍是 OD 正族（只要 \(g\) 本身 OD）。
- 反过来，若存在 OD 的 \(p\in\mathcal P_c\)，则 \(g:=N_p\) 是序数可定义、可读 \(v\) 的函数，AP 对 \(g=N_p\) 给出正子族 \(E'\) 满足 \(N_p>N_p\)，直接矛盾；或等价地由定理 AK 取 \(g=p\restriction\chi\) 直接矛盾。**因此 (9-ODP) 必须为假**——这正是定理 M1/M2 所证的。

### 4.2 (9-BOUND) 不是入口，而是 AP 的直接否定（并纠正 H 报告的措辞不一致）

- H 报告 §1.2 的 H9-7 已经把“在 SPLIT 下不存在固定 \(p\in\mathcal P_c\)、正族 \(E\) 与序数可定义 \(g\) 使 \(N_p\le g\) 于 \(E\)”列为**已否**。
- 任务书 §1-M 与 H 报告 §5.2 又把 (9-BOUND) 列为“最优先攻击入口”。这两处措辞冲突：**在 SPLIT 内 (9-BOUND) 已被 AP 证明为假**，不能被“攻下来”（除非先有 \(\neg\)SPLIT）。
- 建议把 (9-BOUND) 从“入口”栏移到“已否的充分条件”栏；与 (9-ODP) 一起，二者现在都属于“在 SPLIT 内被证否的充分目标”。

### 4.3 一致统计量的精确障碍与最小反例

**(a) \(\inf_{p\in\mathcal P_c}N_p(v)\) 方向错误（最小反例）**

- 障碍：\(\inf\) 是下界 \(N_{\min}\le N_p\)，不是上界。AP 的结论（正子族上 \(N_p>N_{\min}\)）与 \(\inf\) 的定义相容，不会矛盾。
- 最小反例（**纯抽象，非 \(\mathsf{ZF}(j)\) 反例**）：设 \(E=\{v_0\}\)，\(\mathcal P_c=\{p_0,p_1\}\)，\(N_{p_0}(v_0)=1\)，\(N_{p_1}(v_0)=0\)。则 \(\inf_p N_p(v_0)=0\)，但 \(N_{p_0}(v_0)=1\not\le 0\)。所以“\(\inf_p N_p\) 是每个成员的共同上界”这一推理本身为假。此例只是反驳该推理的逻辑骨架，不声称在 \(\mathsf{ZF}(j)\) 中由 SPLIT 实现（在分支内 AQ 已给出更强得多的 \(\sup=\omega\)，见 (b)）。

**(b) \(\sup_{p\in\mathcal P_c}N_p(v)=\omega\)（分支内的精确事实）**

AQ 在正集 \(Y\subseteq S_c\)（\(S_c\setminus Y\in\mathcal J\)）上断言：对每个 \(v\) 与每个充分大的 \(m\)，存在 \(p\in\mathcal P_c\) 使 \(\forall i\le m\ p(b_i(v))<A(v)\)，即 \(N_p(v)>m\)。因此
\[
\sup_{p\in\mathcal P_c}N_p(v)=\omega .
\]
所以不存在有限值的统计量 \(g(v)=\sup_p N_p(v)\)；更不能拿它去应用 AP。

**(c) \(Z_m(v)\) 的序数投影**

- \(Z_m(v)\) 对每个 \(m\) 非空，而 \(\bigcap_m Z_m(v)=\varnothing\)；任给有限 \(Q\subseteq\mathcal P_c\)，有 \(M=\max_{p\in Q}N_p(v)\) 使 \(m\ge M\) 时 \(Q\cap Z_m(v)=\varnothing\)。**“检验门”保持原样**：任何只用有限多个 \(\mathcal P_c\) 成员、或只检查有限多个 \(m\) 的论证都不可能闭合 SPLIT。
- 任何“从 \(Z_m(v)\) 的序数投影得到 \(g(v)\)”的尝试：只要 \(g\) 是由 \((v,\text{有限序数})\) 定义的 \(\omega\)-值函数，AP 就适用于它，结论是某个正子族上 \(N_p>g\)；所以 \(g\) 不可能成为 \(N_p\) 的 OD 上界。若想把 \(Z_m(v)\) 中的“某个 \(p\)”定义地选出来，则需一个序数可定义的选择规则；对固定 \(v,m\)，这会给出一个 OD 的 \(p\in\mathcal P_c\)，与 M1 矛盾。若退而只给 \(\mathcal P_c\) 一个序数可定义的良序 \(\prec\)，其 \(\prec\)-最小元是 OD 的（“\(p\in\mathcal P_c\) 且 \(\forall q\in\mathcal P_c\ p\preceq q\)”），同样与 M1 矛盾。故“用 OD 良序在 \(Z_m(v)\) 里挑首个”也不可行。
- 若选择规则允许以 \(v\) 为参数（读真实序列），所得输出一般不是 OD，不直接与 M1 冲突；但最终它若被压缩成序数统计量，仍落入 (c) 第一句的 AP 射程。

**综合**：对全体 \(p\in\mathcal P_c\) 的“一致统计量”，要么给出下界（方向不对），要么等于 \(\omega\)（不在 \(\omega\) 中取值），要么就是 AP 已经排除的 OD \(g\)。三条都失败，且 AQ 的有限阶段非紧性保证不能靠取有限交/有限批绕过。

### 4.4 边界（不越界声称）

1. **“\(\mathrm{OD}(V_h)\)”变体未覆盖。** 若把 (9-ODP) 放宽为“\(p\) 可由有限个 \(V_h\) 元素加有限序数定义”（\(\mathrm{OD}(V_h)\)），则 M1 的证明不适用：\(p\restriction\chi\) 未必属于 HOD，AK 不能取 \(g=p\restriction\chi\)。该放宽版本本报告**未决**。但注意：AP 的 \(g\) 也只允许序数参数，所以即使存在 \(\mathrm{OD}(V_h)\) 的 \(p\)，\(g=N_p\) 也不满足 AP 前提，此变体对 AP 路线没有直接帮助。
2. **SPLIT 之外的 \(Q_i\restriction V_R\) 是否 OD**：本报告只在 SPLIT 内由 M1 得“非 OD”；在 SPLIT 之外不声称。文献中“\(j\) 不可由参数定义”（Suzuki 1999 等，`work/05_literature.md` L10）不能被直接当成“\(Q_i\restriction V_R\) 非 OD”的证明；这是本报告的一个诚实边界。
3. **单调性/绝对性**：M1 只用了 AK 的已证版本与 HOD 的基本闭包；没有新增“HOD 内部正则性搬到 V”的外推。S_c 只是在 HOD 中平稳，并没有被当成 V-平稳。
4. **“OD 集合无 OD 元素”不矛盾。** \(\mathcal P_c\) 是 OD 集合、非空而无 OD 元素，这在 ZF 中完全可能。ZFC 类比（只作直觉，不是 \(\mathsf{ZF}(j)\) 结论）：若 \(V\ne\mathrm{HOD}\)，非 OD 实数组成的集合是 OD 的（可无参数定义），且没有 OD 元素。所以 M1 不构成矛盾。
5. **本报告不对 \(\mathsf{ZF}(j)\) 的一致性/不一致性下任何结论**；也不声称 SPLIT 假或真。M1–M3 都是“在 SPLIT（及前八轮假设）下”的条件性结论。

---

## 5. 是否建议 Gemini 升级汇报给 GPT

**分类：支线战报（已否型 / 负结果）。不是红灯，不是主线突破，不建议打断 GPT 第十六轮主线。**

理由：
1. 本报告没有发现既有主线（`MovingCells`、`IdealSplit`、`TraceAtoms`、AK/AL/AP/AQ）中的数学错误；相反，M1 是 AK 的直接推论、M3 与 H9-7 一致。因此不存在“红灯”（无定理被推翻）。
2. 结果是有价值的**负结果**：9-ODP 与 9-BOUND 两个“最优先入口”在 SPLIT 内都被证否，能防止后续把精力花在不可能的目标上；并且把 H 报告“\(p\) 一般非 OD（未证）”升级为“在 SPLIT 内可证无 OD 成员”。
3. 与 GPT 第十六轮（统一短表 / 低序数辅助种子 / 固定外图）零重叠；本报告未读 `work/gpt_log/`，未做这些方向。

**给 Gemini 的建议动作**：
- 在汇总 `work/21_deepseek_round2_summary.md` 的“独立分支战报”栏记录：
  - `SPLIT-OPEN`：未决；
  - `(9-ODP)`：在 SPLIT 内**已否**（推论于定理 AK）；`(9-BOUND)`：在 SPLIT 内**已否**（推论于定理 AP，与 H9-7 一致）。
  - AP 是锐的：OD 的 \(p\) 与 OD 的 \(g\) 都不存在，AP 无法再加强。
- 请 Gemini 复核 H 报告 §5.2 与 H9-7 的措辞冲突，并在记录中把 (9-BOUND) 从“入口”改为“已否的充分条件”；任务书 §1-M 的“备选入口”应同样更正（否则会重复劳动）。
- 是否把这升级为“红灯”？**否**。是否“支线突破”？按“支线战报（负结果）”报 Gemini 复核即可；若 Gemini 认为需要对 GPT 说一句话，建议措辞为：“第 9 轮可分割分支的两个充分入口已在 SPLIT 内被证否；SPLIT-OPEN 仍未决，需新工具；不要在报告中把第 9 轮写成已闭合。”
- 不建议让 GPT 改变当前主线；完整反证仍须另外排除第八轮 `U_ev` 与第九轮 `SPLIT`（沿用 H 报告的结论与 `STATUS.md`）。

---

## 附录 A　改动与未做之事

- 本报告**只写** `work/ds_M_branch9_attack.md`；未修改 `01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/`、`README.md`、`STATUS.md`、`HANDOFF.md`、`PROJECT_MAP.md` 或 `work/` 中其他文件。
- **未读取** `work/gpt_log/`；未做“统一短表”“低序数辅助种子”“固定外图”方向（与 GPT 第十六轮隔离）。
- 未运行 Lean 编译（本任务为纸面集合论推导；`TraceSplit.lean` 的抽象命题仅作既有记录引用，不解释为对 \(j,Q_i,\mathrm{HOD}\) 的验证）。
- 任务板：`task-19` 此前已由主控指派给 `ds-m-branch9`（`team_task_get` 显示 owner 为本代理）；本报告完成后按最新 revision 置 `complete`。

## 附录 B　证据索引（行号）

- 第九轮设定、SPLIT、\(\mathcal P\) 与 AJ：`02_覆盖与正规理想分支/MovingCells.md:5–21, 49–66, 70–85`。
- 定理 AK：`02_覆盖与正规理想分支/MovingCells.md:23–45`。
- 定理 AL、ETA、AM：`02_覆盖与正规理想分支/MovingCells.md:49–85`。
- 定理 AP 及其“可读序列、序数参数”前提：`02_覆盖与正规理想分支/MovingCells.md:88–104`。
- 定理 AQ、\(Z_m(v)\)：`02_覆盖与正规理想分支/MovingCells.md:115–137`。
- 第八轮分支设置 \(A,S,\mathcal J\)、\(\chi\setminus S\in\mathcal J\)：`02_覆盖与正规理想分支/TraceIdeal.md:52–63`；`02_覆盖与正规理想分支/IdealSplit.md:5–15`。
- 分割与 \(\chi\) 不可测的强制：`02_覆盖与正规理想分支/TraceAtoms.md:13–32`。
- ProfileTests §4 的闭点论证（对照）：`02_覆盖与正规理想分支/ProfileTests.md:70–94`。
- 第 14 轮 \(Q_i\) 口径与尾引理：`work/01_Qi_audit.md`（定理 T）；`work/17_gpt_independent_cw_alpha.md:32–80`。
- H 的压制结论与 H9-7：`work/ds_H_branch8_branch9_audit.md:53–70, 219–345, 606–637`。
- 相关边界：`work/05_literature.md` L10（\(j\) 不可定义）；`work/ds_H_branch8_branch9_audit.md` §4.2（AP 隐含前提）。
