# 子任务 B2：第九轮 SPLIT-OPEN 瓶颈的判定（$p\restriction\chi\notin\mathrm{HOD}$ 之后）

2026-12-28　执行：b2-split

输入：`HANDOFF.md`（全文，§五.3、§五.5、§八）；`01_主线/Round28Summary.md`、`Round33Summary.md`、`Round35Summary.md`、`WellorderedBounds.md`、`SmallProjection.md`；`02_覆盖与正规理想分支/IdealSplit.md`、`MovingCells.md`、`TraceAtoms.md`、`TraceIdeal.md`、`TraceLimits.md`、`LeastWidth.md`；`work/ds_M_branch9_attack.md`、`work/ds_H_branch8_branch9_audit.md`；`方案一与方案三评估/01–06`。

**开工前 skill 检查**：已看本会话 `<available_skills>`（Windows 沙箱 ACL、DSH 文档、HOI4 模组、游戏逆向、视频生成、Office 等），**没有**与本项目（$\mathsf{ZF}(j)$、Reinhardt、HOD/OD 集合论推导）匹配的 skill；未加载任何 skill。全程只读上述项目文件，只写 `work/ds_B2_split_open.md`。

---

## ★ 结论速报（先看）

**裁决：归约合并（reduce/merge）。** 归并到第 28 轮墙 (c)「HOD amenability 缺口」的**「固定序数平稳分割」外观**（`HANDOFF:250-254`）。不是可突破；也不建议按「硬阻塞封死」永久关闭。

一句话：SPLIT-OPEN 没有在现有对象上留下"待证不等式"，留下的是一个 **$V$-侧 $j$-相容表示对象**；五类能想到的桥（OD 元素 / OD 均匀界 / HOD 包络 / $V$-侧弱正规理想 / 尾列定义性）在既有文献里已逐条被严格否掉（M1、M3、N1、N2、N3–N4、AP 锐性）。这正是 `HANDOFF:254` 所说"HOD 尾模型、$j\restriction\mathrm{HOD}$ 可和性与固定序数平稳分割都应视为同一类表示问题的不同外观"的一个实例。故把 SPLIT-OPEN 登记为**与墙 (c) 同码**，而不是独立未决。

次判：

1. **不是可突破**：本轮没有找到能过「无选择 + I1 校准」自检的新命题。§3 检查了两个最自然的新候选（把 $\mathcal P_c$ 送进第 33 轮 small-family 检验；把 $\eta_c$ 当失控坐标重做第 28 轮两图），都在**第 0 步**倒掉，且倒掉理由是绝对的（$\kappa\notin j''\mathrm{Ord}$；$\operatorname{cf}^V\delta=\omega$ 而第 33 轮要 $\delta$ 正则）。
2. **不是硬阻塞封死**：没有反例模型；也没有可写的 I1 障碍（§7：SPLIT 的参数在 $\delta=\lambda$ 之上，$V_{\lambda+1}$ 里装不下，I1 造不出该分支的反例模型）。既然第 28 轮墙 (c) 本身未决，把其名下实例"永久关闭"不诚实。
3. **新增三个可引用的精确指纹 F1–F3**（§5）。F1 最关键：$\kappa\notin j''\mathrm{Ord}$，使任何"把 $p\in\mathcal P$ 限制到 $V_\delta$ 再送 $j$-像"的路线都在**像成员**处失败——这也是第 33 轮 small-family 试金石**不能**改用于 SPLIT 分支的精确原因。

**是否升级**：不建议升级（非红灯、非主线突破）。建议汇总里把 SPLIT-OPEN 从"待攻入口"移到"并入墙 (c) 账本（同码）"，并把 §3.1–3.4 四条失败点记为"已检验、勿再投入"。

---

## 1 精确设定与量词（复核用）

沿用 `MovingCells.md` §1、`IdealSplit.md` §1–2、`TraceIdeal.md` §4 与 `ds_H:223-343` 的记号：

- $\mathsf{ZF}(j)$：$j:V\to V$ 非平凡类初等；$\kappa=\operatorname{crit}(j)$；$\kappa_i=j^i(\kappa)$；$\delta=\sup_i\kappa_i=\lambda$（**注意：此 $\delta$ 就是第 33 轮的 $\lambda$，$\operatorname{cf}^V\delta=\omega$，非正则**）；$h>\delta$；$\chi>h$ 在 $\mathrm{HOD}$ 中正则（`IdealSplit.md:5`）。
- $\mathcal D$ 序数可定义正族（"正"= 不能用 $h$ 个输入的统一规则无穷多次命中；`LeastWidth.md:9-13`）。对 $v\in\mathcal D$，$b_m(v)$ 是第 $m$ 个有定义的实际命中下标（按步骤列出，**不必递增**）；$A(v)=\sup_m b_m(v)<\chi$；$\operatorname{cf}^V A(v)=\omega$（`IdealSplit.md:6-8`）。$S=\operatorname{ran}A\in\mathrm{HOD}$，$\chi\setminus S\in\mathcal J$（`TraceIdeal.md:53-62`）。
- $\mathcal J=\{X\in\mathcal P(\chi)^{\mathrm{HOD}}:\mathcal D_X$ 是小族$\}$，是 $\mathrm{HOD}$ 中 $\chi$ 上真正规、$\chi$-完备、含 $\mathrm{NS}_\chi^{\mathrm{HOD}}$ 的理想（`TraceIdeal.md:50-62`）。
- **SPLIT**：$\exists\vec S=\langle S_\xi:\xi<\delta\rangle\in\mathrm{HOD}$，两两不交、$S_\xi\subseteq S$、$S_\xi\notin\mathcal J$（`MovingCells.md:9`；`ds_H:223-233`）。
- 固定 $\gamma<\delta$、$\beta<\chi$、HOD-club $K\subseteq\chi$、$R>\chi+\omega$ 足够高：
  $$\mathcal P=\{p:V_R\to V_R\text{ 初等}:p(\delta)=\delta,\ p(h)=h,\ p(\chi)=\chi,\ p(\beta)=\beta,\ p(S)=S,\ p(K)=K,\ \gamma<\operatorname{crit}(p)<\delta\},$$
  $\mathcal P_c=\{p\in\mathcal P:\operatorname{crit}(p)=c\}$（`MovingCells.md:11-13`）。$\mathcal P\ne\varnothing$ 由尾列 $Q_i\restriction V_R$ 给出（`ds_M:169-175`）。
- 已证：AJ、AK、AL、ETA、AM、AP、AQ（§2 表列，不重证）。

**量词边界提醒**（`ds_H:343`，本轮继续遵守）：$\mathcal P_c$ 是 OD 集合而成员一般不 OD（M1）；$v\in\mathcal D$ 的真实序列表一般不在 HOD；$\mathcal J$ 只在 $\mathcal P(\chi)^{\mathrm{HOD}}$ 上定义；AP 的 $g$ 只允许有限序数参数（可读整条真实序列）。

---

## 2 已关门清单（哪些桥已被严格证否）

| 编号 | 内容 | 依据 | 用 AC？ |
|---|---|---|---|
| **M1** | $\mathrm{SPLIT}\vdash\forall p\in\mathcal P\ (p\restriction\chi\notin\mathrm{HOD})$，故 $\mathcal P\cap\mathrm{OD}=\mathcal P_c\cap\mathrm{OD}=\varnothing$ | AK 取 $g=p\restriction\chi$ 一行推论；`ds_M:72-105` | 否 |
| **M3** | $\mathrm{SPLIT}\vdash\neg(9\text{-BOUND})$：不存在固定 $p$ 与 OD 的 $g:E\to\omega$ 使 $N_p\le g$ 于 OD 正族 | AP 的直接否定；`ds_M:119-139` | 否 |
| **N1** | HOD 包络塌缩：$g_{\min}(\xi)=\min_{p\in\mathcal P_c}p(\xi)$ 的闭点清空全称包络；$\exists$-包络在 $\eta$ 处塌缩为常数；HOD 内造不出 S3 所需无界退缩 | `方案一与方案三评估/04:9-28` | 否 |
| **N2** | $V$-侧弱正规理想排斥：任何含全部有界集、对 $r_p$ 弱正规的 $V$-侧理想 $\tilde{\mathcal I}$ 必使 $S_c\in\tilde{\mathcal I}$（否定 D3-B1） | `04:32-52` | 否 |
| **N3** | $j$-不变理想上 $S\in I^+\Leftrightarrow j(S)\in I^+$；尾列 $Q_i$ 对固定 $S\in\mathrm{HOD}\cap V_\Gamma$ 冻结（$Q_i(S)=S$，充分晚） | `04:56-71` | 否 |
| **N4** | 对 $C\in\mathrm{HOD}\cap\mathcal P(\lambda)$、$|C|^{\mathrm{HOD}}=\lambda$，充分晚 $i$：$Q_i(C)=C$ 且 $C\not\subseteq Q_i[\lambda]$ | `04:75-95` | 否 |
| **AP 锐性** | 任何 OD 的 $g:E\to\omega$ 都被 AP 推成正子族上 $N_p>g$；"方向正确"的均匀上界不可 OD | `ds_M:142-165` | 否 |
| **AQ** | $Z_m(v)$ 非空、$\bigcap_m Z_m(v)=\varnothing$；任给有限多张 $p$ 有 $M$ 使 $m\ge M$ 时 $Q\cap Z_m(v)=\varnothing$ | `MovingCells.md:113-137` | 否 |

**读法**：M1+N1+N2+N3+N4 恰好封住了"把 SPLIT 推向矛盾"所需的五类中间对象。五类之外唯一活口是"某个 $V$-侧、非 HOD、$j$-相容、能表示 $\langle S_\xi\rangle$ 的对象"——这正是墙 (c) 的原文（`HANDOFF:254`；`Round28Summary:70-78`）。

---

## 3 本轮新检验（为什么不能宣称突破）

### 3.1 候选 A：把 $\mathcal P_c$ 送进第 33 轮 small-family 试金石 —— 第 0 步就死

试金石（`Round28Summary:84-90`）说：$\delta$ **正则**固定点、$J=j\restriction V_\delta$、$X\subseteq\mathcal E_\delta$、$J\in j(X)$ 且 $\forall\xi<\delta\ \sup_{K\in X}K(\xi)<\delta$ $\Rightarrow\bot$。
自然候选：$Q_c=\{p\restriction V_\delta:p\in\mathcal P_c\}$。

**引理 A1.** $Q_c\subseteq\mathcal E_\delta$。证：$p$ 初等且 $p(\delta)=\delta$，故 $p\restriction V_\delta:V_\delta\to V_\delta$ 初等；$\operatorname{crit}(p)=c<\delta$，非平凡。∎

**引理 A2（像成员必失败）.** 若 $j(\delta)=\delta$ 且 $\mathcal P_c$ 由参数 $(c,\delta,h,\chi,\beta,S,K,\gamma)$ 定义，则
$$\forall q\in j(Q_c)\quad \operatorname{crit}(q)=j(c)\ne\kappa,$$
故 $j\restriction V_\delta\notin j(Q_c)$（$j\restriction V_\delta$ 的临界点是 $\kappa$）。

证。初等性对**定义**推进（不是 $j(Q_c)=j''Q_c$，后者一般不成立）：
$$j(Q_c)=\{q\in\mathcal E_{j(\delta)}:\exists p\in j(\mathcal P_c)\ q=p\restriction V_{j(\delta)}\}=\{q\in\mathcal E_\delta:\exists p\in j(\mathcal P_c)\ q=p\restriction V_\delta\}.$$
而 $\mathcal P_c$ 的定义把 $c$ 固定为参数，故 $j(\mathcal P_c)=\{p\in j(\mathcal P):\operatorname{crit}(p)=j(c)\}$。于是 $j(Q_c)$ 每成员临界点为 $j(c)$。又 $c\in(\gamma,\delta)$、$j(\delta)=\delta$ 且 $j$ 严格递增，得 $j(c)\in j''(\gamma,\delta)$。最后 **$\kappa\notin j''\mathrm{Ord}$**：$\alpha<\kappa\Rightarrow j(\alpha)=\alpha<\kappa$；$\alpha\ge\kappa\Rightarrow j(\alpha)\ge j(\kappa)>\kappa$。故 $j(c)\ne\kappa$。∎

**推论 A3.** 试金石的三条前提（$\delta$ 正则；逐坐标有界；像成员）里，**像成员**对 $Q_c$ 绝对失败，且失败原因与 $\mathcal P_c$ 的参数无关。
**推论 A4.** 试金石第 0 条假设也塌：本分支 $\delta=\sup\kappa_i$ 满足 $\operatorname{cf}^V\delta=\omega$（`MovingCells.md:7`），**非**正则；第 33 轮的正则 $\delta=\eta^+$ 是另一层（$\eta>\lambda$，`WellorderedBounds.md:91-95`）。
**结论：候选 A 死**，且不是"差一个引理"，是三条前提各倒一条。

（附：$j$ 并不把 $\mathcal P_c$ 整体搬走。尾列满足 $Q_i\restriction V_R\in\mathcal P_{\kappa_i}$（`ds_M:169-175`），且在 $j(R)=R$ 时 $j(Q_i\restriction V_R)=Q_{i+1}\restriction V_R$，所以 $j(\mathcal P)$ 里含的是**尾段**成员；序列 $\langle Q_i\rangle$ 与 $j$ 的关系是移位，没有"首项"落在像里——这正是 A2 的机制。）

### 3.2 候选 B：第 34–35 轮小投影 / 不连续枚举直接用于 SPLIT —— 量词不匹配

第 35 轮工具（`SmallProjection.md:7`、`Round35Summary:9-19`）的假设是：$\eta=\sup_n\eta_n$（$\eta_n$ 为严格递增、逐项 $j$-固定的 almost supercompact）、$\delta=\eta^+$ 正则、$\Theta(V_\eta)=\delta$、$j(\eta)=\eta$、$j(\delta)=\delta$、$J=j\restriction V_\delta$，以及 **$X\subseteq\mathcal E_\delta$ 且 $J\in j(X)$**。结论形如"对每个 $C'\in j(\mathcal C)$（$\mathcal C$ 为可良序的 $\delta$ 上闭无界集族）与下界 $l<\delta$，存在 $x\in C'\cap(l,L)$，$\operatorname{cf}(x)=\omega$，$N(x)=n$"。

SPLIT 分支的层是"$\chi$ 在 HOD 中正则、$\chi>h>\delta=\lambda$"，而第 35 轮的 $\delta$ 是"$\eta$ 的**后继**正则"，**不是** $\lambda$；且 $\mathcal E_\delta$ 与 $J=j\restriction V_\delta$ 在 SPLIT 里根本没出现（SPLIT 的移动图是 $\mathcal P\subseteq\{p:V_R\to V_R\}$，限制到 $V_\delta$ 得 $Q_c$，但如 A2 其像成员失败）。因此：

- 工具的假设 $\delta=\eta^+$ 与 SPLIT 的 $\delta=\lambda$ 不可互换；
- 工具的主对象 $\mathcal C$ 是 $\delta$ 上闭无界集族；SPLIT 的 $S_\xi$ 是 HOD 的 $\mathcal J$-正集，**不是**闭无界集的像；
- 工具的结论是"命中/不连续枚举"的**局部读数**，不触及 $\mathcal P_c$。

**结论：候选 B 不适用**；硬套会在"把 $\chi$ 层读成 $\delta$ 层"这一步丢掉实质前提（量词错位，不是技术细节）。

### 3.3 候选 C：用 $\eta_c$ 与 $\langle S_\xi\rangle$ 造 $V$-侧分离集 —— 缺口是"理想只看 HOD 子集"

ETA（`MovingCells.md:57-66`）给：对固定可实现 $c$，$\exists\eta_c$，$\forall p\in\mathcal P_c\ p[\eta_c]\subseteq\eta_c$，$\sup_{p\in\mathcal P_c}p(\eta_c)=\chi$，$\operatorname{cf}^V\eta_c\ge c>\gamma$。
AM（`MovingCells.md:68-86`）：$\eta_c\in K$ 对任意给定 HOD-club $K$，故 $\{\eta_c\}$ 在 HOD 中平稳；当 $\gamma\ge\omega$，$\eta_c\notin S$（ETA-OUT，`MovingCells.md:85`），从而 $\eta_c\in\mathcal J$。
于是 $M=\{\eta_c:c\in C\}$（$C$ 为可实现临界点集）满足 $M\subseteq\mathcal J$（$\mathcal J$ 向下封闭）且 $M$ 在 HOD 中平稳（`MovingCells.md:78-85`）。另一方面每个 $S_\xi\notin\mathcal J$、$S_\xi\cap S_{\xi'}=\varnothing$、$S_\xi\cap M=\varnothing$（因 $S_\xi\subseteq S$）。
**这并不矛盾**：$\mathcal J\supseteq\mathrm{NS}_\chi^{\mathrm{HOD}}$（`TraceIdeal.md:57`、`IdealSplit.md:15`），而 $\mathcal J$-零集可以是 HOD 平稳的（HOD 平稳只是"与每个 HOD-club 相交"）。要产生矛盾需"$\mathcal J$-正集必避开 $M$"之类命题，但 $\mathcal J$ 正规性给的是"$\mathcal J$-正集与每个 HOD-club 相交"，**恰好与 $M$ 的平稳性同向**，不给分离。
再看能否用 $\mathcal J$ 正性直接排除 $M$：不行；`IdealSplit.md:50-57` 的不可分割情形本身允许这种 $R$ 型（$\operatorname{cf}^{\mathrm{HOD}}\alpha=\alpha$ 且 $\operatorname{cf}^V\alpha=\omega$）集合作为 $\mathcal J$-零的"HOD 平稳带"。
**结论：候选 C 只是把同一现象写两遍**（HOD 平稳但 $\mathcal J$-零），不是矛盾。这就是墙 (c) 的"固定序数平稳分割"外观。

### 3.4 候选 D：对 $N_p$（或 $Z_m$）取统一统计量 —— 已由 M4 封死

`ds_M:142-165`：$\inf$ 方向错（AP 只给 $N_p>N_{\min}$，与 $N_{\min}\le N_p$ 相容；最小反例 $N_{p_0}=1,N_{p_1}=0$）；$\sup$ 在 AQ 的正集上恒为 $\omega$（不是 $\omega$-值函数）；任何 $(v,\text{有限序数})$ 定义的 $\omega$-值 $g$ 都落进 AP 的量词，被 AP 推翻。本轮复核后认为 M4 无需修补。
（附：ZF 里只给"每个 $v$ 有有限 $N_p(v)$"，不给"对全体 $v$ 的 uniform 上界"，也不给"取 $\min$ 的 $p$ 存在"——后者正是 9-ODP，已否。）

### 3.5 候选 E：把 SPLIT 与第 33 轮根族 $X_\eta$ / $[\eta,\eta^+)$ 编码层对接 —— 层不相交

第 33 轮的主对象（`WellorderedBounds.md:91-95`、`RootFibres.md`）是：$\eta>\lambda$ 为极限基数、$\delta=\eta^+$ 正则、$J=j\restriction V_\delta$、根族 $X_\eta=\{K\in\mathcal E_\delta:K\restriction V_\eta\in R(r)\}$（$r=j\restriction V_\eta$），有 $J\in j(X_\eta)$。
SPLIT 的主对象是 $\chi$ 层：$\chi>h>\delta=\lambda$，$S_\xi\subseteq\chi$，移动图 $p:V_R\to V_R$ 固定 $h,\chi,\beta,\delta$、临界点 $c\in(\gamma,\delta)$。

要"对接"至少需要三件事：(1) $\eta$ 与 $\chi$ 可比；(2) $j(\eta)=\eta$ 与 $p(\eta)=\eta$ 同时成立；(3) $p\restriction V_\eta$ 能认出 $X_\eta$ 的成员条件。
三条全部没有来源：$\eta$（第 33 轮）与 $\chi$（第 8 轮）都在 $\lambda$ 之上但**互不可比**；$p$ 只被保证固定 $h,\chi,\beta,\delta$，对 $\eta$ 不保证 $p(\eta)=\eta$；根族条件 $K\restriction V_\eta\in R(r)$ 里的 $r$ 是 $j\restriction V_\eta$，而 $\mathcal P_c$ 里没有这个 $r$。
**结论**：候选 E 在"把第 33 轮的 $\eta$ 层与第 8 轮的 $\chi$ 层比较"这一步就缺前提；不属于可用工具。

### 3.6 候选 F：用 $\mathcal P_c$ 的复合封闭造新的 OD 对象

$\mathcal P_c$ 对普通复合封闭（`MovingCells.md:55`）：$p,q\in\mathcal P_c\Rightarrow p\circ q\in\mathcal P_c$，且 $\operatorname{crit}(p\circ q)=c$。于是对给定 $p\in\mathcal P_c$，$\langle p^n:n<\omega\rangle$ 是 $\mathcal P_c$ 中的一条 $\omega$-链。
但这不产生 OD 对象（$\langle p^n\rangle$ 用 $p$ 作参数，而 $p$ 非 OD），也不产生 $j$-不动点（$j(p^n)=(j(p))^n$ 的临界点 $j(c)\ne c$）。要把链换成"极限对象"需先有 $\mathcal P_c$ 的某种 $\omega$-极限（无 DC、无完备性），且 $\mathcal P_c$ 无 OD 元素（M1）。**结论**：候选 F 无新内容。此点与 `AQ` 的"有限阶段非紧"（$\bigcap_mZ_m(v)=\varnothing$）同型。

---

## 4 归约命题（精确形式）

**定义（记录式）.** 称 $W$ 是 $(\mathrm{SPLIT},\mathcal J)$ 的 **$V$-侧分裂表示**，若 $W$ 是 $V$ 中集合（或由 $j$-不变参数定义的 $V$-对象），满足

- (W1) $W$ 不由序数参数定义（$W\notin\mathrm{HOD}$ 的"参数层"意义），且不是从 HOD 规范良序可构造的函数；
- (W2) $W$ 至少编码下列之一：(a) 对每个可实现 $c$ 选出一个 $p_c\in\mathcal P_c$（或 $\mathcal P_c$ 的一段共尾选择）；(b) 一个对 $\langle S_\xi\rangle$ "$\mathcal J$-正侧保持"的 $V$-侧理想/滤子；(c) 一个把 $\eta_c$ 与 $S_\xi$ 关联起来的序数函数 $f:\delta\to\chi$，其定义用 $j$ 的迭代。

**命题 R（归约定位；元层面的精确陈述）.** 在 $\mathsf{ZF}(j)$+第八轮有界正则分支下，下列三项**在现有定理上是同一个缺口**：

- (R1) $\mathrm{SPLIT}\vdash\bot$（即 SPLIT-OPEN 的求解）；
- (R2) 存在 $(\mathrm{SPLIT},\mathcal J)$ 的 $V$-侧分裂表示 $W$；
- (R3) 第 28 轮 §三 墙 (c)：HOD 的规范分割/测度/尾模型资料不能自动成为 $V$ 中可用的 $j$-不变对象（`Round28Summary:70-78`、`HANDOFF:250-254`）。

**证明骨架（三条方向的现状）.**

- $(R1)\Rightarrow(R2)$：一个 $\mathrm{SPLIT}\vdash\bot$ 的证明，最后一步必使用某个不是 OD、不在 HOD、且不能被 $j$ 的序数像生成的对象（M1 排除 $p\in\mathrm{OD}$；M3/AP 排除 OD 均匀界；N1 排除 HOD 包络；N2 排除 $V$-侧弱正规理想；N3–N4 排除尾列定义性）。这个对象必满足 W1–W2。**（直陈：这一步是"消去式"论证，不是形式化定理；其内容 = §2 表里五类桥都被严格否掉。）**
- $(R2)\Rightarrow(R1)$：**未证**。现有 W1–W2 的任何具体候选都还不知如何走到矛盾。这是本轮的诚实边界：**不主张 R1 与 R2 的数学等价**，只主张 R1 的任意已有型证明要么经五类桥（已否）、要么须给出 R2。
- $(R3)$ 与 $(R2)$ 的身份：`HANDOFF:254` 逐字："HOD 尾模型、$j\restriction\mathrm{HOD}$ 可和性和固定序数平稳分割都应视为同一类表示问题的不同外观"。$\langle S_\xi\rangle$ 正是"固定序数平稳分割"（由序数参数定义、HOD 平稳、$\mathcal J$-正）；R2 是它"$V$ 中可用"的对应物。

**判词**：R1 与 R3 同码（归约合并）。不是形式等价（$(R2)\Rightarrow(R1)$ 未证），是"缺口定位式归约"。

**系（不可归约到 small-family 检验）.** 由 A3/A4：把 SPLIT 归到第 28 轮 small-family 试金石（墙 (a)）要同时补"像成员"与"正则层"，而在本分支里像成员被 $\kappa\notin j''\mathrm{Ord}$ 绝对阻断，正则层是另一层。**故 SPLIT-OPEN 归到墙 (c)，不是墙 (a)。** 这一区分可检验，是本轮唯一"否"的归约方向。

**与第 28 轮三外观的对照**：

| 第 28 轮外观 | SPLIT 中的对应物 | 本轮判定 |
|---|---|---|
| (a) 低支撑覆盖缺口 | $\mathcal P_c$ 在 $\eta_c$ 处失控，无逐坐标有界族（ETA） | 逐坐标有界失败集 = 尾段 $[\eta_c,\chi)$（F2） |
| (b) 下一层编码缺口 | $\eta_c$ 是 HOD 平稳点却 $\notin S$；$\mathcal P_c$ 的成员不在 HOD | M1 + N1 封掉"编码层"两桥 |
| (c) HOD amenability 缺口 | $\langle S_\xi\rangle$ 是 HOD 规范分割，要用它须有 $V$-侧 $j$-不变对象 | **其余缺口 = 这一条（R 命题）** |

### 4.1 归约登记的强度（本报告不宣称的形式强度）

**可检验、本轮已给（引用既有定理或本报告新引理）**：

- (A) 五条否证链：M1、M3、N1、N2、N3–N4（§2 表；均有出处在案）。
- (B) 自然小族候选在**像成员**处必败：F1/A2（$\kappa\notin j''\mathrm{Ord}$）。

**未证、必须标注为研究判断**：

- (C) $(R2)\Rightarrow(R1)$（有 $W$ 就能从 SPLIT 推出矛盾）。
- (D) 任给 W2-型信息都能走到矛盾（甚至未给出"W 长什么样就足够"的充分条件）。

**故本报告的形式强度**：(A)(B) 是定理，(C)(D) 是研究判断；"归约合并"的用法是**缺口登记/同码**，不是定理等价。这一点请复核者按字面读，不要把它读成"已证等价"。

### 4.2 "同码"的操作含义（给汇总可直接抄的三行）

1. SPLIT-OPEN 从"待攻入口"移到"并入墙 (c)：HOD amenability / 固定序数平稳分割"。
2. 任何声称解决 SPLIT-OPEN 的新证明，须指出它构造的 $W$ 属于 W1–W2 哪一种，并说明为何不犯 §6–§7 的隐藏 AC / I1 校准。
3. 若不能指出 $W$，则该证明必在某条已否桥上重复（M1 / M3 / N1 / N2 / N3–N4），可作为审稿否决词。

---

## 5 三个精确指纹（可引用）

**F1（像成员阈值 = $\kappa\notin j''\mathrm{Ord}$）.** 对任意由 $(c,\delta,h,\chi,\beta,S,K,\gamma)$ 定义的 $Q_c=\{p\restriction V_\delta:p\in\mathcal P_c\}$：
$$\forall q\in j(Q_c)\ \operatorname{crit}(q)=j(c),\qquad\text{而 }j\restriction V_\delta\notin j(Q_c)\text{（}\operatorname{crit}(j\restriction V_\delta)=\kappa\notin j''\mathrm{Ord}\text{）}.$$
**同时说明**：任何"先限制到 $V_\delta$ 再取 $j$-像"的路线一律在同一处失败；失败与 $\mathcal P_c$ 的规模、$\eta_c$、$S_\xi$ 无关。（强调：这里用**定义推进**算 $j(Q_c)$，不是 $j''Q_c$；$j$ 对集合一般有 $j(X)\supsetneq j''X$，算错会把 A2 变成假。）

**F2（失控坐标单点化；与根族 $[\eta,\eta^+)$ 层同型）.** ETA 给 $\forall p\in\mathcal P_c\ p[\eta_c]\subseteq\eta_c$ 且 $\sup_{p\in\mathcal P_c}p(\eta_c)=\chi$。由 $p$ 递增，对每个 $\xi\ge\eta_c$ 有 $\sup_{p\in\mathcal P_c}p(\xi)=\chi$。故
- $\mathcal P_c$ 的"逐坐标有界"失败集恰是尾段 $[\eta_c,\chi)$，首次失控坐标是**单点** $\eta_c$；
- 对照 `HANDOFF:213-232`、`Round29Summary`：根族的失控坐标落在 $[\eta,\eta^+)$ 这个**层**；SPLIT 里没有 successor-cardinal 结构，层退化成点，但取值直冲 $\chi$；
- 因此借"逐坐标有界"类工具（第 28 轮试金石 / 第 33 轮覆盖）的诸路线，会同时在"$\eta_c$ 之后整段无界"处失败。

**F3（缺口的"OD 集无 OD 元"算术）.** 非空 OD 集 $\mathcal P_c$ 且 $\mathcal P_c\cap\mathrm{OD}=\varnothing$（M1）；$\mathcal J$ 的每个正集 HOD 平稳；$M=\{\eta_c\}\in\mathcal J$ 但 HOD 平稳。三者并存说明：本分支里**"存在性"与"可命名性"完全脱钩**——任何"取一个 $p$"或"取一个 $\eta$"的方案若要供定义使用，要么得 OD 名字（无），要么接受非 HOD 参数（AP 的 $g$ 不允许）。此即墙 (c) 的"无选择 + 不可定义"两张脸的合并。

---

## 6 隐藏选择公理自检（逐条）

对 §3–§5 每一步，标出它用的是哪种"选择"：

1. 取 $v\in E'$（正子族非空）、取 $p\in\mathcal P_c$（已给、固定）——单次存在实例化，**不是**选择。
2. 取 $\min\{p(\xi):p\in\mathcal P_c\}$（N1 的 $g_{\min}$）、取 $\sup_p p(\xi)$（AL）——序数集上 min/sup，ZF 可定义，**不是**选择。
3. 取"最小可实现 $c$"、"最小见证 $\eta_c$"（AL 的 min witness）——$\chi$ 是序数，min 存在，**不是**选择。
4. 取"给每个 $c$ 一个 $p_c$"——**需要选择函数**；这是本轮明确禁止的。SPLIT 的现有证明从不做这件事（AK 只对给定 $g$；AP 只对给定 $p$；AQ 每个 $m$ 只用"存在"）。
5. 取"HOD 的规范良序"——$\mathrm{HOD}\models\mathsf{ZFC}$ 是 ZF 定理，**不是 $V$ 的 AC**（`方案一与方案三评估/02:11-17` 同结论）。
6. "$V$-侧分裂表示"的 (a) 型信息（$c\mapsto p_c$）若由某个 $V$-侧函数统一给出——即 R2 的 W2，属墙 (c)，不是本轮可用。
7. 第 33–35 轮工具中"只在已有良序上选最小"（`Round35Summary:45`）——已按原文复核，无 AC。

**结论**：本轮无新增隐藏 AC；并标出唯一一个"若需要就违规"的动作（$\sigma$-选择、$c\mapsto p_c$），供后续复核一眼看到。

---

## 7 I1 / I0 校准自检

红线（`work/27_deepseek_new_directions_screening.md:25,49,93`）：若论证只用 $j\restriction V_\lambda$、$V_{\lambda+1}$、$L(V_{\lambda+1})$ 或 $j''V_\lambda$ 就能跑通，则它在 $\mathsf{ZFC}+\mathrm{I1}$ 或 $\mathsf{ZF}+\mathrm{I0}$ 中相容，不可能推出 $\mathsf{ZF}(j)$ 矛盾。

1. **能否为 SPLIT 造 I1 反例模型？** 不能。SPLIT 的 $h,\chi$ 满足 $\chi>h>\delta=\lambda=\sup_n j^n(\kappa)$，二者都在 $\lambda$ 之上；I1 只给 $i:V_{\lambda+1}\to V_{\lambda+1}$，$V_{\lambda+1}$ 里没有大于 $\lambda$ 的序数。要实例化 $\mathcal P$（$p:V_R\to V_R$，$R>\chi+\omega$）更是远超 $\lambda+1$。**故 I1 不是本分支的反例模型来源**；这也是本轮不选"硬阻塞封死"的原因之一（无 I1 障碍可写）。
2. **I0 反例？** I0 的 $j:L(V_{\lambda+1})\to L(V_{\lambda+1})$ 是内模型；SPLIT 的 $\mathcal D$、$\mathcal J$、$S$ 是 $V$ 侧对象（真实序列、真实 club）。**未尝试**，不主张。
3. **若有人宣称突破，如何判死？** 检查其证明是否只用 $j\restriction V_\delta$（$\delta=\lambda$）或 $j\restriction V_{\eta^+}$ 上的局部事实与 HOD 内 ZFC。若是，则可在 $\mathsf{ZFC}+\mathrm{I1}$ 的 $\lambda$ 层逐字复制（$\operatorname{cf}^V\lambda=\omega$ 与 $\lambda$ 的 HOD-正则性可同时成立：`方案一与方案三评估/02:11-17` 提醒"外部可数序列未必属于 HOD"，正说明 $\lambda$ 可以 HOD-正则而 $\operatorname{cf}^V\lambda=\omega$）。那就不是 $\mathsf{ZF}(j)$ 特异，判死。**本轮没有提出这种正向论证**，故无需判死；把这条写成"后续验收标准"。
4. **一个警示**：AP 的证明只用引理 AD（回退值固定）与序数最小/有限最大值（`MovingCells.md:96-104`），这些都是"ZF 内 + 已证定理"，不涉及 $\lambda+1$ 以上。所以 **AP 型论证（含 M3）本身是低强度**；不能因"AP 卡死很多入口"就以为越过了 I1 校准。反过来，真正能产生矛盾的对象必在"$V$ 侧非 HOD"处，那也恰是 I1 看不到的地方——两个校准结论一致。

---

## 8 精确缺口 / 反例 / 边界

**精确缺口（一句话）**：SPLIT 给了 HOD 的 $\delta$ 个不交 $\mathcal J$-正集，但缺一个 $V$-侧 $j$-相容对象去用它；五类候选桥全部被严格否掉；五类之外尚无构造。

**没有反例模型**：没有 $\mathsf{ZF}(j)+\mathrm{SPLIT}+\neg\bot$ 的模型；也没有 $\mathsf{ZF}(j)+\neg\mathrm{SPLIT}$ 的模型。本轮不声称一致性/不一致性。
**本轮未做之事**：
1. 未读 `work/gpt_log/`，未读 `D:\CodexData\`。
2. 未写 Lean；未改任何 canonical 文件；只写 `work/ds_B2_split_open.md`。
3. 未尝试 forcing / 内模型反例构造。
4. 未深挖"$p\in\mathcal P$ 与 $j(p)$ 的时序"（只做到 F1 的像成员一步）。
**边界（不越界）**：
- R 命题的 $(R2)\Rightarrow(R1)$ 未证；"归约合并"读法是本报告写法（缺口同码），不是定理等价。
- F1 只对 $Q_c$ 这个"自然候选"证；对别的 $X\subseteq\mathcal E_\delta$ 不排除。
- "$\kappa\notin j''\mathrm{Ord}$"只用到 $j$ 严格递增与 $j(\kappa)>\kappa$，是 $\mathsf{ZF}(j)$ 定理。
- 第 33/35 轮工具的"正则 $\delta$"与 SPLIT 的"$\delta=\lambda$"是**两个不同层**；不要合并记号（本轮最容易误用之处）。

### 8.1 精确失效步骤表（每条候选路线一句）

| 候选 | 失效步骤 | 结论 |
|---|---|---|
| A small-family | 像成员 $j\restriction V_\delta\in j(Q_c)$ 假（$j(Q_c)$ 各成员 crit $=j(c)$，$\kappa\notin j''\mathrm{Ord}$）；且 $\operatorname{cf}^V\delta=\omega$ 非正则 | 死 |
| B 小投影 | 假设层 $\delta=\eta^+$ 与分支 $\delta=\lambda$ 不可比；$S_\xi$ 不是 club 的像 | 不适用 |
| C $\eta_c$ 分离 | $M\in\mathcal J$ 且 HOD 平稳；$\mathcal J$ 正规性给的是同向事实 | 不矛盾 |
| D 统计量 | $\inf$ 方向错；$\sup=\omega$；OD 型 $g$ 被 AP 排除 | 已否（M4） |
| E 根族对接 | $\eta$ 与 $\chi$ 不可比；$p(\eta)$ 未被固定 | 不适用 |
| F 复合链 | 非 OD、无 $\omega$-极限对象、不产生 $j$-不动 | 无新内容 |

---

## 9 建议（是否升级）

1. **不建议升级为红灯，不建议改主线。** 本轮无新矛盾、无新反例、无既有定理被推翻；两条最自然新路线（3.1、3.2）在第 0 步失败。
2. **建议把 SPLIT-OPEN 在汇总/账本里记为"并入墙 (c)，同码"**（R 命题），从"待攻入口"移到"已定位缺口"。三条具体"勿再投入"：
   - 不要再用第 33 轮 small-family 检验打 SPLIT（A2/A4：像成员 + 正则，两条都倒）；
   - 不要再用尾列 $Q_i$ 把 HOD 对象变非 HOD 或证可和性（N3/N4）；
   - 不要再用"弱正规 $V$-侧理想"保 $S_c$ 正（N2）。
3. **将来若要重启 SPLIT**，唯一有内容的入口是造 R2 的 $W$（$V$ 侧非 HOD 的 $j$-相容表示），或整体推进墙 (c)（HOD amenability）。两者都不在本分支射程内。
4. **给主线的提示**：完整反证仍须同时排除第 8 轮 (U-OPEN)、第 9 轮 SPLIT-OPEN、第 12 轮 $(CW_\alpha)/B_*$。本轮不改变这个结构，只把 SPLIT-OPEN 归到墙 (c)。

---

## 附录 A　逐条依赖（含是否用选择）

| 编号 | 内容 | 上游 | 用选择？ | 备注 |
|---|---|---|---|---|
| B1 | SPLIT 设定与 $\mathcal J$ 的性质 | `MovingCells.md:5-13`；`TraceIdeal.md:50-62` | 否 | |
| B2 | AJ/AK/AL/ETA/AM/AP/AQ 引用 | `MovingCells.md:15-137` | 否 | 原逐条已核 |
| B3 | M1/M3/M4 | `ds_M:72-165` | 否 | |
| B4 | N1–N4 | `方案一与方案三评估/04:9-95` | 否 | |
| B5 | $Q_c\subseteq\mathcal E_\delta$（引理 A1） | $p(\delta)=\delta$ | 否 | 新 |
| B6 | $j(Q_c)$ 成员 crit$=j(c)$（引理 A2） | 初等性、$\mathcal P_c$ 定义、$\kappa\notin j''\mathrm{Ord}$ | 否 | 新 |
| B7 | F2：$\sup_p p(\xi)=\chi\ (\xi\ge\eta_c)$ | ETA + $p$ 递增 | 否 | 新 |
| B8 | F3：$M\in\mathcal J$ 且 HOD 平稳 | ETA-OUT + AM 推论 | 否 | |
| B9 | 归约命题 R | B2–B4；`HANDOFF:254` | 否 | $(R2)\Rightarrow(R1)$ 未证 |
| B10 | I1 校准检验 | I1 的 $V_{\lambda+1}$ 界 + 分支 $\chi>h>\lambda$ | 否 | 结论：不适用 |

**选择审计**：全文只做单次存在实例化、序数 min/sup、HOD 规范良序；没有使用 AC、DC、可数选择、超滤子引理、$\sigma$-选择、$c\mapsto p_c$ 的选择函数。

## 附录 B　证据索引（行号）

- SPLIT 定义 / 图族 / AJ：`02_覆盖与正规理想分支/MovingCells.md:5-21`
- AK / AL / ETA / AM：同文件 `23-86`
- AP · AQ / $Z_m$：同文件 `88-137`
- AG / AH（分裂与极限点）：`02_覆盖与正规理想分支/IdealSplit.md:17-47`
- AN / AO：`02_覆盖与正规理想分支/TraceAtoms.md:13-64`
- 引理 AC/AD、$\mathcal J$ 的构造：`02_覆盖与正规理想分支/TraceIdeal.md:7-17,36-62`
- 小族 / 最小宽度 / 定理 Z：`02_覆盖与正规理想分支/LeastWidth.md:7-64`
- M1 / M3 / M4 / M5：`work/ds_M_branch9_attack.md:70-165`
- SPLIT 的精确剩余命题与量词边界：`work/ds_H_branch8_branch9_audit.md:223-345`
- N1–N4：`方案一与方案三评估/04_ObstructionProofs_N1_to_N4.md:9-95`
- 墙 (c) 与"固定序数平稳分割"：`HANDOFF.md:250-254`；三墙：`01_主线/Round28Summary.md:70-78`；试金石：同文件 `84-90`
- 第 33 轮 small-family 与正则层：`01_主线/WellorderedBounds.md:86-134`、`01_主线/Round33Summary.md:7-19`
- 第 35 轮假设：`01_主线/SmallProjection.md:5-14`、`01_主线/Round35Summary.md:9-19`
- I1 校准红线：`work/27_deepseek_new_directions_screening.md:25,49,93`；`work/28_deepseek_screening_summary.md:13,108`
- HOD$\models$ZFC / 外部可数序列未必在 HOD：`方案一与方案三评估/02_HOD_Amenability_Barrier.md:11-17`

## 附录 C　改动与未做之事

- 只写 `work/ds_B2_split_open.md`；未改 canonical 任何文件；未写 Lean；未读 `work/gpt_log/` 与 `D:\CodexData\`。
- 任务板：`task-36` claim（revision 2）→ 本文件写成 → complete（最新 revision）。
