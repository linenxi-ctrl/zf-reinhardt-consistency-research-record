# 子任务 S：第十八轮 `NoMarkedBound.md` + `HighTableEscape.md` 对抗式逐行深审

日期：2026-12-28  
执行：DeepSeek 侧翼子代理 S（`ds-s-round18`，task-24）  
依据：`work/23_deepseek_round3_tasks.md` §一、§二.S  
审阅目标：`01_主线/NoMarkedBound.md`、`01_主线/HighTableEscape.md`  
必查上游：`01_主线/RightMap.md`、`01_主线/AdaptiveCover.md`、`01_主线/SeedClosure.md`、`01_主线/ConeEscape.md`、`01_主线/MarkedBounds.md`、`04_审计/`（第十四轮勘误与 Γ 选取）、`02_覆盖与正规理想分支/FixedTests.md` 等

> **边界声明**：本报告只读巡检了目标文件与上游文件，唯一写入文件是 `work/ds_S_round18_audit.md`。未修改 `STATUS.md`、`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/` 的任何文件；未建立或修改任何 Lean 文件；未触碰第十九轮开放缺口（最小 HOD 基数 $\alpha>h$ 的两个共尾度分支）；不宣称 $\mathsf{ZF}(j)$ 已被证伪或证相容。
>
> **skill 检查**：开工前读取了本会话 `<available_skills>` 全表。表中均为 HOI4 模组工具、DSH 自身、Office 文档、游戏逆向/建造、视频流水线等；**没有与集合论逐行审计/依赖核查匹配的 skill**。因此本任务未调用任何 skill，全部工作按纸面数学审计完成。

---

## 0　结论（先看这里）

### 0.1　红灯结论

**本报告发现 0 条红灯。** 未发现实质逻辑漏洞、隐藏 AC/DC、量词交换、域或高度越界、或需要中止主线的不可小修补前提。

**无需打断 GPT 第十九轮推进。** 但建议向 Gemini 转呈 §5 的若干“黄灯补丁”，尤其是 $Q_i$ 的 $\Gamma$ 下界与 $T$ 的高度余量。

### 0.2　致命点 A–F 逐点判决

| 点 | 核查内容 | 判决 | 一句话理由 |
|---|---|---|---|
| **A** | 封闭序数定位：$r=a(i)$、$a(d(s))=k$；$(k,d(s)]$ 内有无另一封闭序数 | **绿** | $H(k)$ 严格低于 $k$ 以上首个封闭序数（`RightMap.md:25`），而 $d(s)<H(k)$；故 $(k,d(s)]$ 中没有封闭序数，$a(d(s))=k$ 成立。见 §3.A |
| **B** | $d,e$ 的一致域：$e(B)=d(B)$、$e(\xi)=d(\xi)$，$B\subset h$ 有限且可贴近 $h$ | **绿** | 两图在**整个 $V_h$** 上相同（`AdaptiveCover.md:36`），不只到某个 $\delta$ 或截段；$i<h$、有限 $B\subset h$、$\xi<\delta<h$ 都在 $V_h$ 内。$d(h)=k\ne L=e(h)$ 是唯一要避开的边界。见 §3.B |
| **C** | $e(f_{B,\xi})(d(s))=d(x)$ 与 $D_x=(f_{B,\xi})_*D_s$ 的初等性/绝对性 | **绿** | $f$ 定义在 $h$ 上，$e(f)$ 是定义在 $e(h)=L$ 上的函数；$d(s)<H(k)<L$。用 $e$ 的搬运公式和 $d$ 的初等性逐项读出 $d(x)$；推前恒等式由逆像与 $e$ 交换得到。见 §3.C |
| **D** | $Q_i$ 固定 $D_s$ 的秩条件（$D_s$ 是集合，秩约 $h+2$；$\Gamma>h+\omega$ 是否够） | **黄灯（可修补，不是红灯）** | 不能靠“固定 $D_s$ 的所有元素”；论证要用**秩保护**：$Q_i$ 固定 $h$ 与 $\rho_h(D_s)$ 即固定 $D_s$。而 $\rho_h(D_s)<H(h)$ 不一定 $<h+\omega$，故字面 $\Gamma>h+\omega$ 不够；必须取 $j$-不动 $\Gamma$ 高于 $H(h)$、反射高度等有限参数（这种 $\Gamma$ 无界存在）。原文“充分晚且足够高的 $Q_i$”已含此意，但未写明。见 §3.D、§4.4 |
| **E** | HighTableEscape §1–2：$\forall i<h,\ e(i)=d(i)$；$e(f_i)(d(c))=d(g)(d(i))$ | **绿** | 同 B：公共限制对整个 $V_h$ 成立，故对所有 $i<h$ 成立；$f_i$ 的解码与 $e$ 的搬运另用 $d$ 的初等性（不能误用 $e(a_\cdot)$），见 §3.E |
| **F** | 满足关系反射：$d(\zeta)<L=e(h)$ 时 $V_{d(\zeta)}$ 的真值在 $V_L$ 与 $V$ 间是否偏差 | **绿** | $L$ 封闭且 $d(\zeta)<d(T)<L$，故 $d(\zeta)+\omega<L$；$V_{d(\zeta)}$ 的满足关系属于 $V_L$，对传递秩段绝对，无偏差。见 §3.F |

### 0.3　其余核查的总体判定

| 核查项 | 判定 |
|---|---|
| `NoMarkedBound §1` 式 (1) 的精确量词与 $\mathfrak b=\omega$ | **绿** |
| `NoMarkedBound §2` 仅用 $h,\delta$ 定义 $F$；最小 $B,\xi$ 无需选择 | **绿** |
| `NoMarkedBound §3` 仅用 $(s,h,\delta,D_s)$ 普通递归生成整列 $D_{z_n}$ | **绿**（递归与外部标记序列无关） |
| $\Gamma>h+\omega$ 对 NoMarkedBound §3 的固定性是否足够 | **黄灯**：字面不够；须按被固定对象的参数重取大 $j$-不动 $\Gamma$（见 §3.D） |
| 式 (1) 中 $N$ 对所有起点 $x$ 一致；是否依赖 `RightMap §5` 的 $z_i\in C(\Phi^n(x))$ | **绿**；确实依赖，且该依赖被正确使用（见 §4.2） |
| HighTableEscape §1：$\mathcal G$ 是集合、首 OD 代码、$T$ 共同界 | **绿**（OD 的一阶可定义性需一句说明，见 §5 Y-2） |
| HighTableEscape §3：$Q_i$ 固定 $g,W_c,h,\delta$ 的秩边界 | **黄灯**：取 $\Gamma>T+\omega$（$T>R(h)+\omega>H(h)$）即可；原文未写明（见 §4.4） |
| HighTableEscape §3–4：$Y^\downarrow$ 的 HOD 大小 $\le h$ | **绿**（见 §4.5） |
| HighTableEscape §4：真实秩历史 $\notin\mathrm{OD}(V_h)$ | **绿**（经 $Y^\downarrow$ 与 (5)，见 §4.6） |
| HighTableEscape §6：每张 HOD 小表上的 $\Phi\restriction Y\in\mathrm{OD}(V_\delta)$ | **绿**（有一处引用小补丁，见 §4.7、§5 Y-5） |
| HighTableEscape §5：最小失败序数 $\alpha$、$\operatorname{cf}^V\alpha=\omega$、HOD 基数性、$j(\alpha)=\alpha$ | **绿**（“最小 HOD 基数”措辞需精确，见 §4.8、§5 Y-8） |

---

## 1　精确命题与量词

### 1.1　NoMarkedBound

固定一对满足右秩函数篇高度要求的图 $d,e$，记
$$
\delta=\sup_{n<\omega}j^n(\operatorname{crit}(j)),\qquad
H=H(h)=\operatorname{ran}\rho_h,\qquad I=I_h=[h,H),
$$
以及
$$
D_x=\{A\subseteq h:d(x)\in e(A)\},\qquad
\Phi(x)=\rho_h(D_x)\quad(x\in I).
$$
`RightMap.md:11-29` 定义这些对象；`RightMap.md:23` 给出 $k\le d(x)<H(k)<L$ 与 $\Phi(x)\in I$。

**式 (1)**（`NoMarkedBound.md:9-17`）：
$$
\forall s\in I\ \exists N<\omega\ \forall x\in I\ \forall n\ge N\qquad
\Phi^n(x)\notin L_s,
\qquad L_s=C^+(s)\cap I. \tag{NB-1}
$$
量词读法：$N$ 可依赖 $s,\Phi$，**不依赖起点 $x$**；$L_s$ 是 $s$ 的下锥（允许任意有限低标记）。

**式 (2)**（`NoMarkedBound.md:26-31`）：
$$
\forall s\in I\ \forall x\in L_s\qquad
F(s,x,D_s)=D_x, \tag{NB-2}
$$
其中 $F$ 是一个**只用 $h,\delta$ 定义**（另以 $(s,x,D_s)$ 为输入参数）的部分函数，且
$$
D_x=\{A\subseteq h:d(x)\in e(A)\}.
$$
式 (2) 的证明在 §2；$F$ 的构造只用到 $h,\delta$、最小有限 $B\subset h$、位置 $\xi<\delta$ 及函数族
$f_{B,\xi}:h\to h$。

**结论**：若 $z_0=h$、$z_{n+1}=\Phi(z_n)$，则
$$
\mathfrak b=\omega
\tag{NB-3}
$$
（`NoMarkedBound.md:18-21`；$\mathfrak b$ 的定义见 `MarkedBounds.md:11`）。并且
$$
\forall s\in I\quad
\{n<\omega:u_n\in L_s\}\text{ 与 }\{n<\omega:w_n\in L_s\}\text{ 均有限}. \tag{NB-4}
$$

### 1.2　HighTableEscape

沿用 $H=H(h)$、$I=[h,H)$。令
$$
\mathcal G=\{\,g:h\to I:g\text{ 是 OD 函数}\,\}.
$$
对每张 $g\in\mathcal G$ 取第一个序数定义代码
$$
c=\operatorname{code}(\zeta,m,\vec a),
$$
使 $V_\zeta$ 按公式 $m$ 和有限序数参数 $\vec a$ 唯一定义 $g$（`HighTableEscape.md:9-13`）。所有 $c$ 及其解码计算有共同界 $T>R(h)+\omega$。

对 §1 的可用见证（在选 $d,e$ 前先加入高度要求），令
$$
W_c=\{A\subseteq h:d(c)\in e(A)\},
$$
并对 $i<h$ 定义解码函数 $f_i:h\to h$。式 (1)（`HighTableEscape.md:19-33`）为
$$
\boxed{\quad D_{g(i)}=(f_i)_*W_c\qquad(i<h).\quad} \tag{HT-1}
$$

**最终短表逃逸**（`HighTableEscape.md:43-50`）：
$$
\forall Y\in\mathrm{HOD}\ 
\Big(Y\subseteq I,\ |Y|^{\mathrm{HOD}}\le h\Big)
\ \exists N<\omega\
\forall n\ge N\qquad \Phi^n[I]\cap Y=\varnothing. \tag{HT-2}
$$
这里的 $N$ 可依赖 $Y$ 与两图，但对所有起点 $x\in I$ 一致。

**短表上的局部限制**（`HighTableEscape.md:71-86`）：
$$
\forall Y\in\mathrm{HOD}\ 
\Big(Y\subseteq I,\ |Y|^{\mathrm{HOD}}\le h\Big):
\qquad
\Phi\restriction Y\in\mathrm{OD}(V_\delta),\qquad
\exists Z\in\mathrm{HOD}\ 
\big(\Phi[Y]\subseteq Z\subseteq I,\ |Z|^{\mathrm{HOD}}\le h\big). \tag{HT-3}
$$

**最小失败序数**（`HighTableEscape.md:63-67`）：
令 $\mu=|P|^{\mathrm{HOD}}$。存在最小序数 $\alpha\le\mu$，使在 $\alpha$ 中有一条可数列不能被 HOD 中大小至多 $h$ 的序数集覆盖；该 $\alpha$ 是严格大于 $h$ 的 HOD 基数，且
$$
\operatorname{cf}^V\alpha=\omega,\qquad j(\alpha)=\alpha. \tag{HT-4}
$$

> 精确措辞说明：原文证明的是“**满足失败性质的最小序数** $\alpha$，且这个 $\alpha$ 是 $>h$ 的 HOD 基数”；它没有声称“$\alpha$ 是大于 $h$ 的最小 HOD 基数”。见 §4.8、§5 Y-8。本文不进入 $\operatorname{cf}^{\mathrm{HOD}}\alpha$ 的两个尚未解决分支。

---

## 2　逐条依赖清单（含是否用选择）

口径：表中“否”表示该步只使用 ZF（含 ZF(j) 中允许的 $j$），没有 AC、DC、未证明的可数并，也没有把 $\forall\xi\exists w$ 偷换成 $\exists w\forall\xi$。所有“取最小/首个”的选取都是序数的良序最小元或可定义集合的首次代码，不是从非空集合族中选取代表。

| 编号 | 结论/步骤 | 文件与行 | 直接依赖 | 是否用 AC/DC/可数并 |
|---|---|---|---|---|
| S-1 | $H(s),R(s),I_s$、$D_x$、$\Phi(x)$、$a(y)$ | `RightMap.md:11-29` | 比较秩、封闭性、$e$ 的求值 | 否 |
| S-2 | $H(k)$ 严格低于 $k$ 以上首个封闭序数；$a(d(x))=k$ | `RightMap.md:25`；补充论证见本报告 §3.A | $W_k\subseteq\mathcal P(\mathcal P(k))$、$k$ 对 $+\omega$ 的封闭性（`No-Berkeley.md:27-31`） | 否 |
| S-3 | 定理 O：$\theta_B(A)<c_B(\Phi[A])$ | `RightMap.md:44-59` | 比较秩保护、尾交、$d,e$ 共同限制 | 否 |
| S-4 | 定理 P：$y\in C_B(A)\Rightarrow\Phi(y)\in C_B(\Phi[A])$ | `RightMap.md:67-88` | 元组求值、$e(B)=d(B)$、$e(\xi)=d(\xi)$、引理 G | 否 |
| S-5 | 下界轨道：$z_i<z_{i+1}$、$z_i\in C(\Phi^m(x))$；全交为空 | `RightMap.md:111-124` | 定理 O/P、固定高度 $R$ 的基础图族、最小临界点论证 | 否 |
| S-6 | 两图共同限制 $d\restriction V_h=e\restriction V_h=s$、$d(h)=k<e(h)=L$、$k,L$ 封闭 | `AdaptiveCover.md:32,36-38` | 最小无界外移高度 $h$、合格图的定义 | 否（`AdaptiveCover §2` 的归谬已由侧翼 I 复核；本审计不重证） |
| S-7 | $s(a)<h$ 对 $a<h$；$h$ 对 $+\omega$ 封闭 | `AdaptiveCover.md:32`；`No-Berkeley.md:31` | 最小性与复合、Hartogs | 否 |
| S-8 | $C^+(u)$、$K(u)$；$C^+(u)\hookrightarrow h$ | `SeedClosure.md:13-29` | 有限低标记、$\widehat C_B$ 的序型 $<\delta$ | 否（编码是序数编码；位置取最小） |
| S-9 | $u_i,w_i\in C(u_n)$；$w_n\in C(u_{n+1})$ | `RightMap.md:91-108` | 定理 O/P、左投影、引理 G | 否 |
| S-10 | 固定参数 BH：每个 $D\in\mathcal W_h$ 与有限个固定参数定义的集合由固定图固定 | `FixedTests.md:9-21` | 反射、上游引理 3、尾固定性 | 否（“首个代码/最小标记”） |
| S-11 | 计数事实 $\Theta(Z)<\delta$（以及 $X_\alpha$ 的版本） | `FixedTests.md:43`；`FixedRanks.md:138-146` | 逐点固定图、预良序的商序号 | 否 |
| S-12 | 两个可用/种子引理：$\Phi[I]\subseteq P$、原递归各项在 $\mathcal W^\infty$ | `ConeEscape.md:33,70-80`；`RankCones.md:17-23,34-51` | 固定种子引理、整表稳定、乘积引理 | 否 |
| S-13 | $\mathfrak b$ 的定义与 $\mathfrak b=\omega$ 的序数论证 | `MarkedBounds.md:11-23`；`NoMarkedBound.md:18-21` | $P$ 有限有向、$z_{n+1}\in P$、式 (NB-1) | 否（取最小上界是序数最小） |
| S-14 | 低参数覆盖等价式 (5) | `MarkedBounds.md:88-95` | 反射、$h$ 封闭、HOD 内的递增枚举 | 否（HOD 内选择是 HOD-ZFC 定理） |
| S-15 | 第十四轮尾固定性：$\forall\alpha<\Gamma\exists N\forall i\ge N\ Q_i(\alpha)=\alpha$ | `work/01_Qi_audit.md:150-169`；`STATUS.md:81-84`；`04_审计/FixedHeightAudit.md:1-9` | $j(\Gamma)=\Gamma$、取值迭代 $Q_i=j^i(j\restriction V_\Gamma)$、尾序列最小反例 | 否 |
| S-16 | $Q_i$ 固定 $h$ 与 $\rho_h(D_s)$ 后，秩保护给出 $Q_i(D_s)=D_s$ | `NoMarkedBound.md:50,54`；`No-Berkeley.md:119-123` | 比较秩保护、$D_s\in\mathcal W_h$、$\Gamma$ 足够大 | 否（见 §3.D 的 $\Gamma$ 黄灯） |
| S-17 | HighTableEscape §1：$\mathcal G$ 是集合、首 OD 代码、$T$ | `HighTableEscape.md:9-13` | OD 的一阶可定义性、反射、替代 | 否 |
| S-18 | $W_c\in\mathcal W_h$、式 (HT-1) | `HighTableEscape.md:19-33` | 求值嵌入、定理 P §3 的同一求值公式、$d(c)<L$、$e(i)=d(i)$ | 否 |
| S-19 | $z$ 轨道最终避开 $Y^\downarrow$：式 (HT-2) | `HighTableEscape.md:39-51` | `RightMap §5`、$C^+$ 的传递性、$Y^\downarrow$ 的 HOD 大小界 | 否（`∀i` 的存在实例化，不汇成序列，见 §4.2） |
| S-20 | $u_n,w_n$ 的最终避开与 $\notin\mathrm{OD}(V_h)$ | `HighTableEscape.md:51,55`；`NoMarkedBound.md:60-65` | $z_i\in C(u_i)$、$z_{i+1}\in C(w_i)$、式 (5) | 否 |
| S-21 | 最小失败序数 $\alpha$、$\operatorname{cf}^V\alpha=\omega$、HOD 基数性、$j(\alpha)=\alpha$ | `HighTableEscape.md:63-67` | 式 (HT-2)、HOD 内编号、$\delta$ 的一阶定义 | 否（HOD 内双射是规范最小双射） |
| S-22 | 短表限制式 (HT-3) | `HighTableEscape.md:69-86` | 式 (HT-1)、$\Theta(X_r),\Theta(X_r^2)<\delta$、$J$ 的首差位置编码 | 否 |

> **选择核查结论**：S-1 至 S-22 **不出现在任何需要 AC/DC 的地方**。可能的误读有两处，均已在第 4 节解释为**不是**选择：
> 1. “对每个 $i$ 取一次 $n\ge i$ 的命中”（§4.2）：这是证明 $\forall i$ 的逐点存在实例化；即使要形式化，也可用序数良序取最小 $(n,x)$，不形成选择函数。
> 2. “取每个 $g$ 的首个代码”与“取最小 $B$”（§4.1、§4.3）：最小元属于序数的良序；对集合族 $\mathcal G$ 用替代收集代码集，不是从非空族选代表。

---

## 3　致命点 A–F 逐条核查

### 3.A　封闭序数定位：$a(d(s))=k$

**引文**（`RightMap.md:25-29`）：
> 记 $a(y)$ 为不大于 $y$ 的最大封闭序数，空时填零。封闭高度的极限仍封闭，且 $H(k)$ 严格低于 $k$ 以上首个封闭序数。因此
> $$a(d(x))=k\quad(x\in I_h).$$

**核查 1：$k$ 是封闭序数。** `AdaptiveCover.md:38` 明说 $k,L$ 封闭；`RightMap.md:5` 也以 "$k,L$ 封闭" 开头。闭包定义见 `No-Berkeley.md:27`：无限极限序数 $a$ 称为封闭，若没有任何 $\xi<a$ 的 $V_\xi$ 子集可满射到 $a$。

**核查 2：$(k,H(k))$ 内没有封闭序数（不只是 $k$ 上方“首个封闭”在 $H(k)$ 以上）。** 
设 $a$ 为 $k$ 以上首个封闭序数，假设反证 $H(k)\ge a$。$H(k)=\operatorname{ran}\rho_k$ 按项目定义是序数（`RightMap.md:11`；`No-Berkeley.md:117` 给出其图属于 $V_L$ 的相应论证）。$W_k\subseteq\mathcal P(\mathcal P(k))$：
- 每个 $D\in W_k$ 是 $k$ 上超滤子，$D\subseteq\mathcal P(k)$，故 $D\in\mathcal P(\mathcal P(k))$；
- $W_k\subseteq\mathcal P(\mathcal P(k))\in V_{k+3}$（$k$ 无限极限，$\operatorname{rank}(\mathcal P(\mathcal P(k)))=k+2$，属 $V_{k+3}$）。

若 $H(k)\ge a$，因 $H(k)$ 是 $\rho_k$ 的值域序数，对每个 $\beta<a<H(k)$ 都有 $D\in W_k$ 使 $\rho_k(D)=\beta$。于是 $\rho_k$ 在 $W_k$ 上给出到 $a$ 的满射——更精确地，$W_k\subseteq V_{k+3}$ 且 $k+3<a$（封闭 $a>k$ 蕴含 $k+\omega<a$，`No-Berkeley.md:31`）。这与 $a$ 封闭矛盾。故
$$
H(k)<a.
$$
**这一步不需要 AC，也不需要 $a$ 的正则性；只用“$W_k$ 在 $V$ 中有界秩、$a$ 封闭”。**

**核查 3：$d(s)<H(k)$。** 对 $s\in I_h$，`RightMap.md:23` 给出
$$
k\le d(s)<H(k)<L.
$$
于是 $d(s)\in[k,H(k))\subset[k,a)$；$k$ 本身封闭，$(k,d(s)]\subset(k,H(k))$ 内无封闭序数。所以 $a(d(s))=k$。**A 判绿。**

> 反向攻击已试：若让区间 $(k,d(s)]$ 含另一个封闭序数，需要 $d(s)\ge a>H(k)$，与 $d(s)<H(k)$ 矛盾。因此不存在“$a(d(s))>k$”的反例路径。
>
> 补充：上述 $H(k)<a$ 的极小论证在 `RightMap.md:25` 只作为断言出现，未逐字展开；建议把它作为一条引理补入（§5 Y-4）。这属于“补一行证明”，不是漏洞。

### 3.B　$d$ 与 $e$ 的一致域：$e(B)=d(B)$、$e(\xi)=d(\xi)$

**引文**（`AdaptiveCover.md:34-38`）：
> 所需结论是对每个充分大的高度要求，都有两张源域足够高的合格图 $d,e$，满足
> $$d\restriction V_h=e\restriction V_h=s,\qquad h<k=d(h)<L=e(h).$$
及 `AdaptiveCover.md:32` 的 $s(a)<h$ 对每个 $a<h$。

**核查：**
1. 这里的等号是**在整个 $V_h$ 上**的函数相等，不是只在 $\delta$ 以下或在某个低于 $h$ 的截段上相等。**注意 $V_h$ 包含每一个序数 $i<h$**（$\operatorname{rank}(i)=i<h$）。
2. 因此对 $i<h$：$i\in V_h$，故
   $$
   e(i)=d(i).
   $$
3. 对任意有限 $B\subset h$：因 $h$ 是极限基数，$\sup_{b\in B}(b+1)<h$（$B$ 的秩小于 $h$），故 $B\in V_h$，于是
   $$
   e(B)=d(B).
   $$
   **即使 $\max B$ 任意接近 $h$，$B$ 仍在 $V_h$ 中**；没有“只到某个 $\delta<h$ 的截段”的限制。
4. 对 $\xi<\delta$：$\xi<h$，故 $e(\xi)=d(\xi)$。
5. 唯一不能把 $h$ 本身放入的地方是 $h$：$d(h)=k\ne L=e(h)$。第 18 轮两篇均只对 $i<h$ 或 $B\subset h$（而非 $B\subseteq h$ 且含 $h$）使用等式；没有越界。

**判决：B 绿。** 
补充说明：若干早期轮（如 `TestChain.md` 的第 5 节）只写 $d\restriction\delta=e\restriction\delta$；第十八轮用的 **$V_h$ 全一致**来自 `AdaptiveCover.md:36`，是更强且已由项目采用的版本。若错误退化到“只到 $\delta$ 的截段”，致命点 E 会对所有 $i\in[\delta,h)$ 失败；本审计确认当前文本用的不是这个退化版本。

### 3.C　$e(f_{B,\xi})(d(s))=d(x)$ 与 $D_x=(f_{B,\xi})_*D_s$

先区分两个不同的对象，避免类型错误：

- $f=f_{B,\xi}$ 是定义在 $h$ 上、取值 $<h$ 的函数（`NoMarkedBound.md:33`）。
- 我们用的不是 $f(s)$（$s\in I$，$s\ge h$，不在 $f$ 的域 $h$ 中），而是 $e(f)$ 在 $d(s)$ 处的值。$e(f)$ 由初等性是关于 $e(h)=L$ 的函数：
  $$
  e(f):e(h)=L\longrightarrow L.
  $$
  $d(s)<H(k)<L$，故 $e(f)(d(s))$ 有定义。
- 一般地，$e(f)$ 不是把 $f$ 的点像集合逐个搬到 $e``h$ 上；由于 $e(h)=L$ 且 $e``h\ne L$，$e(f)$ 在 $d(s)$ 这样不在 $e``h$ 的输入处也可以有值。这个值由 $f$ 的定义公式经 $e$ 变换后计算。

**逐步核查：**
1. $f$ 的定义（`NoMarkedBound.md:33`）：输入 $i$，令 $r=a(i)$；若 $r>\delta$、$B\subset r$、$i\in I_r$，在高度 $R(r)$ 按第 2 节公式计算 $\widehat C^{\,r}_B(\{i\})$ 并输出第 $\xi$ 项，否则输出 $0$。
2. $e(f)$ 的定义是同一公式的 $e$ 变换：参数 $h\to L$、$\delta\to\delta$、$B\to e(B)=d(B)$、$\xi\to e(\xi)=d(\xi)$；对输入 $d(s)$ 计算 $r=a(d(s))$。由 A，$a(d(s))=k$。$k>\delta$，$d(B)\subset k$，$d(s)\in I_k$（因为 $k\le d(s)<H(k)$）。
3. 于是 $e(f)(d(s))$ 是在高度 $R(k)$ 计算
   $$
   \widehat C^{\,k}_{d(B)}(\{d(s)\})
   $$
   的第 $d(\xi)$ 项。
4. 由 $d$ 的初等性（$d$ 固定 $h$ 的像为 $k$，且 $B,\xi$ 是 $h$ 以下的对象）：
   $$
   d(\widehat C^{\,h}_B(\{s\}))
   =\widehat C^{\,k}_{d(B)}(\{d(s)\}).
   $$
   $x$ 是左边集合的第 $\xi$ 项（`NoMarkedBound.md:33` 中 $\xi$ 的定义），故右边第 $d(\xi)$ 项是 $d(x)$。因此
   $$
   e(f)(d(s))=d(x).
   $$
   这一步不需要 $e(f)=d(f)$（一般也不成立）；$d$ 的初等性用于搬 $\widehat C$ 和 $B,\xi$，$e$ 的初等性用于把 $f$ 的定义式搬到 $L$ 上的函数。
5. **推前**：
   $$
   (f)_*D_s=\{A\subseteq h:f^{-1}(A)\in D_s\}.
   $$
   由 $D_s$ 的定义与 $e$ 的初等性（$f,h,A$ 均在 $h$ 以下的足够秩中）：
   $$
   f^{-1}(A)\in D_s
   \iff d(s)\in e(f^{-1}(A))
   \iff e(f)(d(s))\in e(A)
   \iff d(x)\in e(A).
   $$
   故 $(f)_*D_s=D_x$。最后一步用 $e(f^{-1}(A))=e(f)^{-1}(e(A))$（$e$ 对逆像初等）。所有对象都在 $V_L$ 内（$d(s),d(x)<H(k)<L$），计算由 `RightMap.md:16` 的高度余量（$R(k)+\omega\cdot3<L$）保证绝对。

**判决：C 绿。** 没有用 AC；没有把 $\forall x\exists f$ 与 $\exists f\forall x$ 交换。这里 $f$ 依赖 $x$ 的 $B,\xi$，但式 (NB-2) 的 $F$ 把这一选择内化为可定义的最小 $(B,\xi)$，因此 $F$ 自身只用 $h,\delta$。

### 3.D　$Q_i$ 固定 $D_s$ 的秩条件

**问题原文**（任务书要求）：$D_s\subseteq\mathcal P(h)$ 不是序数，其秩约 $h+2$ 或 $h+3$；第十四轮尾固定性（$j(\Gamma)=\Gamma$ 且 $\Gamma>h+\omega$）是否保证对充分大的 $i$，同一张 $Q_i$ 确实逐点固定集合 $D_s$（而不仅是序数），并固定整个递归？

**逐条核查：**

1. **不要尝试用元素逐点固定 $D_s$。** $D_s$ 是 $h$ 的子集族；一般没有理由让一个 $V_\Gamma$ 自图逐点固定它的每个元素。文本实际用的是**比较秩保护**，不是逐点：`NoMarkedBound.md:50` 明确写“先反射刚才的一个定义，再取充分晚的 $Q_i$ 固定反射高度、$s,h,\delta,\rho_h(D_s)$。秩保护给 $Q_i(D_s)=D_s$”。
2. **秩保护的正确前提。** `No-Berkeley.md:119-123` 的引理 3 形如：若 $r:V_L\to V_L$ 初等、$r(k)=k$、$D\in\mathcal W_k$，则
   $$
   r(D)\ne D\Longrightarrow \rho(D)<r(\rho(D)).
   $$
   故若 $Q_i$ 是足够高秩段的自图，$Q_i(h)=h$，且 $Q_i(\rho_h(D_s))=\rho_h(D_s)$，则 $Q_i(D_s)=D_s$。这里 $D_s\in\mathcal W_h$：$s\in I$，故 $d(s)\in[k,H(k))\subset L$，求值嵌入给出 $h^h/D_s$ 良序，正是 $\mathcal W_h$ 的定义。
3. **$\Gamma$ 需多大。** $\rho_h(D_s)<H(h)$。$H(h)$ 不必 $\le h+\omega$；实际上 $H(h)$ 是全部 $\rho_h$-秩的值域序数，可能远大于 $h+\omega$。因此：
   - 若只取 $\Gamma>h+\omega$，则 $Q_i$ 的尾固定性只保证固定 $\Gamma$ 以下的序数；$\rho_h(D_s)$ 可能 $\ge\Gamma$，无法保证固定。
   - 必须取一个 $j$-不动点 $\Gamma$ 高于有限个参数：$\Gamma>\max\{H(h),R(h),\text{反射高度},h,\delta,\rho_h(D_s)\}$（并留出计算余量）；这样的 $j$-不动点无界存在（从任意 $\theta$ 取 $\sup_{n<\omega}j^n(\theta+\omega)$ 即可）。
   - 然后由第十四轮尾固定性，对每个有限列表中的序数同时取足够大的 $i$，$Q_i$ 固定它们。于是 $Q_i(h)=h$、$Q_i(\rho_h(D_s))=\rho_h(D_s)$，秩保护给出 $Q_i(D_s)=D_s$。
4. **固定整个递归。** 给定 $h,\delta,D_s$，递归
   $$
   x_0=h,\qquad W_n=F(s,x_n,D_s),\qquad x_{n+1}=\rho_h(W_n)
   $$
   是一阶可定义的（选择最小 $(B,\xi)$ 用序数编码）；$Q_i$ 固定 $h,\delta,D_s$ 后由初等性固定这个递归的唯一解（序列），继而在每个 $n$ 固定 $D_{x_n}$。这里固定“序列”也只需 $Q_i$ 固定定义参数，不需要把序列的每个元素逐个当作序数处理。
5. **备选证明（FixPar）的无选择核查。** `NoMarkedBound.md:50` 还引 `FixedTests §1` 的 BH：给有限个可固定参数（$h,\delta$ 为序数，$D_s$ 由 BH(3) 因 $D_s\in\mathcal W_h$ 可固定；$s$ 为序数），定义出的序列由 BH(2) 固定。BH 的证明只用有限公式反射与唯一性；首个代码/标记是序数最小，无 AC。因此备选路线也不依赖选择。
6. **为什么这不构成实质漏洞。** 所有需要固定的序数参数都是集合（有限个），$j$-不动 $\Gamma$ 可以取在它们之上；“充分晚且足够高”正是这个意思。问题仅是**文本没有把 $\Gamma$ 的下界展开写**，而任务书/`STATUS.md:81-84` 的泛泛条件 $\Gamma>h+\omega$ 字面上不够。

**判决：D 为黄灯（前提未明说的可修补缺口），不是红灯。** 
建议把 `NoMarkedBound.md:50,54` 的“充分晚的 $Q_i$”补成：先取 $j$-不动 $\Gamma>H(h)+\omega$（并高于反射高度），再取充分晚的 $i$。

### 3.E　HighTableEscape §1–2：$e(i)=d(i)$ 与 $e(f_i)(d(c))$

**引文**（`HighTableEscape.md:19-31`）：
> 因为 $d(c)<L$，求值嵌入保证 $W_c\in\mathcal W_h$。...
> 对每个 $i<h$ 定义函数 $f_i:h\to h$。...
> 由 $e(i)=d(i)$，且 $d(g(i))<H(k)<L$，
> $$e(f_i)(d(c))=d(g)(d(i))=d(g(i)).$$
> 从而
> $$D_{g(i)}=(f_i)_*W_c\qquad(i<h).\tag{1}$$

**核查：**
1. **$e(i)=d(i)$ 对每个 $i<h$ 成立**：由 §3.B，$d\restriction V_h=e\restriction V_h$ 且 $i<h\Rightarrow i\in V_h$。任务书所担心的“只到低于 $h$ 的截段”不适用于 `AdaptiveCover.md:36` 的 $V_h$-全一致。
2. **$d(c)<L$**：$c<T$，$L>d(T)+\omega$（`HighTableEscape.md:15`），故 $d(c)<d(T)<L$。
3. **$e(f_i)$ 的求值**：$f_i:h\to h$ 的定义是：输入 $b<h$ 解码为 $(\zeta,m,\vec a)$，在相应 $V_\zeta$ 中做唯一性检验，若唯一对象的 $i$ 处值为 $<h$ 的序数则输出，否则 0（`HighTableEscape.md:25`）。$e(f_i)$ 是 $e$ 搬后的定义：域 $L$，参数 $e(h)=L$、$e(i)=d(i)$、$h$-界变成 $L$。对输入 $d(c)$，由 $d$ 的初等性，$d(c)$ 是 $d(\zeta),m,d(\vec a)$ 的代码，$V_{d(\zeta)}$ 中由该公式唯一给出的是 $d(g)$。$e(f_i)$ 的解码/检验在 $V_{d(\zeta)}$ 中绝对，且 $d(g)(d(i))=d(g(i))<H(k)<L$。故等式成立。
4. **为何用 $d$ 而非 $e$ 搬代码参数**：$c$ 的代码参数 $\zeta,\vec a$ 可能 $\ge h$（$c<T$ 且 $T>h$）。对这类参数不能假定 $e(\vec a)=d(\vec a)$；$d\restriction V_h=e\restriction V_h$ 只对 $h$ 以下成立。文本明确说“沿 $d$ 搬运原代码的满足断言”，这是**正确而且必要**的；$e(f_i)$ 的公式不需要 $e(\vec a)$，它从输入 $d(c)$ 自行解码出 $d(\vec a)$。因此不存在“在 $e$ 的搬运中误用了 $e(\vec a)$”的漏洞。
5. **$f_i$ 只依赖 $h,i$ 及编码约定**：代码的输入 $b$ 是变量，不把 $c$ 放进参数；这保证 $e(f_i)$ 对 $d(c)$ 的求值不依赖 $d,e$ 的额外信息。这个结构是式 (1) 的关键，复核成立。
6. **推前**：与 §3.C 相同：
   $$
   \{A\subseteq h:f_i^{-1}(A)\in W_c\}
   =\{A:d(c)\in e(f_i^{-1}(A))\}
   =\{A:d(g(i))\in e(A)\}
   =D_{g(i)}.
   $$

**判决：E 绿。** 唯一需要补充的是：$e(f_i)$ 不是 $d$ 或 $e$ 搬运 $g$ 的结果，而是 $f_i$ 的 $e$-像；它使用 $d(c)$ 的解码（$d$ 的初等性）和 $e(i)=d(i)$。文本的“沿 d 搬运原代码”已把这层写对。

### 3.F　满足关系反射与 $V_{d(\zeta)}$ 的绝对性

**引文**（`HighTableEscape.md:25`）：
> 这是沿 $d$ 搬运原代码的满足断言，且 $d(\zeta)<L$，在 $e$ 的靶内也能绝对复算。

**核查：**
1. $d(\zeta)<d(T)$（因 $\zeta<T$ 且 $d$ 严格递增）且 $d(T)<L$（`HighTableEscape.md:15` 的 $L>d(T)+\omega$）。故 $d(\zeta)<L$。
2. $L=e(h)$ 是封闭序数（`AdaptiveCover.md:38`；由 $h$ 封闭在初等像下保持）。因此对 $d(\zeta)<L$，有
   $$
   d(\zeta)+\omega<L
   $$
   （`No-Berkeley.md:31` 的封闭 $\Rightarrow$ 对 $\xi<a$ 有 $\xi+\omega<a$）。
3. 对集合结构 $V_{d(\zeta)}$，其满足关系 $\operatorname{Sat}(V_{d(\zeta)})$ 的构造只需在 $d(\zeta)+\omega$ 以下的秩层中做公式递归，故它是 $V_L$ 的元素。$V_L$ 传递，$V$ 与 $V_L$ 对 $V_{d(\zeta)}$ 的满足关系计算一致（对集合结构 $V_{d(\zeta)}$ 的真值定义是绝对的，不需 $V_L$ 满足完整的 ZF）。
4. 因此“$V_{d(\zeta)}\models$ 公式 $m$ 在参数 $d(\vec a)$ 下唯一给出对象”这一事实，在 $V_L$、在 $e$ 的靶中、在外部 $V$ 中三者一致；唯一对象为 $d(g)$。没有因 $V_{d(\zeta)}$ 的真值在 $V_L$ 与 $V$ 之间出现偏差的风险。
5. 反例排查：若试图让 $d(\zeta)$ 接近 $L$ 而不留 $\omega$ 余量，可能会有 $d(\zeta)+\omega\ge L$；但 $L$ 的封闭性和 $d(\zeta)<L$ 已经排除了这种情况。故不是漏洞。

**判决：F 绿。**

---

## 4　其余指定核查

### 4.1　仅用四参数 $(s,h,\delta,D_s)$ 的递归与外部标记无关

`NoMarkedBound.md:44-48` 的递归为
$$
x_0=h,\qquad W_n=F(s,x_n,D_s),\qquad x_{n+1}=\rho_h(W_n).
$$
逐项检查：
- $F$ 的定义（`NoMarkedBound.md:26-40`）只使用 $h,\delta$ 以及输入 $s,x,D_s$；它**不**以 $d,e$、任何特定标记序列或见证为参数。
- 每步的 $W_n$ 只用**同一个** $D_s$，不用 $D_{z_n}$；这正是式 (2) 的内容。
- 取最小 $B$ 和位置 $\xi$ 由 $s,x,h,\delta$ 通过序数编码唯一确定（§4.3 检查最小 $B$ 无选择）。
- 总化时在无效输入填固定主超滤子（`NoMarkedBound.md:48`）；固定一个主超滤子不需要选择（例如集中在 $0$ 的主超滤子，$h>\delta>\omega$）。普通 $\omega$-递归由 ZF 的递归定理得到；不需要 DC，因为每一步的函数值唯一。
- 在假设 $\forall n\ z_n\in L_s$ 下，外部的归纳给出 $x_n=z_n$、$W_n=D_{z_n}$（归纳用 $F(s,z_n,D_s)=D_z$ 与 $x_{n+1}=\rho_h(D_{z_n})=\Phi(z_n)$）；无效分支从未用到。

**判决：绿。** 没有把外部标记序列藏进 $F$；“最小 $B$”是序数编码最小，不是选择。

### 4.2　式 (1) 中 $N$ 对所有起点的统一，及 $z_i\in C(\Phi^n(x))$

`NoMarkedBound.md:56` 的证明是：
- 假设 $\forall n\ z_n\in L_s$ 导出矛盾后，取第一个 $z_N\notin L_s$（$N$ 由 $\omega$ 的最小性得到）。
- 对任意 $x\in I$、$n\ge N$，`RightMap.md:116-118` 给出
  $$
  z_N\in C(\Phi^n(x)).
  $$
  这是 `RightMap §5` 的下界轨道性质（$z_i\le\Phi^i(x)$，$z_i\in C(\Phi^i(x))$，并对 $m\ge i$ 有 $z_i\in C(\Phi^m(x))$）。
- 若 $\Phi^n(x)\in L_s=C^+(s)\cap I$，则 $\Phi^n(x)\in C^+(s)$。由 $C^+$ 的传递性（`SeedClosure.md:23` 的有限标记取并）：
  $$
  C^+(\Phi^n(x))\subseteq C^+(s).
  $$
  于是 $z_N\in C(\Phi^n(x))\subseteq C^+(\Phi^n(x))\subseteq C^+(s)$；又 $z_N\in I$，故 $z_N\in L_s$，与 $z_N\notin L_s$ 矛盾。
- 因此同一个 $N$（只依赖 $s$ 与对图，也就是 $\Phi$）对所有 $x\in I$ 与所有 $n\ge N$ 有效。

**判定：绿。** 量词是 $\forall s\exists N\forall x\forall n$，其中 $N$ 由 $s$ 和 $\Phi$ 决定；在这里没有把 $\forall x\exists N$ 偷换成 $\exists N\forall x$，因为 $N$ 的选择使用了**同一个下界轨道 $z_N$**，不是分别对 $x$ 取 $N_x$。

> 关于 HighTableEscape §3 的同样统一性：那里设若任意晚 $n$ 都有 $x\in I$ 使 $\Phi^n(x)\in Y$，对每个 $i$ 取 $n\ge i$ 及相应 $x$（这是对 $\forall i$ 的逐点存在实例化；为了完全形式化可取最小 $(n,x)$，无需 AC）。由 `RightMap §5` 得 $z_i\in C(\Phi^n(x))$；$z_i\in I$ 且 $\Phi^n(x)\in C^+(y)$（某个 $y\in Y$）给出 $z_i\in Y^\downarrow$。故整条 $\vec z$ 落入 $Y^\downarrow$。若 $Y^\downarrow$ 能被一张 OD 满射表 $g$ 覆盖，则前面已证明的“整条 $z$ 若落入 $\operatorname{ran}g$ 便违反 `RightMap §5`”给出矛盾。因此 $\exists N\forall n\ge N\ \Phi^n[I]\cap Y=\varnothing$。这正是 (HT-2) 的 $N$ 对所有起点一致的原因。**关键依赖 `RightMap §5` 的 $z_i\in C(\Phi^n(x))$ 与 $C^+$ 传递性，二者均成立。**

### 4.3　HighTableEscape §1：$\mathcal G$ 是集合、首 OD 代码、$T$

1. **$\mathcal G$ 是集合**：$I$ 是集合，${}^h I$ 是集合。$g:h\to I$ 是 OD 函数当且仅当存在反射高度 $\zeta$、公式码 $m$ 和有限序数元组 $\vec a$，使 $V_\zeta$ 按 $m,\vec a$ 唯一定义 $g$。这个“OD”谓词可由一阶公式表达（$V_\zeta$ 的满足关系是集合上的递归定义），因此 $\mathcal G$ 可由分离从 ${}^h I$ 中分出。**这不使用类真值谓词。**
2. **每张表取首个代码**：所有代码 $(\zeta,m,\vec a)$ 可编码为 ordinals；每个 $g\in\mathcal G$ 至少有一个代码，取序数最小的那个。对集合 $\mathcal G$ 使用替代，代码集合和有限序数参数集合均为集合；其上确界 $T_0$ 是序数。取 $T>T_0,R(h)+\omega$ 即可。此处不是“从每个 $g$ 的代码集合中选一个代表”的 AC，因为代码集是 well-ordered 的序数子集，每个非空集合有唯一最小元。
3. **$T$ 的共同界**：每个代码的 $\zeta\le c$（采用“分量不大于代码”的编码约定，`HighTableEscape.md:13`），解码计算的秩约 $\zeta+\omega$，故取 $T$ 高于所有 $\zeta+\omega$ 及 $R(h)+\omega$ 即可。所有解码计算都在 $V_T$ 中可算。
4. **每项属于 HOD**：$g$ 是序数到序数的函数，且 OD；其传递闭包全由序数和序数对组成，因而全为 OD，故 $g\in\mathrm{HOD}$。这不需要选择。
5. **$W_c\in\mathcal W_h$**：$d(c)<L$（$c<T$，$L>d(T)+\omega$）。对 $A,B\subseteq h$ 与 $f,g:h\to h$，若 $\{i:f(i)<g(i)\}\in W_c$，则 $d(c)\in e(\{i:f(i)<g(i)\})=\{\alpha<L:e(f)(\alpha)<e(g)(\alpha)\}$，故 $e(f)(d(c))<e(g)(d(c))$。映射 $[f]_{W_c}\mapsto e(f)(d(c))$ 保序嵌入 $L$，所以 $h^h/W_c$ 良序，$W_c\in\mathcal W_h$。不需要 $W_c$ 含全部尾段。

**判决：绿。** 唯一说明：$\mathcal G$ 集合性的“OD 一阶可定义”没有在原文展开，属于一句概念补充（§5 Y-2），但不是缺口。

### 4.4　$Q_i$ 固定 $g,W_c,h,\delta$ 的秩边界（高源 §3）

`HighTableEscape.md:37` 说“一张充分晚且足够高的 $Q_i$ 固定 $g,W_c,h,\delta$ 及这个递归”。逐项拆开：

1. **固定 $h,\delta$**：$h,\delta<\Gamma$（若 $\Gamma$ 足够大）；尾固定性给充分晚的 $Q_i$ 固定它们。
2. **固定 $W_c$**：$W_c\in\mathcal W_h$；令 $r=\rho_h(W_c)<H(h)$。$Q_i$ 固定 $h$ 与 $r$（要求 $r<\Gamma$），由秩保护得 $Q_i(W_c)=W_c$。**这里不能只取 $\Gamma>h+\omega$**；$r$ 可能大于 $h+\omega$。若只取 $\Gamma>h+\omega$，$Q_i$ 未必固定 $r$，论证断开。
3. **固定 $g$**：取 $g$ 的首个代码 $c=\operatorname{code}(\zeta,m,\vec a)<T$。若 $\Gamma>T$，尾固定性给充分晚的 $Q_i$ 固定 $\zeta,m,\vec a$ 和 $V_\zeta$ 的满足计算所需参数（取 $\Gamma>T+\omega$ 更保险），由 $V_\zeta$ 中唯一定义的对象可得 $Q_i(g)=g$。**不需要**按 $g$ 的秩（$\approx H(h)+3$）来固定；但若要按“$g\in V_\Gamma$”处理，$\Gamma>T>R(h)>H(h)$ 也自动满足。两种路线都需要 $\Gamma$ 高于 $T,H(h)$，而不是仅 $h+\omega$。
4. **固定递归**：递归只用 $g,W_c,h,\delta$（式 (1)）；这些件被固定后，递归的唯一解被 $Q_i$ 固定；同时也要 $\Gamma$ 高于所用函数图的秩，取 $\Gamma>T+\omega$ 即可。
5. **是否存在这样的 $j$-不动 $\Gamma$**：存在。对任意 $\theta$，令 $\Gamma=\sup_{n<\omega}j^n(\theta+\omega)$，则 $j(\Gamma)=\Gamma$ 且 $\Gamma>\theta$；可取 $\theta>T,H(h),R(h)$。第十四轮尾固定性对任意 $j$-不动 $\Gamma$ 成立（`work/01_Qi_audit.md:150-169`；`STATUS.md:81-84`）。**与 `RightMap §5` 兼容**：`RightMap §5` 的反证不要求固定 $\Gamma$；只要求 $Q_i$ 是足够高秩段的初等自图，$j$-不动 $\Gamma$ 的此类图满足。
6. **结论**：需要的是“取 $\Gamma$ 高于所有被固定对象的参数和前像的秩”，原文的“足够高”包含此意；但字面只写“充分晚且足够高”而不写 $\Gamma>T+\omega$ 会给审阅和后续引用留口。**黄灯**（见 §5 Y-1），不是红灯。

### 4.5　$Y^\downarrow$ 在 HOD 中大小至多 $h$

定义（`HighTableEscape.md:39-43`）：
$$
Y^\downarrow=\bigcup_{y\in Y}\big(C^+(y)\cap I\big).
$$
核查：
1. 对每个 $y\in I$，`SeedClosure.md:25` 给出 $C^+(y)$ 可单射到 $h$：用序数配对给有限 $B\subset h$ 编码，对每个点取最小编码，再附上该点在相应 $\widehat C_B$ 中的位置；整个单射由 $h,\delta,y$ 定义（`SeedClosure.md:29`），不依赖 $d,e$，也不依赖选择。故在 HOD 中 $|C^+(y)|^{\mathrm{HOD}}\le h$。
2. $Y\in\mathrm{HOD}$，且 $|Y|^{\mathrm{HOD}}\le h$；映射 $y\mapsto C^+(y)$ 由 $h,\delta,y$ 定义（$h$ 是 $\delta$ 的一阶定义高度），故在 HOD 中可定义；HOD 满足 ZFC，于是
   $$
   |Y^\downarrow|^{\mathrm{HOD}}
   \le |Y|^{\mathrm{HOD}}\cdot h
   \le h\cdot h=h.
   $$
3. 每个 $C^+(y)$ 是 OD 的 $h$-以下序数集；$Y$ 是 OD（HOD 元素），故 $Y^\downarrow$ 是 OD 序数集，属于 HOD。$Y^\downarrow\subseteq I$ 由定义中取 $\cap I$ 保证。
4. 这里需要 $Y$ 是 HOD 元素（$Y\in\mathrm{HOD}$），原文的量词正是如此；没有把任意外部 $Y$ 当作 HOD 集合。

**判决：绿。** 没有使用 V 的选择公理；HOD 内的 $h\times h=h$ 是 HOD 的 ZFC 定理。

### 4.6　真实秩历史 $\notin\mathrm{OD}(V_h)$

`HighTableEscape.md:51,55` 的路线：
1. 先由 `RightMap §5` 和定理 P 得到
   $$
   z_n\in C(u_n),\qquad z_{n+1}\in C(w_n)\quad(n<\omega).
   $$
   证明（重述）：$z_0=h\in C(u_0)$（$h$ 被所有基础图固定）；若 $z_n\in C(u_n)$，则定理 P 给 $z_{n+1}\in C(\Phi(u_n))=C(w_n)$；又 $w_n\in C(u_{n+1})$（`RightMap.md:93`），故 $C(w_n)\subseteq C(u_{n+1})$，归纳得 $z_{n+1}\in C(u_{n+1})$。
2. 对任一 HOD 小集 $Y\subseteq I$，若 $u_n\in Y$，则 $z_n\in C(u_n)\subseteq C^+(u_n)$，故 $z_n\in Y^\downarrow$（因 $u_n\in Y$）。由 (HT-2) 对 $Y^\downarrow$（也是 HOD 小集）得充分大的 $n$ 有 $z_n\notin Y^\downarrow$，因此只有有限多个 $n$ 满足 $u_n\in Y$。
3. 若 $w_n\in Y$，同理 $z_{n+1}\in C(w_n)\subseteq C^+(w_n)$，故 $z_{n+1}\in Y^\downarrow$；由 (HT-2) 只有有限多个 $n$。
4. 因此 $u_n,w_n$ 两条序数列都不能被任何 HOD 小集覆盖；由 `MarkedBounds.md:88-95` 的低参数覆盖等价式 (5)：
   $$
   f\in\mathrm{OD}(V_h)
   \iff \exists Y\in\mathrm{HOD}\ (Y\subseteq P,\ \operatorname{otp}Y<h,\ \operatorname{ran}f\subseteq Y),
   $$
   取逆否：若 $f\in\mathrm{OD}(V_h)$，则存在 HOD 的 $Y$（序型 $<h\subseteq\le h$）覆盖 $\operatorname{ran}f$，与小集无法覆盖矛盾。故 $u_n,w_n,z_{n+1}$ 各列都不属于 $\mathrm{OD}(V_h)$。
5. “后两列不依赖 $b_0$ 的选择”：只需 $b_0$ 产生原递归；上述 $z_i\in C(u_i)$、$z_{i+1}\in C(w_i)$ 的归纳只用原递归等式，不依赖 $b_0$ 的具体值。成立。

**判决：绿。** 这里没有把“小集大小 $\le h$”与“短表序型 $<h$”混用：前者用于 (HT-2) 排除覆盖，后者用于等价式 (5) 的方向（短 $\Rightarrow$ 小）。

### 4.7　每张 HOD 小表上的 $\Phi\restriction Y\in\mathrm{OD}(V_\delta)$

`HighTableEscape.md:69-86` 的证明链：
1. 对非空 $Y\subseteq I$（$Y\in\mathrm{HOD}$，$|Y|^{\mathrm{HOD}}\le h$），取一张 OD 满射表 $g:h\to I$ 使 $Y\subseteq\operatorname{ran}g$（或 $g:h\to Y$）。$g$ 取 §1 的首代码 $c<T$。
2. $W_c$ 由 (HT-1)；记 $r=\rho_h(W_c)$，$X_r=\{W\in\mathcal W_h:\rho_h(W)=r\}$。对 $W\in X_r$ 与 $i<h$，令
   $$
   p_W(i)=\rho_h((f_i)_*W).
   $$
   $(f_i)_*W\in\mathcal W_h$：因为 $h^h/(f_i)_*W$ 经 $[q]\mapsto[q\circ f_i]_W$ 保序嵌入 $h^h/W$，后者良序（`HighTableEscape.md:82` 的“推前仍有商良序”）。故 $p_W(i)$ 有定义。
3. `FixedRanks.md:138-146` 给出 $\Theta(X_r)<\delta$；同型（或 `FixedTests.md:43` 计数文字）给出 $\Theta(X_r^2)<\delta$。**引用小补丁**：`FixedTests.md:43` 的“由这些集合经有限乘积、有限次幂集”字面上未必直接说 $X_r$；但同行的备选“直接取充分晚且高度足够的 $Q_j$，固定 $h,r$，因而逐点固定 $X_r$……”给出了自足的证明：$Q_j$ 固定 $h,r$ 后，秩保护逐点固定每个 $W\in X_r$，从而逐点固定 $X_r^2$，任何在其幂集上给出长度至少为临界点的预良序会固定临界点，矛盾。故 $\Theta(X_r),\Theta(X_r^2)<\delta$ 成立。
4. $Z_i=\{p_W(i):W\in X_r\}$ 是 $X_r$ 的满射像，故
   $$
   \operatorname{otp}Z_i<\Theta(X_r)<\delta.
   $$
   $Z_i$ 是 OD 序数集：$X_r$ 由 $h,r$（及 $\delta$）定义，$f_i,p_W$ 的定义只依赖 $h,i$ 与序数参数；$r$ 是序数参数，允许在 OD 定义中使用。
5. 对不同的 $p_W,p_{W'}$ 取首个差异位置，组成
   $$
   J=\{i<h:\exists W,W'\in X_r\ \text{使 }i\text{ 是 }p_W,p_{W'}\text{ 的首个差异}\}.
   $$
   $J$ 是 $X_r^2$ 的部分满射像，故 $\operatorname{otp}J<\Theta(X_r^2)<\delta$。
6. 令 $j_0<j_1<\cdots<j_{\nu-1}$ 为 $J$ 的递增枚举，其中 $\nu=\operatorname{otp}J<\delta$。对每个 $j\in J$，记录 $p_{W_c}(j)$ 在 $Z_j$（按序数递增）中的位置 $\rho_j$。因为每个 $Z_j$ 的序型 $<\Theta(X_r)<\delta$，每个 $\rho_j<\delta$。又 $\nu<\delta$，取
   $$
   \eta=\max\{\Theta(X_r),\Theta(X_r^2)\}<\delta,
   $$
   则序列 $\langle \rho_{j_\xi}:\xi<\nu\rangle$ 是长度、值都 $<\eta$ 的序数列；由 ZF 的秩计算，它属于 $V_\eta\subseteq V_\delta$。
7. **这些位置唯一确定 $p_{W_c}$**：若 $W'\in X_r$ 且 $p_{W'}$ 与 $p_{W_c}$ 在 $J$ 上处处相同，则它们任意不同处的首个差异位置会属于 $J$，在那点值不同，矛盾。故在 $\{p_W:W\in X_r\}$ 中至多有一个函数与这些记录相容；$W'=W_c$ 的实现保证存在。于是由“在 OD 集 $J$ 上的位置序列”可定义 $p_{W_c}$ 为 $h$ 上函数。
8. **由 (HT-1) 得到 $\Phi\restriction Y$**：对 $y\in Y$，取最小的 $i< h$ 使 $g(i)=y$（若 $Y$ 用 $g$ 的满射表）；则
   $$
   \Phi(y)=\Phi(g(i))=\rho_h(D_{g(i)})=\rho_h((f_i)_*W_c)=p_{W_c}(i).
   $$
   因此 $p_{W_c}$ 加上 $g$（$g$ 是 OD）决定 $\Phi\restriction Y$。$p_{W_c}$ 由 $V_\delta$ 参数（位置序列）、$h,r,\delta$ 等序数参数和 $X_r$ 的定义确定。所以
   $$
   \Phi\restriction Y\in\mathrm{OD}(V_\delta).
   $$
   这里 $\mathrm{OD}(V_\delta)$ 的许可含任意有限个序数参数（含 $r,h,\delta$）以及有限个 $V_\delta$ 参数（位置序列），与 `SeparatorLimits.md:60` 的定义一致。
9. **覆盖集 $Z$**：对 $i<\beta$（$\beta=|Y|^{\mathrm{HOD}}\le h$，无限；有限情形直接取 $h$）令 $Z=\bigcup_{i<\beta} Z_i\cap I$。在 HOD 中，每个 $Z_i$ 的序型 $<\delta<h$，故
   $$
   |Z|^{\mathrm{HOD}}\le \beta\cdot\delta=\max(\beta,\delta)\le h.
   $$
   且 $\Phi[Y]\subseteq Z$ 由 8。$Z\in\mathrm{HOD}$：$Z_i$ 由 $h,r,\delta,i$ 一致 OD 定义，$h,r,\delta$ 是序数，故 $Z$ 是 OD 序数集，属于 HOD。这给出 (HT-3) 的第二项。

**判决：绿**（引用有 §5 Y-5 的小补丁）。

### 4.8　最小失败序数 $\alpha$ 的精确结论

按 `HighTableEscape.md:61-67`，令 $\mu=|P|^{\mathrm{HOD}}$，用 HOD 中的双射把 §4 的序列编号到 $\mu$。定义
$$
\alpha=\min\{\gamma\le\mu:\exists f:\omega\to\gamma
\text{ 不能被某个 }Y\in\mathrm{HOD},\ |Y|^{\mathrm{HOD}}\le h
\text{ 覆盖}\}.
$$
存在性：$\gamma=\mu$ 有由 $z_{n+1}$ 经 HOD 双射得到的序列。最小序数存在。

核查：
1. **$\alpha>h$**：若 $\alpha\le h$，则 $\alpha$（作为序数集）是 HOD 中大小 $|\alpha|^{\mathrm{HOD}}\le h$ 的集合，覆盖任何 $f:\omega\to\alpha$，矛盾。
2. **$\alpha$ 是 HOD 基数**：若 $\alpha$ 不是 HOD 基数，则 HOD 中有双射 $b:\beta\to\alpha$，$\beta<\alpha$。把失败列 $f$ 用 $b^{-1}$ 搬到 $\beta$；若存在 HOD 大小 $\le h$ 的集合 $Y\subseteq\beta$ 覆盖它，则 $b[Y]$ 是 HOD 中大小 $\le h$ 的集合覆盖原 $f$，矛盾于 $\alpha$ 的最小性。故 $\alpha$ 是 HOD 基数。
3. **失败列必须无界**：若 $\operatorname{ran}f\subseteq\gamma<\alpha$，则同一 $f$ 是 $\gamma+1<\alpha$ 中的失败列，矛盾。故 $\operatorname{ran}f$ 在 $\alpha$ 中无界；$f$ 是 $\omega$-序列，因此 $\operatorname{cf}^V\alpha=\omega$。
4. **$j(\alpha)=\alpha$**：$\alpha$ 的整个定义（$P,h,\delta,\mathrm{HOD},\mathrm{OD}$、HOD 基数）都是 $\delta$ 的一阶定义；$h$ 是 $\delta$ 的一阶定义高度（`AdaptiveCover §2`；侧翼 I 复核），$j(\delta)=\delta$（`TestChain.md:67`）。对唯一性公式应用 $j$ 得 $j(\alpha)=\alpha$。
5. **精确措辞**：这只证明 $\alpha$ 是“**满足失败性质的最小序数**”，且它本身是 $>h$ 的 HOD 基数。它没有证明“$\alpha$ 是大于 $h$ 的最小 HOD 基数”；若某个 HOD 基数 $h<\beta<\alpha$ 没有失败列，原文不矛盾。任务书的简写“最小 HOD 基数 $\alpha>h$”应按前一种读法理解，否则需额外论证（本报告不把这一更强陈述当成原文结论）。
6. **不触及第十九轮开放缺口**：`HighTableEscape.md:65-67` 只给出 $\operatorname{cf}^{\mathrm{HOD}}\alpha>h$ 时的一个条件性推论和 $\le h$ 时不能合并的说明；本报告只核对这两句的量词与前提，不进一步解决两分支。

**判决：绿（附措辞黄灯 Y-8）。**

### 4.9　NoMarkedBound §4 的后果（附核）

- `NoMarkedBound.md:60` 的 $z_n\in C(u_n)$、$z_{n+1}\in C(w_n)$ 已由 §4.6 的归纳核对；`NoMarkedBound.md:62-64` 的“$\{n:u_n\in L_s\}$ 与 $\{n:w_n\in L_s\}$ 有限”由 (NB-1) 与 $C^+$ 传递性得到：若 $u_n\in C^+(s)$，则 $z_n\in C(u_n)\subseteq C^+(u_n)\subseteq C^+(s)$，故 $z_n\in L_s$；无限多个 $u_n$ 会与 (NB-1) 的最终避开矛盾；$w_n$ 用 $z_{n+1}$ 同理。
- `NoMarkedBound.md:65` 的“$M$ 为空”：$M$ 中记录若存在 $s\in P$ 使所有 $u_n\le_*s$，则所有 $u_n\in L_s$（因 $u_n\in C^+(s)\cap I$），与上面的有限性矛盾，故 $M=\varnothing$。无选择。
- `NoMarkedBound.md:67` 的 $\ell(t)$：对每个 $t\in I$，$z_0=h\in C(t)\subseteq C^+(t)$ 且 $h\in I$，故 $z_0\in L_t$，$\ell(t)$ 有定义；$L_t\subseteq L_{t'}$ 若 $t\le_*t'$，故单调；定理 P 给 $\ell(\Phi(t))\ge\ell(t)+1$；在 $P$ 的每个上锥中，用乘积引理将 $t$ 与 $z_n$ 取共同上界可得 $\ell$ 任意大。此分层依赖实际 $\Phi$、不自动属于 HOD，原文明确如此，正确。

---

## 5　精确缺口或反例（全部是黄灯级补丁，无红灯）

以下按优先级排列。均不影响第 18 轮主结论的真值；**没有发现可击穿结论的实际反例**。

### Y-1（高优先级）`HighTableEscape.md:37,82`：$Q_i$ 的 $\Gamma$ 下界未写

- 原文：“一张充分晚且足够高的 $Q_i$ 固定 $g,W_c,h,\delta$ 及这个递归”（`HighTableEscape.md:37`）；§6：“充分晚且高度足够的 $Q_j$，固定 $h,r$，因而逐点固定 $X_r$……”（`:82`）。
- 所需：$Q_i=j^i(j\restriction V_\Gamma)$ 的尾固定性只对 $\alpha<\Gamma$ 成立；需
  $$
  \Gamma>\max\{T,\ H(h),\ R(h),\ \rho_h(W_c),\ h,\delta\}
  $$
  （并留出对 $V_\zeta$ 满足关系的 $\omega$ 余量，故建议 $\Gamma>T+\omega$）。$T>R(h)+\omega>H(h)$（`HighTableEscape.md:13`），所以 $\Gamma>T+\omega$ 足够同时固定 $g$ 的代码、$W_c$ 的秩和递归。
- 存在性：对任意 $\theta$，$\Gamma=\sup_{n<\omega}j^n(\theta+\omega)$ 是 $j$-不动点且 $>\theta$。
- 补丁：在 §3 第一段和 §6 第一段各加一句“取 $j$-不动 $\Gamma>T+\omega$（用 `FixedRanks` 的取法）；下文的 $Q_i$ 均指此 $\Gamma$”。
- 同型：`NoMarkedBound.md:50,54` 没有写 $\Gamma$，只在 `STATUS.md:81-84` 有 $\Gamma>h+\omega$。那里要固定反射高度、$s,h,\delta,\rho_h(D_s)$ 以及整列递归，需取 $\Gamma$ 高于这些参数（至少 $>R(h)+\omega$，建议同样 $\Gamma>H(h)+\omega$）。**仅 $\Gamma>h+\omega$ 字面不足。**
- 级别：**黄灯**（隐含条件未明说）。**不是红灯**：原文的“足够高”允许选大 $\Gamma$，且 $j$-不动点无界。

### Y-2（概念补丁）`HighTableEscape.md:9-13`：$\mathcal G$ 集合性与 OD 谓词

- 原文直接说“这是一个集合”。建议补一句：“OD 可在一阶公式中经反射到 $V_\zeta$ 的满足关系表达，故 $\mathcal G$ 是 ${}^h I$ 的可定义子集；各表首代码由替代收集成集合。”这是概念自足性补丁，不是逻辑缺口。
- 同处 $T$ 的取法可写明 $T>\sup\{\zeta+\omega:\zeta\text{ 为代码分量}\}$。

### Y-3（引用补丁）`RightMap.md:25` 的 $H(k)<$ 首个封闭序数

- 原文把它作为断言。建议引用或补上本文 §3.A 的两行论证（$W_k\subseteq\mathcal P(\mathcal P(k))\in V_{k+3}$，$H(k)\ge a$ 将给出从 $V_{k+3}$ 子集到 $a$ 的满射，违背 $a$ 封闭）。这不改变结论。

### Y-4（引用补丁）`NoMarkedBound.md:35` 的“定理 P §3 的单输入求值”

- 该式依赖两件事：$a(d(s))=k$ 来自 `RightMap §1`；$e(B)=d(B),e(\xi)=d(\xi)$ 来自 `AdaptiveCover §2` 的公共限制；$e(f)(d(s))=d(x)$ 才是定理 P 证明中的求值等式。建议把三个来源分别列出，避免读者把 $a(d(s))=k$ 误当成 P 的结论。级别：黄灯（引用精确性）。

### Y-5（引用补丁）`HighTableEscape.md:82` 的 $\Theta(X_r),\Theta(X_r^2)<\delta$ 来源

- 原文引 `FixedTests §2` 的“计数事实”，但其字面为“由这些集合和 $\sigma<\delta$ 经有限乘积、有限次幂集构造”，未字面列 $X_r$。可改为引 `FixedRanks §6`（$\Theta(X_\alpha)<\delta$）加一句：同型证明对 $X_r^2$ 适用（Q_j 固定 h,r 后逐点固定 X_r，故也逐点固定 X_r^2，预良序商序号被固定）。文本同句已给“直接取 Q_j”的替代证明，故结论成立。级别：黄灯。

### Y-6（表述补丁）`NoMarkedBound.md:33` 的“在 $h$ 上构造函数 $f_{B,\xi}$”

- 应明说：$f_{B,\xi}$ 的值只对 $h$ 的输入定义，真正使用的是 $e(f_{B,\xi})$ 在 $L$ 上、输入 $d(s)$ 的值；不能读成 $d(s)$ 在 $f$ 的原定义域中，也不能读成 $e(f)(d(s))=d(f(s))$。这属于记号/类型澄清，不是漏洞。

### Y-7（表述补丁）HighTableEscape §4 的“违反 (2)”

- §4 对“有限秩历史 + $V_h$ 输入”的 OD 规则作了闭包小集论证，并写“违反 (2)”。严格说 (HT-2) 只直接针对 $\Phi$-轨道 $\Phi^n[I]$；对原始父秩/右秩历史，要先使用 §3 已说明的 $z_i\in C(u_i)$、$z_{i+1}\in C(w_i)$ 推出它们的最终避开（§4.6）。建议加一句“原始父/右秩的同一结论由上述 $z$ 关联得到”。级别：黄灯（表述），不影响主结论。

### Y-8（措辞补丁）`HighTableEscape.md:63` 的“最小 HOD 基数 $\alpha>h$”

- 原文精确证明的是“存在最小序数 $\alpha\le\mu$ 具有失败性质；这个 $\alpha$ 是 $>h$ 的 HOD 基数”。不要把这句话加强为“$\alpha$ 是大于 $h$ 的最小 HOD 基数”。若后续轮次（第十九轮）要使用“最小 HOD 基数”的更强读法，需要独立论证所有更小 HOD 基数都有覆盖；本报告不解决该问题。级别：黄灯（记号/措辞，不触及本轮结论）。

### 5.1　未发现反例的死胡同（供审计记录）

- 试图在 $(k,d(s)]$ 放第二个封闭序数：被 $d(s)<H(k)<a$ 排除（§3.A）。
- 试图让 $B$ 含 $h$ 本身以破坏 $e(B)=d(B)$：有限 $B\subset h$ 不含 $h$，且 $B\in V_h$；若取 $B$ 含 $h$ 会越出“有限 $B\subset h$”的域，不是原文用法。
- 试图让 $e(f)(d(s))$ 无定义：$d(s)<H(k)<L=e(h)$，且 $e(f)$ 是定义在 $L$ 上的函数，否定。
- 试图用 $V_{d(\zeta)}$ 与 $V_L$ 的满足关系偏差：$L$ 封闭 + $d(\zeta)<L$ 给 $\omega$ 余量，偏差不成立（§3.F）。
- 试图把“对每个 $i$ 取命中”解释为可数选择：不需要汇成序列；即使汇成也可由序数最小定义，不是 AC。
- 试图在 $Q_i$ 固定 $D_s$ 时用“逐元素固定”找不到图：原文用的是秩保护，不是逐元素；逐元素路线才是错误的攻击方向。
- 试图把 $\Theta(X_r)$ 的界当 $h$ 的界：原文正确用的是 $\delta$ 的界，不是 $h$；第 18 轮没有把 $\Theta(V_h)<h$ 这种不存在的界当成事实。
- 试图把两图的公共限制误读为只在 $\delta$ 以下：`AdaptiveCover.md:36` 写的是 $V_h$，故所有 $i<h$ 都一致；这是本轮能成立的关键上游事实。

---

## 6　是否建议向 Gemini 申请升级汇报给 GPT

- **红灯数：0。** 按任务书 §三，本批无需因 S 的报告“打断 GPT 第十九轮推进”。
- **建议升级（非紧急、非红灯）**：向 Gemini 转交以下三组黄灯补丁，供 GPT 自检/写入正文：
  1. **Y-1**：`HighTableEscape.md:37,82` 与 `NoMarkedBound.md:50,54` 的 $\Gamma$ 下界应明写；字面 `STATUS.md:81-84` 的 $\Gamma>h+\omega$ 不够，应取 $j$-不动 $\Gamma$ 高于 $T,H(h),R(h)$（且 $\omega$ 余量）。
  2. **Y-2/Y-3/Y-4/Y-5**：`G` 集合性与 OD 一阶定义一句；`RightMap.md:25` 的 $H(k)<$ 首个封闭序数补两行证明；`NoMarkedBound:35` 的引用分解；`HighTableEscape:82` 的 $\Theta(X_r)$ 引用改为 `FixedRanks §6` 的 $X_\alpha$ 版本或保留 Q_j 替代证明。
  3. **Y-6/Y-7/Y-8**：$e(f)(d(s))$ 的“不是点像”说明；§4 对父/右秩历史的应用需转引 $z$ 关联；$\alpha$ 的“最小失败序数”与“最小 HOD 基数”措辞区分。
- **不升级为红灯/不中止主线**：以上均为文本高度/引用/措辞补丁，不改变第十八轮主结论的真值；本报告没有发现隐藏 AC/DC、量词交换或域越界。

---

## 7　自检声明

1. 本报告只写入了 `work/ds_S_round18_audit.md`；未修改 `STATUS.md`、`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/` 中任何文件。
2. 未建立、修改或编译任何 Lean 文件。
3. 未在本文中推导或解决第十九轮开放缺口（$\alpha>h$ 的 $\operatorname{cf}^{\mathrm{HOD}}\alpha$ 两分支）；仅在 §4.8 记录 `HighTableEscape §5` 原文给出的条件性陈述并明确不进入分支。
4. 本报告不宣称 $\mathsf{ZF}(j)$ 已被证伪，也不宣称其相容；第 18 轮结论中的“$\mathfrak b=\omega$、短表逃逸、$\alpha>h$ 的覆盖失败”均在已接受上游（第十四轮尾固定性、`AdaptiveCover §2` 的 $h$/封闭性、比较秩保护、`RightMap O/P/§5`）下条件成立。
5. **结论复核**：A–F 均无红灯；**A、B、C、E、F 绿**；**D 黄（$\Gamma$ 下界未明说）**；总红灯 **0**。建议将 §5 的补丁转交 Gemini 记录，不请求中止 GPT 第十九轮。
