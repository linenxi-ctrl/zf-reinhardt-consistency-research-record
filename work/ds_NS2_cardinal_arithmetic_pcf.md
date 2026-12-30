# NS2（方向 B）第一轮初筛：无选择基数算术、Θ(V_α) 跳变、共尾度与组合约束

执行：ns2-cardinal（DeepSeek 并行子代理 · NS2）
日期：2026-12-28
任务书：`work/27_deepseek_new_directions_screening.md` §二 NS2；状态参照 `work/26_deepseek_round4_summary.md`
性质：**1-Round Screening Only**。只筛不推；不写完整证明；不新建 Lean；不修改主线。
结论先行：**3 个主变体全部 DEAD END，0 个 SURVIVED；另留 1 组残余问句（不计存活）。**

全程在 $\mathsf{ZF}(j)$ 中：$j:V\to V$ 非平凡初等，语言 $\{\in,j\}$ 允许分离与替代；不假设任何形式的选择；$\mathsf{ZF}(j)$ 的一致性 **未决**，本文只定位障碍，既未证伪也未证相容。

---

## §0 摘要表

| 编号 | 变体 | 裁决 | 死亡机制（最短、最锋利） | 推荐优先级 |
|---|---|---|---|---|
| **B1** | $\theta_\lambda$ 的 $\omega$-共尾性与 $\lambda^+$ 的共尾度/正则性冲突 | **DEAD END** | 能证的只有二分：$\theta_\lambda=\sup_n j^n(\theta_\kappa)$，且「$\theta_\kappa$ 是 $j$-不动点」或「$\mathrm{cf}^V(\theta_\lambda)=\omega$」。整个二分只用 $\theta$ 的 ZF-可定义性 + $j\restriction V_{\lambda+1}$（I1 级）→ **红线 1**。想把它升级为矛盾必须给 $\lambda^+$ 一个「正则」性质；而 $\mathsf{ZF}\nvdash \mathrm{cf}(\kappa^+)\ne\omega$（FL 型模型）→ **红线 2**；若动用「$\lambda^+$ 上 $\omega$-Jónsson」则是重证 Kunen 的 $\neg\mathrm{AC}_\lambda$ → **红线 3** | 弃 |
| **B2** | 真类长序列 $\langle\theta_\alpha\rangle_{\alpha\in\mathrm{Ord}}$ 与 $\aleph(\cdot)$ 在 $j$-不动点间跳变 | **DEAD END** | $\alpha\mapsto\theta_\alpha$ 是**无参数 ZF-可定义**类函数，$j(\theta_\alpha)=\theta_{j(\alpha)}$ 是重言式、零信息；唯一与选择有关的跳变是 $\aleph(\bigcup_nX_n)\ge\sup_n\aleph(X_n)$ 的严格侧（**红线 2**：等号需一致选择）；$\theta$ 的 even/odd 周期已是 Goldberg 2020 的正式课题（**红线 3**） | 弃 |
| **B3**（自创） | $j$-不变 $\lambda^+$-强着色 / $\lambda^+$ 的 $\omega$-club 滤子「超滤化」 | **DEAD END** | 要让 $j$-不变强着色与 $j$ 冲突，需要 $|C\cap\lambda^+|=\lambda^+$（$C$ 为 $j$-不动点类）——而无选择下 $\lambda^+$ 可奇异，$|C\cap\lambda^+|$ 未被决定（**红线 2**）；「$\omega$-club 滤子（限制在适当 stationary 集上）是 $\lambda^+$-完备超滤」是 Woodin 在 $\mathrm{DC}_\lambda$ 下的定理，而 $\mathrm{DC}_\lambda+j$ 已不一致（Hamkins）→ 只能重证 $\neg\mathrm{DC}_\lambda$（**红线 3**） | 弃 |
| **B4**（残余问句，**不计存活**） | Q1：$\aleph(V_\lambda)=\sup_n\aleph(V_{\kappa_n})$ 可否；Q2：$\mathrm{cf}^V(\theta_\lambda)\ne\omega$ 可否 | — | 见 §5；仅作校准用，不构成可推进路线 | 低（仅校准） |

**结论：0 个 SURVIVED。** 任务书 §三允许如实报 0；本方向不做凑数包装。

---

## §1 无选择下可用的硬事实（所有判死的尺子）

以下全部只用 $\mathsf{ZF}$（或 $\mathsf{ZF}(j)$）；**凡越出此表的语句一律不在本文使用。**

记 $\kappa=\mathrm{crit}(j)$，$\kappa_0=\kappa$，$\kappa_{n+1}=j(\kappa_n)$，$\lambda=\sup_{n<\omega}\kappa_n$，$C=\{\alpha:j(\alpha)=\alpha\}$。

**(F1) 临界序列的基本形状。** $\kappa_n$ 严格增；$\lambda=\sup_n\kappa_n$ 是基数且 $\mathrm{cf}^V(\lambda)=\omega$；$j(\lambda)=\lambda$；$\lambda$ 是 $>\kappa$ 的**最小** $j$-不动点（若 $j(\alpha)=\alpha>\kappa$，则 $\alpha=j(\alpha)>j(\kappa)=\kappa_1$，归纳 $\alpha\ge\kappa_n$，故 $\alpha\ge\lambda$）。
*（无选择用量：只用 $\omega$ 的序数算术与 $j$ 的初等性。）*

**(F2) 后继基数的移动。** $j(\lambda)=\lambda\Rightarrow j(\lambda^+)=j(\aleph(\lambda))=\aleph(j(\lambda))=\lambda^+$；同理 $j(\lambda^{+n})=\lambda^{+n}$。这里 $\aleph(\cdot)$ 是无参数 ZF-可定义类函数。

**(F3) 不动点类的闭性（比「只有 $\omega$-闭」强）。** 若 $S\subseteq C$ 共尾于极限序数 $\beta$，则
$$j(\beta)=j(\sup S)=\sup_{s\in S}j(s)=\sup S=\beta,$$
故 $C$ 是闭类（对一切共尾度）。又任意 $\alpha$ 有 $\sup_n j^n(\alpha)\in C$，故 $C$ 是 Ord 的无界闭真类。由此 $C\cap\lambda^+$ 在 $\lambda^+$ 中**闭且无界**（闭无界）：
- 无界：若 $C\cap\lambda^+$ 有界且 $\beta=\sup(C\cap\lambda^+)$，则 $C$ 闭给出 $\beta\in C$；又 $\beta\in C\cap\lambda^+$，但 $\beta=\sup(C\cap\lambda^+)$ 且 $\beta+1\in C\cap\lambda^+$（因 $j(\beta+1)=\beta+1<\lambda^+$），矛盾。
- **但无选择下「$\lambda^+$ 中的无界子集」不必有基数 $\lambda^+$**（$\lambda^+$ 可奇异）；故 **$|C\cap\lambda^+|\overset{?}{=}\lambda^+$ 不可白拿**，更不可当作「$C$ 大得能撑起 $\omega$-Jónsson 反例」。

**(F4) $\mathsf{ZF}\nvdash\mathrm{cf}(\kappa^+)\ne\omega$。** Feferman–Levy 型模型满足 $\mathrm{cf}(\omega_1)=\omega$（可数多个可数集之并）。故「后继基数正则」不能进入任何 $\mathsf{ZF}(j)$ 论证。*（注意方向：被否掉的是「$\mathrm{cf}(\kappa^+)>\omega$」；不要把它与「$\mathsf{ZF}$ 可证 $\mathrm{cf}(\kappa^+)\ge\omega$」混为一谈。）*

**(F5) $j\restriction\lambda^+$ 是 $(\lambda^+,<)$ 的非平凡初等自嵌入**（由 (F2)）。它**不**蕴含 $|C\cap\lambda^+|=\lambda^+$（见 (F3)）。

**(F6) Goldberg 的 $\theta$ 序列（把「$\Theta(V_\alpha)$」用对版本）。**
记 $\theta_\alpha:=\Theta(V_\alpha)$，按 Goldberg 2020（arXiv:2006.01084）Definition 1.2 与 2.9 取**满射型**定义
$$\theta_\alpha:=\sup\{\gamma:\ \gamma\ \text{是某个}\ V_\beta\ (\beta<\alpha)\ \text{的满射像}\}.$$
则（全部为 ZF 定理，见 Goldberg 2020 §1 与 §4）：
- $\theta_\alpha$ 是 ZF-可定义、单调的类函数（**无参数**），故 $j(\theta_\alpha)=\theta_{j(\alpha)}$；
- 极限 $\lambda$ 处 $\theta_\lambda=\sup_{\alpha<\lambda}\theta_\alpha$；
- **对极限序数 $\lambda$：$\theta_\lambda$ 是强极限基数，且 $\theta_{\lambda+1}=(\theta_\lambda)^+$**（Goldberg 2020 §1 的 "Note"）；
- 对极限 $\alpha$，$\theta_\alpha$ 也等于「$V_\alpha$ 内良序类型的上确界」：$\le$ 显然（良序 $R\in V_\alpha$ 的定义域是某个 $V_\beta$ 中的集合，故 $\mathrm{otp}(R)<\theta_\alpha$）；反向用商集——$\gamma<\theta_\alpha$ 取满射 $f:V_\beta\twoheadrightarrow\gamma$（$\beta<\alpha$），按 $f$ 的纤维等价类作成商集 $Q\subseteq V_{\beta+2}$ 并令 $[u]\prec[v]\iff f(u)\in f(v)$，这是 $V_{\beta+5}$ 中（$Q\in V_{\beta+2}$、$\prec\subseteq V_{\beta+3}$；因 $\alpha$ 极限而 $\beta+5<\alpha$，故仍在 $V_\alpha$ 内）型为 $\gamma$ 的良序。
- $\theta_\alpha\ge\alpha$（极限 $\alpha$ 时：每个 $\beta<\alpha$ 是 $V_\beta$ 的满射像，故 $\theta_\alpha\ge\sup_{\beta<\alpha}\beta=\alpha$）；$\kappa$ 与 $\lambda$ 都是极限序数（$\kappa$ 是无限基数，$\lambda$ 有共尾度 $\omega$）。
- **推论（用得到的一条）**：$\theta_\lambda$ 与 $\theta_{\lambda+1}=(\theta_\lambda)^+$ 都是 $j$-不动点（由 $j(\theta_\alpha)=\theta_{j(\alpha)}$ 与 $j(\lambda)=\lambda$、$j(\lambda+1)=\lambda+1$）。

**(F7) $\aleph$ 对可数并只能给单调地界。** $\sup_n\aleph(X_n)\le\aleph(\bigcup_nX_n)$ 是 ZF 定理；反向不等式 $\aleph(\bigcup_nX_n)\le\sup_n\aleph(X_n)$ 需一致选取各 $X_n$ 的注入（$\mathrm{AC}_\omega$ 型资源），$\mathsf{ZF}$ 不可证。**不要把 $\theta$ 的连续性误当成 $\aleph$ 的连续性。**

**(F8) 已知边界（仅作红线 3 校准，不作结论）。**
(i) Kunen 1971 的组合半：$\mathrm{AC}\Rightarrow$ 每个无限基数承载 $\omega$-Jónsson 函数。按任务书的既有口径（BKW 2019 / Goldberg / Schlutzenberg 一线），$\mathsf{ZF}(j)$ 已经推出**「$\lambda^+$ 上不存在 $\omega$-Jónsson 函数」**（等价地 $\lambda^+$ 具有 $\omega$-Jónsson 型性质）；由此 $\mathsf{ZF}(j)\vdash\neg\mathrm{AC}$。**⇒ 凡以「在 $\lambda^+$ 上造出/去掉 $\omega$-Jónsson 函数」为结论的论证，只是重证已知（红线 3）。**
(ii) $\lambda$（首个非平凡不动点）是 rank-Berkeley，$\mathrm{cf}(\lambda)=\omega$，且 $\lambda$ 在 $\mathrm{HOD}$ 中正则（Goldberg–Schlutzenberg；Lücke 2024 讲义）。
(iii) $\mathsf{ZF}+j+\mathrm{DC}_\lambda$ 不一致（Hamkins 2017）。
(iv) $j:V_{\lambda+2}\to V_{\lambda+2}$ 且 $\mathrm{DC}_\lambda$ 时 $\lambda^+$ 可测；$\omega$-club 滤子（限制到适当 stationary 集上）是 $\lambda^+$-完备超滤（Woodin，见 Goldberg 2020 §5）。
(v) Goldberg 2020 §4 系统研究了 $\theta_\alpha$ 的 **even–odd 周期**：Thm 4.2（$\theta_{\epsilon+2},\theta_{\epsilon+3}$ 间正则基数 $<\mathrm{crit}$）、Thm 4.12（$\mathrm{DC}_{\kappa_\omega(j)}$+Collection 时 $\theta_{\epsilon+2}$ 强极限）、Thm 4.19（无满射 $V_\epsilon\times\gamma\twoheadrightarrow\mathcal P(\theta_\epsilon)$）、Conjecture 4.1（$\theta_{\epsilon+1}=(\theta_\epsilon)^+$）。**任何只靠 $\theta$ 的局部结构重算一遍的路线，都落在这篇论文已经处理的范围内。**

### 1.1 记号表（本文件统一用法）

| 记号 | 含义 | 出处/注意 |
|---|---|---|
| $\kappa$；$\kappa_n$；$\lambda$ | $\kappa=\mathrm{crit}(j)$，$\kappa_{n+1}=j(\kappa_n)$，$\lambda=\sup_n\kappa_n$ | (F1)；$\lambda$ 是 $>\kappa$ 的最小 $j$-不动点 |
| $C$ | $\{\alpha\in\mathrm{Ord}:j(\alpha)=\alpha\}$，Ord 的无界闭真类 | (F3)；$j$ 在序数上连续，故 $C$ 对任意共尾度封闭 |
| $\theta_\alpha$ $:=$ $\Theta(V_\alpha)$ | $\sup\{\gamma:\gamma \text{ 是某 } V_\beta,\ \beta<\alpha\text{ 的满射像}\}$ | Goldberg 2020 Def.1.2/2.9；**限定极限 $\alpha$ 时才与良序型读法一致**（(F6)） |
| $\theta(X)$ | 最小的不是任何 $S\in X$ 的满射像的序数；$\theta(X)=\mathcal H(X)\cap\mathrm{Ord}$ | Goldberg Def.2.9；本文只用 $\theta_\alpha=\theta(V_\alpha)$ |
| $X\preceq^* Y$ | 存在 $Y$ 到 $X$ 的部分满射 | Goldberg Def.2.4；无选择时「大小比较」的自然形式（不必线性） |
| $\mathrm{cf}^V(\nu)$ | 在 $V$ 中计算的最小共尾子集序型 | 不取任何内模型的 cf；不假设正规性 |
| $\mathrm{DC}_\lambda$ | $\lambda$-依赖选择（每棵 $\lambda$-闭无最大枝的树有共尾枝） | Goldberg Def.2.3 |
| I1 / I3 / I0 | $j:V_{\lambda+1}\prec V_{\lambda+1}$ / $j:V_\lambda\prec V_\lambda$ / $j:L(V_{\lambda+1})\prec L(V_{\lambda+1})$ | 红线 1 的相对相容参照；I0 最强，I1 弱于 I0，I3 弱于 I1 |
| $\omega$-Jónsson 函数 | $f:[\nu]^\omega\to\nu$ 且对每个 $|\!A\!|=\nu$ 有 $f``[A]^\omega=\nu$ | 任务书既有口径：$\mathsf{ZF}(j)$ 已证 $\lambda^+$ 上无此函数 |

**约定**：$\theta$-相关一切「大小」比较只在 $\preceq^*$（部分满射）意义下陈述；不用 $\mathrm{AC}$ 下才等价的三分律。文档中的「基数」均为初始序数；「无界子集」不附带大小断言。

### 1.2 三条最常被暗用的越界（写在一处，后文反复引用）

1. **「后继基数正则」**：(F4) 已给反例；$\lambda^+$ 的正则性在 $\mathsf{ZF}$ 中不可证。
2. **「无界子集有基数 $\lambda^+$」**：在 $\mathsf{ZF}$ 中，若 $\lambda^+$ 奇异，$\lambda^+$ 的无界子集可能只有基数 $\lambda$（极小上界集）；「闭无界」在无选择下不是「大」的同义词。
3. **「两个 ZF-可定义集合必有大小比较」**：$\preceq^*$ 只是预序，不必线性；$\theta_\lambda$ 与 $\lambda^+$ 的比较因此不是「必然可比」的。

*（这三条一起构成 §2–§4 全部判死的技术核心；每条判死都对应其中至少一条。）*

---

## §2 变体 B1：$\theta_\lambda$ 的 $\omega$-共尾性与 $\lambda^+$ 的共尾度冲突

### 2.1 思路

在 $\lambda=\sup_n\kappa_n$ 处用 (F6) 取 $\theta_\lambda$；由 $j(\theta_{\kappa_n})=\theta_{\kappa_{n+1}}$ 得 $j$-轨道上确界；再把 $\theta_\lambda$ 与 $\lambda^+$（都是 $j$-不动点）放到同一序数轴上，试图在 $\lambda^+$ 处得到「既 $\omega$-共尾又被 $j$ 固定」的基数，进而与 $\lambda^+$ 上某个组合性质冲突。三个子切入：

- **B1a**：用 $\theta_\lambda\ge\lambda^+$ 把 $\theta_\lambda$ 的 $\omega$-共尾性搬到 $\lambda^+$ 上；
- **B1b**：用 $j\restriction\lambda^+$ 的初等性造 $\lambda^+$ 上 $\omega$-Jónsson 函数的「$j$-不变对偶」；
- **B1c**：用 $C\cap\lambda^+$（闭无界）当大集去撞 stationary/着色性质。

### 2.2 能证到什么（引理）

**引理 B1.1（ZF(j)，无选择）。** $\theta_\lambda=\sup_n j^n(\theta_\kappa)$。
*证明*：由 (F6) 连续性与 $j(\theta_{\kappa_n})=\theta_{\kappa_{n+1}}$，$\theta_\lambda=\sup_n\theta_{\kappa_n}=\sup_n j^n(\theta_\kappa)$。

**引理 B1.2（ZF(j)，无选择）。** 下列二分成立：
(I) $\theta_\kappa$ 是 $j$-不动点（此时 $\theta_\lambda=\theta_\kappa$）；或
(II) $\theta_{\kappa_0}<\theta_{\kappa_1}<\cdots$ 严格增，$\mathrm{cf}^V(\theta_\lambda)=\omega$，且 $\theta_\lambda$ 是 $\ge\theta_\kappa$ 的最小 $j$-不动点。

*证明骨架*：由 (F6) 单调性，$\theta_{\kappa_n}$ 递增。若 $\theta_{\kappa_1}=\theta_{\kappa_0}$，则 $\theta_{\kappa_n}=j^n(\theta_\kappa)=\theta_\kappa$ 全部相等，(I)。否则 $\theta_{\kappa_1}>\theta_{\kappa_0}$；$j$ 严格单调给出 $\theta_{\kappa_{n+1}}=j(\theta_{\kappa_n})>j(\theta_{\kappa_{n-1}})=\theta_{\kappa_n}$，严格增 $\omega$-序列的上确界共尾度 $\omega$；「最小不动点」同 (F1) 论证。∎

**观察 B1.3（I1 校准）。** B1.1/B1.2 的论证只用 $\theta$ 的无参数 ZF-可定义性（故 $j(\theta_\alpha)=\theta_{j(\alpha)}$）与 $\lambda=\sup_n\kappa_n$。在 $\mathsf{ZFC}+\mathrm{I1}$（存在非平凡 $i:V_{\lambda+1}\prec V_{\lambda+1}$，$\lambda=\sup_n i^n(\mathrm{crit}(i))$；限制到 $V_\lambda$ 得 I3，故 $\lambda$ 是强极限基数，Kanamori 标准事实）中：$\alpha<\lambda$ 时 $\theta_\alpha<\lambda$（$\mathsf{ZFC}$ 中极限 $\alpha$ 的 $\theta_\alpha=\mathrm{beth}_\alpha$、后继 $\gamma+1$ 的 $\theta_{\gamma+1}=(\mathrm{beth}_\gamma)^+$，而 $\lambda$ 强极限给出 $\mathrm{beth}_\alpha<\lambda$ 与 $(\mathrm{beth}_\gamma)^+<\lambda$），$\theta_\lambda=\mathrm{beth}_\lambda=\lambda$，且 $\theta$ 在 $V_{\lambda+1}$ 内计算与 $V$ 中一致（$\lambda$ 强极限给出所有需要的幂集在 $V_\lambda$ 内）。于是 B1.1–B1.2 的每个对象都 $\le\lambda$、在 $V_{\lambda+1}$ 内，$i$ 的初等性逐个见证；**逐行照搬，无一处需要 $V_{\lambda+1}$ 以上的 $j$**。B1.4 的等式 $\theta_{\lambda+1}=(\theta_\lambda)^+$ 是 (F6) 的 ZF 定理（对极限 $\lambda$ 成立），不需要 $i$ 参与。**⇒ B1.1/B1.2 的全部结论在 $\mathsf{ZFC}+\mathrm{I1}$ 中已成立** → **红线 1**（I1 相对 I0 相容，强度远低于 ZF(j)）。

**观察 B1.4（附注）。** (F6) 还给出 $\theta_{\lambda+1}=(\theta_\lambda)^+$ 与 $j(\theta_{\lambda+1})=\theta_{\lambda+1}$：$\theta_\lambda$、$\theta_\lambda^+$ 都是 $j$-不动点。这条把「$\lambda^+$ 侧的冲突」更精确地定位为 **$\theta_\lambda$ 的（$\omega$-共尾/强极限/后继）结构**——正是 Goldberg 2020 §4 的课题（(F8)(v)）。

### 2.3 三条子切入的死亡机制

**B1a 死（$\theta_\lambda\ge\lambda^+$ 不可证）。** $\theta_\lambda$ 是 $\lambda$ 处的满射型，$j$ 不决定它与 $\lambda^+$ 的大小关系。*对照*：在 $\mathsf{ZFC}$ 中若 $\lambda$ 是强极限基数则 $\theta_\lambda=\lambda$（$\theta_\lambda=\mathrm{beth}_\lambda=\lambda$）；但在 $\mathsf{ZF}$ 中「$\lambda$ 强极限」本身就是 $j$ 未给出的条件（(F6) 只给 $\theta_\lambda$ 强极限，不给 $\lambda$ 强极限）。即使反设 $\theta_\lambda\ge\lambda^+$，$\theta_\lambda$ 的 $\omega$-共尾性也不是矛盾（$\mathsf{ZF}$ 中 $\mathrm{cf}=\omega$ 的序数满地都是，$\lambda$ 本身即是）。要把 $\theta_\lambda$ 的 $\omega$-共尾性升级成矛盾，必须补「$\lambda^+$ 正则」或「$\lambda^+$ 承载 $\omega$-Jónsson 函数」；前者被 (F4) 否掉（红线 2），后者一旦由 $\mathsf{ZF}(j)$ 证出就直接命中 (F8)(i) 的已知结论（红线 3）。**红线 2 + 红线 3。**

**B1b 死（$j$-不变 $\omega$-Jónsson 对偶无对象）。** 若 $f:[\lambda^+]^\omega\to\lambda^+$ 由 $j$ 无参数定义（$j(f)=f$），则对 $s\in[C]^\omega$：$j(s)=s$（逐点固定）且 $j(f)(s)=j(f(s))$，故 $f(s)=j(f(s))\in C$，即
$$f``[C]^\omega\subseteq C . \tag{$\dagger$}$$
要使这条与「$f$ 是 $\omega$-Jónsson（$f``[A]^\omega=\lambda^+$ 对每个 $|A|=\lambda^+$）」冲突，必须知道 $|C\cap\lambda^+|=\lambda^+$；**无选择下这正是缺的**（(F3)）：$\lambda^+$ 在 $\mathsf{ZF}$ 中不必正则，$C\cap\lambda^+$ 虽是闭无界集，但**无法排除其基数为 $\lambda$**（无界子集不必有基数 $\lambda^+$）。若改走「$\mathrm{cf}(\lambda^+)>\omega$」，那又是 (F4) 不可证的。**红线 2。**

**B1c 死（$C$ 当大集）。** $C\cap\lambda^+$ 确实闭无界（(F3)），但在 $\mathsf{ZF}$ 中无界子集不必有基数 $\lambda^+$；把它当 $\lambda^+$ 大小的对象去撞 stationary 分解/Kunen 组合题，等于暗用「$\lambda^+$ 正则」或「$|C\cap\lambda^+|=\lambda^+$」。**红线 2。**

### 2.4 第四个子切入 B1d：club-guessing / 分割性质的无选择版本

**想法**：用 $j$ 的闭无界点类 $C$ 代替 $\mathrm{AC}$ 的 Solovay 分割：造一个 $\lambda^+$ 上的「猜测序列」$\langle A_\beta:\beta\in S\rangle$（$S\subseteq\lambda^+$），并造一个 club $C^*\subseteq\lambda^+$，使 $C^*$ 本身 $j$-不变，于是任取 $\beta\in S\cap C^*$ 得 $j(\beta)=\beta$，$A_{j(\beta)}=A_\beta$，再与「$A_\beta$ 位于 $C^*$ 的错误侧」相撞。两个最自然的取法：

- $S=\{\beta<\lambda^+:\mathrm{cf}^V(\beta)=\omega\}$ 做 $\omega$-club 猜测（无选择下的 club guessing）；
- $C^*=\{\beta<\lambda^+: j``\beta\subseteq\beta\}$（$j$-闭点），把它当作 $j$-不变的 club。

**死于 (F4) 的同一条缺口（红线 2）**：$C^*$ 的接受性定义是「$j``\beta\subseteq\beta$」。$C^*$ 对递增 $\omega$-链封闭，但**无界性**只有在 $\mathrm{cf}(\lambda^+)>\omega$ 时才好证：若 $\langle\beta_n\rangle$ 共尾于 $\lambda^+$ 且 $\mathrm{cf}(\lambda^+)=\omega$，则对任意 $\alpha<\lambda^+$ 可能出现 $\sup_n j^n(\alpha)=\lambda^+$（这时 $C^*$ 中没有大于 $\alpha$ 的元素）。即「$C^*$ 无界」$\iff$「$\forall\alpha<\lambda^+\ \sup_n j^n(\alpha)<\lambda^+$」，这是 $\mathrm{cf}(\lambda^+)>\omega$ 型条件，**(F4) 下不可证**。$S=\{\mathrm{cf}=\omega\}$ 的 stationary 性同样要求「与每个 club 相交」，即要求 $C^*$ 类对象可用——同一缺口。
**结论**：B1d 与 B1c 同源，DEAD END（红线 2）。**附带一句正面收回**：在 ZFC 中 $C^*$ 是 club（因 $\lambda^+$ 正则），这是 Kunen 1971 证明里真正用到 $\lambda^+$ 正则的地方；无选择时它崩掉的方式，与本报告 (F4) 指向的缺口完全一致。

### 2.5 B1 的三条必要条件（任何想把 B1 升级为矛盾的路线都必须先独立证明）

若某条路线要在 B1 的框架里闭合，至少必须先独立证明下列之一（每条都独立于 (F6) 的 ZF 内容）：

- **(N1)** $|C\cap\lambda^+|=\lambda^+$（等价地，$\lambda^+$ 的无界子集 $C\cap\lambda^+$ 有基数 $\lambda^+$）。典型充分条件是 $\lambda^+$ 正则（此时任何无界子集都有基数 $\lambda^+$）。
- **(N2)** $\mathrm{cf}^V(\lambda^+)>\omega$（或更强的「$\lambda^+$ 正则」）。
- **(N3)** $\theta_\lambda\ge\lambda^+$（把 $\theta_\lambda$ 的 $\omega$-共尾性转嫁到 $\lambda^+$ 上的前提）。

三条都**不**由 $\mathsf{ZF}(j)$ 推出，且与 (F6) 的 ZF 定理相容。**它们是真缺口，不是「已证结论」的别称。** 这组必要条件也解释了为什么「用 $\theta$ 的共尾度打 $\lambda^+$」的直觉看起来可行、实际卡死：它需要一笔 $\lambda^+$ 侧的大小/正则税。

**小结（B1 含 B1a–B1d）**：$\theta$ 的共尾度二分（B1.1/B1.2）+ $\theta_{\lambda+1}=(\theta_\lambda)^+$（B1.4）是 ZF(j) 内能拿到的一切，且全部是 I1 级/文献既有结构。**DEAD END。**

---

## §3 变体 B2：真类长序列 $\langle\theta_\alpha\rangle_{\alpha\in\mathrm{Ord}}$ 与 $\aleph(\cdot)$ 的跳变

### 3.1 思路

利用 $j$ 的**全局**初等性（定义域是整类 $V$，不只 $V_{\lambda+1}$）：考察 $F(\alpha)=\theta_\alpha$ 在其真类定义域上的作用，以及 $\aleph(\cdot)$ 在 $j$-不动点与非不动点之间的跳变；试图让 $j$ 的某个不动点被 $F$ 或 $\aleph$ 推入「不存在」。

### 3.2 能得到的等式都无信息

**(a) $j(F)=F$ 是重言式。** $F$ 无参数 ZF-可定义 ⟹ $j(F(\alpha))=F(j(\alpha))$，即 $j(\theta_\alpha)=\theta_{j(\alpha)}$（(F6)）。这不需要任何「$j$ 的全局新性质」，也不施加任何限制：$j$ 保持 $F$ 的图，$F$ 把 $C$ 映入 $C$。

**(b) $F$ 处处连续**（(F6)），所以「$\theta$ 在 $\lambda$ 处跳变」的图景不能发生；真正可能跳的是 $\aleph$ 在可数并处的严格不等式（(F7)）。

**(c) 与 $\aleph$ 的跳变**：$\theta_{\lambda+1}=(\theta_\lambda)^+$（Goldberg，ZF）已把 $\theta$ 的「后继」行为钉死；$\aleph$ 在 $\bigcup_n V_{\kappa_n}=V_\lambda$ 处的严格跳变是纯 ZF 现象，与 $j$ 无关（把等号当定理即 (F7) 的误用）。

**(d) $F$-不动点与 $j$-不动点**：$C\cap\mathrm{Fix}^F$ 是 Ord 的闭无界真类（对任意 $\alpha$，$\alpha_0:=\sup_n\theta^n(\alpha)$ 是 $F$-不动点；再取 $\sup_n j^n(\alpha_0)$ 得 $C\cap\mathrm{Fix}^F$ 的元素）。**但这是任何两个正常类函数的通用性质**，无 $j$ 特有内容。

### 3.3 死亡机制

1. **(红线 1)** B2 的所有对象由 ZF 定义、所有论证只需 $j$ 逐层初等；把 $j$ 换成任意 $j\restriction V_\theta$（$\theta$ 固定，I1/I3 级）逐行成立。**没有一句用到了「$j$ 是真类上的嵌入」。**
2. **(红线 2)** 唯一可能把「跳变」用成矛盾的是 $\aleph(\bigcup_nX_n)>\sup_n\aleph(X_n)$（(F7)）；要用它就得把等号或上界变成定理，即补一致选择。
3. **(红线 3)** $\theta$ 的 even–odd 周期、$\theta_{\epsilon+2},\theta_{\epsilon+3}$ 的正则基数计数等已是 Goldberg 2020 §4 的定理/猜想（(F8)(v)）。

**结论：B2 DEAD END。** 它留下的只是一句裁决：$F\restriction C:C\to C$ 是 normal，且 $C\cap\mathrm{Fix}^F$ 是闭无界真类——这正是 rank-Berkeley/周期理论已经在用的结构，不是新机制。

### 3.4 一条形式化的判死：$\alpha\le\lambda$ 的一段全是 $\mathsf{ZFC}+\mathrm{I1}$ 定理，$\alpha>\lambda$ 的一段是重言式

设 $i:V_{\lambda+1}\prec V_{\lambda+1}$ 非平凡且 $\lambda=\sup_n i^n(\mathrm{crit}(i))$（I1）。Kanamori 的标准事实：I1 限制到 $V_\lambda$ 得 I3，且 I3 的 $\lambda$ 是强极限基数。于是对 $\alpha\le\lambda$：$\theta_\alpha\le\lambda$（$\mathsf{ZFC}$ 中极限 $\alpha$ 的 $\theta_\alpha=\mathrm{beth}_\alpha$、后继 $\gamma+1$ 的 $\theta_{\gamma+1}=(\mathrm{beth}_\gamma)^+$；$\alpha<\lambda$ 时两者都 $<\lambda$，$\alpha=\lambda$ 时 $\theta_\lambda=\lambda$），且 $\theta$ 在 $V_{\lambda+1}$ 内计算与 $V$ 中一致（$\lambda$ 强极限保证所需幂集都在 $V_\lambda$ 内）。由 $i$ 在 $V_\alpha$（$\alpha\le\lambda$）上的初等性得 $i(\theta_\alpha)=\theta_{i(\alpha)}$；$\theta_\lambda=\sup_n\theta_{\kappa_n}$；$\theta_\lambda=\lambda$ 是 $i$-不动点；$i``C\subseteq C$ 等 (F6) 连续性也照搬。*（$\theta_{\lambda+1}=(\theta_\lambda)^+=\lambda^+$ 已超出 $V_{\lambda+1}$、不在 I1 的可评值范围；但这只用到 (F6) 的 ZF 定理，无需 $i$。）*

**所以在 $\mathsf{ZFC}+\mathrm{I1}$ 中，B1/B2 在 $\alpha\le\lambda$ 上的全部等式成立而无矛盾。** 对 $\alpha>\lambda$，$\mathsf{ZFC}+\mathrm{I1}$ 里没有类延拓可谈；此处的「全局 $j$」给 B2 的额外信息**仅是**：$\alpha\mapsto\theta_\alpha$ 是无参数 ZF-可定义类函数，故 $j(\theta_\alpha)=\theta_{j(\alpha)}$ 对全体 Ord 成立——这正是 (F6) 的重言式侧（§3.2(a)）。**B2 的内容因此严格切成两块：（i）$\alpha\le\lambda$ 一段是 I1 定理；（ii）$\alpha>\lambda$ 一段是「可定义类函数与 $j$ 等变」的重言式。两块都不产生矛盾。**（红线 1 的形式化版本。）

---

## §4 变体 B3（自创）：$j$-不变的 $\lambda^+$-强着色 / $\lambda^+$ 的 $\omega$-club 滤子

### 4.1 动机

Kunen 的原始路线（1971）与后续 Rinot 版，结构都是「先在 $\lambda^+$ 上取 $\mathrm{AC}$ 造出的强着色/$\omega$-Jónsson 函数，再与 $j$-不变性相撞」。$\mathsf{ZF}(j)$ 中该对象造不出来（(F8)(i)）。自创问题：**能不能用 $j$ 本身造出 $\lambda^+$ 上的强着色，从而完全避开 $\mathrm{AC}_\lambda$？** 三个子切入：

- **B3a**：令 $f$ 由 $j$ 无参数定义（如按 $j$-轨道或 $C$-闭包着色），验证 $f$ 在 $\lambda^+$ 上是强着色；
- **B3b**：把 $\lambda^+$ 上的 $\omega$-club 滤子（$A$ 无界且对可数极限封闭）证成 $\lambda^+$-完备超滤；
- **B3c**：用 $\lambda^+$ 上 stationary 集二分（Solovay）与 $j$-不变性冲突，绕开 $\mathrm{AC}$。

### 4.2 三条子切入的死亡机制

**B3a 死（$(\dagger)$ 闸门 + $|C|$ 缺口）**：由 §2 的 $(\dagger)$，$j$-不变着色必满足 $f``[C]^\omega\subseteq C$。要它「不强」需要 $|C\cap\lambda^+|=\lambda^+$。无选择下这一点不可证（(F3)）。于是 B3a 的两种结局都是死：
- 若要证 $|C\cap\lambda^+|=\lambda^+$，等价于要证 $\lambda^+$ 正则型结论（(F4) 不可证）→ **红线 2**；
- 若不走这步，则「$j$-不变着色」在 $C$ 上取值于 $C$ 这一事实就是 **Kunen 组合半的 $\mathsf{ZF}$ 骨架**：它只说明「不存在由 $j$ 无参数定义的强着色」，是 $\neg\mathrm{AC}_\lambda$ 的另一种写法 → **红线 3**。

**B3b 死（Woodin + Hamkins 夹击）**：
- Woodin 定理（(F8)(iv)）：$j:V_{\lambda+2}\to V_{\lambda+2}$ 且 $\mathrm{DC}_\lambda$ 时，$\lambda^+$ 可测，且 $\omega$-club 滤子（限制到适当 stationary 集上）是 $\lambda^+$-完备超滤；
- Hamkins 定理（(F8)(iii)）：$\mathsf{ZF}+j+\mathrm{DC}_\lambda$ 不一致。
因此：**在 $\mathsf{ZF}(j)$ 中想无选择地证明「$\lambda^+$ 上存在完备超滤」，要么就是抹掉 Woodin 定理里的 $\mathrm{DC}_\lambda$ 假设（一旦成功是新定理，但无任何线索），要么押在 $\mathrm{DC}_\lambda$ 上（矛盾）**。而 $\mathrm{AD}$ 世界里 $\omega_1$ 可测、$\omega$-club 滤子是 $\sigma$-完备超滤（Solovay）说明**「$\lambda^+$ 上有完备超滤」本身不是矛盾**——它只是在 $\mathsf{ZF}$ 中与 $\neg\mathrm{AC}$ 相容的现象。**红线 2 + 红线 3。**

**B3c 死（stationary 二分撞 (F4)）**：Solovay 的 stationary 二分需要正则性与 $\kappa^{<\kappa}$ 型基数算术，在 $\mathsf{ZF}(j)$ 中 $\lambda^+$ 的正则性不可证（(F4)）；且若 $\mathrm{cf}(\lambda^+)=\omega$，stationary 概念退化。与 B1c 同源 → **红线 2**。

**B3d（补一条：把连续统型的强极限当免费品）**：容易顺手写「$\theta_\lambda$ 强极限（(F6)）$\Rightarrow$ $\theta_\lambda$ 不会被 $V_\beta$ 满射 $\Rightarrow$ $\theta_\lambda$ 上有某种 club 论」。但 (F6) 的强极限是「$\theta_\lambda$ 不是任何 $\mathcal P(\beta)$（$\beta<\theta_\lambda$）的满射像」，不是「$\theta_\lambda$ 上有完备滤子」；从「非满射像」到「存在一个大滤子」中间隔着对偶化（取补集族、向上封闭），无选择时这个对偶化未必给出滤子的完备性。**无论证价值**，仅记录以免后文误引。

**小结（B3）**：自创变体也判死。留下两条墓碑（见 §6 第 6、7 条）。

### 4.3 与 NS5（方向 E：无选择超滤子代数）的边界声明

- NS5 的对象是**超滤子代数**（Ketonen 序、Mitchell 序、超幂比较、全局良基性）；本 §4 没有任何 Ketonen/Mitchell 序计算、没有超幂迭代、没有全局良基性论证。B3b 只是把「$\lambda^+$ 上有完备超滤」当作**已知定理的边界**引用（Woodin 的 $\mathrm{DC}_\lambda$ 版本），用于说明该路线**已经没有无选择的无偿入口**。
- 两边**共用同一组文献事实**（Woodin 定理 + Hamkins 不一致性），但用途相反：NS5 关心「无选择下超滤子代数还有多少结构化定理」，本报告只用它做红线判死。若 NS5 另有一条不依赖 $\mathrm{DC}_\lambda$ 的超滤构造，B3b 的判死仍然成立（判死针对的是「$\lambda^+$-完备超滤 ⟸ $j$ 无选择」这一命题，而不是针对任何具体构造）。
- 若有重合，按「本方向 B3 判死、NS5 自行处置」记录，避免两份报告给出互斥的裁决。

---

## §5 残余问句 B4（**不计存活**；只作校准）

**Q1（$\theta$ 在 $\lambda$ 处的连续性边界）。** $\mathsf{ZF}(j)\vdash\theta_\lambda=\sup_n\theta_{\kappa_n}$ 已是 (F6) 的 ZF 定理；真正未决的是**$\aleph$ 侧的跳变**：
$$\aleph(V_\lambda)\ \overset{?}{=}\ \sup_n\aleph(V_{\kappa_n}).$$
$\ge$ 是单调性（ZF）；$\le$ 需一致选取各 $\iota_n$（(F7) 的 $\mathrm{AC}_\omega$ 型资源）。$j$ 给出 $\langle V_{\kappa_n}\rangle$ 是 $j$-轨道这一额外结构，但**不足以看出能否把「逐 $n$ 选」换成「$j$-递推」**——未知。即便证出等号，得到的也只是 $\aleph(V_\lambda)$ 是 $\omega$-共尾的 $j$-不动点（与引理 B1.2 (II) 同形），**不产生矛盾**。

**Q2（引理 B1.2 (II) 可否排除）。** $\mathsf{ZF}(j)\vdash\mathrm{cf}^V(\theta_\lambda)\ne\omega$ 吗？由 B1.2，它等价于「$\theta_\kappa$ 是 $j$-不动点」等价于「$\theta_\kappa\ge\lambda$」（因 $j$-不动点 $>\kappa$ 都 $\ge\lambda$）。这是「$V_\kappa$ 的满射像已经超过 $\lambda$」的**洪大基数假设**；无理由与 $\mathsf{ZF}(j)$ 冲突，也无理由支持。

**判词**：Q1/Q2 都是**校准型问句**，不是走向矛盾的通道；任务书允许 0 存活，故不包装成 SURVIVED。

### 5.1 即使 Q1/Q2 被解决，也不构成推进（三段）

1. **若 Q1 的等号成立**：得到 $\aleph(V_\lambda)=\sup_n\aleph(V_{\kappa_n})$ 是一个共尾度 $\le\omega$ 的 $j$-不动点（$\aleph$ 是无参数可定义函数，故 $j(\aleph(V_{\kappa_n}))=\aleph(V_{\kappa_{n+1}})$）——与引理 B1.2 (II) 完全同型的结构，没有新信息。（注意不要写成 $\aleph(V_\lambda)=\theta_{\lambda+1}$：$\theta_{\lambda+1}$ 是「$V_\lambda$ 的满射像上确界」，$\aleph(V_\lambda)$ 是「$V_\lambda$ 的 Hartogs 数」，两者在 $\mathsf{ZF}$ 中不必相等，$\mathrm{AD}$ 下的 $\Theta(\mathbb R)$ 与 $\aleph(\mathbb R)$ 就是分例。）
2. **若 Q1 的反面成立（严格增）**：那只是把 (F7) 的 choiceless 现象在 $\kappa_n$ 的并处实例化；要变成矛盾，仍需 (N1)–(N3) 之一（§2.5）。
3. **若 Q2 成立**：$\theta_\kappa$ 是 $j$-不动点且 $\theta_\kappa\ge\lambda$。这只是说 $\theta_\kappa$ 越过 $\lambda$；$\theta_\alpha$ 随 $\alpha$ 单调且在极限处连续，其取值由 $V_\alpha$ 的满射像决定，没有「上界障碍」（$\theta_{0}=0$、$\theta_{\omega}=\omega$ 均不矛盾），与初等性无冲突。反之若证出 $\mathrm{cf}^V(\theta_\lambda)=\omega$，也只是 B1.2 (II) 的情形已发生（I1 中的常态）。

### 5.2 三个标准模型：每条出口都被封死

| 模型（$\mathsf{ZF}$ 内的已知情境） | 证明哪条出口走不通 |
|---|---|
| Feferman–Levy 型（$\mathrm{cf}(\omega_1)=\omega$） | 「后继基数必正则」→ 否（(F4)/(N2)） |
| $\mathrm{AD}$ / Solovay（$\omega_1$ 可测，$\omega$-club 滤子为 $\sigma$-完备超滤） | 「后继基数上有完备超滤就是矛盾」→ 否（B3b 不能靠存在超滤得矛盾） |
| $\mathsf{ZFC}+\mathrm{I1}$（$i:V_{\lambda+1}\prec V_{\lambda+1}$，$\theta_\alpha\le\lambda$，$\theta_\lambda=\lambda$） | 「$\theta$ 的等式 + 共尾度二分是矛盾」→ 否（$\alpha\le\lambda$ 的等式全部成立） |

*（这三行不是「$\mathsf{ZF}(j)$ 相容」的论证——$\mathsf{ZF}(j)$ 的一致性未知；它们只是**封死三条最常见的、把等号当矛盾的误推**。）*

---

## §6 死胡同墓碑（可复用的通用红线）

1. **后继基数不自带正则性**：$\mathsf{ZF}\nvdash\mathrm{cf}(\kappa^+)\ne\omega$（FL 型模型）。把 $\lambda^+$「正则/正则型」当免费品的论证当场作废；无界子集不必有基数 $\lambda^+$。
2. **$\lambda^+$ 上的 $\omega$-Jónsson/强着色路线只重证 $\neg\mathrm{AC}_\lambda$**（Kunen 组合半 + BKW/Goldberg/Schlutzenberg）；这是已知的，不是新矛盾。
3. **$C$ 是闭类但不保证大小**：$C$ 对一切共尾度的上确界封闭（$j$ 在序数上连续），$C\cap\lambda^+$ 闭无界；但「$|C\cap\lambda^+|=\lambda^+$」与「$\lambda^+$ 正则」同档，不可白拿。
4. **$\aleph$ 不交换可数并**：$\sup_n\aleph(X_n)\le\aleph(\bigcup_nX_n)$ 是 ZF 定理；反向需一致选择。任何「$\theta$ 连续 ⟹ $\aleph$ 也连续」的迁移无效。
5. **无参数 ZF-可定义类函数 $F$ 的 $j$-不变性是重言式**（$j(F)=F$）；只有把 $j$ 以不可消去方式放进定义（$j$-轨道、$j$-不变对象）才可能出新信息。
6. **$\lambda^+$ 上的完备超滤路线与 $\mathrm{DC}_\lambda$ 等价**（Woodin 定理 / Hamkins 的不一致性）；无选择地造它若成功就抹掉了 Woodin 的假设，若押在 $\mathrm{DC}_\lambda$ 上就只重证 $\neg\mathrm{DC}_\lambda$。
7. **$j$-不变着色在 $C$ 上取 $C$-值**：$f``[C]^\omega\subseteq C$；这是任何「由 $j$ 造 $\lambda^+$-强着色」路线的第一道闸门。$|C\cap\lambda^+|< \lambda^+$ 时它不咬人，但此时也拿不到矛盾。
8. **$\theta$ 的 even–odd 周期是 Goldberg 2020 的正式课题**（Def 1.2、Conjecture 4.1、Thm 4.2/4.12/4.19）；任何只重算 $\theta$ 局部结构的路线属于文献重复。

---

## §7 自检声明

- **只做了一轮初筛**：三个变体每个只写「能证的一小段 + 死亡机制」，未展开完整证明、未提交完整推导。
- **未触碰四大绝对禁区**：没有使用「共同见证 / 相干超幂 / 种子级共同见证 / 可数测试同步 / 可数辅助行打包为 $j$-相容种子系统」；未回到第 19–27 轮的全序读数 $R(t)$、外壳 $H_B$、`LagCancellation`；未用「最小失败秩 $\rho^*\ge\kappa\Rightarrow j(\rho^*)>\rho^*$」；未把 $\mathcal J$ 扩成弱正规理想、未造 $S\in\mathcal I^+\land j(S)\in\mathcal I$、未用 $Q_i$ 尾列证 $j\restriction\mathrm{HOD}$ 的 $\omega$-可和性。
- **四道红线逐条过检**：B1（2.3、2.4 的 B1d、2.5 的 N1–N3）、B2（3.3、3.4）、B3（4.2）均点名了命中的红线与不可用资源。
- **只读纪律**：未修改任何已有主线或评估文件；本批只写了 `work/ds_NS2_cardinal_arithmetic_pcf.md`。未新建或修改 Lean 文件。未读 `work/gpt_log/`，未读 `D:\CodexData\`。
- **未做越界断言**：全篇把 $\mathsf{ZF}(j)$ 当未决；「已证」均限定为「$\mathsf{ZF}(j)$（或 $\mathsf{ZF}$）内一小段的纸面推导」；「0 SURVIVED」只指本方向本轮未找到可推进候选，不代表证明路线终止。
- **skill 目录检查**：可用 skill 为 `diagnose-windows-sandbox-acl`、`dsh-doc`、`game-client-to-server-reverse`、`kiant-hoi4-*`、`minimax-h3-local-pipeline`、`nms-base-build`、`office`、`office-docx`、`office-pptx`、`office-xlsx`、`ppt-master`；**无集合论/无选择基数算术匹配者**（任务书亦预期「通常无匹配」），未加载任何 skill，按任务书直接执行。

### 7.1 与第 19–24 轮读数框架的关系（确认未触碰禁区 2）

- **对象不交**：本文从头到尾的操作对象是 $\theta_\alpha$、$\lambda^+$、$C$、$\aleph(\cdot)$、$\mathrm{cf}$——序数与基数的 ZF 算术对象。**没有出现**全序读数 $R(t)$、轨道外壳 $H_B$、`LagCancellation`、覆盖族、种子、正族、$B_D$ 等第 19–24 轮的任何对象。
- **不依赖 (R1)–(R10)**：`26_deepseek_round4_summary.md` §4.3 的 T2 模型说明读数抽象（(R1)–(R10)）可被满足、不能自证矛盾；T2 与本方向**完全无关**：本方向不做读数，不做「同一读数 vs 不同见证」的两图论证，也不使用 oracle/表计数。
- **不依赖禁区 1/3/4**：未提共同见证、未提相干超幂、未提 $\rho^*$、未提 $\mathcal I^+$、未提 $Q_i$ 尾列与 $j\restriction\mathrm{HOD}$ 的 $\omega$-可和性。

---

## §9 本轮可引用的短引理清单（全部在 $\mathsf{ZF}(j)$ 内、无选择）

| 编号 | 陈述（$\mathsf{ZF}(j)$ 内） | 证明位置 |
|---|---|---|
| L1 | $\lambda=\sup_n\kappa_n$ 是基数、$\mathrm{cf}^V(\lambda)=\omega$、$j(\lambda)=\lambda$，且 $\lambda$ 是 $>\kappa$ 的最小 $j$-不动点 | (F1) |
| L2 | $j(\lambda^{+n})=\lambda^{+n}$ 对一切 $n<\omega$；$j\restriction\lambda^+$ 是 $(\lambda^+,<)$ 的非平凡初等自嵌入 | (F2)/(F5) |
| L3 | $C$ 对一切共尾度的上确界封闭，且在 Ord 中无界；$C\cap\lambda^+$ 在 $\lambda^+$ 中闭且无界；但 $|C\cap\lambda^+|=\lambda^+$ 不可证 | (F3) |
| L4 | $\theta_{\lambda}=\sup_n j^n(\theta_\kappa)$；且「$\theta_\kappa$ 是 $j$-不动点」或「$\mathrm{cf}^V(\theta_\lambda)=\omega$ 且 $\theta_\lambda$ 是最小 $\ge\theta_\kappa$ 的不动点」 | 2.2（B1.1/B1.2） |
| L5 | $\theta_\lambda$ 强极限、$\theta_{\lambda+1}=(\theta_\lambda)^+$ 且两者都是 $j$-不动点；对极限 $\alpha$，$\theta_\alpha$ 也等于 $V_\alpha$ 内良序型上确界 | (F6) |
| L6 | 若 $f$ 由 $j$ 无参数定义（$j(f)=f$）且 $f:[\lambda^+]^\omega\to\lambda^+$，则 $f``[C]^\omega\subseteq C$ | B1b $(\dagger)$ |

*（L1–L6 都短、无选择、无矛盾；**不**构成任何存活候选，只供后续复核与「别重证」查表用。）*

---

## §10 边界文献（仅用于校准，不用于结论）

- Kunen 1971（ZFC 下无 $j:V\to V$；组合半用 $\omega$-Jónsson 函数）。
- Bagaria–Koellner–Woodin, *Large cardinals beyond choice* (2019)：Reinhardt/Berkeley 层级；$\mathrm{DC}_\lambda$ 失败。
- Goldberg, *Even ordinals and the Kunen inconsistency*（arXiv:2006.01084，2020/2021）：$\theta_\alpha$ 定义（Def 1.2）、even–odd 周期、Conjecture 4.1、Thm 4.2/4.12/4.19；讲义 https://math.berkeley.edu/~goldberg/Slides/EvenOrdinalsAndTheKunenInconsistency.pdf
- Goldberg–Schlutzenberg（rank-Berkeley）；Lücke 2024 讲义（$\lambda$ 为 cf $\omega$ 且在 HOD 正则）：https://www.math.uni-hamburg.de/personen/luecke/talks/Vienna_2024_talk.pdf
- Woodin：$j:V_{\lambda+2}\to V_{\lambda+2}+\mathrm{DC}_\lambda\Rightarrow\lambda^+$ 可测（$\omega$-club 滤子为 $\lambda^+$-完备超滤），见 Goldberg 2020 §5 引述。
- Hamkins, *Inconsistency of a super-Reinhardt cardinal*（2017）：$\mathsf{ZF}+j+\mathrm{DC}_\lambda$ 不一致。https://jdh.hamkins.org/wp-content/uploads/2017/12/choiceless-Jan-2-2018-b.pdf
- Schlutzenberg, *Reinhardt cardinals and iterates of $V$*（arXiv:2002.01215, 2020）；*On the consistency of ZF with an elementary embedding from $V_{\lambda+2}$ into $V_{\lambda+2}$*（arXiv:2006.01077）。
- Feferman–Levy 型模型（$\mathsf{ZF}$ 中 $\mathrm{cf}(\omega_1)=\omega$）——用于 (F4)。
