# NS1 方向 A 一轮初筛：超幂线性迭代与直接极限良基性

- 日期：2026-12-28　执行：ns1-ultrapower（task-30）　任务书：`work/27_deepseek_new_directions_screening.md` §二 NS1
- 性质：**一轮死胡同初筛（1-Round Screening Only）**。只写本文件；未改任何主线/评估文件；未新建 Lean；未读 `work/gpt_log/` 或 `D:\CodexData\`；未对 $\mathsf{ZF}(j)$ 做“证伪/证相容”的越界断言。
- **结论先行：本方向 0 个存活。** 三个变体全部判死；死法不是“暂时没想通”，而是被一条已发表定理（Schlutzenberg 2020, Lemma 3.3）与两条结构性障碍提前封死。

---

## 0　摘要表

| 变体 | 命题要点 | 裁决 | 死亡机制 / 备注 | 推荐优先级 |
|---|---|---|---|---|
| **V1** | 把 $(V,j)$ 的线性迭代 $(M_\alpha,i_{\alpha\beta})$ 推到某个极限步 $\eta$（$\omega$、$\omega_1$、任意极限 $\ge\lambda$），问 $M_\eta$ 是否非良基 | **DEAD END** | 直接撞 **Schlutzenberg, arXiv:2002.01215, Lemma 3.3**：$\mathsf{ZF}(j)$ 中 $\forall\alpha\in\mathrm{Ord}$，$M_\alpha$ 良基且 $\models\mathrm{ZFR}$，$i_{\alpha\beta}$ 初等且 $\in$-共尾；证明只用最小反例与初等性，不用 $\mathsf{DC}$ | 弃 |
| **V2** | 由同一个 $j$ 造两个“不同”直极限，借 Goldberg–Schlutzenberg 的唯一性/吸收性得到两个不相容的 $N,N'$ | **DEAD END** | 同一有向系统的直极限在同构意义下唯一（集合大小指标下取最小共尾元，不需选择）；吸收律 $(\widetilde M_\beta)^{M_\alpha}=M_{\alpha+\beta}$ 把“迭代的迭代”并回同一条链；只有一个 $j$ 时没有第二条链 | 弃 |
| **V3** | （自拟）推到类长 $\mathrm{Ord}$ 的直极限 $N_{\mathrm{Ord}}$，取极限临界点 $c=\operatorname{crit}(j_{\mathrm{Ord}})$，试图得到“临界点高于一切 $\kappa_\alpha$”的 $\mathrm{ZFR}$ 模型 | **DEAD END** | 序数部分出现**高于一切实际序数**的元素 $c_\alpha=[\alpha,\kappa_\alpha]$：类直极限非集合式、无传递坍缩，$j_{\mathrm{Ord}}$ 固定一切序数却移动 $c_\alpha$，因而不可能初等；$N_{\mathrm{Ord}}$ 不是 $\mathrm{ZFR}$ 模型 | 弃 |

---

## 0.1　记号、文献锚点与“两腿”判据

**记号.** 全程在 $\mathsf{ZF}(j)$（$\mathsf{ZF}$ 的语言加类谓词 $j$，分离/替代允许出现 $j$）中。$j:V\to V$ 非平凡初等，$\kappa=\operatorname{crit}(j)$，$\kappa_n=j^n(\kappa)$，$\lambda=\kappa_\omega(j)=\sup_{n<\omega}\kappa_n$；$j(\lambda)=\lambda$。

**Schlutzenberg 的线性迭代（arXiv:2002.01215，Definition 3.2）.** $M_0=(V,j)$，且对 $\alpha\le\beta\in\mathrm{Ord}$ 定义 $M_\alpha=(N_\alpha,j_\alpha)$、$i_{\alpha\beta}$：
$$M_{\beta+1}=(N_\beta,\,j_\beta(j_\beta)),\qquad i_{\alpha,\beta+1}=j_\beta\circ i_{\alpha\beta};$$
极限 $\eta$ 处 $M_\eta=\varinjlim_{\beta<\eta}M_\beta$，$i_{\alpha\eta}$ 为直极限映射，$i_{\alpha\alpha}=\mathrm{id}$，$i_{\alpha\gamma}=i_{\beta\gamma}\circ i_{\alpha\beta}$。

**已核对的关键事实（均取自同一文献原文）.**

- **(F1)** Definition 3.2：上述递归；并指出 $M_\alpha$ 若良基则取传递坍缩。
- **(F2)** **Lemma 3.3**：对所有 $\alpha\in\mathrm{Ord}$，$M_\alpha$ 良基，$M_\alpha=(N_\alpha,j_\alpha)\models\mathrm{ZFR}$，且 $i_{\alpha\beta}$ 初等、$\in$-共尾。文献明说其证明是“单正规测度线性可迭代性的通常证明”（Hamkins 在 MathOverflow 指出）。
- **(F3)** 有限步：$N_n=V$（$n<\omega$）；$i_{0,n}:V\to V$ 初等。
- **(F4)** **Theorem 3.7**：$\mathrm{HOD}\subseteq N_\omega$，$\mathrm{Hull}^{(V,M_\omega)}(N_\omega)=N_\omega$；$(\lambda^+)^{N_\omega}<\lambda^+$，且 $(\lambda^+)^{N_\omega}$ 是 $\omega\times\lambda$ 的满射像；$\lambda$ 在 $\mathrm{HOD}$ 中 greatly Mahlo、在 $\mathrm{HOD}^{N_\omega}$ 中弱紧、在 $V$ 中 $N_\omega$-Berkeley。
- **(F5)** **Theorem 3.14**：每个集合在 $N_\alpha$ 上 set-generic。**Theorem 3.19**：$\alpha\ge\omega\Rightarrow N_\alpha$ 不是 $V$ 的 set-ground。
- **(F6)** **Theorem 3.21 + §3.5**：$V\ne\mathrm{Hull}^{(V,M_\omega)}(N_\omega\cup X)$ 对每个集合 $X$；$j\!\upharpoonright\!\mathrm{Ord}$ 不能由参数与谓词 $(N_\omega,j_\omega)$ 定义（强化 Suzuki）。
- **(F7)** **Theorem 3.25**：$J=\bigcap_{\alpha\in\mathrm{Ord}}N_\alpha$ 是传递真类；$i_{\alpha\beta}\!\upharpoonright\!J$ 初等；$\mathrm{HOD}\not\subseteq J$；$j\!\upharpoonright\!V_{\kappa_\omega}^{J}$ 不在 $J$ 上 set-generic。
- **(F8)** **Goldberg–Schlutzenberg, arXiv:2006.01103, Theorem 6.1**：$\lambda=\kappa_\omega(j)$ 时，$\forall\alpha\ge\lambda\ \forall\eta<\lambda\ \exists k:V_\alpha\to V_\alpha$ 初等，$\operatorname{crit}(k)>\eta$ 且 $\kappa_\omega(k)=\lambda$。**只给集合大小嵌入，且 $\operatorname{crit}<\lambda$。**
- **(F9)** Schlutzenberg 在 Lemma 3.3 前注明：单正规测度的线性可迭代性（以及 $\mathrm{I0}$ 及其推广的迭代，引 Woodin [20]）是已知的；本文的（V,j）迭代证明仿照前者。

**“两腿”判据（本轮反复使用）.** 反证 $\mathsf{ZF}(j)$ 需要两条 $\mathsf{ZF}(j)$-定理互相矛盾。迭代产出的对象（$M_\alpha$、$N_\alpha$、$J$、直极限）是**由 $j$ 定义出的类结构**；“某迭代非良基”本身只是关于该结构的定理，不是 $\bot$。迭代线要产生 $\bot$，必须至少满足下列之一：

- **(腿 A)** 从 $\mathsf{ZF}(j)$ 推出某个 $M_\eta$ **必非良基**，同时 Lemma 3.3 推出它**必良基**；或
- **(腿 B)** 迭代让某个本应被 Kunen/不可定义性排除的对象**变得可定义 / amenable**，从而在内部模型里触发 $\mathsf{ZFC}$ 的 Kunen 定理。

本轮三个变体在这两条上都失败：没有腿 A（没有“必非良基”的独立证明）；也没有腿 B（非可定义性反而在文献里被加强，F6）。

---

## 0.2　三个出口的“两腿”对照

| 想走的出口 | 需要的两条腿 | 现实 |
|---|---|---|
| 非良基极限步（V1） | ① $\mathsf{ZF}(j)\vdash\exists\eta$ 极限使 $M_\eta$ 非良基；② Lemma 3.3 给 $\forall\alpha$ 良基 | ① 不存在；② 是定理。**先手已死** |
| 两个不相容直极限（V2） | ① 由单个 $j$ 定义出**第二个独立系统**；② 两系统直极限不等且某唯一性迫使相等 | ① 被吸收律/共尾子链同构否掉；第二个 $j'$ 不在 $\mathsf{ZF}(j)$；② 唯一性只对同系统成立 |
| 类长 $\mathrm{ZFR}$ 模型（V3） | ① $N_{\mathrm{Ord}}$ 传递且 $\models\mathrm{ZFR}$；② 与 Thm 6.1（或 Kunen）冲突 | ① 序数部分非集合式，不成立；② 论域错误 |
| Amenable 化 / HOD-Kunen | ① $N_\omega$ 或 $J$ 使 $j\!\upharpoonright\!\mathrm{HOD}$ amenable；② HOD 内 Kunen | ① F6 给出不可定义性，堵死；② 属 NS4，且需要 HOD 猜想类输入 |

---

## 1　V1：极限步直极限的非良基性

### 1.1　精确命题与量词

设 $j:V\to V$ 非平凡初等，$M_\alpha$ 如上（Definition 3.2）。待检命题：

$$
(\mathrm{T1})\qquad \exists\eta\in\mathrm{Ord}\ \big[\eta\ \text{是极限}\ \wedge\ M_\eta\ \text{非良基}\big],
$$

或其加强：“$\exists\eta\ge\lambda$ 使 $\mathrm{Ord}^{M_\eta}$ 有非良基部分，且 $i_{0\eta}$ 把某序数映入其中”。题面提到的 $\eta=\omega$、$\omega_1$、以及“超过 $\lambda$ 的正则步”都在这一量词内。

**量词注记.** 在 $\mathsf{ZF}$ 中 $\omega_1$ 未必正则（Feferman–Levy 模型给出 $\operatorname{cf}(\omega_1)=\omega$）；因此像“取 $\omega_1$ 作为正则迭代步”的写法本身暗用 $\mathsf{DC}$，属于红线 2 的偷渡。好在 (T1) 对所有 $\eta\in\mathrm{Ord}$ 陈述，不需要正则性。

### 1.2　死亡机制（Lemma 3.3 的证明梗概）

1. 后继步 $M_{\beta+1}$ 与 $M_\beta$ **同宇宙** $N_{\beta+1}=N_\beta$，只换谓词 $j_{\beta+1}=j_\beta(j_\beta)$；故良基性只可能在极限步失败。
2. 设 $\eta$ 是最小使 $M_\eta$ 非良基的序数。于是 $\mathrm{Ord}^{M_\eta}$ 有非良基部分；取最小序数 $\lambda_0$ 使 $i_{0\eta}(\lambda_0)$ 落入其中。
3. 直极限的元来自某个更早的集合大小阶段，故存在 $\alpha<\eta$ 与 $\lambda_1$，使
   $$\lambda'=i_{0\alpha}(\lambda_0)>\lambda_1,\qquad i_{\alpha\eta}(\lambda_1)\in\text{非良基部分}.$$
4. 令 $\eta'=i_{0\alpha}(\eta)\ge\eta$。由 $i_{0\alpha}$ 对含谓词公式的初等性，$M_\alpha\models$“$\eta'$ 是最小使 $\widetilde M_\gamma$ 非良基的 $\gamma$”。因 $M_\alpha$ 良基、$(\widetilde M_\beta)^{M_\alpha}=M_{\alpha+\beta}$、$\alpha+\eta'=\eta$，得 $\eta'=\eta$，于是 $\widetilde M_\eta^{M_\alpha}=M_\eta$。
5. 再次用初等性，$M_\alpha\models$“$\lambda'$ 是最小使 $\widetilde i_{0\eta}(\xi)$ 落入非良基部分的 $\xi$”。但 $\widetilde i_{0\eta}^{M_\alpha}=i_{\alpha\eta}$，而第 3 步的 $\lambda_1<\lambda'$ 已满足 $i_{\alpha\eta}(\lambda_1)$ 非良基——矛盾。

**锋利点.** 这不是“良基结构的直极限仍良基”这种**在 $\mathsf{ZF}$ 中并非定理**的一般命题（见红线 2），而是专门利用“后继步同宇宙、极限步可由初等性回拉、最小反例在最小步上自指”的结构论证。换言之：**自嵌入 $j:V\to V$ 的初等性本身把整条迭代内化了**——正是任务书“重点排雷”所问的第二种情形。

### 1.3　片段版（j 限制到 V_{λ+1} / L(V_{λ+1})）会被红线 1 判死

若把 (T1) 写在 $j\!\upharpoonright\!V_{\lambda+1}$ 或 $j\!\upharpoonright\!L(V_{\lambda+1})$ 上，得到的分别是 $\mathrm{I1}$ 线性迭代与 Woodin 的 $\mathrm{I0}$ 迭代。它们都在已知的 `一致` 强度内（$\mathsf{ZFC}+\mathrm{I1}$、$\mathsf{ZF}+\mathrm{I0}$，F9）。因此：

- 任何**只用片段**的矛盾论证，都会在 $\mathsf{ZFC}+\mathrm{I1}$ 或 $\mathsf{ZF}+\mathrm{I0}$ 中照样跑通，与已知一致性冲突——直接按红线 1 判死；
- 本轮更强：片段版的 (T1) 也不成立（同一最小反例证明对它同样有效）。所以这条路线连“可否”的悬念都没有。

### 1.4　四道红线逐条

| 红线 | 检查 | 结论 |
|---|---|---|
| 1　$\mathrm{I0}/\mathrm{I1}$ 校准 | 片段版落入 Woodin $\mathrm{I0}$ 迭代 / 标准 $\mathrm{I1}$ 迭代（F9），与 $\mathsf{ZF}+\mathrm{I0}$、$\mathsf{ZFC}+\mathrm{I1}$ 相容 | 片段版踩线；全局版不产生矛盾 |
| 2　无选择底线 | Lemma 3.3 只用序数取最小、初等性、替换；不取代表、不用 $\mathsf{AC}$、$\mathsf{DC}$、$\mathsf{AC}_\omega$、超滤子引理；**没有**把“直极限保良基”当一般定理用 | 过 |
| 3　已知文献边界 | 这正是 Schlutzenberg 2020 的 Lemma 3.3；它推出结构定理（F4–F7），**不推出 $\bot$**；也非重证 $\mathsf{AC}$/$\mathrm{DC}_\lambda$ 失败 | 过（无 $\bot$） |
| 4　只读纪律 | 仅读任务书、`work/26`、`work/05_literature.md`、`STATUS.md` 与公开预印本；只写本文件 | 过 |

### 1.5　两个重点排雷的正面回答

**(a) “无 $\mathsf{DC}$ 时形成第 $\omega$ 步超幂，良基性本就会失效吗？”**

对这个**特定系统**不会。两件事必须分开：

- **一般警示**：$\mathsf{ZF}$ 中“良基结构沿可数链的直极限仍良基”不是定理；其通常证明要用可数选择挑代表/造下降链。缺 $\mathsf{DC}$ 时，“非良基”甚至不必有 $\omega$-下降链见证。$\omega_1$ 也未必正则。**所以任何以“$\omega_1$ 是正则步、直极限保良基”为用法的写法都暗用 $\mathsf{DC}$ 级选择。**
- **本系统的特殊性**：$M_0=(V,j)$ 是自嵌入，后继步不换宇宙，极限步的每个元素都来自某个更早的集合大小阶段；Lemma 3.3 的最小反例论证只用初等性，**不使用任何一般直极限定理**。故从 $\mathsf{ZF}(j)$ 出发，$\omega$ 步、$\omega_1$ 步、任意 $\eta\in\mathrm{Ord}$ 步**全部良基**。

**(b) “即便没有 $\mathsf{DC}$，$j$ 自身的初等性能直接内嵌保证迭代良基吗？”**

**能**——这正是 Lemma 3.3 的实际机制：最小非良基步若存在，元素性把它回拉到更小步并自指矛盾；等价地说，整条迭代由 $j$ 的初等性“自我实现”，没有外部选择成分。因此迭代良基性**不是**新大基数原则，而是 $\mathsf{ZF}(j)$ 的定理；它推不出矛盾（若推得出，会与 Schlutzenberg 的整篇结构理论冲突）。

### 1.6　定量细节（便于复核）

- $i_{0,n}(\kappa)=\kappa_n$（$n<\omega$）；$i_{0,\omega}(\kappa)=\lambda$。
- $N_\omega\neq V$（否则 $i_{0,\omega}$ 的临界点 $\kappa$ 被映到 $\lambda$，与满射性冲突；更直接地，Theorem 3.19 给出 $N_\omega$ 不是 set-ground）。
- $\operatorname{crit}(j_\omega)=\lambda$，且 $j_\omega(\lambda)=i_{0,\omega}(\kappa_1)>\lambda$；而原嵌入 $j(\lambda)=\lambda$。二者是**不同的嵌入**（$j_\omega$ 定义在 $N_\omega$ 上），不矛盾。
- $(\lambda^+)^{N_\omega}<\lambda^+$ 是**无选择基数算术**的定理，不是对 $\lambda^+$ 的否定。
- $i_{0,\omega}$ 是直极限映射，不是“$j$ 的 $\omega$ 次幂 $j^\omega$”；不可把 $i_{0,\omega}$ 与 $j^n$ 的极限混同。

### 1.7　裁决

$(\mathrm{T1})$ 的否定是 $\mathsf{ZF}(j)$ 定理。**V1 = DEAD END，优先级 弃。** 附带产出（可复用）：$M_\alpha$ 良基、$\mathrm{HOD}\subseteq N_\omega$、$(\lambda^+)^{N_\omega}<\lambda^+$ 等是进一步构造的资源，不是反证路线。

---

## 2　V2：两个不相容的直极限（唯一性 / 吸收性）

### 2.1　精确命题与量词

待检命题：存在两个由 $j$ 定义的线性迭代系统 $\mathcal S_1,\mathcal S_2$（例如同一 $\mathrm{Ord}$ 链的两个共尾子链；$(V,j)$ 的自迭代与从某个 $i_{0,n}$ 出发的迭代；或种子超幂迭代与自迭代），其直极限 $N_1,N_2$ 满足

$$
(\mathrm{T2})\qquad \exists\gamma\in\mathrm{Ord}\ \big[i^{(1)}_{0,\infty}(\gamma)\ne i^{(2)}_{0,\infty}(\gamma)\big]
\quad\text{或}\quad N_1\not\cong N_2\ \text{（在应有的唯一性下）}.
$$

（题面所谓“在某高于 $\lambda$ 的层级导出两个不相容的直接极限”。）

### 2.2　死亡机制

**(a) 同系统换共尾子链不产生新极限.** 设指标为一个序数 $\eta$（集合大小）与共尾 $C\subseteq\eta$。映射
$$\Phi:\varinjlim_{\alpha\in C}M_\alpha\to\varinjlim_{\alpha<\eta}M_\alpha,\qquad [\!\alpha,x\!]\mapsto[\alpha,x]$$
是规范同构。满射：给定 $[\alpha,x]$，取 $\beta=\min(C\setminus\alpha)$（$C$ 是序数集，有最小；**不需选择**），则 $[\alpha,x]=[\beta,i_{\alpha\beta}(x)]$。单射：若 $[\alpha,x],[\alpha',x']$ 在 $\eta$-极限中相等，则在某 $\gamma\ge\alpha,\alpha'$ 处 $i_{\alpha\gamma}(x)=i_{\alpha'\gamma}(x')$；取 $\delta=\min(C\setminus\gamma)$，则两元在 $C$-极限中也相等。故两个共尾表述给不出 (T2)。

**(b) 吸收律：迭代的迭代还是同一条链.** Lemma 3.3 的证明用到
$$(\widetilde M_\beta)^{M_\alpha}=M_{\alpha+\beta}.$$
因此从 $M_n$（或从有限迭代 $i_{0,n}:V\to V$）重新开始迭代，得到的正是原链的尾段 $M_{n+\beta}$；移位映射满足 $i_{\alpha\gamma}=i_{\beta\gamma}\circ i_{\alpha\beta}$。**“用有限迭代另起炉灶”不会得到第二个系统**——它被吸收回原系统。特别地，$n<\omega$ 时 $N_n=V$ 且 $i_{0,n}:V\to V$ 是原系统第 $n$ 段，不是独立的第二个 Reinhardt。

**(c) 种子超幂迭代也在同一理论内.** 由 $j$ 导出 $U=\{X\subseteq\kappa:\kappa\in j(X)\}$。在 $\mathsf{ZF}(j)$ 中 $U$ 是 $\kappa$ 上正规的 $\kappa$-完备超滤子：

- **$\kappa$-完备**：设 $\mu<\kappa$ 且 $\langle X_\xi:\xi<\mu\rangle$ 各属 $U$。$j$ 固定 $\mu$，故 $j(\bigcap_{\xi<\mu}X_\xi)=\bigcap_{\xi<\mu}j(X_\xi)$；而每个 $j(X_\xi)\ni\kappa$，故 $\kappa\in j(\bigcap X_\xi)$，即 $\bigcap X_\xi\in U$。
- **正规**：设 $f:\kappa\to\kappa$ 在 $U$-大集上回归，$X=\{\alpha:f(\alpha)<\alpha\}\in U$。则 $\kappa\in j(X)$，故 $j(f)(\kappa)<\kappa$；令 $\beta=j(f)(\kappa)$，则 $\kappa\in j(\{\alpha:f(\alpha)=\beta\})$，即 $f$ 在 $U$-大集上取常值 $\beta$。

有限步超幂都**内部实现**于 $V$：$k_1([f])=j(f)(\kappa)$ 给出 $\mathrm{Ult}(V,U)$ 到 $V$ 的一个 $\in$-嵌入（良基性立得，不需选择）；后继各步用同样的“种子”$j^n(\kappa)$ 实现。极限步正是单正规测度线性迭代的标准情形（F9）。因此种子迭代也给不出“必非良基”的第二极限。退一步说，即使某个极限步的良基性证不出来，**“该极限非良基”也只是关于一个可定义类结构的陈述，不是 $\bot$**（两腿判据的腿 A 仍缺）。

**(d) 唯一性的准确含义.** 由同一 $U$ 得到的**典范超幂映射**唯一（同构意义下），但这不意味着由 $U$ 唯一确定原嵌入 $j$：$j=k\circ i_U$ 中的因子映射 $k:\mathrm{Ult}(V,U)\to V$ 可以不相同。因此“唯一性”既不能用来把 $j$ 与别的嵌入强行比较，也不能制造矛盾。

**(e) 唯一可能的第二系统来源.** 是**第二个真正独立的** Reinhardt 嵌入 $j'$。$\mathsf{ZF}(j)$ 只给一个 $j$；两个不同 Reinhardt 的**比较/联合迭代**在文献中没有理论，也不由单个 $j$ 推出。若外加“存在第二个 $j'$”作为新假设，那已不是 $\mathsf{ZF}(j)$ 的反证，而是新的双 Reinhardt 假设（且比较问题本身是开放的，不是 $\bot$）。

### 2.3　“吸收性”结论不是矛盾（逐条核对）

- $\mathrm{HOD}\subseteq N_\omega$（F4）与“存在 $\alpha$ 使 $\mathrm{HOD}\not\subseteq N_\alpha$”（同定理）不冲突：前者是 $\omega$ 层，后者是别的 $\alpha$。
- $N_\alpha$（$\alpha\ge\omega$）不是 $V$ 的 set-ground（F5），而每个集合在 $N_\alpha$ 上 set-generic（F5）：这是“逐集合 generic 但无单一 generic”的无选择现象，正是可能情形，不含矛盾。
- $J=\bigcap_{\alpha\in\mathrm{Ord}}N_\alpha$ 是传递真类且 $\mathrm{HOD}\not\subseteq J$（F7）：与 $\mathrm{HOD}\subseteq N_\omega$ 相容（$J$ 比每个 $N_\alpha$ 都小）。
- $(\lambda^+)^{N_\omega}<\lambda^+$（F4）：$\mathsf{ZF}$ 中后继基数可奇异，这不是对 $\lambda^+$ 的矛盾。
- $j\!\upharpoonright\!\mathrm{Ord}$ 对 $(N_\omega,j_\omega)$ 不可参数定义（F6）：这是**堵死** amenable 化的定理，不是两极限相撞。

### 2.4　四道红线逐条

| 红线 | 检查 | 结论 |
|---|---|---|
| 1　$\mathrm{I0}/\mathrm{I1}$ 校准 | 若把 T2 的“两个极限”写在 $j\!\upharpoonright\!V_{\lambda+1}$ 或 $L(V_{\lambda+1})$ 上，即 $\mathrm{I1}$ 线性迭代 / $\mathrm{I0}$ 迭代比较，属已知可迭代的 $\mathrm{I0}$ 理论，与 $\mathsf{ZF}+\mathrm{I0}$ 相容，红线 1 直接判死；写成全局 $j$ 时则被 (a)(b) 封死 | 片段版踩线；全局版被结构事实封死 |
| 2　无选择底线 | (a) 取最小共尾元只用序数良序；(b) 吸收律是元素性，不用选择；(c) 正规测度的存在与有限实现不用选择（上述验证全在 $\mathsf{ZF}(j)$ 内）。**不**使用“$\omega_1$ 正则”、不取代表、不用超滤子引理 | 过 |
| 3　已知文献边界 | 唯一性/吸收性 / 非 set-ground / generic / HOD 结论都是 Schlutzenberg 2020（F4–F7），已发表且相容；没有纯 $\mathsf{ZF}(j)$ 的 $\bot$ | 过（无越界） |
| 4　只读纪律 | 同 V1 | 过 |

### 2.5　裁决

$(\mathrm{T2})$ 的两种来源都失败：同系统换共尾子链得到规范同构；换初始段被吸收律并回原链；只有第二个独立 $j'$ 才能给新系统，而 $\mathsf{ZF}(j)$ 不给。**V2 = DEAD END，优先级 弃。** 即使假设第二个 $j'$，比较问题也只会变成新的开放大基数理论，不是从 $\mathsf{ZF}(j)$ 推 $\bot$。

---

## 3　V3（自拟）：类长 $\mathrm{Ord}$-直极限与“极限临界点”

### 3.1　精确命题与量词

令 $N_{\mathrm{Ord}}=\varinjlim_{\alpha\in\mathrm{Ord}}M_\alpha$ 为**类长**（指标集是真类 $\mathrm{Ord}$）直极限，$j_{\mathrm{Ord}}$ 为谓词 $j_\alpha$ 的直极限。待检命题：

$$
(\mathrm{T3})\qquad N_{\mathrm{Ord}}\ \text{是传递真类且}\models\mathrm{ZFR},\quad
j_{\mathrm{Ord}}\ \text{初等},\quad
\operatorname{crit}(j_{\mathrm{Ord}})=\sup_{\alpha\in\mathrm{Ord}}\operatorname{crit}(j_\alpha),
$$

从而得到“临界点高于一切 $\kappa_\alpha$（因而是 $j$ 的固定点、且 $>\lambda$）的 $\mathrm{ZFR}$ 模型”，并以此与 Goldberg–Schlutzenberg Theorem 6.1（集合大小嵌入必有 $\operatorname{crit}<\lambda$）冲突。

### 3.2　死亡机制（可逐行验算）

记 $\kappa_\alpha=\operatorname{crit}(j_\alpha)$（$\alpha\in\mathrm{Ord}$）。由 $j_{\beta+1}=j_\beta(j_\beta)$ 得 $\kappa_{\beta+1}=j_\beta(\kappa_\beta)>\kappa_\beta$，极限步取上确界；故 $\alpha\mapsto\kappa_\alpha$ 严格增且 $\kappa_\alpha\ge\alpha$，于是**在 $\mathrm{Ord}$ 中无界**。

在类直极限的序数部分（即 $\mathrm{Ord}$ 沿 $i_{\alpha\beta}$ 的直极限）考虑
$$c_\alpha:=[\alpha,\kappa_\alpha]\qquad(\alpha\in\mathrm{Ord}).$$

1. **所有 $c_\alpha$ 相等。** 因 $i_{\alpha\beta}(\kappa_\alpha)=\kappa_\beta$（后继由定义，极限由连续性），故 $[\alpha,\kappa_\alpha]=[\beta,\kappa_\beta]$；记共同值为 $c$。
2. **$c$ 高于一切实际序数 $\delta$。** 给定 $\delta\in\mathrm{Ord}$，取 $\beta$ 使 $\kappa_\beta>\delta$。对 $\gamma>\beta$，$i_{\beta\gamma}$ 的临界点为 $\kappa_\beta>\delta$，故 $[\beta,\delta]=\delta$（其前驱恰是 $[\beta,\varepsilon]$、$\varepsilon<\delta$，序型为 $\delta$）。于是
   $$c=[\beta,\kappa_\beta]>[\beta,\delta]=\delta.$$
3. **更一般地**，对任意 $\alpha$ 与 $\gamma>\kappa_\alpha$，$[\alpha,\gamma]$ 都高于一切实际序数：取 $\beta$ 使 $\kappa_\beta>\delta$，则 $i_{\alpha\beta}(\gamma)>i_{\alpha\beta}(\kappa_\alpha)=\kappa_\beta>\delta$。

所以 $\mathrm{Ord}$ 沿 $i_{\alpha\beta}$ 的类直极限有一个元素 $c$，其**前驱是真类**（包含所有实际序数）。这个类序不是集合式（set-like）的，不能取传递坍缩；$c$ 不是任何 $\mathsf{ZF}$ 序数。

后果：

- **$j_{\mathrm{Ord}}$ 固定一切实际序数。** 对 $\delta$ 取 $\beta$ 使 $\kappa_\beta>\delta$，则 $\delta=[\beta,\delta]$，且
  $$j_{\mathrm{Ord}}(\delta)=j_{\mathrm{Ord}}([\beta,\delta])=[\beta,j_\beta(\delta)]=[\beta,\delta]=\delta.$$
- **但 $j_{\mathrm{Ord}}$ 移动 $c$。** $j_{\mathrm{Ord}}(c)=[\alpha,j_\alpha(\kappa_\alpha)]=[\alpha,\kappa_{\alpha+1}]$；在 $\alpha+1$ 层比较，
  $$[\alpha,\kappa_{\alpha+1}]=[\alpha+1,j_\alpha(\kappa_{\alpha+1})]>[\alpha+1,\kappa_{\alpha+1}]=c,$$
  因为 $\kappa_{\alpha+1}>\kappa_\alpha=\operatorname{crit}(j_\alpha)$ 被 $j_\alpha$ 移动。
- **结论：$N_{\mathrm{Ord}}$ 不是传递类模型。** 若它是传递类且 $j_{\mathrm{Ord}}$ 初等，则“固定一切序数”的初等嵌入必为恒等（取秩最小被移动集合的标准论证），与 $j_{\mathrm{Ord}}(c)\ne c$ 矛盾。因此 (T3) 的前件不成立：**类长直极限非集合式、无传递坍缩，$j_{\mathrm{Ord}}$ 不初等，$N_{\mathrm{Ord}}\not\models\mathrm{ZFR}$。**
- **与 Thm 6.1 无冲突。** Thm 6.1 的 $k:V_\alpha\to V_\alpha$ 是集合大小结构，其 $\operatorname{crit}(k)<\lambda$；$N_{\mathrm{Ord}}$ 既不是 $V_\alpha$ 也不是传递模型，“$\sup_{\alpha\in\mathrm{Ord}}\kappa_\alpha$”根本不是序数（$\mathrm{Ord}$ 无上界）。把两者相比是**量词/论域错误**。

**为什么最小反例证明不能在 $\mathrm{Ord}$ 处跑.** Lemma 3.3 的证明要取“最小非良基步 $\eta$”；若唯一的坏处只在类长极限，那里没有“最小”也没有“上一步”，证明无法启动。这不是证明缺口，而是对象本身不满足所需性质（序数部分已有高于一切序数的元素，前驱类非集）。

### 3.3　四道红线逐条

| 红线 | 检查 | 结论 |
|---|---|---|
| 1　$\mathrm{I0}/\mathrm{I1}$ 校准 | T3 真正使用了全局 $j$ 与类长迭代，不是 $\mathrm{I1}/\mathrm{I0}$ 片段论证，故**不**因校准被判死；它死于“类直极限非集合式”的结构事实 | 不踩（仍死） |
| 2　无选择底线 | $\kappa_\alpha$ 无界与取最小共尾元只用序数/替换；类直极限的“非集合式”在 $\mathsf{ZF}$ 内可直接证明（前驱类是真类，不能成集）。**没有**把“Ord 有上确界”当序数用（$\mathrm{Ord}$ 无上界，正是障碍本身） | 过 |
| 3　已知文献边界 | 不是已知 $\bot$；Lemma 3.3 只对 $\alpha\in\mathrm{Ord}$（集合长度的类递归）陈述，类长 $\varinjlim_{\alpha\in\mathrm{Ord}}$ 不在其量词内；没有与 Thm 6.1 冲突 | 过（无越界） |
| 4　只读纪律 | 同 V1 | 过 |

### 3.4　子变体 V3′（一并判死）

“用 $j_{\mathrm{Ord}}$ 的临界点得到 $\operatorname{crit}>h$（$h>\lambda$）的初等嵌入”：$N_{\mathrm{Ord}}$ 无传递坍缩，$c$ 不是序数，“$\operatorname{crit}(j_{\mathrm{Ord}})$”不存在；且 Thm 6.1 只约束集合大小 $V_\alpha$ 的嵌入。**量词 $\exists$ 模型 $\forall h$ 的顺序错置**。判死。

### 3.5　裁决

$(\mathrm{T3})$ 的反例就是类直极限本身：序数部分有高于一切序数的元素，非集合式。**V3 = DEAD END，优先级 弃。** 附带**正面**结论（不是路线）：$\mathsf{ZF}(j)$ 中“任意集合长度的迭代都良基”（F2），但“类长极限是 $\mathrm{ZFR}$ 模型”**不成立**；两条一起把“用更长迭代得到更强模型”的幻想封死。

---

## 4　存活候选与最小试金石引理

### 4.1　清单

**0 个存活。** 本方向三个变体全部判死；没有“暂未发现明显阻碍”的候选，故**没有**“核心机制 + 新全局性质 + 最小试金石引理”需要提交。

### 4.2　为什么不能硬凑

- V1 的出口被 Lemma 3.3 直接取反；若要说“存活”，必须先假设 Lemma 3.3 的证明错，或假设“存在某个非良基的极限步”作为新的独立原则——两者都不是 $\mathsf{ZF}(j)$ 的定理，也不属于已知开放问题。
- V2 需要第二个独立 $j'$；单个 $j$ 的所有迭代（含有限迭代、种子迭代）都被吸收律并回同一条链。文中“唯一性/吸收性”只支持相容，不支持矛盾。
- V3 的“类长模型”不成立；把它当 $\mathrm{ZFR}$ 模型是论域错误，不是缺口。

### 4.3　若将来要“救活”，需要什么（仅作为封存问题，不是本轮路线）

1. `(OPEN-COMPARE)` 两个**独立** Reinhardt 嵌入的联合迭代/比较理论（不是单个 $j$ 的有限迭代）是否良基、是否可比较？目前文献无；也不是 $\mathsf{ZF}(j)$ 的推论。
2. `(OPEN-NONSL)` 能否在 $\mathsf{ZF}(j)$ 中造出一个**非集合式**但可用的类模型（例如另作截断）仍满足 $\mathrm{ZFR}$？本轮 V3 说明自然的 $\mathrm{Ord}$-极限不行；若有别的截断，仍需先回答“它凭什么推出 $\bot$”。
3. `(OPEN-AMENABLE)` $N_\omega$ 是否让 $j\!\upharpoonright\!\mathrm{HOD}$ 对 $\mathrm{HOD}$ amenable？**已被 Theorem 3.21/§3.5 的不可定义性结论堵住**（$j\!\upharpoonright\!\mathrm{Ord}$ 对 $(N_\omega,j_\omega)$ 都不可参数定义）；且该问题属 HOD/内模型线（NS4），不在 NS1。

### 4.4　“试金石”其实已经在文献里

- 对 V1，试金石就是 **Lemma 3.3** 本身（一轮内“可否”已由文献给定）；
- 对 V2，试金石是“**直极限对共尾子系统的规范同构 + 吸收律**”；
- 对 V3，试金石是“**$c_\alpha$ 高于一切序数**”的一行验算。

三条都一轮内可核，且都已核为“死”。

### 4.5　几个容易混淆的断言与澄清

1. **$N_\omega\neq V$**，也不是 set-ground（F5）；但 $\mathrm{HOD}\subseteq N_\omega$（F4）不意味着 $V=\mathrm{HOD}$ 或 $N_\omega=\mathrm{HOD}$。
2. **$N_\omega\models\mathrm{ZFR}$，故 $N_\omega\models\neg\mathsf{AC}$**：若 $N_\omega\models\mathsf{AC}$，则在 $N_\omega$ 内 $j_\omega$ 给出 $\mathsf{ZFC}$ 中的 $j:V\to V$，与 Kunen 定理（在 $\mathsf{ZFC}$ 内可证）矛盾。这是 $N_\omega$ 的定理，不是 $V$ 的矛盾。
3. **$j_\omega$ 与 $j$ 是不同嵌入**：$\operatorname{crit}(j)=\kappa$，$\operatorname{crit}(j_\omega)=\lambda$；$j(\lambda)=\lambda$ 而 $j_\omega(\lambda)>\lambda$。互不冲突。
4. **$N_n=V$ 只对 $n<\omega$**；极限步 $N_\omega$ 起才是真内模型。不要把“有限步未换宇宙”推广到极限步。
5. **$\lambda$ 在 $V$ 中 $N_\omega$-Berkeley（F4）** 不违反 BKW/文献边界：它推出的是已知的无选择 DC 失败类结论，不是 $\bot$。
6. **“唯一性”只对同一测度/同一系统的典范超幂成立**；不能推出不同真实嵌入相等（因子映射 $k$ 可变），也不能推出两个独立 $j,j'$ 的比较。

### 4.6　给 lead 的一句话

**NS1 建议直接弃**：这一方向已被 Schlutzenberg 2020 的“迭代结构理论”正向做完；它的所有自然出口（非良基性、两极限、类长模型、amenable 化）都有明确定理/结构障碍封死。若还要在“迭代”上做，只能是新的双 Reinhardt 比较理论（新假设、非本轮方向）。

---

## 5　死胡同墓碑（可复用红线 / 障碍机制）

1. **“迭代会不会在第 $\omega$/$\omega_1$/某正则步非良基”在 $\mathsf{ZF}(j)$ 中是定理的否定。** Lemma 3.3：$\forall\alpha\in\mathrm{Ord}$，$M_\alpha$ 良基且 $\models\mathrm{ZFR}$，$i_{\alpha\beta}$ 初等 $\in$-共尾；证明不用 $\mathsf{DC}$。以非良基性为出口的迭代路线**先手已死**。
2. **不要用“良基结构的直极限仍良基”来证良基。** 该命题在 $\mathsf{ZF}$ 中不是定理；Lemma 3.3 靠的是“后继步同宇宙 + 最小反例 + 初等性自指”，不是一般直极限定理。写成后者就是暗用选择。
3. **“$\omega_1$ 是正则步”在 $\mathsf{ZF}$ 中不成立**（Feferman–Levy 模型 $\operatorname{cf}(\omega_1)=\omega$）。任何把 $\omega_1$（或“正则基数 $\ge\lambda$”）当作现成迭代长度的写法，都是 $\mathsf{DC}$/选择偷渡。
4. **同一有向系统换共尾子链不产生新极限。**（集合大小指标下取最小共尾元，无选择。）**吸收律 $(\widetilde M_\beta)^{M_\alpha}=M_{\alpha+\beta}$** 把“迭代的迭代”（含有限迭代 $i_{0,n}$）并回同一条链。所谓“两个不相容直极限”只能来自第二个独立嵌入，而 $\mathsf{ZF}(j)$ 只给一个 $j$。
5. **迭代不会让 $j$ 变可定义/amenable。** Theorem 3.21/§3.5：$j\!\upharpoonright\!\mathrm{Ord}$ 不能由参数与 $(N_\omega,j_\omega)$ 定义。因此“用 $N_\omega$、$\mathrm{HOD}\subseteq N_\omega$ 或 $J=\bigcap N_\alpha$ 去喂 Kunen 的 $\mathrm{HOD}\models\mathsf{ZFC}$”此路被已知不可定义性堵住（属 NS4 的 HOD 线；NS1 不能绕开）。
6. **类长 $\mathrm{Ord}$-直极限不是 $\mathrm{ZFR}$ 模型。** 序数部分出现高于一切序数的元素 $c=[\alpha,\kappa_\alpha]$（前驱是真类），非集合式、无传递坍缩；$j_{\mathrm{Ord}}$ 固定一切序数却移动 $c$，故不初等。不要把它当“更强的 Reinhardt 模型”，也不要拿它去和 Theorem 6.1（集合大小 $V_\alpha$，$\operatorname{crit}<\lambda$）比较——那是论域错误。
7. **关于迭代的一切“成/败”都是可定义类结构的性质，不是 $\bot$。** 要让迭代线产生 $\bot$，必须从 $\mathsf{ZF}(j)$ 推出同一对象的**相反**性质，或让迭代把某对象变得可定义而触发 Kunen。目前两条腿都没有；本轮三个变体也不提供。
8. **“无选择 $\Rightarrow$ 良基性失效”是错误的一般化。** 在 $\mathsf{ZF}$ 中直极限的良基性可以失效，但对由全局初等自嵌入生成的这条特殊迭代，最小反例论证给出无选择的良基性；**局部的无选择病理不能自动搬到这个系统上**。
9. **适用边界：** Schlutzenberg 的 $M_\alpha$（$\alpha\in\mathrm{Ord}$）是集合长度的迭代，极限步是集合大小的直接极限，所以良基；**类长 $\mathrm{Ord}$ 极限不是他的定理**，也不良基为 $\mathrm{ZFR}$ 模型。两者不要混同。
10. **文献已把这一方向“正向做完”：** $N_\alpha$、$J$、$\mathrm{HOD}\subseteq N_\omega$、$(\lambda^+)^{N_\omega}<\lambda^+$、每集合 set-generic、非 set-ground、非可定义，都是定理；剩下的是结构理论与开放比较问题，不是 $\bot$。

---

## 6　自检声明

- **只筛不推**：未展开任何完整证明。本文最长证明是 Lemma 3.3 的机制梗概（引自文献）与 V3 的类直极限序数计算（数行），均属一轮内可核的“障碍判定”，不是把某条路线推到底。
- **未触碰四大禁区**：未涉及共同见证/相干超幂/种子系统（禁区 1）；未用两图读数 $R(t)$、轨道外壳 $H_B$、步长消去（禁区 2）；未提“最小失败秩 $\rho^*$”命题（禁区 3）；未碰弱正规理想/$S_c$、局部 $Q_i$ 尾列（禁区 4）。
- **未修改任何已有主线或评估文件**；未新建或修改 Lean 文件；未读取 `work/gpt_log/` 或 `D:\CodexData\`；未对 $\mathsf{ZF}(j)$ 作“已证伪/已证相容”的断言。
- **skill 检查**：当前可用 skill 目录（`diagnose-windows-sandbox-acl`、`dsh-doc`、`game-client-to-server-reverse`、`kiant-hoi4-*`、`minimax-h3-local-pipeline`、`nms-base-build`、`office-*`、`ppt-master` 等）**无任何集合论/大基数/文献调研匹配项**，故本任务无匹配 skill，未调用 skill。
- **文献核对方式**：`work/05_literature.md`（项目内只读）与 arXiv 公开摘要/HTML（`2002.01215v4`、`2006.01103`、`2106.05916`）逐条比对；定理编号取自原文。凡“未核实”的文献细节不在本文作为依据。
- **未做的核查（诚实边界）**：未核 Woodin $\mathrm{I0}$ 迭代论文原文（只经 Schlutzenberg 的引文确认其可迭代性）；未核 Goldberg 关于 wellordered collection 的定理编号细节；这两处均不影响本轮判死。

---

## 7　引用

1. F. Schlutzenberg, *Reinhardt cardinals and iterates of $V$*, arXiv:2002.01215v4 (2020). Definition 3.2, Lemma 3.3, Theorems 3.7, 3.14, 3.19, 3.21, 3.25, §3.4–3.5.
2. G. Goldberg, F. Schlutzenberg, *Periodicity in the cumulative hierarchy*, arXiv:2006.01103; JEMS 26 (2024) 2091–2126. Theorem 6.1.
3. G. Goldberg, *Measurable cardinals and choiceless axioms*, arXiv:2106.05916; Ann. Pure Appl. Logic 175 (2024) 103323.
4. J. Bagaria, P. Koellner, W. H. Woodin, *Large cardinals beyond choice*, Bull. Symbolic Logic 25 (2019) 283–318.
5. K. Kunen, *Elementary embeddings and infinitary combinatorics*, J. Symbolic Logic 36 (1971) 407–413.
6. 项目内（只读）：`work/27_deepseek_new_directions_screening.md`、`work/26_deepseek_round4_summary.md`、`work/05_literature.md`、`STATUS.md`。

---

*本文件只写 `work/ds_NS1_iterated_ultrapowers.md`；未改动项目任何其它文件；结论为“方向 A 一轮初筛 0 个存活”，不是对 $\mathsf{ZF}(j)$ 的一致性/不一致性断言。*
