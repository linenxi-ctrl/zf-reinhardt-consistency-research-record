# NS4 一轮初筛：参数内模型 $L(V_\lambda)$、$L(V_{\lambda+1})$、$L(V_\Gamma)$、$L[j]$ 的刚性与高阶延拓冲突

日期：2026-12-28　执行：ns4-inner-model（DeepSeek）　任务书：`work/27_deepseek_new_directions_screening.md` §二 NS4
纪律：仅一轮初筛；未改任何主线/评估文件；未新建 Lean；未读 `work/gpt_log/` 或 `D:\CodexData\`；
不对 $\mathsf{ZF}(j)$ 作证伪或证相容断言。
skill 检查：本会话 skill 目录（office、kiant-hoi4-*、nms-base-build 等）**无集合论/数学证明类匹配项**，本任务无可用 skill。

---

## 0　摘要表

| 变体 | 裁决 | 死亡红线 / 核心机制（或若存活：新 $j$ 性质） | 优先级 |
|---|---|---|---|
| **D1a** 用全局 $j$ 的 $V_\Gamma$ 片段把 $i=j\restriction L(V_{\lambda+1})$ 补成 $\mathcal L$ 内可定义 | **DEAD END** | 红线 1（I0 校准）：$V_{\lambda+1}$ 以上的 $j$-信息**对 $\mathcal L$ 不可见**；可见部分是 $\mathsf{ZF}+\mathrm{I}_0$ 已有内容。且“Ord-作用缺口”：任何 $j\restriction V_\Gamma$ 都定不了 $i$ 的真类序数作用 | 弃 |
| **D1b** $\Theta^{L(V_{\lambda+1})}$ 的 $\Theta$-视界 vs. $V$ 的 $\Theta(V_{\lambda+1})$、$j$ 在 $\Theta$ 上的固定 | **DEAD END** | 红线 1（I0 校准）+ 初等性：两边都是 $j$-不动点（$\mathcal L$ 内者由 $V_{\lambda+1}$ 定义、外部者亦然）；差异无 $j$-信息，只是内模型截断 | 弃 |
| **D2** 多层链 $L(V_{\Gamma_0})\subseteq L(V_{\Gamma_1})\subseteq\cdots$ 迫使定义序数落入 $[\kappa_n,\kappa_{n+1})$ | **DEAD END** | 红线 1（I1 校准）+ 不动点吸收：仅 $j$-固定参数定义的序数必为 $j$-不动；$\lambda$ 是最小 $\omega$-不动点，故 $[\kappa,\lambda)$ 无不动点但**固定参数不可命中**；用移位参数（$\kappa_n$、$j\restriction V_\Gamma$）则退化为方向一的参数自洽严格递增链 | 弃 |
| **D3（自构）** $\Theta$-塔自指序数 $\Gamma=\Theta^{L(V_\Gamma)}$ / $\Gamma_{n+1}=\Theta^{L(V_{\Gamma_n})}$ | **DEAD END** | 不动点吸收 + 连续性未证：自指若存在则由无 $j$ 参数唯一确定，故 $j$-不动；用 $j$ 定义则落到参数移位；$f(\alpha)=\Theta^{L(V_\alpha)}$ 单调但**连续性未证**（$V_\delta$ 只在 $L(V_\delta)$ 出现、$\mathrm{Def}$ 层新造满射），固定点定理不可用 | 弃 |

**存活候选：0 个。** 方向 D（内模型刚性/高阶延拓）本轮三轮变体全军覆没；
判死不是“没有想法”，而是：**可定义性/刚性类定理全部是否定式定理**（Suzuki 1999；Goldberg–Schlutzenberg 2019/2024 Thm 1.1；
Schlutzenberg 2002/2006 的不可定义性），
要把它们变成矛盾必须正证“某对象可定义”——而 $\mathsf{ZF}(j)$ 里恰恰没有任何正面来源，见 §3 墓碑 7。

---

## 0.1　公共记号与三条公共引理

记 $j:V\to V$ 非平凡初等嵌入；
$\kappa=\operatorname{crit}(j)$，$\kappa_{n+1}=j(\kappa_n)$，$\lambda=\kappa_\omega(j)=\sup_{n<\omega}\kappa_n$。
$\mathcal L:=L(V_{\lambda+1})$，$i:=j\restriction\mathcal L$（它是 $\mathcal L$ 的初等自嵌入，$\operatorname{crit}(i)=\kappa<\lambda$，即 $\mathrm{I}_0$ 在 $\lambda$ 处）。

### 引理 A（不动点逃逸；纯初等性，不用选择）
1. $j\restriction V_\kappa=\mathrm{id}$；故 $\alpha<\kappa$ 都被 $j$ 固定。
2. $j(\lambda)=\lambda$，且 $\lambda$ 是**严格大于 $\kappa$ 的最小 $j$-不动点**。
3. $\kappa\le\alpha<\lambda\implies j(\alpha)>\alpha$。
等价地 $[\kappa,\lambda)$ 是 $\alpha\ge\kappa$ 中**全部**无不动点区间；
任何“$\rho$ 落入某个 $[\kappa_n,\kappa_{n+1})$”式的矛盾最终都只是“$\rho\in[\kappa,\lambda)$”。
4. 若 $\alpha$ 由 $j$-固定参数在 $\mathsf{ZF}(j)$ 中一阶定义（包括无参数定义），则 $j(\alpha)=\alpha$；
特别地由 $\kappa,\lambda$ 定义的序数都 $\ge\lambda$ 或 $<\kappa$，不可能落在 $[\kappa,\lambda)$。
5. 若 $\alpha$ 由形如 $\kappa_n$ 或 $j\restriction V_\Gamma$（$\Gamma$ 为 $j$-不动）的**非固定**参数定义，
则 $j(\alpha)$ 是同一公式在 $j$ 的像参数处的值：$j(\alpha(\kappa_n))=\alpha(\kappa_{n+1})$，
$j(\alpha(j\restriction V_\Gamma))=\alpha(j(j\restriction V_\Gamma))$，且
   $$j(j\restriction V_\Gamma)=\{(j(x),j^2(x)):x\in V_\Gamma\}$$
   （对 $x\in V_\Gamma$ 有 $j(j\restriction V_\Gamma)(j(x))=j^2(x)$；
这即项目里的 $Q_1$ 型移位图，**不是** $j\restriction V_{j(\Gamma)}$）。故只产生严格递增的像列，不产生不动/移动的直接冲突。

> 证明要点：(1)(2) 是序数嵌入的标准局部事实；(3) 由 $j$ 保序，$\kappa_n\le\alpha$ 对一切 $n$，得 $\lambda\le\alpha$ 才有不动点；(4)(5) 是初等性的代入。全不使用 AC。

### 引理 B（$\mathcal L$ 的“视界”缺口）
1. $j\restriction V_{\lambda+1}$（作为 $V_{\lambda+1}$ 的自嵌入）是**可**由 $V_{\lambda+1}$ 参数定义的：
$\lambda+1$ 为奇层，
Goldberg–Schlutzenberg 周期律（[2006.01103](https://arxiv.org/abs/2006.01103) Thm 1.1）给出它可由参数 $j``V_\lambda\in V_{\lambda+1}$ 在 $V_{\lambda+1}$ 中定义；
而 $i=j\restriction\mathcal L$ 作为 $\mathcal L$ 的类嵌入**不可**由 $\mathcal L$ 参数定义（Suzuki 定理的类模型版本；
[2002.01215](https://arxiv.org/abs/2002.01215) 引言/§3）。
2. $i\restriction V_{\lambda+1}$ 与 $i\restriction\mathrm{Ord}$ 一起才决定 $i$：
$\mathcal L=L(V_{\lambda+1})$ 的每一层 $L_\alpha(V_{\lambda+1})$ 由 $V_{\lambda+1}$ 与该层的序数递归决定。
**任何单个集合 $j\restriction V_\Gamma$（$\Gamma$ 固定）都不含 $i$ 在 $\ge\Gamma$ 层序数上的作用**，因而不能定出其真类 Ord-作用。
3. $V_{\lambda+2}^{\mathcal L}=\mathcal P(V_{\lambda+1})\cap\mathcal L$ 可能严格小于 $V_{\lambda+2}$；
凡用 $V_{\lambda+2}$ 全集上的信息去和 $\mathcal L$ 的 $V_{\lambda+2}$ 比较，都夹带了不属于 $\mathcal L$ 的参数。
$j$ 在 $V_{\lambda+2}\setminus\mathcal L$（若该差非空）上的值**不是** $\mathcal L$ 内可用的数据。
4. （文献一致性边界）$\mathsf{ZF}+\mathrm{I}_0$ 与 $\mathsf{ZF}+\text{“}\exists j:V_{\lambda+2}\to V_{\lambda+2}\text{ 初等”}$ **等一致**；
[2006.01077](https://arxiv.org/abs/2006.01077) Thm 8.2 证明“$\mathsf{ZF}+\mathrm{I}_0$”一致 $\Rightarrow$ 存在内模型 $M\supseteq V_{\lambda+1}$ 满足 $\mathsf{ZF}+\mathrm{I}_0$ 加上“$V_{\lambda+2}$ 存在初等自嵌入”（Thm 4.2 的加强）；反之从 $j:V_{\lambda+2}\to V_{\lambda+2}$ 可复原 $\mathrm{I}_0$。所以“$j$ 高阶初等性”本身在 $\mathrm{I}_0$ 级别是**已知自洽**的，而不是新矛盾源。$\mathrm{I}_0$ 下 $\lambda^+$ 在 $\mathcal L$ 可测是 Woodin 的经典结果（见 [Dimonte survey §4](https://ar5iv.labs.arxiv.org/html/1707.02613)）。

### 引理 C（$\Theta$-视界）
对任意序数 $\alpha$，令 $\Theta_\alpha:=\Theta^{L(V_\alpha)}$（$L(V_\alpha)$ 中“$V_\alpha$ 的满射像的上确界”）。

1. 在 $L(V_\alpha)$ 中，$\mathrm{rank}:V_\alpha\to\alpha$ 是一阶可定义（参数可无，因为 $(V_\alpha,\in)$ 能正确识别 $V_\beta$，$\beta<\alpha$），且是满射；故 $\Theta_\alpha\ge\alpha$（$V_\alpha$ 无限，单点修改即得 $\alpha+1$ 的满射，故 $\Theta_\alpha>\alpha$）。
2. $\alpha\le\beta\implies\Theta_\alpha\le\Theta_\beta$（内模型嵌入）；
但 $\Theta_\alpha$ 作为 $\alpha$ 的函数**未必连续（未必是正常函数）**：
在极限 $\delta$ 处连续性要求 $L(V_\delta)=\bigcup_{\alpha<\delta}L(V_\alpha)$，而 $V_\delta$ 本身只在 $L(V_\delta)$ 出现（秩为 $\delta$），且 $\mathrm{Def}$ 层可新造满射；
故在未证明连续性的情况下，$\Theta_\delta=\sup_{\alpha<\delta}\Theta_\alpha$ 不可假定（类比 $\alpha\mapsto\alpha^+$）。
3. 因此 $\Theta$-塔、$\Theta$-自指**没有**固定点定理可用；任何以“$\Theta$ 函数正常 ⇒ 有不动点 ⇒ 与 $j$ 冲突”为骨架的论证在第二步就坍塌。

---

## 1　变体逐条

### 1.1　D1a（切入点 1 的第一种实现）：高阶延拓、可定义性与 $\mathcal L$ 的视界

**构想。** 取 $j$-不动点 $\Gamma>\lambda$，$j\restriction V_\Gamma$ 是集合、且 $j\restriction V_\Gamma$ 是 $V_\Gamma$ 的自嵌入。
想用它在 $\mathcal L$ 之外“看到”$i$ 的 Ord-作用，从而把 $i$（作为 $\mathcal L$ 的类嵌入）装成 $\mathcal L$-参数可定义，与 Suzuki/G–S 的不可定义性（引理 B1）冲突。
更精确地：$i\restriction V_{\lambda+1}$ 已可定义（参数 $j``V_\lambda$），若还能用高阶片段补出 $i\restriction\mathrm{Ord}$，则 $i$ 可定义，矛盾。

**死亡机制（两段，均不需选择）。**

段 1（**Ord-作用缺口**）：$j\restriction V_\Gamma$ 只给出 $i$ 在 $\mathcal L\cap V_\Gamma$ 上的值；
$\mathcal L$ 是到真类多 Ord 层的构造，
$i$ 在 $\ge\Gamma$ 层的行为（尤其 $i\restriction\mathrm{Ord}$ 的尾部）**不被任何集合 $j\restriction V_\Gamma$ 决定**（引理 B2）。
要把 $i\restriction\mathrm{Ord}$ 变成 $\mathcal L$ 的参数是不可能的：它不是集合；而 $\mathcal L$ 内可用的参数只有集合。
故“补出 $i$ 的定义”这一步没有可达到的对象。

段 2（**像的移位律**）：若退而求其次，把 $j\restriction V_\Gamma$ 本身当作 $\mathcal L$-参数（它至多是 $\mathcal L$ 的一个元素），初等性只给
$$j\bigl(\rho(j\restriction V_\Gamma)\bigr)=\rho\bigl(j(j\restriction V_\Gamma)\bigr),$$
而 $j(j\restriction V_\Gamma)$ 是移位图 $\{(j(x),j^2(x))\}$（引理 A5），**不是** $j\restriction V_\Gamma$。
所以要么 $\rho$ 被动（不矛盾），要么把 $j$ 的迭代都裹进定义，得到 $\rho_0<\rho_1<\cdots$ 的合法 $\omega$-链（方向一的参数自洽墙，已被外部 AI 判死；
不得重提为 $\rho^*\ge\kappa\Rightarrow j(\rho^*)>\rho^*$）。

**四道红线逐条。**

- 红线 1（I0/I1 校准）：**踩红**。
论证的所有“可见”数据（$i\restriction V_{\lambda+1}$ 可定义、$i$ 不可 $\mathcal L$-参数定义、$j\restriction V_\Gamma$ 初等自嵌入）在 $\mathsf{ZF}+\mathrm{I}_0$ 内（对 $i$）或 $\mathsf{ZFC}+\mathrm{I}_1$（对 $V_\Gamma$ 自嵌入族，
用 $\lambda$ 替代 $\Gamma$）已经全备；高阶片段不提供 $\mathcal L$-内可用的新约束。**判死。**
- 红线 2（无选择）：未用 AC/DC/超滤子引理；canonical extension 与引入 $\mathcal L$ 内的公式均为 ZF 内操作。**不踩红。**
- 红线 3（已知文献）：其“不可定义性”部分正是 Suzuki 1999 + Goldberg–Schlutzenberg 2019 + Schlutzenberg 2002/2006 的重述，甚至不是新的不可定义性。
**不构成新矛盾。**
- 红线 4（只读）：未改任何文件，未越界断言。

**裁决：DEAD END。**

---

### 1.2　D1b（切入点 1 的第二种实现）：$\Theta$-视界与“全局 $j$ 移动远高于 $\Theta$ 的序数”的冲突？

**构想。** $\Theta=\Theta^{L(V_{\lambda+1})}$ 是 $\mathcal L$ 的 $\Theta$，由 $V_{\lambda+1}$ 定义，故 $j(\Theta)=\Theta$。
在 $V$ 中还有 $\Theta(V_{\lambda+1})$（$V$ 的满射像上确界）。
若 $\Theta(V_{\lambda+1})>\Theta$，则二者之间有 $\mathcal L$ 外的序数；
全局 $j$ 把它们移动（或固定），也许会与 $\mathcal L$ 的 $\Theta$ 的 I0 精细结构（Woodin 的 $\lambda^+$ 可测；
Cramer 的逆极限反射）冲突。另一个子版本：用 $j$ 的“$\Theta$ 以上的不动点”$\Gamma$ 想造出 $\mathcal L$ 内可定义而被 $j$ 移动的序数。

**死亡机制。**

1. 两个 $\Theta$ 都是 $j$-不动点（引理 A4）：$\Theta$ 由 $V_{\lambda+1}$ 定义；
$\Theta(V_{\lambda+1})$ 由 $V_{\lambda+1}$ 及 $V$-满足关系定义，仍是不带活动参数的序数定义，且 $j(V_{\lambda+1})=V_{\lambda+1}$。
**“固定”不产生矛盾**。
2. $\Theta(V_{\lambda+1})\ge\Theta$（$V$ 里可用的满射更多），可能严格大于 $\Theta$；
$\mathcal L$ 的精细结构只谈 $\Theta$（$\mathcal L$ 内可用的满射到 $\Theta$ 为止），外部更大的 $\Theta_V$ 不进入 $\mathcal L$ 的公式。
要把 $\Theta_V$ 塞进 $\mathcal L$ 的比较，
就要用 $V_{\lambda+2}$ 全集的数据（$\mathcal P(V_{\lambda+1})$ 的全体），
而 $V_{\lambda+2}^{\mathcal L}$ 只是其中一部分（引理 B3）——这一步一用就把“$\mathcal L$ 内的 I0 结构化”（Woodin/Cramer 的全部定理）置换成“$V$ 的两侧比较”，
而 $V$ 的两侧比较里 $\Theta(V_{\lambda+1})$ 与 $j$ 的关系只是 $j$ 固定它。
3. 用“$\Theta$ 以上的不动点 $\Gamma$”造定义序数：取 $\Gamma$ 为 $j$-不动点作为参数，则由初等性，任何由 $\Theta,\Gamma$ 无 $j$-谓词定义的序数都是 $j$-不动点；
$\Theta^{L(V_\Gamma)}$ 也是 $j$-不动点（$\Gamma$ 固定，$\mathcal L_\Gamma$ 被 $j$ 映自身）。若把“是 $j$-不动点”写进定义，则参数 $j$ 随 $j$ 移动，落回 D2 的移位情形。
整条 $\Theta$-塔全落在 $j$-不动点类里（引理 A4），无法制造 $[\kappa,\lambda)$ 内的可定义序数。
4. I0 下的 $\mathcal L$ 精细结构（Woodin 的 $\lambda^+$ 在 $\mathcal L$ 可测；Cramer 逆极限反射）本身是在**$\mathcal L$ 内**用 $V_{\lambda+1}$ 参数证明的，它没有给出 $V$ 层的新约束；
把它们与全局 $j$ 的高阶行为放在一起，只是 $\mathrm{I}_0$ + “$j$ 的高阶初等性”，
而后者已由 [2006.01077](https://arxiv.org/abs/2006.01077) Thm 4.2/8.2 证明**等一致于 $\mathrm{I}_0$**（引理 B4）。
故“高阶全局延拓与 $\Theta$-精细结构冲突”这个直觉被文献一致性结果压平。

**四道红线。**

- 红线 1：**踩红**。
D1b 的一切内容在 $\mathsf{ZF}+\mathrm{I}_0$ 内（因为 $\Theta$-塔各层也可以用 $\lambda$ 的对应物替换）；
$j$ 的全局性没有在 $\mathcal L$ 内产生任何新对象，只产生 $\Theta$ 以上更多的固定点。
- 红线 2：没有用 AC/DC；涉及的 $\sup$ 都是序数上确界（无需选择）。**不踩红。**
- 红线 3：部分重述了已知的“$V\neq\mathrm{HOD}$、$j$ 不可参数定义”；无新矛盾。
- 红线 4：通过。

**裁决：DEAD END。**

---

### 1.3　D2（切入点 2）：内模型链与“无不动点区间”逃逸

**构想。** 取 $j$-不动点 $\Gamma_0<\Gamma_1<\cdots$（夹在 $\lambda$ 以上），考察
$$\mathcal L_0=L(V_{\Gamma_0})\subseteq \mathcal L_1=L(V_{\Gamma_1})\subseteq\cdots.$$
$j\restriction\mathcal L_n$ 是 $\mathcal L_n$ 的初等自嵌入，临界点同为 $\kappa$，临界序列同为 $\langle\kappa_n\rangle$，$\lambda$ 同。试图定义某个“由链产生的可定义序数”$\rho$ 并证 $\kappa_n\le\rho<\kappa_{n+1}$（或 $\kappa\le\rho<\lambda$），逼出 $j(\rho)=\rho$ 与引理 A3 冲突。

**死亡机制（逐层收窄）。**

1. **第一层（固定参数不可命中）。** 链上所有由 $\lambda$、各 $\Gamma_i$、各 $\Theta_i$ 的迭代以及它们的有限组合一阶定义的序数，都是 $j$-不动点（引理 A4）。 故它们要么 $<\kappa$、要么 $\ge\lambda$；**不可能落在 $[\kappa,\lambda)$**，
因而更不可能落入 $[\kappa_n,\kappa_{n+1})\subset[\kappa,\lambda)$（对每个 $n$ 均有 $\kappa_{n+1}\le\lambda$）。
这是方向一“不动点逃逸墙”的逐字重述——**禁区 3 不允许把它当作新机制**。
2. **第二层（一旦用非固定参数）。** 唯一能造出 $j$-非不动点定义对象的办法，是在定义里放入 $\kappa_n$、或 $j\restriction V_\Gamma$、或某个 $Q_i$。 此时引理 A5 给出 $j(\rho)=\rho$ 在“新参数处的值”：
   $$\rho=\rho(\kappa_n)\ \Rightarrow\ j(\rho)=\rho(\kappa_{n+1});\qquad \rho=\rho(j\restriction V_\Gamma)\ \Rightarrow\ j(\rho)=\rho(Q_1\text{ 型移位}).$$
   没有任何等式 $\rho(\kappa_n)=\rho(\kappa_{n+1})$ 的理由；
相反，若 $\rho$ 随参数单调（例如“第一个由 $F$ 定义成功的高度”），就得到 $\rho_0<\rho_1<\cdots$ 的合法严格增链，**不矛盾**。
要矛盾需递减链或 $j(\rho)=\rho$ 但 $\rho\in[\kappa,\lambda)$——前者方向一/良基性已封，后者正是第 1 层要避开的东西（而第 1 层说它不可能）。
3. **第三层（链本身无用）。** 对每个 $n$，$j\restriction\mathcal L_n$ 是 $\mathcal L_n$ 的初等自嵌入且 $\mathcal L_n$ 满足 $\mathsf{ZF}$； $\mathcal L_{n+1}$ 看到 $\mathcal L_n$ 的全部。
GS 周期律在偶数/奇数层给出的恰是“$j\restriction V_\Gamma$ 的可定义性在 $\Gamma$ 偶时失败”（Thm 1.1），**它是不可定义性（否定），不能当作“必须可定义”的正面事实**。
链上的每一层都无矛盾；
链的极限（$n\mapsto\omega$）是 $\bigcup_n\mathcal L_n\subseteq L(V_{\sup_n\Gamma_n})$（$\sup_n\Gamma_n$ 仍为 $j$-不动点；注意 $\subseteq$ 未必取等：$L(V_\delta)$ 通常严格大于 $\bigcup_{\alpha<\delta}L(V_\alpha)$，$V_\delta$ 本身只在 $L(V_\delta)$ 里出现）。
没有任何一层产出 $[\kappa,\lambda)$ 内的可定义序数。

**四道红线。**

- 红线 1：**踩红（I1 校准）**。
$\mathsf{ZFC}+\mathrm{I}_1$ 下取 $j:V_{\lambda+1}\to V_{\lambda+1}$ 及其到各 $V_\alpha$（$\alpha\le\lambda+1$）的限制，已包含本变体用到的全部对象（只是把 $\Gamma$ 换成 $\lambda+1$）；
D2 的机制（固定参数定义必固定、$[\kappa,\lambda)$ 无不动点、参数移位律）不依赖 $\Gamma>\lambda$ 的任何特殊内容。
故即使把 $\Gamma$ 全换成 $\lambda$ 论证也原样成立，
而 $\lambda$ 处 $\mathsf{ZF}+\mathrm{I}_0$ / $\mathsf{ZFC}+\mathrm{I}_1$ 内的 $\mathrm{I}_0$ / $\mathrm{I}_1$ 无矛盾（[2006.01077](https://arxiv.org/abs/2006.01077) Thm 8.2）。
**判死。**
- 红线 2：不用选择；“$[\kappa,\lambda)$ 无不动点”仅用序数初等亏格。**不踩红。**
- 红线 3：其内核（最小失败秩 vs 不动点）与已被外部 AI 证否的方向一原表述同构，不得重提。
- 红线 4：通过。

**裁决：DEAD END。**

---

### 1.4　D3（自构）：$\Theta$-塔自指 / $\Theta$-不动点与“$\Theta$ 函数的连续性缺口”

**构想。** 令 $f(\alpha)=\Theta^{L(V_\alpha)}$（$\alpha$ 无穷序数）。
问：是否存在 $\Gamma$ 使 $\Gamma=f(\Gamma)$？若存在，$\Gamma$ 是不带 $j$ 参数的定义序数，因而 $j(\Gamma)=\Gamma$；
又 $\Gamma=\Theta^{L(V_\Gamma)}$ 是 $\mathcal L_\Gamma$ 的“满射上确界”，若恰在 $\Gamma$，
则 $\Gamma=\Theta_\Gamma$ 与引理 C1 的 $\Theta_\Gamma>\Gamma$ 直接冲突。
若取迭代 $\Gamma_0=\lambda,\Gamma_{n+1}=\Theta^{L(V_{\Gamma_n})}$，
取 $\Gamma_\omega=\sup_n\Gamma_n$ 并想用 $\Theta$ 的连续性让它自指，则落入“$\Theta$-塔在极限处 + $j$ 固定”的组合。

**死亡机制（本构想的新内容，也是它的墓碑）。**

1. **$f(\alpha)>\alpha$ 恒成立**：在 $L(V_\alpha)$ 中，$x\mapsto\mathrm{rank}(x)$ 是 $V_\alpha\to\alpha$ 的一阶可定义满射（引理 C1）。
故**自指 $\Gamma=f(\Gamma)$ 从来不存在**；若存在，立刻推出矛盾，但矛盾的来源是“自指不可能”，不产生任何 $\mathsf{ZF}(j)$ 的结构。
2. **连续性未证 ⇒ 固定点定理不适用**：$f$ 单调（$\alpha\le\beta$ 时 $L(V_\alpha)\subseteq L(V_\beta)$），
但**未必连续**：在极限 $\delta$，$V_\delta$ 只是 $L(V_\delta)$ 的新元素，$\mathrm{Def}$ 层还可新造满射，
故不能假定 $\Theta_\delta=\sup_{\alpha<\delta}\Theta_\alpha$。
正常函数固定点定理（其推论是用 $\sup_n f^n(\alpha)$ 造不动点）需要连续性，未必可用，$\sup_n f^n(\Gamma_0)$ 不必是 $f$-不动点。
故“$\Theta$-塔极限是 $\Theta$-不动点”的直觉是错的；它只是另一个 $j$-固定序数，不能供给 $[\kappa,\lambda)$ 内的可定义序数。
3. **若改在定义里放入 $j$（如 $f$ 迭代同时用 $j\restriction V_{\Gamma_n}$）**，则回到 D2 第 2 层：
$j$ 把参数推到 $Q_1$ 型移位，得到 $\Theta$-塔的像“另一条 $\Theta$-塔”，无相撞。
4. **若想用 $j$ 在 $\Theta$ 上的固定**（$j(\Theta^{L(V_\lambda)})=\Theta^{L(V_\lambda)}$）：合法，且这正是引理 A4 的一个特例；
不产生矛盾。
5. 结论：$\Theta$-自指路线**既不产生矛盾，也不产生新的可定义性**；
它唯一得到的真陈述是“$\Theta^{L(V_\alpha)}>\alpha$、且 $f$ 的连续性不能假定”，这些都是纯 ZF 的初等事实。

**四道红线。**

- 红线 1：**踩红**。整条推理不含任何 $j$；
$\Theta_\alpha$ 函数的存在性在 ZF 下已成立（可实例化 $L(V_\alpha)$ 的 $\Theta$）；其连续性未证（见引理 C2）。
用它和 $j$ 的关系只能是 $j(\Theta_\alpha)=\Theta_\alpha$（$\alpha$ 固定），已经穷尽。
- 红线 2：不用选择；但要注意“$\Theta$ 是正则/是基数”在无选择下不能直接搬用 ZFC 的 $\Theta$ 基数算术（本变体未用，但任何加强版必须过此关）。
- 红线 3：不是重证 $\mathrm{ZF}(j)$ 推翻 AC/DC；是纯初等事实，无已知边界问题。
- 红线 4：通过。

**裁决：DEAD END。**

---

## 2　存活候选与最小试金石引理

**本轮存活候选：0 个。** 以下按任务书要求说明为什么没有“最小试金石引理”可留。

- 一个候选要能留下，必须至少满足：① 核心机制明确；② 论证在**某处**实质动用 $V_{\lambda+1}$ 以上的全局 $j$（红线 1）；
③ 不暗用 AC/DC（红线 2）；
④ 不是已知 $\mathrm{ZF}(j)\Rightarrow\neg\mathrm{AC}/\neg\mathrm{DC}_\lambda$ 的重述（红线 3）；
⑤ 能写出一个 1 轮内可证或可否的试金石引理。
- D1a/D1b 折算后剩下的“新信息”只有 $j$ 在高处的**固定点**；而 $f(\alpha)=\Theta^{L(V_\alpha)}$ 在固定参数处的值也是 $j$-固定的，$j$-信息只剩“固定”这一点；
D2 的 ⑤ 是负结果（固定参数 -> 固定），D2 无法写出正面引理；D3 的 ⑤ 是 ZF 初等事实（$\Theta_\alpha>\alpha$、$f$ 未必连续）。
- 唯一**不是**已知不可定义性重述、值得单列的“残业务”是下面这个纯 ZF/内模型问题（**不作为存活候选，仅记为未耗尽的形式化边界**）：

> **边界问题（不推荐投入）。** 在 $\mathsf{ZF}$ 中，$f(\alpha)=\Theta^{L(V_\alpha)}$ 是否在某处连续到足以使 $\sup_n f^n(\lambda)$ 成为不动点？若否，能否找到 $\alpha<\beta$ 使 $f(\alpha)>\beta$ 之类的跳变？这是 $\mathrm{Def}(V_\delta)$ 层的一个纯组合问题，**与 $j$ 无关**，也不含 $\mathsf{ZF}(j)$ 的信息；解决它只会给出 ZF 的结论，不会给出 $\mathsf{ZF}(j)$ 的矛盾，故不予推荐。

- 因而本轮**不存在**“核心机制 + 新 $j$ 性质 + 1 轮试金石引理”三件套的候选；如实报 0。

---

## 3　死胡同墓碑（可复用的通用红线，8 条）

1. **序数作用缺口。** $j$ 的任一集合片段 $j\restriction V_\Gamma$ 都定不了 $j\restriction\mathrm{Ord}$；
单个 $j\restriction V_\Gamma$ 的 $\mathcal L$-内使用只会得到移位图 $\{(j(x),j^2(x))\}$，而不是 $j\restriction V_\Gamma$ 自身。
所有“把全局 $j$ 压成集合参数再回看 $\mathcal L$”的路线，第一步就断在这里。
2. **固定参数必固定，逃逸到 $\lambda$。** 仅由 $j$-不动参数定义的序数必为 $j$-不动（引理 A4）；
因此任何以“最小失败秩”“最短高度”“首个不可定义序数”为名的论证都自动逃到 $\ge\lambda$。这条与方向一墓碑同体，不得换皮重提。
3. **无不动点区间的精确形状。** $[\kappa,\lambda)$ 是 $\alpha\ge\kappa$ 中**全部**无不动点区间（对任何 $n$，
$[\kappa_n,\kappa_{n+1})\subset[\kappa,\lambda)$ 且 $[\kappa_n,\lambda)$ 全无不动点）。
想命中它，必须先造 $j$-非固定参数；
而一旦用了 $\kappa_n$ 或 $j\restriction V_\Gamma$，$j(\rho)$ 与 $\rho$ 的参数像同步移位，只产生合法的 $\omega$-链。
4. **不可定义性不是矛盾源。** Goldberg–Schlutzenberg 周期律（[2006.01103](https://arxiv.org/abs/2006.01103) Thm 1.1）给的是“偶层 $V_\alpha$ 的自嵌入不可由 $V_\alpha$ 参数定义”； Schlutzenberg（[2006.10574](https://arxiv.org/abs/2006.10574) §2, Thm 6.9/7.6/7.12）给的是一串不可定义性/不可构造性。
所有这些都是**否定式**；要它们产生矛盾必须正证“该对象可定义”，而 $\mathsf{ZF}(j)$ 没有这种正面来源。
5. **$\mathrm{I}_0$ 校准的操作化判据。** 对任一字面上出现 $\Gamma>\lambda$ 的候选，
把每个 $V_\Gamma$/$L(V_\Gamma)$/$\Theta^{L(V_\Gamma)}$ 换成它的 $\lambda$-版（$V_{\lambda+1}$、$\mathcal L$、$\Theta$），
看论证是否仍然成立；若成立，判死（I0）。D1–D3 全部如此：唯一不让替换成立的对象是 $j\restriction V_\Gamma$，而它一进公式就落回墓碑 1、3。
6. **“$\Theta$-塔自指”没有固定点定理。** $f(\alpha)=\Theta^{L(V_\alpha)}$ 单调但**连续性未证**（$V_\delta$ 只在 $L(V_\delta)$ 出现，$\mathrm{Def}$ 层还可新造满射），且 $f(\alpha)>\alpha$ 恒真（$V_\alpha\to\alpha$ 的秩满射）；
故既无自指，也不能用 $\sup_n f^n$ 造不动点。以“$\Theta$ 是正常函数”为前提的论证在第二步坍塌。
7. **$\mathrm{I}_0$ 之上无新矛盾：相对一致性封顶。** [2006.01077](https://arxiv.org/abs/2006.01077) Thm 4.2/8.2 给出： $\mathrm{ZF}+\mathrm{I}_0$ 与 $\mathrm{ZF}$+“$V_{\lambda+2}$ 上存在初等自嵌入”等一致（并可在内模型中同时含 $\mathrm{I}_0$ 与该嵌入）；[2006.10574](https://arxiv.org/abs/2006.10574) §7 又说明 $\mathrm{ZF}+j:V_{\delta}\to V_{\delta}$ 的构造性受 $\mathrm{cof}(\delta)=\omega$ 约束。故“全局 $j$ 的高阶延拓”在已知相对一致性下是自洽的，不能仅凭“更高阶”宣传为矛盾源。
8. **落地读数：方向 D 的一切回退终点。** 无论 D1/D2/D3 怎么绕，最终要么回到“固定参数 -> 固定 -> $\ge\lambda$”（墓碑 2），要么回到“移位参数 -> 严格增 $\omega$-链”（墓碑 3），要么回到某条**不可定义性**定理（墓碑 4）。
三条路都已被前人/本方向封死；除非先给出一个新的**正面可定义性机制**，方向 D 无路。

---

## 4　自检声明

- **只做了一轮初筛**：未展开完整证明；未对任何变体给出超出一轮的前推；未把“暂未发现阻碍”伪装成死路。
- **未触碰四大禁区**：未涉及“共同见证/相干超幂/种子级共同见证/可数测试同步/可数辅助行 $j$-相容种子”（禁区 1）；
未做第 19–27 轮读数/外壳/步数消去的小修（禁区 2）；未重提“最小失败秩 $\rho^*\ge\kappa\implies j(\rho^*)>\rho^*$”（禁区 3）；
未触碰方向三的弱正规理想/理想构造/$\omega$-可和性（禁区 4）。
- **未修改任何主线或评估文件**：本批只写本文件 `work/ds_NS4_inner_models_L_V_lambda.md`；
未改 `STATUS.md`、`01_主线/`、`02_…`、`03_辅助/`、`04_审计/`、`05_Lean形式化/`、`方案一与方案三评估/`。
- **未新建/修改 Lean 文件**；未运行 Lean。
- **未读取 `work/gpt_log/` 或 `D:\CodexData\`**；
本文件引用的外部内容仅来自公开文献（Goldberg–Schlutzenberg [2006.01103](https://arxiv.org/abs/2006.01103)、Schlutzenberg [2006.01077](https://arxiv.org/abs/2006.01077)、[2002.01215](https://arxiv.org/abs/2002.01215)、[2006.10574](https://arxiv.org/abs/2006.10574)、Dimonte survey [1707.02613](https://ar5iv.labs.arxiv.org/html/1707.02613)），
以及项目内任务书/既有文本（`work/27`、`work/26`、`work/17`、`work/05`、`方案一与方案三评估/05–06`）。
- **未对 $\mathsf{ZF}(j)$ 作越界断言**：既未宣称 $\mathsf{ZF}(j)$ 不一致，也未宣称其相容；
本文件全部“已证/判死”都是对**候选论证**的判断，不是对 $\mathsf{ZF}(j)$ 的断言。
- **红线 1 自检**：对本文件判死的每个变体，均在逐条红线中写明“若只把 $j$ 限制到 $\ldots$ 上是否仍成立”；
D1a/D1b/D2/D3 均回答“是”，故按任务书红线 1 判死。
**唯一**按红线 1 有疑义的是 D2 的“链本身”（$\Gamma>\lambda$ 的 $L(V_\Gamma)$），但这不影响它的死因：
链上的 $j\restriction\mathcal L_n$ 全是初等自嵌入且 $j$-固定数据，无论 $\Gamma$ 多高都只产生 $j$-不动点（引理 A4），
所以不需要 I1 替代物也能判死——判死依据是固定参数不可命中，不是不可校准。
- **无隐藏选择**：全文未使用 AC/DC/AC$_\omega$/超滤子引理/Loś；
即使补上 $\mathrm{canonical\ extension}$ 的公式 $j^+(A)=\bigcup_{\alpha<\lambda}j(A\cap V_\alpha)$，它也是 ZF 中的集合构造（逐段取值、取并，无选择）；
$\Theta_\alpha$ 的上确界取序数 $\sup$（无选择）；
$\mathrm{rank}:V_\alpha\to\alpha$ 是 $(V_\alpha,\in)$ 的一阶定义，取反函数用分离，不含选择。
- **本轮建议**：方向 D 整体**放弃**（0 存活）；
若主代理后续仍想在内模型方向投入，必须先引用一个**新的、尚未被封死的**正面可定义性/刚性机制，而不是复用 Suzuki/G–S/Schlutzenberg 的否定式不可定义性结果。
建议主代理在 `work/28_deepseek_screening_summary.md` 里把方向 D 列入“0 存活 + 墓碑 1–8”。

---

*本文件只写 `work/ds_NS4_inner_models_L_V_lambda.md`；未修改、未新建任何其他文件；未宣称 $\mathsf{ZF}(j)$ 证伪或证相容。*
