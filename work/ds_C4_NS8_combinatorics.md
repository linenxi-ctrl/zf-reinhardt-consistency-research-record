# NS8（C4）一轮初筛：ω-Jónsson 函数、□/◇ 与非反射平稳集

执行：c4-ns8-combinatorics（DeepSeek C4 / NS8）　日期：2026-12-28　任务：task-43  
性质：**一轮可行性初筛（只筛不推）**；未写 Lean；未改任何既有文件；未读 `work/gpt_log/` 与 `D:\CodexData\`。  
skill 检查：可用 skill 目录无集合论 / 大基数 / 无选择组合学匹配项，本轮未加载 skill。
接口：HANDOFF §二/§六/§七/§十；`work/28_deepseek_screening_summary.md`（NS1–NS5 判死理由与 8 条墓碑）；`01_主线/Round37Summary.md`、`Round35Summary.md`、`Round28Summary.md`；`01_主线/SmallProjection.md`、`WellorderedBounds.md`、`LimitReflection.md`、`StationaryEscape.md`；`方案一与方案三评估/02_HOD_Amenability_Barrier.md`；`work/05_literature.md`。

> **总裁决：【明确死胡同】。**
> 无选择变形并没有“全部死于 DC/AC_ω”。准确的结构是：Kunen 的组合核心在 ZF(j) 中**可以无选择地证出否定方向**（任意 $j$-固定正则 $\delta$ 上无 $\omega$-Jónsson 函数，事实 B）；而**产生矛盾所需的肯定方向**（在 $\delta$ 上造出 $\omega$-Jónsson 函数）所需的是 $[\delta]^\omega$ 的良序（$\mathrm{AC}_\delta$ 量级），**DC、AC_ω 都不够**。于是这一路能产出的只是又一条否定型结论（红线 3 型），产不出 $\bot$。$\square_\eta$、$\Diamond_\delta$、club-guessing、$E^\delta_\omega$ 非反射的“存在”在 ZF(j) 中同样无来源；$\square$/$\Diamond$ 与 I0 的相容性已是文献课题（红线 1 校准），$E^\delta_\omega$ 型结论已由第 37 轮“平稳分割界”占据（红线 4）。十个变体全部判死，存活 0。

---

## 0　摘要表

| 编号 | 变体 | 裁决 | 最短死因（红线） |
|---|---|---|---|
| **V1.1** | Kunen 原版 $\omega$-Jónsson 路线的无选择重建（事实 B） | **明确死路** | 否定方向 ZF(j) 已可证（已知型，红线 3）；肯定方向需 $[\delta]^\omega$ 的良序（红线 2），DC/AC_ω 不够 |
| **V1.2** | $j$-不变 $\omega$-Jónsson 对偶（$f$ 由 $j$ 无参数定义） | **DEAD**（撞禁区） | 与 NS2-B1b 同构（红线 4）；仍需“$F$ 由 $j$ 无参定义”与隐藏选择（红线 2） |
| **V1.3** | 用项目 $W$（$\delta$ 上 $<\delta$-完备超滤子）/ $\Theta(V_\eta)=\delta$ 造 $\omega$-Jónsson | **DEAD** | 造函数时暗中对 $\delta$ 个非空集取代表 / 枚举 $[\delta]^\omega$（红线 2）；超滤子只给测度分割，不给枚举 |
| **V2.1** | $\square_\eta$ 与 $j$ | **DEAD** | 存在性无来源；$\square$-序列 $j$-不变性需可定义性或选择（红线 2）；$\lambda$ 处 square 与 I0 的相容性已被 Shi–Trang 覆盖（红线 1/3） |
| **V2.2** | $\Diamond_\delta$ 与 $j$ | **DEAD** | 同上两条；$\Diamond$ 的 $j$-不变性同样无法无选择取得 |
| **V2.3** | club guessing on $E^\delta_\omega$ | **DEAD**（撞禁区） | 与 NS2-B1d 同构（红线 4）：那一支的 $\mathrm{cf}(\lambda^+)>\omega$ 缺口在本项目层虽已由 $\delta$ 正则补上，但 club-guessing 序列自身仍无来源、其 $j$-不变性仍需选择 |
| **V2.4** | $E^\delta_\omega$ 非反射 / 平稳分割 | **DEAD**（撞已知） | 第 37 轮平稳分割界与“共尾度 $\omega$ 且 $j``\alpha\subseteq\alpha\Rightarrow j(\alpha)=\alpha$”已是 ZF(j) 既定结论（红线 4） |
| **V3** | 自拟：弱 $\omega$-Jónsson（像集**尾无界**而非 $=\delta$） | **DEAD** | $j``\delta$ 本身在 $\delta$ 中共尾（$j(\delta)=\delta$ 且 $j$ 严格增），弱像不撞；结构性死，不涉选择 |
| **V4** | 自拟：$\omega$-Jónsson 的“$j$-不动点集”版本（在 $C$ 上取猜测量） | **DEAD** | 与 V3 同型：测度 $W$ 给出的“almost all”不产生恰好撞上 $j``\delta$ 的满像；且需 $j$ 与 $W$ 的同步，又回到红线 2 |
| **V5** | 自拟：用第 35/37 轮上界读数 $S_\beta$ 充当 $\omega$-Jónsson 替身 | **DEAD** | $S_\beta$ 是 $\delta\to\delta$ 的单参数函数，不是 $[\delta]^\omega\to\delta$；要改造成后者第一步就要 $[\delta]^\omega\to\eta$ 的选择函数；且其撞点是支配关系而非满像 |

**存活 0。** 无可用作下一轮主攻的候选；也无“弱存活-I1 可复现”项（理由见 §2）。

---

## 0.1　记号与三条事实

记 $\kappa=\operatorname{crit}(j)$，$\kappa_n=j^n(\kappa)$，$\lambda=\sup_{n<\omega}\kappa_n$。项目第三十三轮层：$\eta=\sup_n\eta_n$（$\operatorname{cf}(\eta)=\omega$、$j(\eta)=\eta$），$\delta=\eta^+$，$\delta$ 正则，$j(\delta)=\delta$，$\Theta(V_\eta)=\delta$，$J=j\restriction V_\delta$。$W$ 为 [SmallProjection §1](../01_主线/SmallProjection.md) 用外部输入（Goldberg Thm 3.13 的证明代入 $\eta$）所得 $\delta$ 上 $\eta$-完备（因而对 $<\delta$ 交封闭）的超滤子，含全部尾段。$C:=\{\alpha<\delta:j(\alpha)=\alpha\}$，$C^*:=\{\beta<\delta:j``\beta\subseteq\beta\}$。

$\omega$-Jónsson 函数（任务书口径）：$F:[\delta]^\omega\to\delta$，且对每个 $A\subseteq\delta$ 满足 $|A|=\delta$ 有 $F``[A]^\omega=\delta$。

**事实 A（ZF，不用选择）.** 若 $\delta$ 正则不可数且 $j(\delta)=\delta$，则 $C$ 是 $\delta$ 的 club，且其递增枚举 $e:\delta\to C$ 是双射（$\operatorname{otp}(C)=\delta$）。

*证明.* 闭：若 $C\cap\alpha$ 在 $\alpha$ 中共尾，则对每个 $\beta<\alpha$ 取 $\beta'\in C\cap\alpha$ 且 $\beta'\ge\beta$，有 $j(\beta)\le j(\beta')=\beta'<\alpha$，故 $j(\alpha)=j(\sup(C\cap\alpha))=\sup j``(C\cap\alpha)=\alpha$。无界：给定 $\beta<\delta$，令 $\gamma=\sup_n j^n(\beta)<\delta$（因 $\mathrm{cf}(\delta)>\omega$ 且每个 $j^n(\beta)<\delta$），则 $j(\gamma)=\gamma$。大小：若 $\operatorname{otp}(C)=\gamma<\delta$，则 $|C|\le\gamma<\delta$，但递增枚举 $e:\gamma\to C$ 使 $C$ 在 $\delta$ 中共尾，给出 $\gamma$ 长的共尾列，违背 $\mathrm{cf}(\delta)=\delta$。$\square$

> **易踩的坑（复核中发现两次，均已避开）。** $C$ 的定义含类符号 $j$，不是纯集合公式给出的对象，因此 **$j(C)=C$ 不能用初等性搬**：$C$ 的元素虽逐点固定（$j(\alpha)=\alpha$），$j(C)$ 仍可能严格大于 $C$。凡用 $j(e)=e$ 或 $j(C)=C$ 的“三行反证”都是这条陷阱的翻版（初等性只对纯公式成立；对 $j$ 约定的类，只能用分离/替代里已允许的实例）。本文全部避开；§4 另有专门自检。

**事实 B（Kunen 组合核心，ZF(j)）.** 若 $\delta$ 正则、$j(\delta)=\delta$，且 $\delta$ 上存在 $\omega$-Jónsson 函数 $F$，则矛盾。

*证明.* 由事实 A，取 $e:\delta\to C$ 递增双射。**先证对每个 $s\in[C]^\omega$ 有 $j(s)=s$。** 取 $s$ 的递增枚举 $t:\gamma\to s$，$\gamma<\omega_1$。因 $\kappa$ 是不可数基数，$\gamma<\omega_1\le\kappa$，故 $j(\gamma)=\gamma$；又 $t$ 的值全在 $C$，$j(t(\xi))=t(\xi)$。对每个 $\xi<\gamma$，$(\xi,t(\xi))\in t$ 的 $j$-像是 $(j(\xi),j(t(\xi)))=(\xi,t(\xi))\in j(t)$；而 $j(t)$ 按初等性是定义域 $j(\gamma)=\gamma$ 的函数，故 $j(t)=t$，于是 $j(s)=j(\operatorname{ran}t)=\operatorname{ran}(j(t))=s$。**再用 $F$.** “$F$ 是 $\delta$ 上的 $\omega$-Jónsson 函数”是纯公式，$j$ 把它送到“$j(F)$ 是 $j(\delta)=\delta$ 上的 $\omega$-Jónsson 函数”。因 $|C|=\delta$（事实 A），$j(F)``[C]^\omega=\delta$。另一方面，对 $s\in[C]^\omega$，
$$j(F)(s)=j(F)(j(s))=j(F(s))\in j``\delta,$$
故 $j(F)``[C]^\omega\subseteq j``\delta$。而 $\kappa\notin j``\delta$（若 $\kappa=j(\beta)$：$\beta<\kappa$ 时 $j(\beta)=\beta<\kappa$；$\beta\ge\kappa$ 时 $j(\beta)\ge j(\kappa)=\kappa_1>\kappa$），故 $j``\delta\subsetneq\delta$。两边夹出 $\delta=j(F)``[C]^\omega\subseteq j``\delta\subsetneq\delta$，矛盾。$\square$

**推论（ZF(j)）.** 对每个 $j$-固定正则基数 $\delta$，$\delta$ 上没有 $\omega$-Jónsson 函数。项目层 $\delta=\eta^+$ 即一例（正则性由 [Round33 §5](../01_主线/WellorderedBounds.md) 用 Goldberg Cor 2.18 证得）。它与任务书已给的“$\lambda^+$ 上无 $\omega$-Jónsson”同型，**但更强、且不再依赖“$\lambda^+$ 正则”这一 ZF 未定项**。**这是已有型结论，不是矛盾（红线 3）**。

**事实 C（ZF）.** 若 $\delta$ 正则且 $j(\delta)=\delta$，则 $C^*\supseteq C$，且 $C^*$ 是 $\delta$ 的 club，$|C^*|=\delta$。  
*证明.* $C\subseteq C^*$：若 $j(\beta)=\beta$，则对 $\beta'<\beta$ 有 $j(\beta')<j(\beta)=\beta$（$j$ 严格增），故 $j``\beta\subseteq\beta$。$C^*$ 闭：若 $C^*\cap\alpha$ 在 $\alpha$ 中共尾，则对 $\beta<\alpha$ 取 $\beta'\in C^*\cap\alpha$ 且 $\beta'>\beta$，由 $j``\beta'\subseteq\beta'$ 得 $j(\beta)<\beta'<\alpha$，故 $j``\alpha\subseteq\alpha$。无界：含 club $C$。大小：$|C^*|\ge|C|=\delta$ 而 $C^*\subseteq\delta$，故 $|C^*|=\delta$。$\square$

---

## 1　逐个变体

### V1.1　Kunen 原版 $\omega$-Jónsson 路线的无选择重建

**筛的是什么.** 把 Kunen 1971 的证明拆成两半：(a) “存在 $\omega$-Jónsson 函数”由 Erdős–Hajnal 的组合定理给出；(b) “$j$ 固定 $\delta$”与 (a) 相撞得 $\bot$（事实 B）。问：ZF(j) 中能否无选择重建 (a)，或 (a) 的“存在”被否证后能否升级为矛盾。

**能证的（否定方向，不用选择）.** 事实 B + 推论：每个 $j$-固定正则 $\delta$ 上无 $\omega$-Jónsson 函数。此证明只用 $\delta$ 正则、事实 A 的规模、以及 $j$ 对纯公式的初等性——**不需要 DC、AC_ω、$[\delta]^\omega$ 的良序、后继基数正则**。所以本题**不是**“全部死于 DC/AC_ω”：Kunen 的组合半在 ZF(j) 中有一个无选择的自足证明，方向是“无”。

**过不去的（肯定方向）.** (a) 的存在性。ZF 中“每个无限基数承载 $\omega$-Jónsson 函数”是 Erdős–Hajnal 定理，其证明（Kunen 对 $2^\lambda=\lambda^{\aleph_0}$ 情形的简化亦同）需要把 $[\lambda]^\omega$ 排成 $\lambda$ 长表再作递归/二分。在 ZF 中 $[\delta]^\omega$ 的可良序性不是定理：每个可数子集作为序数子集**自带 $\in$-良序**这一点不用 AC，**但那不是“$[\delta]^\omega$ 可良序”**——把全体可数子集排成一张 $\delta$ 长表需要 $\delta$ 次选取/枚举，即 $\mathrm{AC}_\delta$ 量级的资源。DC 与 AC_ω 只给可数多个选择，**给不出这张 $\delta$-长表**。$\Theta(V_\eta)=\delta$ 是**满射型**上界（没有 $V_\eta$ 的子集满射到 $\delta$），$[\delta]^\omega\subseteq\mathcal P(\delta)$ 在 $V_{\delta+1}$ 而不在 $V_\eta$，两者之间没有桥。$W$ 是 $\mathcal P(\delta)$ 上的完备测度，只提供**分割/平稳性**。
⇒ **产生 $\bot$ 所需的“存在”不可从 ZF(j) 得到；能得到的是“不存在”，那是红线 3 型的已知型结论，不产生矛盾。** 本变体作为矛盾来源判死。

**四红线.** R1：事实 B 需 $j$ 作用在 $F$ 上，而 $F\subseteq[\delta]^\omega\times\delta$ 的秩超过 $\delta$，$F\notin V_\delta$，$J=j\restriction V_\delta$ 不能作用；$F$ 也不在 $V_{\lambda+1}$ 内，I1 的局部嵌入看不到它。故这一路线**不能**由 I1 局部理论重建（这一支守住红线 1），但这也正是它拿不到局部支持的原因。R2：见上。R3：否定方向是已知型。R4：不撞 NS1–NS5，不撞第 19–27 轮读数/外壳线，不撞方案一/三 N1–N4。

**“看似能突破”的自检.** 曾想把“$\delta$ 上无 $\omega$-Jónsson”反过来读成“$[\delta]^\omega$ 不能单射进 $\delta$”的证明——成立，但那只是又一条否定性质（与事实 B 同型）。出口只能是“ZF(j) ⊢ 某组合原则失败”，不能是“ZF(j) 不一致”。

---

### V1.2　$j$-不变 $\omega$-Jónsson 对偶（$f$ 由 $j$ 无参数定义）

**思路.** 若 $f:[\delta]^\omega\to\delta$ 由 $j$ 无参数定义（$j(f)=f$），则对 $s\in[C]^\omega$（$j(s)=s$）有 $f(s)=j(f)(s)=j(f(s))\in j``\delta$，即 $f``[C]^\omega\subseteq j``\delta$；与 $f$ 在 $C$ 上的满像相撞。

**裁决.** **DEAD，且撞禁区。** 这正是 NS2-B1b（$j$-不变 $\omega$-Jónsson 对偶）的翻版（红线 4），那里已写出同一 $(\dagger)$：$f``[C]^\omega\subseteq C$。两条同样的缺口：(i) “$j(f)=f$”要求 $f$ 由 $j$ 无参数定义——典型构造（按良序取最小）需要全局良序，即 AC；若改走可定义性，则 $j$ 本身不可由参数定义（Suzuki，见 `work/05_literature.md` §4.3），且 $j$ 只对纯公式初等，对“定义出 $f$”这一步并不自动给出 $j(f)=f$。(ii) 与 $\omega$-Jónsson 相撞需要 $|C\cap\delta|=\delta$——**这一条在本项目层其实已由事实 A 补上**（$\delta$ 正则 ⇒ $|C|=\delta$；NS2 的 $\lambda^+$ 正则性悬项在项目层不存在），**但补上之后剩下的仍是 $f$ 造不出来**（同 V1.1 的红线 2）。故不是新方向：判死，不重复。

**四红线.** R1：所涉 $f$ 的秩超过 $\delta$，不在 $V_\delta$，也不在 $V_{\lambda+1}$；非 I1 可跑。R2：见上两缺口。R3：否定型。R4：撞 NS2-B1b。

---

### V1.3　用 $W$ / $\Theta(V_\eta)$ 造 $\omega$-Jónsson

**思路.** 项目层已把 $\eta$ 的 almost supercompactness 用成两件外部输入：[SmallProjection §1](../01_主线/SmallProjection.md) 得 $\delta$ 上 $<\delta$-完备超滤子 $W$（含全部尾段），[Round33 §5](../01_主线/WellorderedBounds.md) 得 $\Theta(V_\eta)=\delta$。若能从 $W$ 或 $\Theta$ 造出 $\delta$ 上 $\omega$-Jónsson 函数，则事实 B 立得 $\bot$。

**裁决.** **DEAD（红线 2）。** 造 $F:[\delta]^\omega\to\delta$ 的标准路线（把 $[\delta]^\omega$ 排成 $\delta$ 长表、逐项递归使每个大小 $\delta$ 的集被“击满”）需要 (i) $[\delta]^\omega$ 的枚举，或 (ii) 对 $\delta$ 个非空集合的一致选代表。$W$ 只给分割/平稳性（与第 37 轮用的是同一件），$\Theta(V_\eta)=\delta$ 只给满射型上界，都不给这张表。若假装按 $W$ 把 $[\delta]^\omega$ 的“层”分割后逐层取代表，正好踩进隐藏选择：层可能没有良序，取“每层第一个”需要枚举该层；用“almost all”也不把选择函数变成集合。

**顺带排除两个掉包.** (a) 用 $\Theta(V_\eta)=\delta$ 推 $[\delta]^\omega\hookrightarrow\delta$——$\Theta(V_\eta)$ 只管 $V_\eta$ 的满射型，$[\delta]^\omega$ 在 $V_{\delta+1}$，无桥。(b) 用 $W$ 的 $\delta$-完备性做“$[\delta]^\omega$ 上 Ulam 矩阵”——即使能造，长度 $\eta$ 的矩阵仍要显式枚举每行，仍缺良序。两掉包都在“枚举”一步暗用选择。

**四红线.** R1：同上（秩 $\delta+1$）。R2：核心死因。R3：若真造出，直接与事实 B 相撞 ⇒ 这就是“ZF(j) ⊢ 无 $\omega$-Jónsson”的反面，仍然只是已知型的反面。R4：无撞。

---

### V2.1　$\square_\eta$ 与 $j$

**定义（ZF 可写）.** $\square_\eta$：存在 $\langle C_\alpha:\alpha<\eta^+\rangle$，每个 $C_\alpha$ 是 $\alpha$ 的 club、$\mathrm{otp}(C_\alpha)\le\eta$，且追踪 $\alpha\in\lim C_\beta\Rightarrow C_\alpha=C_\beta\cap\alpha$。

**张力.** 若该序列是 $j$-不变的（$j(C_\alpha)=C_{j(\alpha)}$），则对 $j$-不动点 $\alpha$（如各 $\eta_n$、$\eta$ 本身、以及 $\delta$ 内的多个不动点）有 $j(C_\alpha)=C_\alpha$；“每个不动点的局部线程被固定”与 $j$ 的移动性看似冲突。但审查有三处硬伤：

- **$j$-不变性不是白拿**：$j$ 只对纯公式初等，而 $\langle C_\alpha\rangle$ 若由“取首个/最小”的良序选择定义，就用了 AC；若要它 $j$-不变得用可定义性，但 $j$ 不可由参数定义（Suzuki）。⇒ 红线 2。
- **$\square_\eta$ 在 ZF(j) 无来源**：$\square$ 不是 ZFC 定理（反射/forcing 可使其在 $\omega_1$ 失败），ZF 更无来源；项目层也**没有**任何已证结构产出 $\square$-序列；第 37 轮拿到的是平稳分割界与极限点，没有 $\square$。即便 ZF(j) 证出“$\square_\eta$ 失败”，那是否定性质（红线 3 型），不是 $\bot$。
- **I0 文献覆盖（红线 1 校准）**：Shi–Trang, *I0 and combinatorics at $\lambda^+$*（Arch. Math. Logic 56 (2017) 131–154）摘要明列：考察 I0 与 $\lambda^+$-Aronszajn 树、**$\lambda$ 处 square 原则**、$\lambda$ 上 good scales、**$\lambda^+$ 子集的 stationary reflection**、**$\lambda$ 处 diamond 原则**、SCH 的相容性，并讨论这些原则能否在 $L(V_{\lambda+1})$ 中成立。凡把组合原则的“$j$-冲突”压进 $V_{\lambda+1}/L(V_{\lambda+1})$ 层的证法都落进该文范围；本项目 $\delta=\eta^+$ 层在 I1 域之外（§2），故这一支**不能**被 I1 局部理论直接拍死，但它也**拿不到 $\square_\eta$**。

**裁决.** DEAD。

---

### V2.2　$\Diamond_\delta$ 与 $j$

**定义（ZF 可写）.** $\Diamond_\delta$：存在 $\langle A_\alpha:\alpha<\delta\rangle$，$A_\alpha\subseteq\alpha$，使对每个 $A\subseteq\delta$，$\{\alpha<\delta:A\cap\alpha=A_\alpha\}$ 与每个 club 相交（平稳）。

**张力.** 若 $\Diamond$-序列是 $j$-不变，取 club $C=\mathrm{Fix}(j)\cap\delta$（事实 A，$|C|=\delta$），对 $A=C$ 得平稳多个 $\alpha$ 有 $A_\alpha=C\cap\alpha$；在 $\alpha\in C$ 处 $j(\alpha)=\alpha$，又若序列与 $\alpha$ 的枚举被 $j$ 固定，可望造出与 $j(\kappa)>\kappa$ 的冲突。但：
- 与 V2.1 同样，**$j$-不变性/可定义性无来源**（红线 2）；无 $j$-不变的 $\Diamond$-序列时，这只是把 $j$ 与任意猜测序列相对照，产生不了 $\bot$。
- $\Diamond_\delta$ 的“存在”在 ZF(j) 中无来源（$\Diamond$ 在 ZFC 中也不是每个 $\delta$ 都真；$\delta=\eta^+$ 处 ZF 更无逐步证明）；项目层也没有可用 $\Diamond$。
- I0 文献（同上）已把 $\lambda$ 处 diamond 与 I0 的相容性作为课题 ⇒ 红线 1/3。
**裁决.** DEAD。

---

### V2.3　club guessing on $E^\delta_\omega$

**思路.** 在 $S=\{\beta<\delta:\mathrm{cf}(\beta)=\omega\}$ 上造 club-guessing 序列 $\langle C_\beta\rangle$，与 $j$ 的闭点类 $C^*=\{\beta:j``\beta\subseteq\beta\}$ 相撞。

**裁决.** **DEAD，且撞禁区。** 这是 NS2-B1d 的钟头：那一支的缺口是“$C^*$ 是 club 需要 $\mathrm{cf}(\delta)>\omega$ 型无界性”。**在本项目层这个缺口已被补上**（事实 C：$\delta$ 正则 + $C\subseteq C^*$ ⇒ $C^*$ 是 club 且 $|C^*|=\delta$）——实际上第 37 轮[LimitReflection §2](../01_主线/LimitReflection.md) 已把这套闭点论证用在固定共尾度层上。**但 club-guessing 序列自身在 ZF(j) 中仍无来源**（在 ZFC 中由 $\square$ 或 CH 型假设给出，且存在一致的“无 club guessing”模型）；其 $j$-不变性仍需可定义性或选择（红线 2）。⇒ 与 NS2-B1d 与第 37 轮双重撞车（红线 4）。

---

### V2.4　$E^\delta_\omega$ 非反射 / 平稳分割

**已知（本项目第 37 轮）.** [LimitReflection §2](../01_主线/LimitReflection.md) 已证：(i) 在固定共尾度 $\tau$ 的层 $S$ 上，不能列出 $\lambda$ 个两两不交的平稳集；(ii) “少于 $\delta$ 个非平稳集之并仍非平稳”；并给出“$\mathrm{cf}(\alpha)=\omega$ 且 $j``\alpha\subseteq\alpha\Rightarrow j(\alpha)=\alpha$”这一步。⇒ 任何以“$E^\delta_\omega$ 上 $j$ 恒等 + 平稳性”为出发的新“非反射”论证，都从同一批引理出发（红线 4）。

**剩下可问的.** 能否在 ZF(j) 中证“$E^\delta_\omega$ 反射到某个 $\beta<\delta$”或“存在不反射的平稳子集”？这些在 ZFC 中由大型反射原则/$\square$ 决定，ZF(j) 中两侧都无来源；若真能证一侧，也只是新后果（红线 3 型，不是 $\bot$）。
**裁决.** DEAD。

---

### V3（自拟）　弱 $\omega$-Jónsson（像集尾无界）

**动机.** 事实 B 的撞点用的是“$j(F)``[C]^\omega=\delta$”这一**满**等式。把它弱化为“$j(F)``[C]^\omega$ 在 $\delta$ 中无界”（“尾-$\omega$-Jónsson”），看似更易从 $W$/$\Theta$ 得到，又可望仍然与 $j``\delta$ 相撞。

**裁决.** **DEAD（结构性，不涉选择）。** 关键：$j(\delta)=\delta$ 且 $j$ 严格增，故 $j``\delta$ 在 $\delta$ 中**本身共尾**（$\sup j``\delta=j(\delta)=\delta$）。因此“$j(F)``[C]^\omega\subseteq j``\delta$ 且无界”**并不矛盾**：$j``\delta\subsetneq\delta$ 只挡住**满**像，挡不住**无界**像。要撞就必须回到“等于 $\delta$”，而那条路要的正是 V1.1 里缺的 $[\delta]^\omega$ 枚举。把“满”拆成“无界 + 一个不可能性”时，那个“不可能性”是 $j``\delta$ 满射到 $\delta$，即 $\kappa\in j``\delta$ 的反面——已知不成立，且不能当新的撞点。
⇒ **弱化后的对象即使用 $W$ 造出来也不产生矛盾；“满”版本回到枚举缺口。** 两端都封死。

---

### V4（自拟）　“$j$-不动点集上的 $\omega$-Jónsson 猜测”

**动机.** 避开“$[\delta]^\omega$ 全体的良序”这一障碍，改在 $C=\mathrm{Fix}(j)\cap\delta$ 上要求猜测，借助事实 A 的顺型枚举 $e:\delta\to C$ 与事实 B 的 $j(s)=s$ 现成。

**裁决.** **DEAD（同型于 V3）。** 即使把猜测限制到 $C$ 上，撞点仍是“$j(F)``[C]^\omega$ 是否等于 $\delta$”而不是“是否无界”；由 $W$ 的“almost all”或由 $e$ 的枚举得到的弱像只能在 $\delta$ 中无界，这与 $j``\delta$ 共尾一致，不矛盾。要真撞得上必须用满像，就仍需在 $C$ 上逐步枚举 $[C]^\omega$（同样缺良序）。此外“$F$ 与 $j$ 的同步”还要 $F$ 可由 $j$ 无参定义，回到 V1.2 的缺口。
⇒ 判死；无新机制。

---

### V5（自拟）　用第 37 轮上界读数 $S_\beta$ 充当 $\omega$-Jónsson 的替身

**动机.** 第 35 轮定义了对每个 $\beta<\eta$ 的读数 $S_\beta(x)$ = $H_\beta$ 中大于等于 $x$ 的最小元素（$H_\beta$ 由所有 $j(f)(j``\beta)$ 组成，$f:\mathcal P(\beta)\to\delta$）。这些 $S_\beta$ 是 $\delta\to\delta$ 的函数、由 $j$ 直接给出，看似可当“$\delta$ 上的组合对象”。能否改造为 $[\delta]^\omega\to\delta$ 的 $\omega$-Jónsson 函数，从而接上事实 B？

**裁决.** **DEAD。** 三条理由，按强到弱排序：
1. **类型不对**。$S_\beta$ 是单参数的 $\delta\to\delta$ 函数，不是 $[\delta]^\omega\to\delta$ 的函数；要从它造 $F:[\delta]^\omega\to\delta$，第一步就要给每个可数子集指定一个“读取高度 $\beta$”或“参数 $\beta(s)$”——这一步就是 $[\delta]^\omega\to\eta$ 的选择函数，正是 V1.1/V1.3 中缺的良序资源（红线 2）。
2. **值域不含缺失点**。事实 B 的撞点用的是 $\kappa\notin j``\delta$；而 $S_\beta$ 是 $H_\beta$ 的“下一个元素”函数，值域在 $H_\beta$ 中（$H_\beta\subseteq\delta$）。若想用它给出像集 $=j``\delta$，就必须证明 $S_\beta$ 的值域**恰**是 $j``\delta$，而第 35 轮只证了 $S_\beta(h(x))=h(S_\beta(x))$ 一类的交换律，没有也拿不到“$H_\beta$ 的某个端点等于 $j``\delta$”。
3. **已知型结论.** 第 37 轮已把这类 $S_\beta$ 读数用于排除“少于 $\delta$ 项的逐点上确界”，其结论正是“不能最终支配 $J\restriction\delta$”——即 $S_\beta$ 型对象**撞的是支配关系**，不是 $[\delta]^\omega$ 的满像关系。两条撞点不同，不能混。
⇒ 此路不通；不新开。

---

## 2　存活候选与最小试金石引理

**无存活候选**，因此没有“试金石引理”；为把“为什么没有”说清楚，只列三条**不能**当试金石的候选（都只是已有型结论的重言式或已知型否证）：

| 候选试金石 | 状态 | 为何不列入 |
|---|---|---|
| T1：ZF(j) ⊢ “每个 $j$-固定正则 $\delta$ 上无 $\omega$-Jónsson 函数” | **已证**（事实 B 推论） | 是既有型结论的推广，不是新信息，也不能推出 $\bot$ |
| T2：ZF(j) ⊢ “$\delta$ 上不存在 $\omega$-Jónsson 函数” | **与 T1 同一** | — |
| T3：$\delta$ 上 $\square_\eta$ / $\Diamond_\delta$ 的“失败” | 不可证（无来源） | 无对象、无选择来源；证一侧也只是新后果 |

**为何无“弱存活-I1 可复现”项。** 通常“弱存活-I1 可复现”指某条结论在 $V_{\lambda+1}$ 上就能跑通。本方向的全部候选中，凡涉及 $\delta=\eta^+$ 的组合对象（$\delta$ 上的 $\omega$-Jónsson、$\square_\eta$、$\Diamond_\delta$、$E^\delta_\omega$）**都不在 $V_{\lambda+1}$ 内**（$\delta>\lambda$），因而看不见 I1 的局部嵌入；反过来，凡是能在 $V_{\lambda+1}/L(V_{\lambda+1})$ 里跑通的（$\lambda$ 处的 square/diamond 与 I0 的相容性），正是 Shi–Trang 已处理的课题（红线 1）。两端都不落“弱存活-I1 可复现”的格子。

---

## 3　死胡同墓碑（可复用，7 条）

T1. **否定方向无选择可证，肯定方向缺良序.** $\omega$-Jónsson 的“无”在 ZF(j) 中可证（事实 B），不依赖 DC/AC_ω；“有”需要 $[\delta]^\omega$ 的良序，属 $\mathrm{AC}_\delta$ 量级。DC/AC_ω 只处理可数选择，**给不出 $\delta$ 长表**。凡是把“存在 $\omega$-Jónsson”当白拿的路线，都在这里死。

T2. **每个可数子集自带 $\in$-良序 ≠ $[\delta]^\omega$ 可良序.** 前者是事实（无 AC），后者需要 $\delta$ 次选取。写“按首次出现排序 $[\delta]^\omega$”之前，先问那张表从哪来。

T3. **$j``\delta\subsetneq\delta$ 但共尾.** $j(\delta)=\delta$ 与 $j$ 严格增给 $\sup j``\delta=\delta$，且 $\beta\mapsto j(\beta)$ 给出 $\delta$ 到 $j``\delta$ 的双射（故同势）。因此任何只保证“像在 $\delta$ 中共尾/无界”的对象**撞不上 $j$**；要撞必须打到某个 $\kappa\notin j``\delta$ 的**缺失点**上，要求像集**满**。凡“把 Kunen 的等式换成无界”的变形，死在这一条（V3、V4）。

T4. **$j$-不变性不能从“逐点固定”上搬.** $C=\mathrm{Fix}(j)\cap\delta$ 是集合，但它的定义含类符号 $j$，故 $j(C)=C$、$j(e)=e$ 不能用初等性得到（初等性只对纯公式）。$C$ 逐点固定而 $j(C)$ 可严格更大。写出“$j(C)=C$ 三行反证”之前必须核对：$C$ 是否纯公式可定义。

T5. **“组合原则与 $j$ 冲突”若压进 $V_{\lambda+1}$，已被 I0 文献覆盖.** Shi–Trang 2017 已系统考察 I0 与 $\lambda$ 处 square、$\lambda$ 处 diamond、$\lambda^+$ 子集的 stationary reflection、SCH、good scales 的相容性（并讨论 $L(V_{\lambda+1})$ 中能否成立）。任何只在 $V_{\lambda+1}$ 层运作的组合论证落进红线 1 的已知工作范围。

T6. **第 37 轮已有的平稳分割界必须视为“占位”.** 固定共尾度层不能列 $\lambda$ 个两两不交平稳集、少于 $\delta$ 个非平稳集之并仍非平稳、$\mathrm{cf}(\alpha)=\omega$ 且 $j``\alpha\subseteq\alpha\Rightarrow j(\alpha)=\alpha$——这三条已在 $E^\delta_\omega$ 型论证上做过，新论证若从同一前提出发即撞车（红线 4）。

T7. **超滤子 / $\Theta$ 不产枚举.** $W$（$\delta$ 上 $<\delta$-完备超滤子）只给分割与平稳性；$\Theta(V_\eta)=\delta$ 只给满射型上界（$V_\eta$ 的子集不能满射到 $\delta$）。两者都不产生 $[\delta]^\omega$ 的表。把 $W$ 的“almost all”当作选函数，或在 $W$ 的纤维上逐层取第一个，就是隐藏选择。

---

## 4　自检声明

### 4.1　四道红线逐条

- **红线 1（I0/I1 校准）**：本方向任何候选都不能只凭 $j\restriction V_\lambda$ / $V_{\lambda+1}$ / $L(V_{\lambda+1})$ 跑通——因为 $\delta=\eta^+>\lambda$ 上的组合对象（$[\delta]^\omega$、$\square_\eta$、$\Diamond_\delta$、$E^\delta_\omega$）不落在 $V_{\lambda+1}$ 里。反过来，凡在 $V_{\lambda+1}$ 里的组合问题（$\lambda$ 处 square/diamond 与 I0）已被 Shi–Trang 2017 覆盖。**这不是“过”，而是“两头都不成立”**：既没有 I1 可复现的候选，也没有越过 I1 的候选。
- **红线 2（无选择底线）**：全部变体的死点都落在“枚举 $[\delta]^\omega$ / 对 $\delta$ 个非空集选代表 / 良序取最小”上；没有任何变体给出不依赖这些资源的构造。事实 A/B/C 的证明逐行核对：只用 $\delta$ 正则（项目层已证）、$j$ 的严格增与初等性、$\omega$ 是 $j$-不动点（$j(\omega)=\omega$ 的证明：$\omega$ 是纯可定义的最小无限序数，初等性给 $j(\omega)=\omega$；也可直接由 $j$ 固定每个自然数、保序、$\omega=\sup$ 自然数得）。不使用 AC、DC、AC_ω、超滤子引理、后继正则性或任何良序（除序数自身的 $\in$-良序）。
- **红线 3（已知文献边界）**：本方向能证的两条（$\delta$ 上无 $\omega$-Jónsson；$C^*$ 是 club）都是否定型/结构型结论，属已知型；不构成 $\mathsf{ZF}(j)$ 的矛盾。未宣称证明不一致或一致。
- **红线 4（禁撞区）**：不撞 NS1–NS5（V1.2 明确标出与 NS2-B1b 同型而判死，V2.3 与 NS2-B1d 同型而判死）；不碰第 19–27 轮读数 $R(t)$、轨道外壳 $H_B$、`LagCancellation`；不碰方案一/三 N1–N4（未用弱正规理想、未证 $j\restriction\mathrm{HOD}$ 可和性、未用局部分割/尾列）。

### 4.2　专项自检

- **不动点逃逸墙**：本方向全部对象在 $\delta=\eta^+$，不属于 $[\kappa_n,\kappa_{n+1})$ 的无不动点区间，也不靠“把某失败对象压进无不动点区间”的论证。逃逸墙不适用，但也无一处绕过它（因为没有越过墙的正面机制）。
- **HOD amenability**：本方向未用 $j\restriction\mathrm{HOD}$ 的任何可和性/可接近性，也未碰“HOD 平稳集升 $V$-平稳集”的接口（那是方向三的既有障碍）。V1.3 只用 $W$，而 $W$ 是项目已用的外部输入，不是 HOD 对象。
- **缺 AC/DC**：见 4.1 红线 2；另单独核对“事实 A 的大小论证”用的是 $\mathrm{cf}(\delta)=\delta$ 而不是“无界子集有基数 $\delta$”的 ZF 陷阱（后者只在 NS2 的 $\lambda^+$ 层失败，项目层由正则性保证 $\mathrm{cf}(\delta)=\delta$）。
- **隐藏选择 + I1 反例自检**：曾试图把“$\omega$-Jónsson 的存在”弱化到“无界”（V3）以绕过 $[\delta]^\omega$ 的良序，被 $j``\delta$ 共尾挡住；曾试图用 $j$-不变对偶（V1.2）绕开构造，被“$j$-不变无来源 + 撞 NS2-B1b”挡住；曾试图用“$j(C)=C$ 三行反证”直接收尾，被“$C$ 非纯公式”挡住（§0.1 的注）。三条“看似能突破”均在写进报告前自检掉。

### 4.3　边界声明

- 全程只做**一轮初筛**，未深推长证明；所有“已证”均为短引理级（事实 A/B/C）。
- 未修改 `STATUS.md`、`HANDOFF.md`、`PROJECT_MAP.md`、`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/` 中任何文件；未新建 Lean 文件；未读 `work/gpt_log/`、未读 `D:\CodexData\`。
- 未对 $\mathsf{ZF}(j)$ 做越界断言：既未宣称证伪，也未宣称证相容。
- 外部引用：Kunen 1971（$\omega$-Jónsson 组合半）；Erdős–Hajnal 1966（每个无限基数承载 $\omega$-Jónsson 函数）；Shi–Trang, *I0 and combinatorics at $\lambda^+$*, Arch. Math. Logic 56 (2017) 131–154（$\square$/$\Diamond$/stationary reflection 与 I0 的相容性）；Goldberg Cor 2.18 / Thm 3.13（项目 Round33 §5 与 SmallProjection §1 已引）；Suzuki 1999（$j$ 不可由参数定义，见 `work/05_literature.md` §4.3）。均按“外部输入/已知结论”标注，不等同于本地重证。
- 本轮只写 `work/ds_C4_NS8_combinatorics.md` 一个文件。

### 4.4　撞车逐项核对表

| 变体 | 与 NS1–NS5 | 与第 19–27 轮 / 第 28–37 轮 | 与方案一/三 N1–N4 | 结论 |
|---|---|---|---|---|
| V1.1 | 不撞（NS2-B1 是 $\theta_\lambda$ 路线，不同对象） | 不撞（未用读数 $R(t)$、$H_B$、`LagCancellation`） | 不撞 | 只撞“已知型结论”（红线 3） |
| V1.2 | **撞 NS2-B1b**（同型，$(\dagger)$ 已写） | 不撞 | 不撞 | 红线 4 |
| V1.3 | 不撞（NS5-E2 用超滤子，但那是 Mitchell 线；此处是 $W$ 的枚举缺口） | 与第 37 轮的 $W$ 用法相同（属“同样资源”），但未重复其引理 | 不撞 | 红线 2 |
| V2.1 | 不撞（NS2-B1d 是 club guessing，不同） | 不撞 | 不撞（未用弱正规理想、未用 $S_c$） | 红线 1/3 |
| V2.2 | 不撞 | 不撞 | 不撞 | 红线 1/3 |
| V2.3 | **撞 NS2-B1d** | 撞第 37 轮 LimitReflection §2（闭点集） | 不撞 | 红线 4 |
| V2.4 | 不撞 | **撞第 37 轮平稳分割界** | 不撞 | 红线 4 |
| V3 | 不撞 | 不撞 | 不撞 | 结构性死（T3） |
| V4 | 不撞 | 不撞 | 不撞 | 与 V3 同型 |
| V5 | 不撞 | **利用但撞**第 35/37 轮读数结论（支配关系 ≠ 满像） | 不撞 | 类型不对 + 已知型 |

### 4.5　外部文献对齐（本地接口）

| 外部结论 | 在本方向的作用 | 本地方便的接口 |
|---|---|---|
| Erdős–Hajnal（每个无限基数承载 $\omega$-Jónsson 函数，1966） | 证明 V1.1 的“存在”方向需要 AC | 其证明需要把 $[\lambda]^\omega$ 排成表 ⇒ 隐藏 $\mathrm{AC}_\delta$ |
| Kunen 1971（$\omega$-Jónsson ⇒ 无 $j:V\to V$） | 事实 B 的模板；其“$\lambda^+$ 上无 $\omega$-Jónsson”是已知型 | 事实 B 把它推广到任意 $j$-固定正则 $\delta$（含项目层） |
| Shi–Trang, *I0 and combinatorics at $\lambda^+$*, AML 56 (2017) 131–154 | 覆盖 I0 与 $\lambda$ 处 square、$\lambda$ 处 diamond、$\lambda^+$ 子集 stationary reflection、$\lambda^+$-Aronszajn、good scales、SCH 的相容性；并讨论 $L(V_{\lambda+1})$ | 任何把 $\square/\Diamond$/非反射压进 $V_{\lambda+1}$ 的论证都落进其范围（红线 1） |
| Goldberg Cor 2.18、Thm 3.13（项目 Round33 §5 / SmallProjection §1 已引） | 提供 $\delta$ 正则、$W$ 外部输入 | 这两件已被项目用到；本轮只核对“它们不产枚举” |
| Suzuki 1999（$j$ 不可由参数定义） | 排除“用可定义性取得 $j$-不变色/猜测序列”这一路 | `work/05_literature.md` §4.3（R6） |
| Goldberg 2020（$\theta$ 的 even–odd 周期，arXiv:2006.01084） | 与 NS2-B1 的校准有关；本轮不重复 | NS2 报告 §1(F6)(F8)(v) |

### 4.6　若还要碰这个方向：只需复核的问句（不计存活）

1. **Q1.** ZF(j) 是否证“$[\delta]^\omega$ 不能单射进 $\delta$”？本轮只从事实 B 得到弱结论“$\delta$ 上无 $\omega$-Jónsson 函数”（若 $[\delta]^\omega\hookrightarrow\delta$ 存在，按 Erdős–Hajnal 的递归枚举确实能证出 $\omega$-Jónsson 函数；但反过来并不需要单射）。若真能证单射不存在，是否仍只是一条否定性质？能否与 $\Theta(V_\eta)=\delta$ 结合把 $[\delta]^\omega$ 压进 $V_{\eta+1}$ 从而引出新矛盾？（本轮判定：不能，缺枚举；但此问句本身可作为外部复核项。）
2. **Q2.** 项目层 $\delta=\eta^+$ 上是否已有别处可产出 $\square_\eta$ 或 $\Diamond_\delta$（例如 Round33–37 的全部引理中是否隐含）？本轮逐篇核对未发现；若有，V2.1/V2.2 的“无来源”一条需重估。
3. **Q3.** Shi–Trang 的具体定理是否给出“I0 + $\neg\square_\lambda$ 一致”或类似结论（即 $\square$ 在 I0 的某些模型中成立、某些失败）？若给出“可成立”，则任何靠“$\square$ 与 $j$ 冲突”的路线在 I1 层接不上，也提示 ZF(j) 中不能指望“$j$ 排除 $\square$”。
4. **Q4.** 第 37 轮“平稳分割界”用到的 $\lambda=\sup_n j^n(\operatorname{crit}(j))$ 型上界，能否在 $\delta=\eta^+$ 上给出“$E^\delta_\omega$ 型平稳集不能有 $\lambda$ 个不交块”之外的更强结构（如 club guessing 的否定）？本轮判定：该文只做到否定性上界，不产生 club guessing；若有更强形式，V2.3 需重估。

---

## 5　一页总结

- **筛的十个变体**：V1.1（$\omega$-Jónsson 无选择重建）、V1.2（$j$-不变对偶）、V1.3（$W$/$\Theta$ 造函数）、V2.1（$\square_\eta$）、V2.2（$\Diamond_\delta$）、V2.3（club guessing）、V2.4（非反射平稳集）、V3（弱化满像）、V4（固定点集猜测）、V5（读数函数代替）——**全部判死，存活 0**。
- **唯一“正面”结论**：事实 B 推论——ZF(j) 无选择地证明每个 $j$-固定正则 $\delta$ 上没有 $\omega$-Jónsson 函数。这是已知型的推广（红线 3），不是 $\bot$。
- **三条最锋利的死因**：(i) $[\delta]^\omega$ 的良序是 $\mathrm{AC}_\delta$ 量级，DC/AC_ω 不够（T1/T2）；(ii) $j``\delta\subsetneq\delta$ 但共尾，弱像撞不上（T3）；(iii) $\square$/$\Diamond$/非反射在 ZF(j) 无来源，且 $V_{\lambda+1}$ 层的相容性问题已被 I0 文献覆盖（T5）。
- **三处“看似能突破”均已自检掉**：弱化满像 → 共尾性挡；$j$-不变对偶 → 撞 NS2-B1b + 无来源；$j(C)=C$ 三行反证 → 非纯公式陷阱（§0.1 注）。
- **建议**：不列入下一轮主线；若外部复核，只值得把 4.6 的 Q1–Q4 作为“已筛查但未闭合”的接口清单，不需要再派子代理重跑同型检索。

