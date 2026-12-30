# 子任务 Q：第十六轮逐行深审（SeedClosure / RankCones / ConeEscape）

审计日期：2026-12-28  
审计范围：`01_主线/SeedClosure.md`（165 行）、`01_主线/RankCones.md`（117 行）、`01_主线/ConeEscape.md`（169 行），并按需核对上游 `01_主线/AdaptiveCover.md`、`01_主线/FixedRanks.md`、`01_主线/RightMap.md`、`01_主线/Fibre.md`、`01_主线/SeedGap.md`、`01_主线/TestChain.md`、`03_辅助/Marginal.md`、`03_辅助/Branching.md`，以及本地 `large-cardinal-research/berkeley/No-Berkeley.md` 的引理 2、引理 3（比较秩保护）。  

**纪律声明**：本报告只写 `work/ds_Q_round16_audit.md`；未修改 `STATUS.md`、`01_主线/`、`02_覆盖与正规理想分支/`、`03_辅助/`、`04_审计/`、`05_Lean形式化/` 的任何文件；未编写 Lean 文件；未对第十九轮开放缺口（最小 HOD 基数 $\alpha>h$、$\operatorname{cf}^V\alpha=\omega$ 时 $\alpha$ 在 HOD 内正则及 HOD 共尾度至多 $h$ 的情形）作任何推导或评价；未宣称 $\mathsf{ZF}(j)$ 已被证伪或证相容。  

**skill 检查**：本会话可用 skill 为 HOI4 模组、Office、DSH 自身及若干游戏相关条目，没有集合论、ZF、Lean 审计类 skill；本次未加载任何 skill，也未使用任何 MCP，纯纸面审计。  

**任务板**：已 `team_task_get task-22`（revision 2，status `in_progress`，owner `ds-q-round16`）。尝试 `claim` 返回 `not ready to claim`（已由本代理持有），故不重复 claim；写完本文件后 `complete`。  

---

## 一、结论（逐项判定）

**总判定：0 条红灯（无实质漏洞、无隐藏 AC/DC、无量词交换、无高度越界），若干条黄灯小补丁（表述/引用完整性），其余绿灯。** 以下全部结论均为“在项目已接受的上游前提下的条件推导”：上游包括 `AdaptiveCover.md §2` 的封闭高度 $h$ 及其封闭性 $\Theta(V_\xi)<h$、`FixedRanks.md` 引理 1 与定理 I、`RightMap.md` 定理 O/P 与 $\Phi$、`Fibre.md` 定理 D 及 $\rho(W)<o(W)$、第十四轮尾序列最终固定性、以及 `No-Berkeley.md` 引理 3 的比较秩保护。本报告不重证这些上游命题。

### 1.1 SeedClosure.md

1. **§1「$h\subseteq K(u)$ 对非主超滤子」：无误，绿灯。**  
   - 需要的那一层封闭性确实在 `AdaptiveCover.md §2` 中：L32 明言“若有某个 $V_\xi$ 的子集满射到 $h$，$\xi<h$，沿这些延长图搬运，就从固定的 $V_{s(\xi)}$ 的子集满射到任意大序数，违反 Hartogs 界。故 $h$ 封闭”，并接着给出“对 $\xi<h$ 实有 $\Theta(V_\xi)<h$”。`SeedClosure.md` L27 用的是 $\beta<h$ 时 $\mathcal P(\mathcal P(\beta))\subseteq V_{\beta+3}$、而 $\beta+3<h$（$h$ 为极限序数），故它是“某个 $V_\xi$ 的子集（$\xi<h$）满射到 $h$”这一层的一个特例，**并没有超出**已证的封闭性层次，也不需要 AC。  
   - 核对点（最容易出错的 3 处）：(i) $z<h$ 时取 $\beta=z+1<h$，因初等自图严格保序且 $e(\beta)\ge\beta$，故 $z<e(\beta)$，于是 $U_z$ 确实是 $\beta$ 上超滤子沿包含映射的像——即便 $U_z$ 是主超滤子（当 $z\in e[h]$ 时）也成立；(ii) $Y_\beta$ 是“对 $\beta$ 上全体超滤子（这是 $\mathcal P(\mathcal P(\beta))$ 的子集）作推前、仅保留商良序者、再取 $\rho_h$”的序数集，由分离+替代是集合；若 $\operatorname{otp}Y_\beta\ge h$，把“$D\mapsto\rho_h(\mathrm{push}(D))$”与 $Y_\beta$ 的递增枚举在 $h$ 上的逆复合，即得从 $\mathcal P(\mathcal P(\beta))$ 的一个子集到 $h$ 的满射，与 $h$ 封闭矛盾，全程不选代表；(iii) 关键是“位置标记”而非“元素标记”：$\operatorname{otp}Y_\beta<h$ 不推出 $v(z)<h$（原文 L27 明确“没有假设 $v(z)$ 自身低于 $h$”），所以必须把 $\beta$ 与 $v(z)$ 在 $Y_\beta$ 中的**位置** $\xi<h$ 加入 $B$；$Y_\beta$ 在 $V_R$ 由 $h,\beta$ 定义（$\rho_h$ 的图属于 $V_R$，见 No-Berkeley §3 L117 的同型论证 $R(h)=\max\{h,H(h)\}+\omega\cdot4$），故 $p\in\mathcal P_B(\{u\})$ 固定 $h,\beta,\xi$ 后固定 $Y_\beta$、其递增枚举与第 $\xi$ 项 $v(z)$，再用比较秩保护得 $p(U_z)=U_z$。  
   - 唯一可补的一句：在 L27 显式写“$\mathcal P(\mathcal P(\beta))\subseteq V_{\beta+3}$ 且 $\beta+3<h$”；这不是缺口，只是把“$h$ 封闭的哪一层”写透明。

2. **§1「$C^+(u)\hookrightarrow h$ 的规范编码」：无误，绿灯。**  
   - 证据：L29“第二条由每个 $\widehat C_B$ 的序型小于 $\delta$。用序数配对给有限 $B$ 作小于 $h$ 的规范编码，对每个点取可用的最小编码，再附上该点在相应集合中的位置。整个单射由 $h,\delta,u$ 定义，不用选择。”  
   - 核对点：(i) 每个 $\widehat C_B(\{u\})$ 的序型 $\theta_B(u)<\delta$（`FixedRanks.md` 引理 1 的同型枚举论证，RightMap L38–42 已引作 $\theta_B(A)<\delta$），故位置 $\xi<\delta<h$；(ii) 对每个 $y\in C^+(u)$，可用编码集 $\{\mathrm{code}(B):y\in\widehat C_B(\{u\})\}$ 是 $h$（因而序数良序）的非空子集，取最小元是序数最小化，不用选择；(iii) 编码映射 $(B,\xi)\mapsto\pi(\mathrm{code}(B),\xi)$ 单射，因为 $\pi:h\times h\to h$ 是双射（`Fibre.md` L5“配对限制为 $h\times h$ 到 $h$ 的双射”）、$\mathrm{code}$ 对有限子集单射、且给定 $(B,\xi)$ 后第 $\xi$ 项唯一；$\mathrm{code}(B),\xi<h$ 由 $h$ 对有限元组编码封闭（$h$ 封闭且为极限序数，配对像落在 $h$ 内）。  
   - 单射只依赖 $h,\delta,u$（以及固定的配对 $\pi$ 与公式），不依赖见证 $d,e$，也不选代表。

3. **§2「函数封闭与消去 $V_h$ 参数」：核心无误，但有一处引用小补丁（黄灯，补引理，不是实质漏洞）。**  
   - 原文 L41：“其边缘 $U_{z_i}$ 全被 $p$ 固定，由引理 G 的有限元组形式，$p(W)=W$。”但 `03_辅助/Marginal.md` 只陈述并证明了**二元**形式（L9–22，L24–28 的式 (G)），全篇没有“有限元组”字样（grep 无匹配）。有限元组形式确实成立且证明逐字并行：若 $p$ 固定 $W$ 的全部 $m$ 个边缘 $D_i=(\mathrm{proj}_i)_*W$，则对每个 $i$ 由固定超滤子的对角论证得 $F\in D_i$，于是 $\bigcap_i\mathrm{proj}_i^{-1}[F]\in p(W)$，此交含于 $F^m$（逐坐标固定元组），故 $F^m\in p(W)$；对任意 $A\subseteq h^m$，$A$ 与 $p(A)$ 在 $F^m$ 上一致（因对 $x\in F^m$，$p(x)=x$，故 $x\in p(A)\iff p(x)\in p(A)\iff x\in A$），于是 $A\in W\iff p(A)\in p(W)\iff A\in p(W)$。全程只用有限次交与对角递归，不用 AC。**建议补丁 P1：在 Marginal.md 增写“引理 G（有限元组形式）”及上述三行证明。**  
   - 另一处需补的是 $p$ 固定 $f$ 的理由（L51“每个固定 $\eta$ 和原参数的 $p$ 固定 $f$”）。$f$ 的图是外部用固定公式 $\varphi$ 对 $V_R$ 的满足关系定义、再做秩有界收集得到的：其图 $\subseteq h^{m+1}\times h$，秩 $<h+\omega<R$，故 $f\in V_R$ 不假；但“$p$ 固定 $f$”要靠 $p:V_R\to V_R$ 的初等性对 $p$ 传递“$V_R\models\varphi$”，再用 $\eta$（须并入标记集 $B$）与 $a_i$ 固定参数。原文没有把 $\eta$ 併入标记的句子；建议在 L43 或 L51 明写“把 $\eta$ 也加入 $B$”以及上述初等性一句。**补丁 P2。**  
   - 核对点（最易错 3 处）：(i) $T(\vec i)$ 的收集是对 $v'\in V_\eta$ 的像，不是对 $v'$ 作选择，也不是对 $V_R$ 内部真值谓词的假设——原文 L51 明确“对给定公式分别构造函数，没有使用 $V_R$ 内部关于自身的真值谓词”；(ii) 在 $M=V_{e(R)}$ 侧，“由 $e$ 初等，$e(f)$ 按同一规则读取把参数范围扩大到 $V_{e(\eta)}$ 后的行”（L53）成立，需要 $e$ 是 $V_\tau$ 的自图且源含 $V_R$（因 $V_R\in V_\tau$ 且源高度余量含 $R+$ 有限层），这是一条对固定公式的满足关系传递，仍然初等、无选择；(iii) 该行的序型界：$T'(\vec z)=\{y<L:\exists v'\in V_{e(\eta)}\ V_{e(R)}\models\varphi(y,e(\vec a),\vec z,v')\text{ 唯一}\}$ 是偏函数 $v'\mapsto y$ 的值域，若 $\operatorname{otp}T'(\vec z)\ge h$，则递增枚举的前 $h$ 段给出从 $V_{e(\eta)}$ 的一个子集到 $h$ 的满射；这里必须用 $e(\eta)<h$（由 `AdaptiveCover.md` L32 的 $s(a)<h$ 对 $a<h$ 得到，$s=e\restriction V_h$），于是与 $h$ 封闭矛盾。原文 L53 只说“因为它是 $V_{e(\eta)}$ 的部分函数像”，**建议补一句显式满射论证与 $e(\eta)<h$ 的引用**（补丁 P3）。  
   - 结论：**“函数封闭”在补上引理 G 的有限元组形式后严格满足其条件（$\mathcal P_B$ 有限标记、$h^m$ 联合超滤子、$f_*W$ 推前）；消去任意 $V_h$ 参数时 $T(\vec i)$ 的构造与序型界确实有界于 $h$，且没有隐藏 AC、没有偷换 $\forall\xi\exists w$ 与 $\exists w\forall\xi$。** 判定：需小补丁（黄灯，仅引用/表述），无实质漏洞。

4. **§3–§5 对 $K(u)$ 交集与未来右秩纤维的刻画：无误，绿灯。**  
   - §3 的式 (3)（L74–76）：“$b_n\in K_n$，$K_n\subsetneq K_{n+1}$，$\{z<L:v(z)=w_i\}\cap K_n=\varnothing\ (i\ge n)$”，以及 L78“$v^{-1}[\{w_n\}]\subseteq K_{n+1}$”。核对点：(i) $v(b_n)=u_n$（因 $U_{b_n}=E_n$），故 $b_n\in K_n$ 等价于 $u_n\in C^+(u_n)$，后者取空标记即成立；(ii) $w_n\notin C^+(u_n)$ 用定理 O：若有 $B$ 使 $w_n\in\widehat C_B(\{u_n\})$，则 $\mathcal P_B(\{u_n\})\subseteq\mathcal P_B(\{w_n\})$，故 $c_B(w_n)\le c_B(u_n)\le\theta_B(u_n)$，与 $\theta_B(u_n)<c_B(w_n)$（定理 O，$A=\{u_n\}$）矛盾；(iii) 对 $i>n$，由左投影 $u_n\in C(u_i)$ 加定理 P 得 $w_n\in C(w_i)$，故 $w_i\in C^+(u_n)$ 会推出 $w_n\in C^+(u_n)$，仍矛盾。$v^{-1}[\{w_n\}]\subseteq K_{n+1}$ 来自“固定 $u_{n+1}$ 固定 $E_{n+1}$，左投影得 $u_n$，右投影得 $w_n=\Phi(u_n)$”（Marginal L33–36 / RightMap §4），故 $w_n\in C(u_{n+1})\subseteq C^+(u_{n+1})$。  
   - §4 的式 (5)（L96–97）：给定有限 $Z\subseteq K_n$，取最小临界点 $p$，$q=e(p)$，则 $q\restriction(Z\cup\{b_n\})=\mathrm{id}$ 且 $\forall i\ge n\ q(d(u_i))>d(u_i)$。核对点：(i) 对 $z\in Z$，由 $z\in K_n$ 与合并标记得 $p(U_z)=U_z$，对角论证给出 $F_p=\{ξ<h:p(ξ)=ξ\}\in U_z$，故 $z\in e(F_p)$；又 $e(F_p)=\{x<L:q(x)=x\}$（因为 $F_p$ 由 $t=p\restriction V_h$ 定义，$e$ 把它送到 $e(t)=q$ 的不动点集），得 $q(z)=z$；$b_n$ 同型；(ii) 关键反证：若 $q(d(u_i))=d(u_i)$（$i\ge n$），由 $a(d(u_i))=k$（RightMap §1 L25–29）得 $q(k)=k$；在高度 $k$ 用比较秩保护得 $q(d(E_i))=d(E_i)$，再用左投影逐级得到 $q(d(E_n))=d(E_n)$；加上 $q$ 固定 $d[B]$ 各项，$q\restriction V_{R(k)}$ 属于计算 $d(\widehat C_B(\{u_n\}))$ 的图族，故 $q$ 逐点固定 $d(\widehat C_B(\{u_n\}))$ 并固定其枚举，枚举论证给 $d(\theta_B(u_n))<d(c)=d(c_B(u_n))$，与 $c_B(u_n)\le\theta_B(u_n)$ 矛盾；(iii) 局部绝对性由 $R(k)+\omega<L$（RightMap L16 的固定高度余量）保证。原文 L105 已注明“没有从 $q(z)=z$ 反推 $p(U_z)=U_z$”。$p,q$ 的存在只作有限次序数最小化，不用选择。  
   - §5 的式 (6)（L111）：$J_b\cap K_n=\varepsilon_b[C^+(u_n)\cap o(D)]$。核对点：(i) 反方向（$\supseteq$）用 $D$ 与商位置 $\xi$ 唯一确定推前 $f_*D$（`SeedGap` 的截面法/`Fibre` 定理 D 的参数化，所有同位置代表给同一推前），故 $z=e(f)(b)$ 的 $v(z)=\rho_h(f_*D)$ 在标记下被固定，从而 $z\in K_n$；(ii) 正方向（$\subseteq$）设 $z\in J_b\cap K_n$，写 $z=e(f)(b)$、$\xi=[f]_D$；在适当标记下 $p$ 固定 $D,U_z$，由引理 G 固定联合超滤子 $W=U_{\pi(b,z)}$，又截面 $i\mapsto\pi(i,f(i))$ 给出 $h^h/W\cong h^h/D$ 的保序同构，左边 $[r]_W$ 对应 $[f]_D=\xi$，故 $p(\xi)=\xi$，于是 $\xi\in C^+(u_n)$；(iii) “无须选择代表系”是 L113 的明确声明，且是上述“$D$ 与 $\xi$ 决定推前”的直接推论。L115 的基数结论用两次单射（$C^+\hookrightarrow h$ 与 $\xi\mapsto e(\xi)$，$\xi<h$）加 ZF 的 Cantor–Bernstein，不用 AC；且 $e[h]\subseteq J_b$ 由常值函数 $c_\xi$ 给出，位置由 $D$ 与低序数定义。  
   - 边界：$z<L$、$o(D)\le H(h)$（FixedRanks L9）、$C^+(u_n)\subseteq[0,H(h))$、$u_n$ 取 $I_h$，都满足；未发现边界遗漏。对可恢复/不可恢复步骤的说明（L115 末句）与 `SeedGap.md` 的判据 E 一致。

5. **§6（缺失目标）与 §7–§8（外图固定/多外图）**：无误，绿灯（§7–§8 的两点补丁见 §四）。  
   - §7 的“$b_0=\pi(k,z)$ 与原递归”并不要求 $z$ 是 $d$ 的像；定理 O 只要求两图在 $V_h$ 一致（L140），“定理 O 不要求 $z$ 是 $d$ 的像”一句正确。核对点：(i) $b_n\in K_n$ 由 (3) 得，反投影（配对可定义，函数封闭规则）给 $k,z,\zeta,\vec a$ 与以前 $y_i$；(ii) “在 $M$ 中相对化到 $V_\zeta$”需 $V_\zeta\in M$，由 $\zeta<z<L<e(R)$ 成立；(iii) 命中给出 $y_n\in K_n$，与 $y_n=d(u_n)$ 且 $i=n$ 的 (3) 矛盾。严格递增由 $u_n<u_{n+1}$ 与 $d$ 保序，$d$ 为固定合格图，无选择。  
   - §8 的修改递归（L156）与“$K(u_n)$ 包含全部历史坐标”（L158）：$b_n\in K_n$，反投影逐步得 $b_i$ 与 $\mathrm{code}(u_i,(d_j(u_i))_j)$，解码函数可定义，故历史坐标都在 $K_n$；$d_j(u_i)\notin K(u_i)$ 对 $i\ge n$ 由定理 O 的直接推论（与递归无关）给出，再用 $K_n\subseteq K_i$ 得 $d_j(u_i)\notin K_n$，于是 §2 的表封闭性排除任何命中。量词为“先固定有限族 $d_j$，再对任意规则 $G$ 选 $e$ 与构造 $u$”，没有把 $u$ 算入原族，叙述正确。

### 1.2 RankCones.md

1. **§1「固定种子引理」：核心无误，表述小补丁（黄灯，补“高度”与“源高度”一句）。**  
   - 原文 L23：“超滤子元组的可能值构成一个集合，若每一值的延伸高度都有界，用替代取各自最小界就有共同界。固定一种仍有无界延伸的值。给定任意 $\eta$，可另取具有这个值且源足够高的 $e$。由 $[f]\mapsto e(f)(z_j)$ 把该商保序嵌入 $e(\eta)$。同一超滤子适用于每个 $\eta$，不需选择一列延伸。”  
   - 核对点（最易错 3 处）：(i) **只用替代、无 AC**：所有可能值 $v=(U^e_{z_j})_j$ 都落在集合 $\mathcal P(\mathcal P(h))^m$ 中，取值类 $V$ 是集合（分离）；对每个 $v\in V$ 令 $B_v=\sup\{\text{源高度}(e)+1:e\text{ 延 }s,\ e(h)>所有 z_j,\ U^e_{z_j}=v_j\}$（有界时是序数，唯一的定义）；若所有 $v$ 有界，则 $\{B_v:v\in V\}$ 由替代是序数集，其上确界给出所有此类延伸的共同界，与“延 $s$ 的合格图源高度无界”矛盾。这是替代+序数上确界，不是选择。(ii) **同一超滤子对所有 $\eta$ 给良序商，为什么不用选一列延伸**：$\mathcal W^\infty$ 是**逐 $\eta$** 的全称性质 $\forall\eta\in\mathrm{Ord}$ “$\eta^h/D$ 良序”；证它对每个 $\eta$ 成立时，可对**该 $\eta$** 由“值的源高度无界”取一次实例 $e$（存在实例化，属于逻辑推理，不需要选择函数 $\eta\mapsto e$），由 $[f]_{\text{商}}\mapsto e(f)(z_j)$ 保序嵌入序数 $e(\eta)$ 得良序。因为 $e$ 是 $V_\tau$ 的自图（`AdaptiveCover.md §2` “极限基数高度 $V_\tau$ 的初等自嵌入”），源高度 $\tau>e(h)$，所以 $e(h)$ 无界即源高度无界，取 $e$ 时同时可要求源包含 $h\to\eta$ 的函数所需秩；原文“源足够高”需要这句论证支撑。(iii) **$P\ne\varnothing$ 与 $z_j\ge h$**：若 $z_j\ge h$，由 $e[h]\subseteq h$（AdaptiveCover L32 的 $s(a)<h$，$s=e\restriction V_h$）可得 $U^e_{z_j}$ 含全部尾段（对每个 $\xi<h$，$z_j>e(\xi)$，尾段 $\{i>ξ\}\in U$），其秩 $\ge h$（所有集中在 $\xi<h$ 的主超滤子都是其前驱，参 `SeedGap.md` L31），故 $\rho_h(U^e_{z_j})\in P$。若所有种子 $<h$，要得 $P\ne\varnothing$ 需另取一个 $z_j\ge h$（例如 $z=h$）；原文“特别地 $P\ne\varnothing$”未明说此点，属小补丁（可在 L23 加“取一个种子 $=h$”）。  
   - 结论：**“替代取共同界”与“同一超滤子对所有 $\eta$”都严格只用 ZF 的替代+序数上确界逻辑，不需要 AC/DC；所谓“固定一种值”只是对非空集合的单次存在实例化。** 判定：核心无误，黄灯仅在把“延伸高度”明确为源高度与补 $e(h)<\tau$ 的引用。

2. **§2「乘积引理」：无误，绿灯。**  
   - 原文 L34–45：$A\in D\otimes W\iff\{i<h:\{j<h:\pi(i,j)\in A\}\in W\}\in D$；若 $D\in\mathcal W^\infty,W\in\mathcal W_h$ 则 $D\otimes W\in\mathcal W_h$；若 $W\in\mathcal W^\infty$ 则积也 $\in\mathcal W^\infty$。证明 L41–45：“对满足 $\eta^h/W$ 良序的 $\eta$，取其序型 $\nu$。给 $f:h\to\eta$ 配函数 $g_f(i)=[j\mapsto f(\pi(i,j))]_W<\nu$，... $[f]\mapsto[g_f]_D$ 将 $\eta^h/(D\otimes W)$ 保序嵌入 $\nu^h/D$。后者良序。... 没有对一族商类同时选代表，没有假定 $o(W)\le h$。”  
   - 核对点：(i) **无须从商类选代表**：先在函数层面定义 $f\mapsto g_f$，验证若 $f=f'$ $D\otimes W$-a.e. 则 $g_f=g_{f'}$ $D$-a.e.（两层 Fubini 定义；对 $D$-a.e. $i$，$f(\pi(i,j))=f'(\pi(i,j))$ $W$-a.e.），故 $[f]\mapsto[g_f]_D$ 在商类上良定义；由公式定义，不用代表系，也不用 AC；(ii) **保序与严格性**：$[f]<[f']$ mod $D\otimes W$ 当且仅当 $\{i:\{j:f(\pi(i,j))<f'(\pi(i,j))\}\in W\}\in D$，即 $\{i:g_f(i)<g_{f'}(i)\}\in D$；这是严格保序，故单射；(iii) **$W^\infty$ 封闭无条件**：内层 $W\in\mathcal W^\infty$ 对每个 $\eta$（含 $\eta=h$）给良序商，外层 $D\in\mathcal W^\infty$ 对 $\nu=\operatorname{otp}(\eta^h/W)$（任意序数）给 $\nu^h/D$ 良序，故所有 $\eta$ 都成立；没有用到 $o(W)\le h$，也不依赖 $D\otimes W$ 可数完备。  
   - 式 (1)（L49）：$p(t)=t\iff p(a)=a\land p(x)=x$。核对：$D\otimes W$ 的两个坐标投影是 $D,W$（由 Fubini 定义直接算得，$l_*=D,r_*=W$），引理 G（二元形式即可）把“固定 $D\otimes W$”归结为“固定 $D,W$”，再用比较秩保护把固定 $\rho_h(D)=a$、$\rho_h(W)=x$ 与固定 $D,W$ 互推；$t=\rho_h(D\otimes W)$。这是最小共同上界（预序 $\preceq$），且 L51 的“$t>\max(a,x)$”由“非主+ $W_h$ 排除集中到 $\omega$”（L53 的下段论证）与“配对块 $\pi(i,j)>\max(i,j)$”给出；后文只需 $t\ge\max(a,x)$，更安全。  
   - 判定：**乘积引理与式 (1) 无误，绿灯。** 建议补一句“$g_f$ 定义在代表上、式子在商类上良定义”的核对（补丁 P4，纯表述）。

3. **§3「上锥有多大」：无误，绿灯（HOD 一句建议补证明）。**  
   - 原文 L57：“以 $a\in P$ 为底的上锥在 $H$ 中无界。任意有限多个这样的上锥的交仍含一个以 $P$ 中元素为底的上锥。还可要求新底严格高于给出的全部底。只需有限次用 §2。” 核对：由 §2 的乘积上界，对任意 $x\in I$ 有 $t=ρ_h(D\otimes W)$ 同时支配 $a,x$，故 $\uparrow a$ 共尾；有限交交给迭代乘积（$P$ 对有限乘积封闭，因 $W^\infty$ 对 $\otimes$ 封闭）；严格性由 §2 L51。  
   - L63 的基数等式：核对点为 (i) 对每个 $x\in S$ 取 $S$ 中满足 (1) 且 $>a,x$ 的**最小** $t$（序数集良序，存在性由乘积），记录 $x$ 在 $C(t)$ 内的位置；位置 $<\operatorname{otp}C(t)<\delta$，故得 OD 单射 $S\hookrightarrow(S\cap\uparrow a)\times\delta$；该单射由 $h,\delta,a$ 定义，故属于 HOD；(ii) 消去 $\delta$：$P$ 至少含 $h$ 个不同秩（取固定 $D\in\mathcal W^\infty$ 含尾段，用截面 $i\mapsto\pi(i,\xi)$ 推前，$\xi<h$ 时由定理 D 所得秩严格递增；每个推前仍有全部序数商良序，因为函数拉回给出保序嵌入），故 $\operatorname{otp}P\ge h$，在 $V$ 与 HOD 中 $|P|\ge h>\delta$（$h$ 为 $V$ 的基数，也是 HOD 的基数）；(iii) $S$ 为 $I$ 或 $P$，都是序数集，$|S|^2=|S|$ 对无限良序基数在 ZF 中成立（不用 AC），由 $|S|\le|S\cap\uparrow a|\cdot\delta\le|S|^2=|S|$ 得等式。  
   - 建议在 L63 末尾加“该 OD 单射属于 HOD，且 $\operatorname{otp}P$ 是绝对序数，故 HOD 中同样有 $|P|\ge h$”（补丁 P5，纯表述）。判定：无误。

4. **§4「上锥定理」：无误，绿灯；量词次序无滑坡。**  
   - 精确量词（L73–76）：**给定 $G$ 之后存在 $a\in P$，使 $\forall t\in\uparrow a\ \forall d\in\mathcal D_s\ d(t)\notin Y_G$**；$a$ 不依赖 $d$，也不依赖 $d(h)$ 的统一界（L78 明说）。核对点：(i) $e$ 只由 $G$ 的反射码 $z$（L80）与 §1 选取，$a=\rho_h(U^e_z)$，与 $d$ 无关；(ii) $t\in\uparrow a$ 给 $z\in K(a)\subseteq K(t)$（SeedClosure §1 的单调性，$a\in C(t)\Rightarrow a\in C^+(t)$），再由 §2 与 $h$ 封闭得 $Y_G\subseteq K(t)$（L82–86）；(iii) 命中 $d(t)\in Y_G$ 时 $d(t)<\zeta<L$，故 $d$ 与同一 $e$ 满足两图高度要求，定理 O 给出 $\rho_h(U^e_{d(t)})\notin C^+(t)$，即 $d(t)\notin K(t)$，与 $d(t)\in K(t)$ 矛盾。  
   - L90 的“没有把无穷多个上锥的交当作非空”正确：只对有限个 $s$ 或规则用 §3。  
   - 判定：无误，绿灯。

5. **§5「每步重选外图」与 §6：无误，绿灯。**  
   - L100 的 $t_n$ 是“满足有限条件与 (2) 的最小合格底”，存在性来自 §4（对固定历史 $r_n$，把 $G(r_n,\cdot)$ 视作规则）与 §3 的共同上界；最小化是序数最小。$D_s$ 作为“所有延伸 $s$ 的合格外图”集可能不是集合（源高度无界），但文中只说“量化外图用秩段满足关系”，即用一阶公式 $\exists$ 秩段 $V_\tau$ 与其满足关系表达，属合法的一阶量化；$B_{s,G}$ 由分离才是集合（L113–115）。  
   - “固定一张 $d$ 反复回应即可在 ZF 中递归得到一条完整对局”（L105）是对一个固定 $d\in\mathcal D_s$ 的单次存在实例化后作普通递归，不用 DC；文中明确“并未用依赖选择把任意一串非空回应集变成序列”。  
   - §6 的 $B_{s,G}$ 不共尾等价于 §4；L115 的“不仅有序数大小无界不够”正确。  
   - 判定：无误，绿灯。

### 1.3 ConeEscape.md

1. **§2「整表版固定种子引理」：核心无误，有一处必须写出的高度补丁（黄灯）。**  
   - 原文 L33：“具体地，固定一个大于 $b,H(k)$ 的无限初始序数 $\sigma$。沿 $e$ 的无界延伸，同时固定整张表 $\langle U^e_\xi:\xi<\sigma\rangle$。其可能值属于一个函数集合，故[固定种子引理](RankCones.md)的有界性证明逐字适用。对任意 $\eta$ 用同一张表的一份足够高延伸验证 $\eta$ 值函数商良序。于是 $\sigma$ 以下每个种子都给出 $\mathcal W^\infty$ 成员。所有 $d(t)<H(k)$，且由配对封闭，原递归的 $b_n$ 也都低于 $\sigma$。没有同时选代表或对真类取交。”  
   - 核对点：(i) **是集合吗？** 每个 $U$ 是 $h$ 上超滤子，$U\in\mathcal P(\mathcal P(h))$；$\sigma$-长序列属于 $(\mathcal P(\mathcal P(h)))^\sigma$，这是集合（函数空间），取“可实现值的集合”用分离，故是集合。替代取共同界与 RankCones §1 相同：每个值 $v$ 的源高度上界 $B_v$，若都有界则由替代取 $\{B_v\}$ 的上确界，与“延 $s$ 的合格图源高度无界”矛盾；若有界性论证要在“$e(h)>\sigma$ 的延伸”中做，则需 $e(h)>\sigma$ 的延伸源高度无界——由于合格图是 $V_\tau$ 自图（$e(h)<\tau$），$e(h)$ 无界直接给源高度无界。**原文 L33 只给了 $\sigma>b,H(k)$，没有写 $L=e(h)>\sigma$；若 $L\le\sigma$，则 $\xi\ge L$ 的 $U^e_\xi$ 根本没有定义（$e(A)\subseteq L$）。必须在 L33 写“取延伸 $e$ 时同时要求 $L>\sigma$”（由无界延伸可做到），这是唯一需要补的实际条件。** 补丁 P6。  
   - (ii) **$b_n<\sigma$**：原文的 $b=\pi(k,d(z))$ 是首项（L28），递归 $b_{n+1}=\pi(b_n,d(u_n))$。$b<\sigma$；$d(u_n)<H(k)<\sigma$（RightMap L23 的 $d(t)<H(k)$）；$\sigma$ 为无限初始序数，$\pi$ 按最大坐标再字典序在 $\sigma\times\sigma$ 上封闭：对每个 $\delta<\sigma$，部分块的和的基数 $<σ$（因 $\delta<\sigma$ 且每个块大小 $<σ$，对良序基数在 ZF 中 $|\delta\times\delta|<\sigma$），故该和仍 $<σ$（$\sigma$ 是初始序数），总序型 $\le\sigma$ 且 $\ge\sigma$，故等于 $\sigma$；于是 $\pi(b_n,d(u_n))<\sigma$。这条论证在原文只写“由配对封闭”，**建议在 L33 或 L156 补一句 $\sigma$ 为无限初始序数故 $\pi[\sigma\times\sigma]\subseteq\sigma$**。  
   - (iii) **$\Phi[I]\subseteq P$ 与 $a\in P$**：$t\in I$ 时 $d(t)<H(k)<\sigma$，故 $U_{d(t)}$ 是表内成员 $\in\mathcal W^\infty$，$\Phi(t)=\rho_h(U_{d(t)})\in P$；$b<σ$ 故 $a=\rho_h(U^e_b)\in P$。全文“没有同时选代表或对真类取交”正确：值域是函数空间，取的是集合的替代/上确界，没有对真类取交。  
   - 判定：**核心（集合性、替代共同界、$b_n<\sigma$）正确；需补 $L>\sigma$ 与 $\pi$ 封闭一句（黄灯，小补丁）。**

2. **§3「高标记下的严格不等式」：无误，绿灯（补两处引用即可）。**  
   - 设置 L37–43：$\mathcal P^\tau_B(t)$ 为 $V_\tau$ 上固定 $\delta,h,\vec m,R,B,t$、$\operatorname{crit}<\delta$ 的初等自图；$C=\{\xi<H(h):\forall p\in\mathcal P^\tau_B(t)\ p(\xi)=\xi\}$，$\theta=\operatorname{otp}C$；L43“由尾固定性该图族非空，且 $c\le\theta$”。核对：尾固定性（第十四轮）给每个 $\alpha<\Gamma$ 最终被 $Q_i$ 固定；取 $\Gamma>\tau$，同时固定有限参数 $\delta,h,\vec m,R,B,t$ 与 $\tau$（都在 $\tau$ 以下），限制 $Q_i$ 到 $V_\tau$（$Q_i(\tau)=\tau$）即得非空；$c\le\theta$ 因所有 $p$ 的临界点 $\ge c$，故 $c$ 以下每点被所有 $p$ 固定。  
   - (2) 的证明 L50–58：假设 $p$ 固定 $\Phi(t)$。核对点：(i) $p$ 固定 $R$，故 $p\restriction V_R$ 是基础图；$a\preceq t$ 给 $p(a)=a$；比较秩保护给 $p(U^e_b)=U^e_b$，而 $p(\Phi(t))=\Phi(t)$ 给 $p(U^e_{d(t)})=U^e_{d(t)}$；(ii) 令 $q=e(p\restriction V_h)$：对角论证 + $e(F_p)=\{x<L:q(x)=x\}$（因为 $F_p$ 由 $p\restriction V_h$ 定义，$e$ 的初等性把定义送到 $q=e(p\restriction V_h)$）得 $q(b)=b$、$q(d(t))=d(t)$；由 $b=\pi(k,d(z))$ 及 $z$ 编码 $\tau,\vec m,R$，得 $q$ 固定 $k,d(\tau),d(\vec m),d(R)$；又因 $p$ 固定 $B$，$q$ 逐点固定 $d[B]$；$\operatorname{crit}(q)=e(\operatorname{crit}p)=d(\operatorname{crit}p)$；(iii) $q\restriction V_{d(\tau)}$ 是计算 $d(C)$ 的图族成员：高度余量 $L>d(\tau)+\omega\cdot3$ 保证 $d(\tau)+\omega<L$，$V_L$ 正确计算 $V_{d(\tau)}$ 的满足关系与自图族，且 $q$ 固定 $d(C)$ 的全部参数；$q$ 逐点固定 $d(C)$（因 $q\restriction V_{d(\tau)}$ 在定义 $d(C)$ 的族中）并固定其递增枚举；枚举论证得 $d(\theta)<d(\operatorname{crit}p)$，即 (2)。**反射高度足够的核对**：$\tau>R+\omega$（L26）保证 $R$（及 $V_R$）在 $V_\tau$ 内、$G$ 的定义正确；$\tau$ 同时含 $G$、输出集与所需枚举（L26 已要求）。**没有发现 $\tau$ 不足或定义不绝对的问题**，但建议在 L54 末尾补一句“$q$ 固定 $d(\tau)$ 与 $d(t)$ 来自 L52–54，$L>d(\tau)+\omega\cdot3$ 使 $V_L$ 内计算绝对”（补丁 P7，纯引用）。  
   - 判定：无误，绿灯。

3. **§4「读当前秩和全部低参数」：无误，绿灯。**  
   - L64：“反设 $\Phi(t)=G(x,v)$，$a\preceq t$ 且 $x\preceq t$。取 $\eta<h$ 使 $v\in V_\eta$。收集 $G(x,V_\eta)$ 中的序数输出，序型小于 $h$，否则违反 $h$ 封闭。令 $\xi<h$ 为 $\Phi(t)$ 在此集中的位置。取 $B=\{\eta,\xi\}$，令 $p$ 达到 §3 的最小临界点。”核对：(i) 输出集是偏函数 $v'\mapsto G(x,v')$ 的值域（$v'\in V_\eta$），若序型 $\ge h$ 则从 $V_\eta$（$\eta<h$）的子集到 $h$ 有满射，与 $h$ 封闭矛盾；(ii) $p$ 固定 $m$（$G$ 的序数参数）与 $t$，限制到 $V_R$ 后固定 $x$（$x\preceq t$）；$p$ 固定 $\eta$，故固定 $V_\eta$ 与输出集（由 $G,x,\eta$ 定义），固定其递增枚举与位置 $\xi$，故固定 $\Phi(t)$；(iii) 与 (2) 矛盾（若固定 $\Phi(t)$ 则 $\theta<\operatorname{crit}p\le\theta$）。原文 L66“$v$ 可以依赖 $t$，没有要求 $p(v)=v$”正确：只固定输出集合与位置，不固定 $v$。  
   - 判定：无误，绿灯。

4. **§5「先固定真实起点」：无误，绿灯。**  
   - L74–78 的量词是 $\exists a\in P\ \forall$ OD 规则 $G\ \exists$ 可用对 $(a,\Phi)$ 满足 $\forall t\in\uparrow a\ \Phi(t)\notin Y_t$。核对：反设每个实际起点 $b$ 都有反例规则；用 `Branching.md §1` 的首码法对每个 $b$ 取首个有效反例代码（定义性，非选择）；给 $t$ 时从 $C(t)$ 按位置读 $b$（$\operatorname{otp}C(t)=\theta_\varnothing(t)<\delta$，位置与额外低输入合并为 $V_h$ 元素），合成为单个 OD 规则 $G_*$；对 $G_*$ 用 (1) 得起点 $a$ 与可用对，而 $a$ 本身位于每个相应 $C(t)$（由反例在某个 $t\in\uparrow a$ 上命中并读回 $a$），得矛盾。$C(t)$ 序型 $<\delta$ 的引用已在 RightMap L38–42/ FixedRanks 引理 1 中。  
   - 判定：无误，绿灯。

5. **§6「有限问答后整个共同上锥仍有大分叉」：无误，绿灯。**  
   - 删除递归 L98–100：所有格 $(t,r,i)$ 中 $t\in\uparrow a$、$r$ 遍历有限表 $r\subseteq C(t)^2$、$i<h$；这些对象构成集合（$C(t)$ 是集合，有限表是集合，$i<h$），每阶段答案集由分离；删除所有该格函数；族递减至多 $|\mathcal P(F)|^+$（Hartogs）稳定，不用 AC。  
   - 预测器合成 L100：对每格首次触发删除的答案集是 OD 序数集，序型 $<\lambda=(h^+)^{HOD}$；由 `Branching.md §1` 的“$Y$ 序型 $<\lambda$ 时 HOD 中 $h$ 满射到 $Y$”与递增枚举，统一用 $h$ 中序号枚举；输入只需 $r$ 各坐标在 $C(t)$ 的位置（$<\delta<h$）、标记 $i<h$、枚举位置（用 HOD 满射编码进 $h$）。被删的 $\Phi$ 在首次触发格处被同一规则命中，与 §5 的 (3) 矛盾，故幸存者存在。这里用的是 HOD 内部选择（HOD 满足 ZFC，是定理），不是对 $V$ 加 AC；原文未混淆。  
   - (4) 的稳定性结论：若最终某 (t,r,i) 的答案集非空且序型 $<\lambda$，则下一阶段会删除；故最终非空格序型 $\ge\lambda$。L104 的“若所有 $x_j\in P$ 则 $y_j\in P$”正确（$\Phi\in\mathcal M$ 值域在 $P$）；一般 $I$ 输入只在满足条件的 $t$ 上断言，没有量词滑坡。  
   - 判定：无误，绿灯。

6. **§7「可数交为空」：无误，绿灯。**  
   - L110–114：$z_0=h,z_{n+1}=\Phi(z_n)$；$z_n\in P$ 对 $n\ge1$（因 §2 的 $\Phi[I]\subseteq P$，$z_n\in I$ 归纳），$z_n\preceq z_{n+1}$（RightMap §5）。反设 $s$ 是共同上界，取基础图 $p$ 固定 $s$（尾固定性/引理 1 给非空）；$p$ 固定所有 $z_{n+1}$，从而由秩保护固定所有 $D_{z_n}$？更精确：$z_{n+1}=\Phi(z_n)=\rho_h(D_{z_n})$，固定 $z_{n+1}$ 给 $p(D_{z_n})=D_{z_n}$；对角论证给 $F_p\in D_{z_n}$ 对所有 $n$，即 $p\restriction V_h$ 通过全部右投影测试，违反 `RightMap.md §5` 的最小临界点论证。$p$ 是 $V_R$ 自图（$P_\varnothing(\{s\})$）；$F_p$ 取 $h$ 以下，与 RightMap §5 的“全通过者”一致。  
   - 末句“可逐次取严格增大的共同上界，取最小可用秩”是对有限交/序数最小化的描述，不涉及可数选择；无问题。判定：无误。

7. **§8「保留同一实际超滤子前缀」与 §9：无误，绿灯（两处措辞补丁）。**  
   - $\mathcal A_t$（L122–127）：$A\in\mathcal A_t$ 当且仅当有有限 $B\subset h$ 使全体 $p\in\mathcal P_B(\{t\})$ 固定 $A$；它是 $V_R$ 的子集族，由 $h,\delta$ 定义；$x\preceq t\Rightarrow\mathcal A_x\subseteq\mathcal A_t$（合并标记）；$D\in\mathcal W_h$ 且 $\rho_h(D)\in C(t)$ 时 $D\in\mathcal A_t$（比较秩保护固定 $D$，取空标记）。  
   - (5) 的加强（L129–137）：先允许起点依赖 $G$：若命中 $\Phi(t)=G(t,A,v)$，取 $A\in\mathcal A_t$ 的见证标记 $B_A$ 加入 §4 的 $B$，则最小临界点图固定 $A$ 与 $t$、$G$，输出集固定、位置固定，仍与 (2) 矛盾；这一步只对给定的 $A$ 作输出集，不要求枚举整个 $\mathcal A_t$。再用 §5 首码法合成，理由同 §5，$A$ 原样传给反例规则。无选择。  
   - 保留定理 L139–145：记录集是函数 $\Phi$、超滤子列 $\vec E$（及 §9 的 $\mathcal D$）的集合（子集于函数空间与序列空间）；高处图只作存在见证，故记录集是集合（分离）。删除格 $(t,A)$，$t\in\uparrow a,A\in\mathcal A_t$；若有覆盖（由 $A$ 与有限序数参数的 $V_h$ 部分满射）则删该格全部记录；稳定到 Hartogs 界。首次覆盖代码由 `Branching.md §1` 取首码，得 OD 规则 $G(t,A,v)$；若某记录被删，它在允许参数 $(t,A)$ 处被 $G$ 命中 $\Phi(t)$，违反 (5) 给它的见证逃逸；故至少一个记录存活。若稳定后某短格非空且 $\operatorname{otp}<\lambda$，由 HOD 中 $h$ 满射到其序型再复合 $A,t$ 定义的递增枚举，得到该格的一个覆盖，矛盾。全程没有假设 $A$ 属于 HOD（用 $A$ 作参数），正确。  
   - (6) 的具体应用（L147–152）：$A=(v,r)$，$v=(E_0,\dots,E_n)$，$r$ 为有限样本；$u_n\preceq t$ 且 $r$ 坐标在 $C(t)$ 时，基础图固定 $t$ 固定 $u_n$，比较秩保护给 $E_n$（$u_n=\rho_h(E_n)$），左投影给整个 $E_0,\dots,E_{n-1}$，故 $A\in\mathcal A_t$；于是 $S(t,A)$ 非空（含原记录 $\Phi(t)$）且 $\operatorname{otp}\ge\lambda$。$t=u_n$ 时每个答案是同一超滤子前缀后真正右秩；其他 $t$ 不声称是序列项。  
   - §9（L158–168）：$\preceq^+$ 用 $C^+(t)$；将见证 $a\preceq^+t$ 的标记并入 §3 的 $B$，各输入 $x\preceq^+t$ 同理；固定底时用 SeedClosure §1 的 $C^+(t)\hookrightarrow h$ 编码从 $t$ 和低序号统一读取 $C^+(t)$ 的成员；首码法合成预测器可行。§7 可数交证明不能照搬（因为不同项标记不同，不能由单一图不加标记地固定），原文已指出。保存整张 $D$ 表：$x\mapsto D^\Phi_x=U^e_{d(x)}$ 是函数 $I\to$ 超滤子（集合），记录要求 $\mathcal D,\Phi,\vec E$ 同一见证；$T$ 要求前缀 $v$ 与有限指定 $D(x_j)=D_j$；$A=(v,\langle(x_j,D_j)\rangle)$ 属于 $V_R$；若 $u_n\preceq^+t,x_j\preceq^+t,\rho_h(D_j)\preceq^+t$，加标记后基础图固定 $u_n$（给前缀整列）、$D_j$（给其外部超滤子）及 $x_j$，故 $A\in\mathcal A_t$，得 $\operatorname{otp}\ge\lambda$。当查询全在 $P$ 时，$u_n$ 与 $\rho_h(D_j)$ 均在 $P$，由乘积取共同上界 $t\in P$；没有要求 $t$ 是原序列项。  
   - 判定：**无误，绿灯。** 建议两处措辞补丁：L33 的 $L>\sigma$ 与 L148 的“§7 的反射代码”改为“给定 $G$ 的反射代码”（因为 $d_j$ 先于 $G$ 固定，反射代码随 $G$ 而定；L154 的 $e$ 是在给定 $G$ 之后选，应把这句话放在选 $G$ 之后或写成依赖 $G$）。补丁 P8。

---

## 二、精确命题与量词

下面列出本次审计的核心命题与量词；所有“存在/任意”的先后均按原文，不做交换。

1. **SeedClosure §1 基本界：**
   - $\forall u\in I_h\ \forall z<h\ \exists B\in[h]^{<\omega}\ \forall p\in\mathcal P_B(\{u\})\ p(U_z)=U_z$（等价于 $z\in K(u)$）；即 $h\subseteq K(u)$。
   - 存在由 $h,\delta,u$ 定义的**单射** $i_u:C^+(u)\hookrightarrow h$（对所有 $u$ 同时可由同一公式定义）。
2. **SeedClosure §2 封闭定理：**
   $$
   \forall \vec z\in K(u)^m\ \forall a_1,\dots,a_k\in V_R\ \forall \vec w\in V_h\ \forall y<L:
   \Big[V_{e(R)}\models \exists! y\,\varphi\big(y,\vec z,e(\vec a),\vec w\big)\Big]\Longrightarrow y\in K(u).
   $$
   其中每个 $a_j$ 有固定标记；$\varphi$ 任意固定公式。证明中**先把 $h$ 的有限标记、$\eta$ 的标记合并**，得到统一 $B$；没有从 $\forall B$ 交换到 $\exists B$ 的步骤。
   - 短表推论：$y\in T,\operatorname{otp}(T\cap y)\in K(u)\Rightarrow y\in K(u)$（$T\subseteq L$ 由同一类参数定义）。
3. **SeedClosure §3（式 (3)）：** 对原递归 $\forall n$，$b_n\in K_n$、$K_n\subsetneq K_{n+1}$、$\forall i\ge n\ \{z<L:v(z)=w_i\}\cap K_n=\varnothing$；且 $v^{-1}[\{w_n\}]\subseteq K_{n+1}$。注意这里 $w_i=\Phi(u_i)$ 随 $i$ 变，不是同一 $z$ 的族。
4. **SeedClosure §4：** $\forall$ 有限 $Z\subseteq K_n$，取 $B$ 合并标记后存在达到最小临界点 $c$ 的 $p$，得 $q=e(p)$ 满足 $\forall z\in Z\cup\{b_n\}\ q(z)=z$ 且 $\forall i\ge n\ q(d(u_i))>d(u_i)$。这是对每个 $Z$ 各取一张 $q$，不是一张 $q$ 对全部 $Z$。
5. **SeedClosure §5（式 (6)）：** $J_b\cap K_n=\varepsilon_b[C^+(u_n)\cap o(D)]$；等号两边对所有 $(d,e)$ 固定后成立。
6. **RankCones §1：**
   $$
   \forall z_1,\dots,z_m\in\mathrm{Ord}\ \exists (U_1,\dots,U_m)\ \big[\forall j\ U_j\in\mathcal W^\infty\big]\land
   \Big[\{\text{延 }s\text{ 的合格 }e:e(h)>\max z_j,\ U^e_{z_j}=U_j\}\text{ 无界}\Big].
   $$
   注意“无界”指源高度（自图 $V_\tau$）；$U_1,\dots,U_m$ 是**一次固定**，后文对每个 $\eta$ 只用同一个元组，不需 $\eta\mapsto e_\eta$ 的选择函数。
7. **RankCones §2：** 若 $D\in\mathcal W^\infty,W\in\mathcal W_h$，则 $D\otimes W\in\mathcal W_h$；若 $W\in\mathcal W^\infty$ 则 $D\otimes W\in\mathcal W^\infty$；映射 $[f]_{D\otimes W}\mapsto[g_f]_D$ 是良定义、保序、单射，且不选商代表。式 (1)：$p(\rho_h(D\otimes W))=\rho_h(D\otimes W)\iff p(\rho_h(D))=\rho_h(D)\land p(\rho_h(W))=\rho_h(W)$。
8. **RankCones §4（式 (2)）：** $\forall G\ \exists a\in P\ \forall t\in\uparrow a\ \forall d\in\mathcal D_s\ d(t)\notin Y_G$；$a$ 不依赖 $d$，也不要求 $\sup d(h)$ 有界。$\mathcal D_s$ 不形成集合，文中用一阶公式量化“存在一个秩段上的合格自图”；$B_{s,G}$ 由分离为集合。
9. **RankCones §5：** 对历史 $r_n$ 递推 $t_n=$ 最小满足条件与 (2) 的合格底；此后任选 $d_n\in\mathcal D_s$（外部选择一次），得到 $\forall n\forall i\ge n\ y_i\notin Y_{G(r_n,\cdot)}$；固定一个 $d$ 即可构造一条完整对局（普通 $\omega$-递归，不用 DC）。
10. **ConeEscape §1（式 (1)）：** $\forall G\ \exists a\in P\ \exists\Phi\in\mathcal M\ \forall t\in\uparrow a\ \forall x\in I\ [x\preceq t\Rightarrow\Phi(t)\notin Y_x]$；$a$ 可由该见证的高起点序列 $u_0$ 取到，且 $\Phi[I]\subseteq P$、所有 $E_n\in\mathcal W^\infty$。
    - §5 加强：$\exists a\in P\ \forall G\ \exists\Phi$（同一 $a$），量词为 $\exists a\,\forall G\,\exists\Phi\,\forall t$，与 §1 的 $\forall G\,\exists a\,\exists\Phi$ 不同，证明用首码法。
    - §8（式 (5)）：同一量词下加 $\forall A\in\mathcal A_t\ \forall v\in V_h$；先证“起点可依赖 $G$”再用 §5 的首码法固定起点。
    - 保留定理：固定 OD 关系 $T(t,A,\Phi,\vec E)$，存在非空 OD 族 $\mathcal B$，使 $\forall t\in\uparrow a\ \forall A\in\mathcal A_t$，$S(t,A)\ne\varnothing\Rightarrow$ 不存在由 $A$ 与有限序数参数定义的 $V_h$ 部分满射到 $S(t,A)$；特别地 $\operatorname{otp}S(t,A)\ge\lambda$。**“非空 $\Rightarrow$”是条件式，不声称所有格非空。**
    - 式 (6)：$\operatorname{otp}\{\Psi(t):(\Psi,\vec F)\in\mathcal B,\vec F\restriction(n+1)=v,\Psi\supseteq r\}\ge\lambda$，在 $u_n\preceq t$ 且 $r$ 坐标在 $C(t)$ 时成立。
11. **ConeEscape §2：** 给定 $G$，取 $\tau>R+\omega$、$z$ 编码 $\tau,\vec m,R$ 且 $z>H(h)$；取 $s$、$d$、$e$（$L=e(h)>\max\{b,d(\tau)+\omega\cdot3,H(k)\}$，**并需补 $L>\sigma$**）；固定 $\sigma$ 长表 $\langle U^e_\xi:\xi<\sigma\rangle$；$a=\rho_h(U^e_b)$，$b=\pi(k,d(z))$；则 $\Phi[I]\subseteq P$，$a\in P$，$d(t)<H(k)$，$b_n<\sigma$。$\sigma$ 选为无限初始序数，故 $\pi[\sigma\times\sigma]\subseteq\sigma$。

---

## 三、逐条依赖清单（含是否用选择）

记号：“AC?” 指是否使用选择公理（或 DC、可数并的未证假设）。“上游”均按已接受前提。

| # | 命题/步骤 | 依赖 | AC? | 备注 |
|---|---|---|---|---|
| 1 | `SeedClosure §1` $h$ 封闭、$\Theta(V_\xi)<h$ | `AdaptiveCover §2` L30–32 | 否 | 纯一阶定义+替代+Hartogs；$R(h)$ 的图上界用 $h$ 极限 |
| 2 | $Y_\beta$ 是集合、$\operatorname{otp}Y_\beta<h$ | 分离/替代、$h$ 封闭、$\beta+3<h$ | 否 | “$D\mapsto$ 秩”是集合上的函数，无代表选择 |
| 3 | $h\subseteq K(u)$ | 比较秩保护（No-Berkeley 引理 3）、$\rho_h$ 可定义、$h$ 封闭 | 否 | 位置标记 $\xi<h$；不要求 $v(z)<h$ |
| 4 | $C^+(u)\hookrightarrow h$ | FixedRanks 引理 1（$\theta_B<\delta$）、$[h]^{<\omega}$ 编码、配对 | 否 | 最小可用编码是序数最小化 |
| 5 | 函数封闭 $e(f)(\vec z)\in K(u)$ | 引理 G 的**有限元组形式**（需补，P1）、对角论证、函数 $f$、$h$ 封闭、比较秩保护 | 否 | 见 §四 P1/P2 |
| 6 | 消去 $V_h$ 参数（$T(\vec i)$、序型 $<h$） | 固定公式的满足、替代、$e(\eta)<h$、$h$ 封闭 | 否 | 见 P3 |
| 7 | §3 (3)(4) | 定理 O（RightMap L44–59）、定理 P、引理 G、左投影 | 否 | $w_n\in C(w_i)$ 用定理 P |
| 8 | §4 (5) | 定理 O 与引理 1、$R(k)+\omega<L$ 高度余量、固定序数引理 1 的枚举论证 | 否 | 最小临界点是序数最小 |
| 9 | §5 (6) | 定理 D（Fibre L18–42）的截面参数化、引理 G、比较秩保护、$o(D)\le H$ | 否 | 不选代表：$D,\xi\mapsto f_*D$ 唯一 |
| 10 | §7、§8 递归 | 定理 O/P、函数封闭、配对双射、$L$ 足够高 | 否 | $b_0$ 可为 $z$ 非 $d$ 像（§7） |
| 11 | `RankCones §1` 固定种子引理 | `AdaptiveCover §2` 的 $s$（源高无界）、替代、$\mathcal W^\infty$ 定义 | 否 | “固定一个值”是单次实例；“对每个 $\eta$”不用选列（P6） |
| 12 | `RankCones §2` 乘积引理 | Fubini 积、商良序、$\mathcal W^\infty$ 对 $\otimes$ 的左右封闭 | 否 | 无代表选择；不假设 $o(W)\le h$ |
| 13 | §2 式 (1)、$t$ 最小共同上界/严格性 | 引理 G、比较秩保护、$\pi$ 配对块、非主且不集中 $\omega$ | 否 | $D,W$ 非主（主秩 $<h$，$a,x\ge h$） |
| 14 | §3 上锥基数 | 乘积、OD 最小 $t$、$C(t)$ 位置、定理 D 的截面推前、良序基数乘法 | 否 | $|S|$ 为 aleph，$|S|^2=|S|$ 在 ZF 成立 |
| 15 | §4 上锥定理 | 固定种子引理、SeedClosure §1–2、定理 O、$d(t)<\zeta<L$ | 否 | $a$ 与 $d$ 无关（P5） |
| 16 | §5/§6 | 分离、最小序数、普通 $\omega$-递归 | 否 | 不引 DC；$\mathcal D_s$ 仅作公式量化 |
| 17 | `ConeEscape §2` 整表固定 | 集合函数空间、替代、源高无界（自图 $e(h)<\tau$）、$\sigma$ 初始序数配对封闭 | 否 | 需 P6：$L>\sigma$；$b_n<\sigma$ |
| 18 | §2 $\Phi[I]\subseteq P$, $a\in P$ | $d(t)<H(k)<σ$、表内 $\mathcal W^\infty$ | 否 | $P=I\cap\rho_h[\mathcal W^\infty]$ |
| 19 | §3 (2) | 第十四轮尾固定性、引理 1 的枚举论证、$R(k)$、$d(\tau)+\omega\cdot3<L$、引理 G 元组形式、对角论证 | 否 | $d(C)$ 在 $V_L$ 内绝对（P7） |
| 20 | §4 | $h$ 封闭（$G(x,V_\eta)$ 的输出集）、定理 (2)、最小临界点 | 否 | $v$ 不必固定 |
| 21 | §5 | `Branching §1` 首码法、$C(t)$ 序型 $<\delta$、合并低输入 | 否 | 反例规则由首码定义 |
| 22 | §6 删除/保留 | 有限表/标记集合、Hartogs、OD 序数集的 HOD 满射（HOD 内 AC 是定理）、$C(t)$ 位置、首次触发格 | 否（V 中） | HOD 内部用选择是 HOD 定理，不是给 V 加 AC |
| 23 | §7 | 尾固定性、引理 1/min critical point 论证、RightMap §5 | 否 | 共同上界不存在 |
| 24 | §8 | 记录集（函数+超滤子列）、分离、首码、删除稳定性、秩保护、$h$ 满射 | 否 | 不假设 $A\in\mathrm{HOD}$ |
| 25 | §9 | $C^+(t)\hookrightarrow h$ 编码、$C^+$ 传递性、有限合并、保存 $\mathcal D$ 表 | 否 | 逐项添加标记；§7 论证不照搬 |

---

## 四、精确缺口或反例

**没有发现红灯意义上的精确反例**（没有隐藏 AC/DC、量词交换、高度越界或域越界）。以下黄灯都是“补一句/补一则引理”的可修补项；逐条给出文件名、行号与逐字引文、补丁文本建议。

1. **P1（黄灯，Marginal 引理 G 的有限元组形式未写出）**  
   - 位置：`03_辅助/Marginal.md` L9–22（引理与证明，只处理二元投影 $D=l_*W,P=r_*W$）；`01_主线/SeedClosure.md` L41 引作“引理 G 的有限元组形式”。  
   - 引文：SeedClosure L41“把全部标记合并。令 $W$ 为沿 $e$ 由 $\vec z$ 在 $h^m$ 上导出的联合超滤子。其边缘 $U_{z_i}$ 全被 $p$ 固定，由引理 G 的有限元组形式，$p(W)=W$。”  
   - 补丁：在 Marginal.md 增一引理（L22 后）：“对有限 $m$ 与 $W$ 在 $h^m$ 上，$p(W)=W\iff$ 每个坐标投影 $(\mathrm{proj}_i)_*W$ 被 $p$ 固定。证明同 L14–22：由对角论证 $F\in D_i$，故 $\bigcap_i\mathrm{proj}_i^{-1}[F]\in p(W)$，其含于 $F^m$；对 $A\subseteq h^m$，$A$ 与 $p(A)$ 在 $F^m$ 上一致，于是 $A\in W\iff A\in p(W)$。” 不用 AC；写完后 SeedClosure L41 的引用才成立。  
   - 影响：**不改变结论**；只是把隐含的引理补成明文。

2. **P2（黄灯，SeedClosure §2 中“$p$ 固定 $f$”与 $\eta$ 标记的说明）**  
   - 位置：`SeedClosure.md` L43–51（L43“再消去任意低集合参数…固定定义公式…”，L51“每个固定 $\eta$ 和原参数的 $p$ 固定 $f$。”）。  
   - 引文：同上。  
   - 问题：原定理假设给出的标记只固定 $z_i$ 与 $a_i$；构造 $f$ 还依赖 $\eta$，但 $\eta$ 未明确加入 $B$；另外“固定 $f$”需要说明 $p$ 的初等性作用于 $V_R$ 内对固定公式的满足关系（$f$ 的图在 $V_R$ 中是因为其在 $h^{m+1}\times h$ 内，秩 $<h+\omega<R$）。  
   - 补丁：L43 首句“再消去任意低集合参数。将它们打包为 $v\in V_\eta$，$\eta<h$。**把 $\eta$ 并入 $B$（连同 $a_i$ 的标记与 $z_i$ 的标记一起合并）。**” L51 后加：“这里 $f$ 的图是在 $h^{m+1}\times h$ 内由固定公式对 $V_R$ 的满足关系收集、再用分离得到的，秩 $<h+\omega<R$；$p$ 初等且固定 $a_i,\eta$，故把‘$V_R\models\varphi$’的满足断言传递到自身，从而 $p(T(\vec i))=T(p(\vec i))$、$p(f)=f$。”  
   - 影响：不改结论，补后证明闭合。

3. **P3（黄灯，SeedClosure §2 的 $e(\eta)<h$ 与满射论证未写）**  
   - 位置：`SeedClosure.md` L53：“它包含 $y$，因为 $\eta\le e(\eta)<h$。这一行在外部的序型仍小于 $h$，因为它是 $V_{e(\eta)}$ 的部分函数像。令 $x<h$ 为 $y$ 在该行的位置。由 §1 有 $x\in K(u)$...”  
   - 问题：$\eta\le e(\eta)$ 是显然的（初等自图保序），但 $e(\eta)<h$ 需 `AdaptiveCover.md §2` L32 的 $s(a)<h$（$s=e\restriction V_h$）；“序型 $<h$”需一句反证：若 $\operatorname{otp}T'(\vec z)\ge h$，递增枚举的前 $h$ 段与偏函数 $v'\mapsto y$ 的复合给出从 $V_{e(\eta)}$ 的一个子集到 $h$ 的满射，因 $e(\eta)<h$ 与 $h$ 封闭矛盾。  
   - 补丁：L53 后加上述两句，并引 AdaptiveCover L32。  
   - 影响：不改结论。

4. **P4（黄灯，RankCones §1 的“延伸高度”措辞）**  
   - 位置：`RankCones.md` L23：“若每一值的延伸高度都有界，用替代取各自最小界就有共同界。固定一种仍有无界延伸的值。给定任意 $\eta$，可另取具有这个值且源足够高的 $e$。”  
   - 问题：“延伸高度”必须明确为**源高度**（自图 $V_\tau$ 的 $\tau$；因 $e(h)<\tau$，$e(h)$ 无界 $\Rightarrow$ 源高无界）；否则读者会以为只有 $e(h)$ 有界。另 $P\ne\varnothing$ 需取一个种子 $\ge h$（可明确说“取 $z_1=h$”）。  
   - 补丁：L23 中把“延伸高度”改写为“源高度（合格自图 $V_\tau$ 的 $\tau$，且 $e(h)<\tau$）”，并在末尾写“取一个种子 $z_1=h$ 即得 $P\ne\varnothing$”。  
   - 影响：不改结论。

5. **P5（黄灯，RankCones §3 HOD 基数等式的绝对性说明）**  
   - 位置：`RankCones.md` L63：“在 $V$ 和 HOD 中分别成立…对良序基数的乘法即得等式。这里没有要求实际超滤子属于 HOD。”  
   - 问题：等式在 HOD 中成立需要：所构造的 OD 单射属于 HOD；$\operatorname{otp}P\ge h$ 作为序数事实在 HOD 中可读；$h$ 是 HOD 基数且 $\delta<|P|$。这些都需一句说明。  
   - 补丁：L63 末加“该单射由 $h,\delta,a$ 定义，故在 HOD 中；$\operatorname{otp}P$ 是绝对序数，故 HOD 亦有 $\operatorname{otp}P\ge h>δ$；$h$ 为 $V$ 基数故为 HOD 基数。”  
   - 影响：不改结论。

6. **P6（黄灯，ConeEscape §2 未写 $L>\sigma$）**  
   - 位置：`ConeEscape.md` L33；对照 L26–31（$L=e(h)>\max\{b,d(\tau)+\omega\cdot3,H(k)\}$）。  
   - 引文：L33“固定一个大于 $b,H(k)$ 的无限初始序数 $\sigma$。沿 $e$ 的无界延伸，同时固定整张表 $\langle U^e_\xi:\xi<\sigma\rangle$。”  
   - 问题：$U^e_\xi=\{A\subseteq h:\xi\in e(A)\}$ 只在 $\xi<e(h)=L$ 时有定义；$\sigma$ 只要求 $>b,H(k)$，没有保证 $\sigma<L$。  
   - 补丁：L33 开头加“取 $\sigma$ 后，在无界延伸中选取 $e$ 使 $L=e(h)>\sigma$（连同 L29 的下界一起）；以下只考虑 $L>\sigma$ 的延伸。”并承认这是由无界延伸可满足的。  
   - 影响：不改结论，但这是使表有定义的必要明确。  

7. **P7（黄灯，ConeEscape §3 的绝对性/固定 $d(\tau),d(t)$ 引用）**  
   - 位置：`ConeEscape.md` L54：“故 $q\restriction V_{d(\tau)}$ 属于计算 $d(C)$ 所用的图族。$q$ 还固定定义 $d(C)$ 的全部参数。高度余量保证在 $V_L$ 内计算该集合和枚举正确。”  
   - 补丁：加一句“这里 $q$ 固定 $d(\tau)$（由 $q(b)=b$ 与 $b=\pi(k,d(z))$ 解码）与 $d(t)$（由 L52 的对角论证），并由 $L>d(\tau)+\omega\cdot3$ 得 $d(\tau)+\omega<L$，故 $V_L$ 正确计算 $V_{d(\tau)}$ 的满足关系、该图族与枚举；$\operatorname{crit}(q)=d(\operatorname{crit}(p))$。”  
   - 影响：不改结论。

8. **P8（黄灯，ConeEscape §8 的反射代码量词顺序措辞）**  
   - 位置：`ConeEscape.md` L148：“在选 $G$ 前固定任意非空有限族 $d_j$…选 $e$ 使 $L$ 超过 §7 的反射代码及全部 $H(k_j)$。”  
   - 问题：反射代码（$\tau,\vec m,R$ 的 $z$）是给定 $G$ 之后的；$d_j$ 是在 $G$ 之前固定的，不能先有“§7 的反射代码”。应写“给定 $G$ 后取 $e$ 使 $L$ 超过该 $G$ 的反射代码与全部 $H(k_j)$”。  
   - 补丁：改写 L148 的“§7 的反射代码”为“给定 $G$ 的反射代码”；并在 L154 明确首种子编码“该 $G$ 的参数、$\zeta$ 与全部 $k_j$”。  
   - 影响：不改结论。

9. **（可选）P9（SeedClosure §1 补 $\beta+3<h$ 的秩计算）**  
   - 位置：`SeedClosure.md` L27“因 $h$ 封闭，$\operatorname{otp}Y_\beta<h$，否则从 $\mathcal P(\mathcal P(\beta))$ 的子集可满射到 $h$。”  
   - 补丁：加“$\mathcal P(\mathcal P(\beta))\subseteq V_{\beta+3}$，而 $\beta<h$ 且 $h$ 为极限序数，故 $\beta+3<h$；把 $Y_\beta$ 的递增枚举在 $h$ 上取逆并与推前-秩映射复合，即得所需的满射（无代表选择）。”  
   - 影响：不改结论。

10. **（可选）P10（SeedClosure §1 的 $v(z)$ 可能 $\ge h$）**  
   - 位置：L27 末“没有假设 $v(z)$ 自身低于 $h$。”这实际上是正确且重要的；建议在 L27 的展开中明写“位置 $<\operatorname{otp}Y_\beta<h$，即使 $v(z)\ge h$ 也可把位置作为标记”。（不加也可，原文已点明。）

---

## 五、是否建议向 Gemini 申请升级汇报给 GPT

**建议：常规归档（附补丁清单）；不建议以红灯打断 GPT 第十九轮推进。**

理由汇总：
- 三条主线文件的核心推导（`SeedClosure` 的两个基本界与 §2–§5、`RankCones` 的固定种子引理/乘积引理/上锥定理、`ConeEscape` 的整表固定/高标记严格不等式/§§4–9 的起点、读秩、共同上界与保留定理）在已接受上游下**无实质漏洞**；未发现隐藏 AC/DC、$\forall\xi\exists w$ 与 $\exists w\forall\xi$ 的交换、域或高度越界。  
- 需向 GPT 转交的是 8 条左右**表述/引用完整性**补丁（P1–P8；P9–P10 可选）：补 `Marginal` 的有限元组引理 G；补 $p$ 固定 $f$ 的初等性/$\eta$ 标记说明；补 $e(\eta)<h$ 与满射论证；明确 `RankCones` 的“延伸高度=源高度”及 $P\ne\varnothing$；补 HOD 绝对性一句；`ConeEscape §2` 明确 $L>\sigma$；§3 补 $d(\tau),d(t)$ 的固定；§8 把“§7 的反射代码”改为“给定 $G$ 的反射代码”。这些都属于局部改动，不改变任何定理的结论。  
- 本报告未触及第十九轮开放缺口（$\alpha>h$ 的 HOD 正则与共尾度分支），也没有对 $\mathsf{ZF}(j)$ 的相容/不相容作任何断言。

---

## 附：本报告引用的关键原文（便于核对）

- `SeedClosure.md` L25：“**两个基本界。** $h\subseteq K(u)$，且 $C^+(u)$ 可单射到 $h$。”  
- `SeedClosure.md` L27：“…因 $h$ 封闭，$\operatorname{otp}Y_\beta<h$，否则从 $\mathcal P(\mathcal P(\beta))$ 的子集可满射到 $h$。把 $\beta$ 及 $v(z)$ 在 $Y_\beta$ 中的位置加入 $B$ 即可。没有假设 $v(z)$ 自身低于 $h$。”  
- `SeedClosure.md` L50–51：“…每个固定 $\eta$ 和原参数的 $p$ 固定 $f$。这里对给定公式分别构造函数，没有使用 $V_R$ 内部关于自身的真值谓词。”  
- `SeedClosure.md` L53：“由 $e:V_R\to M$ 初等，$e(f)$ 按同一规则读取把参数范围扩大到 $V_{e(\eta)}$ 后的行。它包含 $y$，因为 $\eta\le e(\eta)<h$。这一行在外部的序型仍小于 $h$，因为它是 $V_{e(\eta)}$ 的部分函数像。”  
- `SeedClosure.md` L113：“…所有该位置的代表给同一推前，无须选择代表系。取标记并使用 $o(D)\le H$ 即得 (6)。”  
- `RankCones.md` L23：“…超滤子元组的可能值构成一个集合，若每一值的延伸高度都有界，用替代取各自最小界就有共同界。固定一种仍有无界延伸的值。给定任意 $\eta$，可另取具有这个值且源足够高的 $e$。由 $[f]\mapsto e(f)(z_j)$ 把该商保序嵌入 $e(\eta)$。同一超滤子适用于每个 $\eta$，不需选择一列延伸。”  
- `RankCones.md` L45：“…没有对一族商类同时选代表，没有假定 $o(W)\le h$。”  
- `RankCones.md` L75–76：“$\forall t\in\uparrow a\quad \forall d\in\mathcal D_s\qquad d(t)\notin Y_G$。”  
- `ConeEscape.md` L33：“…固定一个大于 $b,H(k)$ 的无限初始序数 $\sigma$。沿 $e$ 的无界延伸，同时固定整张表 $\langle U^e_\xi:\xi<\sigma\rangle$。…所有 $d(t)<H(k)$，且由配对封闭，原递归的 $b_n$ 也都低于 $\sigma$。没有同时选代表或对真类取交。”  
- `ConeEscape.md` L43：“由尾固定性该图族非空，且 $c\le\theta$，因为 $c$ 以下的序数逐点固定。”  
- `ConeEscape.md` L54：“…故 $q\restriction V_{d(\tau)}$ 属于计算 $d(C)$ 所用的图族。$q$ 还固定定义 $d(C)$ 的全部参数。高度余量保证在 $V_L$ 内计算该集合和枚举正确。”  
- `ConeEscape.md` L145：“…所有可用记录构成集合，因为只保存函数和超滤子列，高处图仅作为存在见证。…”  
- `ConeEscape.md` L166：“…就可用秩保护和有限合并得到 $A\in\mathcal A_t$。因此在专为此检验得到的稳定族中，保留这些**超滤子本身**后，答案 $\Phi(t)$ 仍有至少 $\lambda$ 的序型。”

（完）
