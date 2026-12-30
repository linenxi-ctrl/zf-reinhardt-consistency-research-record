# 第 45 轮独立复核与第 46 轮建议

**建议继续一轮反证研究。** 第 45 轮的 A、B、C 三项主要结论在指定层及前轮输入下通过本次纸面复核。第 44 轮排除了一支，第 45 轮确定了剩余分支的部分结构。当前没有估算距离不一致性证明还有多少步的依据。

## 1　复核范围与结果

核对了用户给出的 ReinhardtStudy-Round45.md 和项目中 SingularSeedRank.md、SeedCardinality.md、SingularSeedVariation.md、Round45Audit.md。保留第 43 轮的分解、首个缺口、参数判据，以及第 44 轮的 $\Gamma=M$ 等输入。此次只重跑新增的 SingularSeed.lean 严格检查与 45_singular_check.cjs，均通过。11 条抽象命题未列出公理依赖。机器检查没有覆盖完整集合论证明。

### A　首次下降判据

设 $\vec r=\langle r_\alpha:\alpha<\kappa\rangle$ 为 $\delta$ 以上的正则基数列，$M=\sup_{\alpha<\kappa}r_\alpha$，$R=r_\kappa$。$C=r_\beta$ 是大于 $s$ 的首个正则基数。对 $b<j(\kappa)$，用 $U_b$ 比较 $P=\prod_{\alpha<\kappa}r_\alpha$ 的函数。

* $[f]\mapsto j(f)(b)$ 保持并反映次序，故商的确良序。每个函数的值域大小至多 $\kappa$，求值在短支撑所及范围 $H$ 内。
* 给定 $y\in H\cap r_b$，只为它取一个支撑 $A$。函数 $f_A(\alpha)=\sup\{x+1:x\in A\cap r_\alpha\}$ 逐坐标合法，取像后在 $b$ 处严格超过 $y$。该步骤无需同时选择支撑。
* 因 $H\cap C=s$，在 $b<\beta$ 时求值像共尾于正则的 $r_b$，在 $b=\beta$ 时共尾于 $s$。商序型 $\chi_\beta$ 由 $\delta,\kappa,U_\beta$ 定义，$U_\beta\in V_\eta$。参数判据才使 $\chi_\beta\le s$ 加强为 $\chi_\beta<s$。因此 $\beta$ 为首次严格下降下标，且 $\operatorname{cf}(\chi_\beta)=\operatorname{cf}(s)$。

一处容易误读的简写可展开。$h(\alpha)=\sup_{\xi<\alpha}r_\xi$ 在 $\kappa$ 处取像给出 $M$，在 $\beta$ 处取像为 $\sup_{\xi<\beta}r_\xi\ge M$。若 $\beta>\kappa$，后一值严格更大。证明 $M+1\le\chi_\beta$ 只需它大于每个 $j(x)$（$x<M$），下界不受影响。

### B　为什么 $C=|s|^+$ 成立

每一层的比较集合可由 $d_n=j\restriction V_{\nu_n+\omega}$ 读取，$d_n\in V_\eta$。用延长后的 $\vec r$ 和位置 $\beta$ 标记 $C$，商序型 $t_n$ 无须实际求值表即可算出。因此 $t_n<s$。不能把整列 $d_n$ 当作一个同样低的参数。

由 $\operatorname{cf}(s)>\omega$，$t=\sup_n(t_n+1)<s$。将每个 $y<s$ 送到首次出现的层号和层内位置，得到 $s\hookrightarrow\omega\times t$。故 $\rho=|s|<s$。这才允许用 $\rho$ 作参数。若 $\rho^+<C$，参数判据给出 $\rho^+<s$，与 $|s|=\rho$ 矛盾。于是 $C=\rho^+$，可测性来自第 43 轮。

这与指定相对 HOD 中 $s$ 强不可达不冲突。内部不一定有外部的等势映射。在没有 AC 的 $V$ 中，后继基数可测这件事本身也不能推出矛盾。

### C　固定函数与候选嵌入

对于有效行，$c_i,\tau_i$ 都固定。$j\restriction c_i$ 的闭合点中共尾度为 $\tau_i$ 的点是固定点，因为 $j\,''\tau_i$ 在 $j(\tau_i)=\tau_i$ 中共尾。因此 $E_i$ 和 $j(E_i)$ 都集中在固定点上，比较 $A$ 与 $j(A)$ 给出 $E_i=j(E_i)$。这一步只用于限制测度。整列可由 $j(\vec E)$ 和 $j\restriction\mu$ 在下标 $j(i)$ 处读回，故 $U_s$ 的恢复没有把 $s$ 偷放进参数。

固定 $n$ 后，若每个秩的求值都有界，则各上确界 $b_\xi<s$ 分别可作参数。逐个得到 $B_\xi\in N$ 后，才在外部对已给的 $\chi_\beta<C$ 项取交。取 $z>s$ 即违反候选求值的共尾性。最后对每层最小无界秩取可数上确界，在共同秩只取一份代表，合法。

该结论的量词是同一个函数对每一层都能通过改变候选而获得无界求值。不能固定单个候选得到无界值，也不能从每层有候选推出有共同候选。这里已经有明确的失败实例。

## 2　一个可供第 46 轮交叉检验的必要条件

本节是复核中的补充推导。若目标 $\chi_\kappa<R$ 成立，即 $\beta=\kappa$，则 $\theta=\operatorname{cf}(s)<M$。第 45 轮 A.4 给出 $a_*W=U_\kappa^j$，且在一个 $W$ 大集 $I$ 上同时有

$$
c_i=r_{a(i)},\quad c_i\text{ 为后继基数},\quad
E_i\text{ 是 }c_i\text{ 上集中于共尾度 }\theta\text{ 的正规测度}.
$$

因此 $A=a\,''I\in U_\kappa^j$，因为 $a^{-1}[A]\supseteq I$。对每个 $\alpha\in A$ 取最小的 $i\in I$ 满足 $a(i)=\alpha$，读取已给的 $E_i$。于是有一张以同一个正规测度大集 $A\subseteq\kappa$ 为域的表，逐项给出 $r_\alpha$ 上集中于同一个 $\theta$ 的正规测度，且这些 $r_\alpha$ 都是后继基数。还可要求 $\alpha$ 为极限序数，只需与闭无界集相交。

这一条件比“在 $M$ 下有一条共尾的可测后继列”更强。没有从 $a_*W=U_\kappa^j$ 推出 $a$ 在 $W$ 大集上单射。最小行号只用于读出一张表。若能独立否定此必要条件，将迫使 $\beta>\kappa$，不会自动排除整个奇异分支。

## 3　给第 46 轮的边界

1. 一次只研究 $\chi_\kappa<R$ 还是 $\chi_\kappa=R$。前者等价于 $\beta=\kappa$，后者等价于 $\beta>\kappa$。后者不能单独推出 $\operatorname{cf}(s)\ge M$。
2. 若得严格不等式，再单独列出尚缺的输入。此时 $\theta<M$，对任意实际给出的 $\theta$ 长乘积函数列，逐坐标在 $r_\alpha>\theta$ 的尾段取严格上界就能在商中超过整列。故要产生矛盾，须从另一条论证提供一批足够小、能命中共尾商类的函数，或给出其他独立冲突。商类的良序不提供截面，第 35 轮的命中表也不能直接覆盖 $\theta\ge\delta>\eta$ 个要求。
3. 若仅得到又一层必要条件，既未判定严格不等式，也未发现独立矛盾机制，建议停止这一支的连续细化，下一阶段单独做相对一致性校准。若判定了不等式，也应先说明下一项新输入来自何处，再决定是否续推。
