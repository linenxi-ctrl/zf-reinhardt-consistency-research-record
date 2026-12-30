# ReinhardtStudy 策略核查 · 覆盖前提的可行性

本备忘只评估已有方案，沿用项目的高源两图、比较秩保护和尾固定性等纸面前提。商序型下界只用 ZF。下文没有证明 $\mathsf{ZF}(j)$ 不一致，也没有排除一般的无穷命中。

| 已有方案 | 核查结果 |
|---|---|
| 用共同下界轨道的有限样本和低输入，经一张表覆盖全部 $P$ | 排除。即使表在 $V$ 中任意选取，输入也太少。 |
| 证明 $\mu=(h^+)^{\mathrm{HOD}}$ 来启用统一时限 | 在高源前提下可推出 $\mu>(h^+)^{\mathrm{HOD}}$。 |
| 允许把 $\Phi$ 的全部原像加入闭包，再求 $H_B=I$ | 尚未排除。若成立，HOD 中的两次幂集基数必须在 $V$ 中降到 $h$，而且同一超滤子必须能对应很长的输入序列。 |
| 从同一外图、同一父项、可恢复投影和比较次序推出可定义分离 | 若上述全覆盖成立，这些条件合起来仍允许两个不同秩对所有低参数检验给出相同答案。此处允许自由选取投影坐标。 |

记 $M=\mathrm{HOD}$，$\lambda=(h^+)^V$，$\lambda_M=(h^+)^M$，$\tau=(2^h)^M$，$\mu=|P|^M$。$h$ 为项目的封闭极限基数，$\operatorname{cf}^V h>\omega$，$\delta<h$。$P$ 只计入全部序数值函数商均良序、且比较秩在 $I$ 中的超滤子。

## 为什么旧表的容量不够

按 [RankCones §1](D:/SHU/ReinhardtStudy/01_主线/RankCones.md)，固定一个含全部尾段的 $D\in\mathcal W^\infty$。令 $o(D)=\operatorname{otp}({}^h h/D)$。对任意 $\alpha<\lambda$，只为这一个 $\alpha$ 固定单射 $a:\alpha\to h$。对 $\beta<\alpha$ 定义

$$
f_\beta(i)=\operatorname{otp}\{\gamma<\beta:a(\gamma)<i\},\qquad
g(i)=\max(\omega,(|i|^+)^V).
$$

花括号内的集合可单射到 $i$，故 $f_\beta(i)<g(i)<h$。若 $\beta<\beta'<\alpha$，则在 $i>a(\beta)$ 后，前一集合是后一集合的真初段。于是 $\beta\mapsto[f_\beta]_D$ 严格递增，值均低于同一个 $[g]_D$。对每个 $\alpha$ 分别论证即可，得到

$$
\lambda\le [g]_D<o(D).
$$

这一步无需选择一整族单射，也未使用 $\lambda$ 在 $V$ 正则。对每个商位置 $\xi<o(D)$，取该位置任一代表 $f$，令 $W_\xi=(i\mapsto\pi(i,f(i)))_*D$。代表改变不影响结果。从 $W_\xi$ 的函数商拉回到 $D$ 的函数商，知 $W_\xi\in\mathcal W^\infty$。它含尾段。[Fibre §1](D:/SHU/ReinhardtStudy/01_主线/Fibre.md) 的退缩投影给出严格递增的 $\xi\mapsto\rho_h(W_\xi)\in P$。所以

$$
|P|^V\ge\lambda,\qquad \mu\ge\lambda .
$$

一条可数轨道的全部有限样本再配一个 $i<h$，其输入可由 $h$ 编号。每个输出取最小输入编号就给出到 $h$ 的单射。故 [FiniteDelays §4 式 (5)](D:/SHU/ReinhardtStudy/01_主线/FiniteDelays.md) 不成立。只做有限元运算和正向迭代、每次用 $h$ 个低标签的有限表达式也只有 $h$ 个编码。

再假设 $\mu=\lambda_M$。因 $\lambda_M\le\lambda$，必有 $\lambda_M=\lambda$。用 $M$ 中的双射将正步数下界轨道 $z_{n+1}$ 编入 $\lambda_M$。若编号有界，初段的像是 $M$ 中大小至多 $h$ 的覆盖，违反 [HighTableEscape §3](D:/SHU/ReinhardtStudy/01_主线/HighTableEscape.md)。若无界，在 $M$ 中预先为每个 $\beta<\lambda_M$ 同时选定从 $h$ 到 $\beta+1$ 的满射。沿这条外部可数共尾列使用它们，得到 $V$ 中从 $\omega\times h$ 到 $\lambda$ 的满射，也矛盾。这证明严格不等式。原有统一时限的其他充分条件要另行判断。

## 反向取原像究竟需要什么

以下采用 [OrbitHull](D:/SHU/ReinhardtStudy/01_主线/OrbitHull.md) 和 [ShortRows §1](D:/SHU/ReinhardtStudy/01_主线/ShortRows.md) 的同一对高源图。令 $D_x=U^e_{d(x)}$，$\Phi(x)=\rho_h(D_x)$，$H_B=\{x:\exists j,n<\omega\ \Phi^j(x)\le_* B_n\}$。这里 $j$ 只作自然数步数。

**先检查完全相同的超滤子。** 若所有集合 $\{x\in P:D_x=U\}$ 的序型有同一界 $\beta<\lambda$，则对每个 $y$，在 $\{x\in P:\Phi(x)=y\}$ 中可以按两项给 $x$ 编号。第一项按最小实现输入排列各个不同的 $D_x$，位置小于 $\delta$，因为 [FixedRanks §6](D:/SHU/ReinhardtStudy/01_主线/FixedRanks.md) 给出同秩超滤子族的 $\Theta<\delta$。第二项是 $x$ 在相同 $D_x$ 那组内的位置。只须选一次 $\beta+1\hookrightarrow h$，故所有反向步骤均可用 $h$ 编号。

若 $x\in P\cap H_B$，就有 $\Phi^j(x)\in C^+(B_n)$。终点可用 $h$ 编号，全部中间点均在 $P$。加上 $j,n$ 和逐步倒推的有限个编号就能恢复 $x$。从而 $|P\cap H_B|^V\le h$，排除全覆盖。故全覆盖要求对每个 $\beta<\lambda$，有某个相同超滤子对应的输入组序型超过 $\beta$。这里没有把无统一界换成存在一个组达到 $\lambda$。

**再检查 HOD 可编码的输入。** 对 $Y\in M$、$Y\subseteq I$、$|Y|^M\le\tau$，可证明 $Y\cap H_B$ 能被外部可数列中的 $M$ 小集覆盖，每个小集在 $M$ 内大小至多 $h$。关键是一次读出整个子集编码。

在 $M$ 中固定单射 $F:Y\to\mathcal P(h)^M$。使用部分表 $g(x,i)$，恰在 $x\in Y$ 且 $i\in F(x)$ 时有定义且值为 $h$。取预留的高源代码 $c$。在 $h^2$ 上令 $R_i$ 检验第一坐标能否按约定解出一张在第二坐标及 $i$ 处有定义的表。只检查定义域，不截断表值。沿 [HitGaps §§1–2](D:/SHU/ReinhardtStudy/01_主线/HitGaps.md) 的代码搬运，$e(i)=d(i)$，故

$$
i\in F(x)\quad\Longleftrightarrow\quad
(d(c),d(x))\in e(R_i)\quad\Longleftrightarrow\quad R_i\in J_x,
$$

其中 $J_x$ 为这对种子导出的联合超滤子。两边缘秩为固定的 $b=\rho_h(U^e_{d(c)})$ 和 $\Phi(x)$。对任一 $t\in I$，遍历边缘秩为 $b,t$ 的联合超滤子 $J$，只保留能由 $\{i:R_i\in J\}$ 经 $F$ 反解出的值。此候选集一致 OD，序型小于 $\delta$，由 [Marginal 的固定性](D:/SHU/ReinhardtStudy/03_辅助/Marginal.md) 和 [FixedRanks §6](D:/SHU/ReinhardtStudy/01_主线/FixedRanks.md) 得到。按序列出即为一张 OD 表 $G$，对每个 $x\in Y$ 有某个 $i<\delta$ 使 $x=G(\Phi(x),i)$。

把 $G$ 作一次有限元组提升，得固定 $b_G$ 和 $\Phi(x)\le_*\{b_G,\Phi^2(x)\}$。若 $j\ge1$ 且 $\Phi^j(x)\le_*B_n$，反复使用 [RightMap 的定理 P](D:/SHU/ReinhardtStudy/01_主线/RightMap.md) 和代入律，得到

$$
\Phi(x)\le_* A_{j,n},\qquad
A_{j,n}=\{B_n\}\cup\{\Phi^s(b_G):s+1<j\}.
$$

对固定的 $j,n$，这些 $x$ 均落在 $G$ 对 $(C^+(A_{j,n})\cap I)\times\delta$ 的像中。此像在 $M$ 内大小至多 $h$，因为所用额外参数只是有限个序数。$j=0$ 用 $C^+(B_n)\cap I$ 即可。覆盖列在 $V$ 中由同一公式给出，不要求整列属于 $M$，也没有假设 $\Phi^s(x)$ 仍在 $Y$。

**全覆盖的代价。** 若 $H_B=I$，则 $\mu>\tau$，否则对 $Y=P$ 使用上述覆盖，逐项取 $M$ 规范枚举，将得到 $|P|^V\le h$。因此可取 $M$ 中大小恰为 $\tau$ 的 $Y\subset P$，将覆盖拉回到 $\tau$，得到 $\tau=\bigcup_n Z_n$，其中 $Z_n\in M$ 且 $|Z_n|^M\le h$。由此 $\operatorname{cf}^V\lambda_M=\omega$，因为 $Z_n\cap\lambda_M$ 在 $M$ 中有界。再对每个 $A\in\mathcal P(\tau)^M$ 记录所有 $A\cap Z_n$ 在 $M$ 规范枚举中的编号，每个编号可取在 $\tau$ 内。用上面的覆盖先将 $\tau$ 单射到 $h$，便把这些 $A$ 单射到 $\;{}^\omega h$。

$\;{}^\omega h$ 的任一可良序子集在 $V$ 中大小至多 $h$。每条列因 $\operatorname{cf}^Vh>\omega$ 而有界。按最小界分层，每层在给定良序下的序型小于 $h$，否则从有界秩的集合可部分满射到 $h$，违反封闭性。层号和位置即给出单射。最终必要条件为

$$
H_B=I\quad\Longrightarrow\quad
\operatorname{cf}^V((h^+)^M)=\omega,\qquad
(2^\tau)^M < (h^+)^V\le\mu,\qquad \tau=(2^h)^M .
$$

## 对早期分离路线的影响

在上述全覆盖假设下，固定一个真实父项 $D=E_n$ 与同一张 $e$，也有两个自由选取的可恢复后继，比较秩严格有序，对 $\mathcal B_*=\mathcal P(h)\cap\mathrm{OD}(V_h)$ 的所有检验却给出相同答案。

使用第一部分的 $W_\xi$，$\xi<\lambda$。由 [Fibre §3](D:/SHU/ReinhardtStudy/01_主线/Fibre.md)，它们均来自同一 $e$。全部 OD 关系 $R\subseteq V_h\times h$ 的首代码可在 $M$ 中用至多 $\tau$ 个位置编号。确实，把每个 $R$ 在 $V_\eta\times\eta$ 的限制，按不同限制首次出现的次序编号。每层位置小于 $h$，整列是 $M$ 中的 $h$ 长序数码，各项小于 $h$。这些码区分全部 $R$，且编码与首代码的对应为 OD 的序数资料。由 $\tau$ 的覆盖，可把关系列分成外部可数批，每批有一张 OD 的 $h$ 项表。空批略去，并允许重复。

对每批 $(R_i:i<h)$，将 $W_\xi$ 的答案合成 $T_\xi=\{(i,t):R_i[t]\in W_\xi\}\subseteq V_h$。[FixedTests 的 BH、BI](D:/SHU/ReinhardtStudy/02_覆盖与正规理想分支/FixedTests.md) 给出 $T_\xi$ 属于某个 $C_a$，不同的 $C_a$ 可用至多 $\tau$ 个指标列出，且各自的 $\Theta$ 小于 $\delta$。每张答案表先取最小可用指标，再在该组按首次出现的 $\xi$ 排列不同答案表，位置小于 $\delta$。故每批实际答案表均可一致单射到 $h$。全部批次合起来是可良序的 $\omega$ 列族，仍只有至多 $h$ 种。取 $\xi<\xi'<\lambda$ 的相同答案，即得 $W_\xi\lhd W_{\xi'}$ 且两者在 $\mathcal B_*$ 上一致。所有低参数检验都在某个 $R_i$ 的截面中，见 [SeparatorLimits §3](D:/SHU/ReinhardtStudy/02_覆盖与正规理想分支/SeparatorLimits.md)。

若要同时使右投影秩严格不同，再用同一个映射 $t\mapsto\pi(l(t),t)$ 推前。新左边缘均为 $D$，右边缘分别为 $W_\xi,W_{\xi'}$，检验一致性由 OD 逆像保持。新种子仍由同一 $e$ 给出，按第二坐标严格增加，较大种子可退缩到较小种子。这里没有声称两项都是原递归指定坐标 $d(\rho_h(D))$ 给出的真实后继。

## 战略判断

停止以缩小全体 $P$ 为目标的工作。直接检验旧覆盖方案时，最有区分力的是同一对高源图上，多少个不同 $x\in P$ 可以令 $U^e_{d(x)}$ 完全相同。要利用投影作分离则须保留指定坐标的来源。排除 $H_B=I$ 只会关闭一个充分条件，无法据此倒推每行都能被无穷命中。以上没有处理一般的 $J_B=I$。
