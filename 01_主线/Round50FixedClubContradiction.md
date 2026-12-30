> **全文撤回，仅存档。** 误将 $j(X)$ 当作 $j\,''X$。临界点 $\kappa$ 是固定点集的非固定极限点。本文不能排除端点或否定 P。见[纠错证明](../04_审计/Round50Correction.md)。

# 第50轮　固定点闭无界集否定端点测度

日期：2026-12-29

## 1. 目标

在项目的完整 \mathsf{ZF}(j) 理论和第48、49轮独立复核所用的指定层中，判断命题

\[
\begin{aligned}
\mathrm P:\quad \exists a<\kappa\ \exists G\quad
&B=r_a,\quad G\text{ 是 }B\text{ 上的 }B\text{ 完备均匀超滤子},\\
&\forall D\subseteq B\,(D\text{ 闭无界}\Rightarrow D\in G),\\
&S^B_\kappa=\{x<B:\operatorname{cf}(x)=\kappa\}\in G,
\quad \operatorname{otp}({}^BB/G)=C.
\end{aligned}
\]

本轮证明更强的事实。只要 (a<\kappa)，就不存在一个 (B=r_a) 上的超滤子同时包含全部闭无界集并集中在 (S^B_\kappa) 上。因此命题 P 为假，商长条件实际上不再需要使用。

## 2. 依赖和前提核对

使用以下已经在独立复核中建立的事实。

1. (\kappa=\operatorname{crit}(j))，(j) 保持序数的次序和序数上确界，且 (j(\kappa)>\kappa)。
2. (r_i) 是由固定的 (\delta) 纯定义的严格递增正则基数列。因 (a<\kappa) 且 (j(a)=a)，有
   \[
   j(B)=j(r_a)=r_a=B.
   \]
3. (B=r_a>\delta>\eta>\kappa>\omega)，并且 (B) 正则。
4. 项目理论允许含 (j) 的分离和替代。纯公式初等性足以证明序数函数的基本性质。
5. 命题 P 中“含全部闭无界集”量化的是 (B) 的实际子集，而不是只量化允许定义的闭无界集。

第2项也可直接从 (r_a) 的纯定义得到。无需把整列 \(\langle r_i:i<\kappa\rangle\) 作为固定集合参数。

## 3. 序数函数的基本事实

### 引理 3.1

对每个序数 \(\xi\)，有 (j(\xi)\ge\xi)。若 \(\xi<\zeta\)，则 (j(\xi)<j(\zeta))。若 \(X) 是序数的集合，则

\[
j(\sup X)=\sup j``X.
\]

### 证明

严格递增性来自纯公式 (\xi<\zeta) 的初等性。对 (j(\xi)\ge\xi)，可对序数归纳。若对所有 \(\alpha<\xi\) 已有 (j(\alpha)\ge\alpha)，则 (j``\xi) 是 (j(\xi)) 内的序数集，并且包含每个 \(\alpha<\xi) 的像。因而 (j(\xi)\ge\xi)。

上确界等式由“\(\lambda=\sup X\)”这一纯公式对集合参数 (X) 取像得到。这里 (j``X) 由替代成集。\(\square\)

## 4. 固定点集是闭无界集

定义

\[
D=\operatorname{Fix}_j(B)=\{x<B:j(x)=x\}.
\]

该集合由含 (j) 的分离模式直接形成。下面证明 (D) 在 (B) 中闭无界。

### 引理 4.1（无界性）

对每个 \(\gamma<B\)，存在 \(\lambda\in D\) 满足 \(\gamma\le\lambda<B\)。

### 证明

由含 (j) 的替代递归，定义唯一的函数 \(f:\omega\to B\)，令

\[
f(0)=\gamma,\qquad f(n+1)=j(f(n)).
\]

归纳得 (f(n)\le f(n+1)<B)。第二个不等式使用 (f(n)<B)、(j(B)=B) 和严格递增性。令

\[
\lambda=\sup\operatorname{ran}(f).
\]

由于 (B) 正则且 \(\omega<B)，有 \(\lambda<B)。把“\(\lambda) 是该序列值域的上确界”取像，并使用 (j(\omega)=\omega)，得到

\[
j(\lambda)=\sup_{n<\omega}j(f(n))
=\sup_{n<\omega}f(n+1)=\lambda.
\]

显然 \(\gamma\le\lambda\)，所以 \(\lambda\in D\) 位于 \(\gamma\) 之上。整个构造只使用替代和序数上确界，没有从逐个存在中选取一列。\(\square\)

### 引理 4.2（闭性）

若 \(\lambda<B\) 是 (D) 的极限点，即 (D\cap\lambda) 在 \(\lambda\) 中无界，则 \(\lambda\in D\)。

### 证明

任取 \(\alpha<\lambda\)。由无界性可取 \(\beta\in D\cap\lambda\) 使 \(\alpha<\beta\)。于是

\[
j(\alpha)<j(\beta)=\beta<\lambda.
\]

因此 (j``\lambda\subseteq\lambda)，从而

\[
j(\lambda)=\sup j``\lambda\le\lambda.
\]

由引理3.1又有 (j(\lambda)\ge\lambda)，故 (j(\lambda)=\lambda)。注意这里没有使用 (j(D)=D)，也没有从“每个点固定”推出集合整体固定。\(\square\)

由两个引理，(D) 是 (B) 中的闭无界集。

## 5. 固定点集与共尾度层不相交

### 引理 5.1

\[
D\cap S^B_\kappa=\varnothing.
\]

### 证明

若 (x\in D\cap S^B_\kappa)，则 (x<B)、(j(x)=x) 且 \(\operatorname{cf}(x)=\kappa)。由共尾度在序数初等嵌入下的绝对变换，

\[
j(\operatorname{cf}(x))=\operatorname{cf}(j(x)).
\]

左侧为 (j(\kappa)>\kappa)，右侧为 \(\operatorname{cf}(x)=\kappa)，矛盾。这里的共尾度等式只需在包含 (x,j(x),\kappa,j(\kappa)) 的固定秩段内验证，正是独立复核第3节式(1)所用的论证。\(\square\)

## 6. 否定命题 P

假设 (G) 见证 P。由第4节，(D) 是 (B) 中闭无界集，故 P 的第一项给出 (D\in G)。P 的第二项给出 (S^B_\kappa\in G)。于是

\[
D\cap S^B_\kappa\in G.
\]

但第5节给出该交为空，这与超滤子为真滤子矛盾。因此

\[
\boxed{\neg\mathrm P}.
\]

证明没有使用 (operatorname{otp}({}^BB/G)=C)、正规性、商截面、AC、DC 或可数选择。它也没有把命题 P 的某个附加源行条件误当成 P 本身。

## 7. 对端点二分的影响

第48、49轮独立复核给出了端点读回的双向等价

\[
\mathrm P\quad\Longleftrightarrow\quad Q=j(C),
\]

其中右侧是精确二分的端点条件。将本轮的 (\not\mathrm P) 与该等价合并，得到

\[
\boxed{Q\ne j(C)}.
\]

因此端点栏 \(\alpha=\kappa_1\) 被排除，精确二分只剩内部栏

\[
\alpha<\kappa_1,qquad Q<j(M).
\]

这不是完整的不一致性证明。内部情形仍然需要新的矛盾机制。

## 8. 依赖审计与剩余风险

* (B=r_a) 的固定性必须来自 (r_a) 的纯定义或项目已证的 (j(r_a)=r_a)，不能只由“下标固定”而未经定义展开地读取整列。
* 无界性使用 (B) 正则。项目把每个 (r_a) 定义为正则基数，且 (B>\delta>\omega)。
* 闭性使用 (j``\lambda) 成集和 (j(\sup X)=\sup j``X)。这两项由含 (j) 的替代以及纯序数公式得到，不使用 (j(D)=D)。
* 若将“闭无界集”改为仅允许定义的闭无界集，则本反证不能直接使用 (D)。当前命题 P 的量词是所有实际子集，因此不存在这一歧义。
* 本轮只排除端点分支。不能把 (Q\ne j(C)) 写成 ZF 加 Reinhardt 嵌入本身不一致。

