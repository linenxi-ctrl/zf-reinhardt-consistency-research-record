> **全文撤回，仅存档。** 误将 $j(X)$ 当作 $j\,''X$。临界点 $\kappa$ 是固定点集的非固定极限点。本文不能排除端点或否定 P。见[纠错证明](Round50Correction.md)。

# 第50轮审计　固定点闭无界集反证

日期：2026-12-29

## 审计结论

固定点集

\[
D=\{x<r_a:j(x)=x\}
\]

在 (a<\kappa)、(B=r_a) 时确实是 (B) 中的闭无界集。它与

\[
S^B_\kappa=\{x<B:\operatorname{cf}(x)=\kappa\}
\]

不相交。因此不存在包含全部闭无界集且集中于共尾度 \(\kappa\) 的 (B)-完备均匀超滤子。

## 逐项检查

### 1. 集合存在性

分离模式允许公式 (x<B\land j(x)=x)，故 (D) 成集。(S^B_\kappa) 由纯公式分离成集。

### 2. (j(B)=B)

项目的 (r_i) 从固定的 \(\delta\) 开始按“第 (i) 个严格大于 \(\delta\) 的正则基数”纯定义。对 (a<\kappa)，(j(a)=a)，所以 (j(r_a)=r_a)。该步骤不需要 (j(\langle r_i:i<\kappa\rangle)=\langle r_i:i<\kappa\rangle)。

### 3. 无界性

从 \(\gamma<B) 出发，用含 (j) 的替代递归定义 \(f(n+1)=j(f(n)))。(B) 正则保证 \(\sup f``\omega<B)。上确界取像后得到该上确界固定。没有使用 DC，也没有逐点存在推出统一选择函数。

### 4. 闭性

若 \(D\cap\lambda\) 在 \(\lambda) 中无界，则每个 \(\alpha<\lambda) 都被某个固定点 \(\beta<\lambda) 严格超过。故 (j(\alpha)<j(\beta)=\beta<\lambda)，即 (j``\lambda\subseteq\lambda)。再由序数连续性得到 (j(\lambda)\le\lambda)，而一般不等式给出反向不等式。

### 5. 共尾度冲突

若 (x) 固定且 \(\operatorname{cf}(x)=\kappa)，则

\[
j(\kappa)=j(\operatorname{cf}(x))=\operatorname{cf}(j(x))=\operatorname{cf}(x)=\kappa,
\]

与临界点定义矛盾。

### 6. 量词范围

命题 P 使用所有 (D\subseteq B) 的闭无界性。若只允许使用允许参数定义的闭无界集，结论需要额外的允许性证明。本轮没有把这一较弱量词偷换成 P。

## 对旧文本的修正

旧文本中“\(\operatorname{Fix}_j(B)\notin G\)，因为固定点不能有共尾度 \(\kappa\)”缺少关键中间句。正确表述是：固定点集先由替代和序数连续性证明为闭无界集，再由共尾度计算证明它与 (S^B_\kappa) 不相交。逐点固定不推出集合整体固定，且本反证不依赖该错误蕴含。

## 结论范围

本审计支持 (\not\mathrm P)。结合已经独立复核的 (\mathrm P\iff Q=j(C))，可排除端点分支。它不排除内部分支，也不单独推出 ZF 加 Reinhardt 嵌入不一致。

