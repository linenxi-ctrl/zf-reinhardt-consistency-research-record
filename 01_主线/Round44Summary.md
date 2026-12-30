# 第四十四轮总结　正则分支排除，首次缺口为 $M$

2026-12-29　[项目状态](../STATUS.md) · [第 43 轮](Round43Summary.md) · [审计](../04_审计/Round44Audit.md) · [交接](../HANDOFF.md)

## 1　结论

在[项目指定层](WellorderedBounds.md)工作，$\kappa=\operatorname{crit}(j)$，$\eta=\sup_n\eta_n$，$\delta=\eta^+$。从零起列举严格超过 $\delta$ 的正则基数 $r_\alpha$，令 $R=r_\kappa$。$\Gamma$ 表示最小的底集长度 $\gamma$，使存在 $\xi<j(\gamma)$ 不属于任何 $j(A)$，其中 $A\subseteq\gamma$ 且 $|A|<\eta$。

**本轮得到 $\Gamma\le M$，结合第 43 轮得**
$$
\boxed{\Gamma=M=\sup_{\alpha<\kappa}r_\alpha<R.}
$$
这是指定层的纸面证明。正则分支 $\Gamma=R$ 已导出矛盾。剩下的奇异分支以及 Reinhardt 假设本身均未排除。

## 2　恢复问题的答案范围

[对复核报告 §5 的再推导](RegularSeedRecovery.md)给出 $j(a)(u)=\kappa$ 和 $a_*W=U_\kappa^j$。其中 $s=\sup j\,''R$，$u=j(\pi)(s)$，$W=\pi_*U_s$。四项等价均成立，包括恢复函数 $g:\kappa\to\mu$ 满足 $j(g)(\kappa)=u$ 当且仅当 $a$ 在某个 $W$ 大集上单射。

试图用同一共尾度内的位置 $d(i)$ 阻止恢复，只得到失败时 $d(i)\ge a(i)$ 几乎处处。正则分支另有一个更直接的矛盾，覆盖恢复成立和恢复失败两种情形。在该分支中没有可实现的实例，不能据此声称已构造 $g$，也不能推出一般的逆映射定理。

## 3　产生矛盾的一步

详见[短支撑合并与取像证明](ShortSupportLift.md)。若 $M$ 上每个目标索引都有短支撑，定义 $p(A)=j(A)$，把定义域放宽到 $[M]^{\le\eta}$。命中表和 $\Theta(V_\eta)=\eta^+$ 保证每个 $B\in[j(M)]^{\le\eta}$ 都包含在某个 $p(A)$ 内。

将这条关于集合函数 $p$ 的纯公式取像，$j(p)$ 同样单调且值域共尾。由 $R<j(M)$ 知 $s<j(R)<j(j(M))$。先取 $B$ 使 $s\in j(p)(B)$，再取 $A$ 使 $B\subseteq p(A)$，便有
$$
s\in j(p)(B)\subseteq j(p)(j(A))=j(j(A)).
$$
因此 $s\in j(j(A)\cap R)$。但 $j(A)\cap R$ 大小至多 $\eta<R$，在 $R$ 中有界，其像不可能含 $s$。这就证明了新的上界。下界只需再引用[第 43 轮 §§3–4](SupportThreshold.md)。

## 4　停止决定

本轮按[复核报告 §§5–6](../04_审计/Post43ProofReview.md)在得到具体矛盾并完成自查后停止。**下一轮先独立复核排除证明，暂不转向相对一致性研究。** 重点核对命中表、大小从 $<\eta$ 放宽到 $\le\eta$、纯公式取像和最后的截断。复核通过后再决定如何处理奇异分支。若发现无法修补的缺口且只剩必要条件，则按原计划转入相对一致性校准。

单人顺序完成。47 个 Lean 文件和 10 份有限检查通过。[新增 11 条抽象命题](../05_Lean形式化/ShortSupportLift.lean)的打印结果无公理依赖。[验证日志](../04_审计/Round44Validation.log)与[审计 §5](../04_审计/Round44Audit.md)说明检查边界。未完成整个 $\mathsf{ZF}(j)$ 证明的形式化，也没有得到一致性或不一致性结论。
