# 将短支撑合并后再取像，排除正则分支

第四十四轮　2026-12-29　[恢复问题](RegularSeedRecovery.md) · [证明审计](../04_审计/Round44Audit.md) · [总结](Round44Summary.md)

> **定理。** 在项目指定的 $\mathsf{ZF}(j)$ 层，令 $M=\sup_{\alpha<\kappa}r_\alpha$，$R=r_\kappa$。存在 $\xi<j(M)$ 没有大小 $<\eta$ 的短支撑。因此 $\Gamma\le M<R$。结合[第 43 轮下界 §§3–4](SupportThreshold.md)，得到 $\boxed{\Gamma=M}$。

证明利用大小界之间的余量。若逐点都有大小 $<\eta$ 的支撑，则每批至多 $\eta$ 个点都有一个大小 $\le\eta$ 的共同支撑。在 $R$ 内，大小恰为 $\eta$ 也足以保证有界。

## 1　参数、输入和一个不可能被覆盖的点

工作于 $\mathsf{ZF}(j)$，$j:V\to V$ 非平凡，对纯集合语言初等。允许含 $j$ 的分离、替代。全文不使用 AC 或 DC。记 $\kappa=\operatorname{crit}(j)$，沿用[指定层 §5](WellorderedBounds.md)的固定极限基数 $\eta=\sup_{n<\omega}\eta_n$，$\delta=\eta^+$，$j(\eta)=\eta$，$j(\delta)=\delta$。称 $\xi<j(\gamma)$ 有短支撑，若某个 $A\subseteq\gamma$ 满足 $|A|<\eta$ 且 $\xi\in j(A)$。$\Gamma$ 为第一次有索引缺少短支撑的底集长度。合并支撑只需以下两项。

* $\Theta(V_\eta)=\delta$，其中 $\Theta(X)$ 是不能由 $X$ 的子集满射到的最小序数。
* 每个由 $\eta$ 个非空集合组成的序列有一张以 $V_\eta$ 的子集为域的表，值域命中每一项。见[第 35 轮 §2](SmallProjection.md)及[本轮审计 §3](../04_审计/Round44Audit.md)。

$\langle r_\alpha\rangle$ 从零开始递增枚举严格超过 $\delta$ 的正则基数，存在性沿用[第 43 轮 §4](SupportThreshold.md)的输入。因 $j$ 固定 $\delta$，对该枚举的纯定义取像得
$$
M<R<j(M)=\sup_{\alpha<j(\kappa)}r_\alpha,\qquad
j(R)=r_{j(\kappa)}>R. \tag{1}
$$
第一处严格不等式用 $R$ 正则且 $\kappa<R$。第二处用 $j(\kappa)$ 为大于 $\kappa$ 的极限序数，故 $r_{\kappa+1}$ 已列入该上确界。

令 $s=\sup j\,''R$。$j(R)$ 正则且大于 $R$，故
$$
s<j(R)<j(j(M)). \tag{2}
$$
后一个不等式对 $R<j(M)$ 取像即可。若 $C\subseteq R$ 且 $|C|\le\eta$，由 $R$ 正则可取 $t<R$ 使 $C\subseteq t$。故
$$
j(C)\subseteq j(t),\qquad j(t)<s,\qquad s\notin j(C). \tag{3}
$$
这里 $j(t)$ 视为初段。$t+1<R$ 保证 $j(t)<s$。式 (3) 不要求 $s$ 是最小无短支撑索引。

## 2　把逐点覆盖加强到小集合覆盖

记 $\mathcal D(X)=[X]^{\le\eta}$，只对序数 $X$ 使用。定义集合函数
$$
p:\mathcal D(M)\longrightarrow\mathcal D(j(M)),\qquad p(A)=j(A).
$$
用含 $j$ 的替代取得图。对给定的 $A$，任一单射 $A\to\eta$ 的像都是单射 $j(A)\to j(\eta)=\eta$，故值域条件成立。$p$ 对包含关系单调。

反设
$$
\forall b<j(M)\ \exists A\subseteq M\quad |A|<\eta\ \land\ b\in j(A). \tag{4}
$$
若 $\Gamma=R$，则 $M<R$ 保证 (4)。我们将证明
$$
\forall B\in\mathcal D(j(M))\ \exists A\in\mathcal D(M)\quad B\subseteq p(A). \tag{5}
$$

固定 $B$。空集情形取 $A=\varnothing$。否则只为这个 $B$ 取一张满射 $v:\eta\to B$。对每个 $t<\eta$ 形成非空集合
$$
\mathcal S_t=\{A\subseteq M: |A|<\eta,\ v(t)\in p(A)\}.
$$
用命中表得到 $T:L\to\bigcup_{t<\eta}\mathcal S_t$，其中 $L\subseteq V_\eta$，且每个 $\mathcal S_t$ 都与 $\operatorname{ran}(T)$ 相交。令
$$
A=\bigcup_{x\in L}T(x).
$$
每个 $T(x)$ 都是序数集且大小小于初始序数 $\eta$，因此 $\operatorname{otp}(T(x))<\eta$。以 $(x,\beta)$ 读出 $T(x)$ 的递增枚举第 $\beta$ 项，限于 $\beta<\operatorname{otp}(T(x))$。$\eta$ 为极限序数，这些有序对都在 $V_\eta$ 中。所得部分满射的值域恰为 $A$。若 $\operatorname{otp}(A)\ge\delta$，按递增枚举的位置截取前 $\delta$ 项便有到 $\delta$ 的部分满射，矛盾。故 $\operatorname{otp}(A)<\eta^+$，即 $|A|\le\eta$。

对每个 $t$，只需存在一个 $x$ 使 $T(x)\in\mathcal S_t$，于是 $v(t)\in p(T(x))\subseteq p(A)$。故 $B\subseteq p(A)$。这证明了 (5)，没有选择 $t\mapsto x_t$，也没有断言 $|A|<\eta$。

## 3　同一张集合函数的两次使用

把 $M,j(M),\eta,p$ 分别当作四个集合参数。下述断言只用纯集合语言表述。

> $p:[X]^{\le e}\to[Y]^{\le e}$ 单调，且对每个 $B\in[Y]^{\le e}$，存在 $A\in[X]^{\le e}$ 使 $B\subseteq p(A)$。

以 $(X,Y,e)=(M,j(M),\eta)$ 代入，断言由 (5) 成立。用初等性得到
$$
q=j(p):\mathcal D(j(M))\longrightarrow\mathcal D(j(j(M)))
$$
同样单调且值域在包含序下共尾。此处取像的是关于一张表的断言，公式中没有类符号 $j$。

1. 由 (2)，$\{s\}\in\mathcal D(j(j(M)))$。用 $q$ 的共尾性取 $B\in\mathcal D(j(M))$，使 $s\in q(B)$。
2. 用 (5) 取 $A\in\mathcal D(M)$，使 $B\subseteq p(A)$。由 $q$ 单调，
   $$
   s\in q(B)\subseteq q(p(A))
     =j(p)(j(A))=j(p(A))=j(j(A)). \tag{6}
   $$
   只在输入 $p(A)=j(A)$ 处化简。对纯公式“$p$ 在 $A$ 处取值 $p(A)$”取像得到中间等式。没有用 $q(B)=j(B)$。
3. 令 $C=p(A)\cap R=j(A)\cap R$。由 $p(A)\in\mathcal D(j(M))$ 得 $|C|\le\eta$。由 (2)、(6) 得
   $$
   s\in j(p(A))\cap j(R)=j(C),
   $$
   与 (3) 矛盾。$\square$

## 4　结论及依赖边界

否定 (4) 给出
$$
\exists \xi<j(M)\quad
\forall A\subseteq M\ \bigl(|A|<\eta\ \Longrightarrow\ \xi\notin j(A)\bigr).
$$
故首次缺口 $\Gamma\le M$。此上界不需要第 43 轮的分解、纤维正规性、相对 HOD 或恢复函数 $g$。要得等式，另用[第 43 轮的下界](SupportThreshold.md) $M\le\Gamma$。具体地，若 $\gamma<M$，取 $\alpha<\kappa$ 使 $\gamma<r_\alpha$。此时 $(\delta,\gamma]$ 中连正则基数都不足 $\kappa$ 个，与缺少短支撑时至少有 $\kappa$ 个可测基数的下界冲突。两式合并排除 $\Gamma=r_\kappa$，留下 $\Gamma=M$。

这里 $s$ 用来反驳 (4)，并未断言它就是 $M$ 上的缺口。实际上 $j(M)<s$，因为 $M<R$。反证也不判定脱离正则分支后的一般恢复问题，更没有从剩下的候选推出 $\mathsf{ZF}(j)$ 不一致。
