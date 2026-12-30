# 第二十九轮：根族逃逸坐标的统一化与有限闭包审计

整理日期：2026-12-28

本轮只处理根族试金石。先复核第二十八轮已经得到的单坐标无界，再检查能否把这个坐标继续加入固定点约束。全文在 `ZF(j)` 中工作。没有使用 AC、DC、后继基数正则性或未声明的良序。

## 一、记号与外部接口

令

\[
  j:V\to V,
  \quad \kappa=\operatorname{crit}(j),
  \quad \lambda=\sup_{n<\omega}j^n(\kappa).
\]

取正则基数 `δ>λ`，满足 `j(δ)=δ`。记

\[
  J=j\restriction V_\delta,
  \qquad \mathcal E_\delta=\{K:V_\delta\to V_\delta
  \text{ 是非平凡初等嵌入}\}.
\]

对 `K,L∈\mathcal E_\delta` 使用应用运算

\[
  K[L]=\bigcup_{\alpha<\delta}K(L\restriction V_\alpha).
\]

这里的方括号运算不是普通复合。对 `r∈\mathcal E_\eta` 写

\[
  R(r)=\{\ell\in\mathcal E_\eta:\ell[\ell]=r\}.
\]

项目原有根族结论对应 Mohammd 的 *Reinhardt Cardinals and Eventually Dominating Functions*，见 [arXiv:2505.00637](https://arxiv.org/abs/2505.00637) [第 3 节 Theorem 3.8 后的说明及 Theorem 3.10](https://arxiv.org/pdf/2505.00637#page=5)。该文给出以下无选择接口。若 `X⊂\mathcal E_\delta` 且 `J∈j(X)`，则存在一个 `a<δ`，使得对每个 `b∈(a,δ)`，都有 `K∈X` 满足 `K(a)>b`。其证明只用正则性、替代公理和 Reinhardt 嵌入的 eventually-dominating 障碍。

## 二、一般逃逸坐标引理

**引理。** 设 `X⊂\mathcal E_\delta` 且 `J∈j(X)`。则存在 `a<δ`，满足

\[
  \forall b\in(a,\delta)\;\exists K\in X\quad K(a)>b.
  \tag{E}
\]

**证明。** 假设不存在这样的 `a`。对每个 `ξ<δ`，取使所有 `K∈X` 满足 `K(ξ)≤b_ξ` 的最小序数 `b_ξ<δ`。最小性保证这一步是唯一取值，替代公理给出函数

\[
  g(\xi)=b_\xi: \delta\to\delta.
\]

由定义，`g` 点态压住 `X` 中每个嵌入。应用 `j` 后，`j(g)` 点态压住 `j(X)`。由于 `J∈j(X)`，得到

\[
  J(\xi)=j(\xi)\le j(g)(\xi)
  \qquad(\xi<\delta).
\]

于是 `j(g):\delta\to\delta` 在尾部支配 `j\restriction\delta`。这与正则固定点上的 eventually-dominating 障碍矛盾。故 (E) 成立。\(\square\)

这个证明的重要点是使用“最小界”形成 `g`，所以没有从一族非空集合中进行选择。

## 三、把引理放回根族

取一个固定极限序数 `η`，满足 `λ<η<δ` 和 `j(η)=η`。令

\[
  r=j\restriction V_\eta,
  \qquad
  X_\eta=\{K\in\mathcal E_\delta:
    K\restriction V_\eta\in R(r)\}.
\]

### 1. 像成员条件

`J∈j(X_η)` 的验证必须使用应用运算。由

\[
  j(r)=r[r]
\]

可知 `r∈R(j(r))`。对 `X_η` 的定义应用 `j` 后，`J\restriction V_η=r` 正好满足目标侧的根条件。因此

\[
  J\in j(X_\eta).
  \tag{1}
\]

若把 `r[r]` 误读成普通复合，(1) 的验证会失效。

### 2. 低层自动有界

对任意 `ξ<η` 和 `K∈X_η`，限制 `K\restriction V_η` 是 `V_η` 的自嵌入，所以

\[
  K(\xi)<\eta.
  \tag{2}
\]

因此 `X_η` 在每个 `ξ<η` 上都有统一界 `η<δ`。

### 3. 逃逸坐标的位置

把第二节引理应用于 `X_η`。得到 `a<δ` 满足 (E)。由 (2)，`a<η` 不可能，因为此时 `K(a)<η` 对所有 `K∈X_η` 都成立。于是

\[
  a\in[\eta,\delta),
  \qquad
  \forall b\in(a,\delta)\;\exists K\in X_\eta\ K(a)>b.
  \tag{3}
\]

若另外选取正则固定点 `δ=η^+`，则 (3) 精确落在

\[
  a\in[\eta,\eta^+).
\]

(3) 与“某个坐标的像集共尾”等价。第三十三轮进一步用 `K(η)=η` 将后继情形的左端点排除，见[同时分歧定理](../01_主线/RootFibres.md)。

## 四、正则固定点的前提可以补齐

项目此前把正则固定点 `δ` 作为根族试金石的输入。这个前提可以通过已知的 `ZF(j)` 结果补齐，但需要把该结果记录为外部输入。

已知 Reinhardt 嵌入推出正则基数构成真类。Goldberg 的 [*Measurable Cardinals and Choiceless Axioms*](https://par.nsf.gov/servlets/purl/10472499) [第 2.4 节 Corollary 2.19](https://arxiv.org/pdf/2106.05916#page=10)给出相应推论，Mohammd 的论文也在[第 4 节 Propositions 4.3–4.5](https://arxiv.org/pdf/2505.00637#page=6) 给出了相应推论。

令 `e:Ord→Ord` 是正则基数的递增枚举。该枚举由纯集合语言中的“第 `ξ` 个正则基数”唯一确定，因此

\[
  j(e(\xi))=e(j(\xi)).
\]

固定点在序数中无界。选取 `j(ξ)=ξ` 且 `e(ξ)>λ`，即可得到

\[
  \delta=e(\xi)>\lambda,
  \qquad \delta\text{ 正则},
  \qquad j(\delta)=\delta.
\]

这一步没有把正则性施加到任意后继基数，也没有使用选择公理。它依赖“正则基数构成真类”这一已知定理。项目自身尚未重新证明该定理。

## 五、继续加入固定坐标时发生什么

上面的 (3) 仍然没有矛盾。可以把它用于更精确的有限闭包审计。

先把根族换成平方与取根闭包 `A(r)`，并令

\[
  \widehat X_\eta=
  \{K\in\mathcal E_\delta:K\restriction V_\eta\in A(r)\}.
\]

应用运算的根闭包满足 `j(A(r))=A(r)`，所以 `\widehat X_η` 是 `j` 固定的集合，且 `J∈\widehat X_η`。对一个满足 `C\subseteq\operatorname{Fix}(j)` 且 `j(C)=C` 的集合 `C\subseteq\delta`，令

\[
  X_C=\{K\in\widehat X_\eta:
  \forall\alpha\in C\;K(\alpha)=\alpha\}.
\]

此时 `X_C` 仍被 `j` 固定，且包含 `J`。对 `X_C` 取第二节中的最小逃逸坐标 `a(C)`。由于 `X_C` 和 `δ` 都固定，`a(C)` 也固定。于是可以把 `a(C)` 加入 `C`，得到下一轮固定坐标约束。

这里的“向上移动”使用了嵌入对序数的严格单调性。若 `C` 在 `s<δ` 中共尾，且 `K(α)=α` 对所有 `α∈C`，则每个 `ξ<s` 都有某个 `α∈C` 满足 `ξ<α`，从而 `K(ξ)<K(α)=α≤s`。若 `s∈C`，坐标 `s` 本身也被固定，所以新的逃逸坐标严格高于 `s`。因此单点约束确实把失控推过该点，但这一步不能替代对共尾集合的集合级打包。

若从 `C_0=\varnothing` 开始，按

\[
  C_{n+1}=C_n\cup\{a(C_n)\},
  \qquad C_\omega=\bigcup_{n<\omega}C_n
\]

递归，则每个 `C_n` 和 `C_ω` 都是 `j` 固定的，且每个成员都是 `j` 的固定点。相同的论证适用于任意长度 `θ<κ` 的递归，因为 `j` 固定所有小于临界点的索引。由于 `δ` 正则且 `θ<κ<δ`，所得固定坐标集在 `δ` 中有界。

第一次真正的障碍出现在长度 `κ`。此时递归序列的索引被 `j` 移到 `j(κ)>κ`，所以不能从逐项固定推出

\[
  j(C_\kappa)=C_\kappa.
\]

`C_κ` 的每个成员仍然是固定点，但递增枚举 `e:κ→C_κ` 的像在新索引 `κ` 处给出严格高于所有旧值的 `j(e)(κ)`。它在 `j(C_κ)` 内。若它固定，初等性反射将给出它在 `C_κ` 内，矛盾。故 `J∉j(X_{C_κ})`。这一必要失败的完整证明见[第三十三轮](../01_主线/RootFibres.md)。

## 六、本轮结论

1. 根族的“后继编码层失控”就是单坐标共尾逃逸。对上述固定极限序数 `η<δ`，逃逸坐标位于 `[η,δ)`。
2. 取 `δ=η^+` 时，项目原先写下的 `[η,η^+)` 定位得到严格证明。其正则性仍是附加前提。
3. 已知的真类正则基数结果加上正则基数的参数自由枚举，可以补齐正则固定点的存在性。该桥接依赖外部已知定理，项目没有把它当作内部重证。
4. 反复加入逃逸坐标可以推进到任意短于临界点的长度，但在临界点长度处失去集合级固定性。没有构造出 small 族，也没有得到 `ZF(j)` 的不一致性证明。

**第三十三轮补记。** 对任何由固定点组成的坐标集，当其序型达到临界点时，像成员条件必然失效。现已改用按有界组和孤立成员作删除的递归，见[根族的局部结构](../01_主线/RootFibres.md)。

