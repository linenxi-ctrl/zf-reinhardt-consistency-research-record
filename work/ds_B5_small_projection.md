# B5：第 35 轮新工具外引排雷 —— `SmallProjection.md` 第 1–3 节逐行核查

日期：2026-12-28　任务：task-39　执行：b5-projection（子代理）

> 范围：只核查 `01_主线/SmallProjection.md` 第 1–3 节（4–76 行内引用到的部分）及所援引的
> Goldberg, *Measurable cardinals and choiceless axioms*, arXiv:2106.05916v3（含已发表版
> Ann. Pure Appl. Logic 175 (2024) 103323 同一文字），以及 Goldberg, arXiv:2201.11557
> 引理 8.1(1) 的出处。**不重证**第三十三轮第 5 节的上游构造与 `Round35Summary.md` 的其余结论。
> 未读取 `work/gpt_log/`；未写 Lean；未修改任何 canonical 文件。

---

## 0　总裁决与一句话摘要

**总裁决：【归约合并】**（对「把 Goldberg 定理 3.13 的证明代入 η 得到 δ 上的 η‑完备超滤子 W」
这一步）。

一句话：第 2 节与第 3 节在 ZF(j) 中严格成立（无 AC_ω、无选择）；第 1 节里
「η 几乎超紧」「cf(η⁺)≥η」「Θ(V_η)=δ」成立或可补，而「无 δ→V_{η+1} 单射」
条件于 W（依赖下句的缺口）；
**但是**定理 3.13 的证明（v3 第 16 页）中间有一句
“If α>κ and j:V_α→V_α is an elementary embedding with j(κ)=κ and crit(j)<λ”
而**原文从未证明这样的 j 存在**；把它代入 η 需要
「∃α>η ∃初等 j:V_α→V_α，j(η)=η，crit(j)<λ₀（最小 rank Berkeley）」。
项目现有资料只能给出全局 J 的限制 J↾V_α（η 是 J‑固定点），
而 crit(J)=κ₀ 是否 <λ₀ 未知；在 λ₀<κ_ω(j) 的情形（GS 定理 6.3，项目文献已记）
反而有 λ₀<κ₀，此时 J↾V_α 不满足 crit<λ₀。故该步**不能**判「可突破」，
也**不是**「硬阻塞」——它是一个可显式写出的未证存在性假设，属于「归约合并」。

分项：

| 部分 | 裁决 |
|---|---|
| §1 L14「η 本身几乎超紧」「存在 ≤λ 的 rank Berkeley」 | **可突破**（逐点存在性，无选择） |
| §1 L16 定理 3.13 证明代入 η → W | **归约合并**（缺 j 的存在性；见 §2.4a–2.4c） |
| §1 L16「先 η_n 段交再可数交」与重新编号 | **可突破**（给出的是 η 长/δ 长交封闭） |
| §1 L16「尾段∈W，成员无界，基数 δ」 | **可突破**（需 δ 正则，已由 Cor 2.18 得） |
| §1 L18「无 δ→V_{η+1} 单射」「每个可良序 V_{η+1} 子集单射到 η」 | **条件成立**（依赖上一条 W 与 Θ(V_η)=δ） |
| §2 两次 Goldberg 推论 2.22 | **可突破**（完全不用可数选择） |
| §3 投影定理（U 可数完备、=_U 等价、q、e、B∈U、π、解码） | **条件成立**（依赖 §1；无隐藏选择） |

---

## 1　精确命题与外部原文

### 1.1 本项目用到的命题（精确量词）

在 ZF(j)（j:V→V 非平凡初等，允许含 j 的分离与替代）中，固定第三十三轮第 5 节构造的层：

- $\kappa=\mathrm{crit}(j)$，$\lambda=\sup_n j^n(\kappa)$，$\eta=\sup_n\eta_n>\lambda$ 为极限基数；
- $\eta_n$ 严格递增、$j(\eta_n)=\eta_n$、每个 $\eta_n$ 几乎超紧（almost supercompact），
  $\Theta(V_{\eta_n})<\eta_{n+1}$；$\delta=\eta^+$；$j(\eta)=\eta$，$j(\delta)=\delta$；$\Theta(V_\eta)=\delta$。

其中 $\Theta(X)=$ 「没有从 $X$ 的子集到它的满射的最小序数」（`SmallProjection.md:7`），
与 Goldberg 的 $\theta(X)$（“the least ordinal that is not the range of a (partial) function on $X$”）
是同一函数。

(S1) **η 几乎超紧**（`SmallProjection.md:14`）：
$$\forall\gamma<\eta\ \forall\nu>\eta\ \exists\bar\nu<\eta\ \exists\pi\ (\,\pi:V_{\bar\nu}\to V_\nu\ \text{初等},\ \pi(\gamma)=\gamma\,).$$
(S2) **W 的存在**（`SmallProjection.md:16`，本报告的核心核查对象）：
在 $\delta=\eta^+$ 上存在一个 **η‑完备超滤子** $W$，且包含全部尾段
（等价地 $W\supseteq$ 闭无界滤子）。
(S3) 由此得 $W$ 对 **η 长的交**封闭，重新编号后对 **任意 $\gamma<\delta$ 长的交**封闭
（`SmallProjection.md:16`）。
(S4) 「无 $\delta\to V_{\eta+1}$ 的单射」，以及等价形式
「每个可良序的 $V_{\eta+1}$ 子集都能单射到 $\eta$」（`SmallProjection.md:18`）。
(S5) **§2 的命中表**（`SmallProjection.md:22–26`）：给定 $\langle A_i:i<\eta\rangle$ 非空，
存在以 $V_\eta$ 的子集为定义域的表，值域命中每个 $A_i$。
(S6) **§3 的投影定理**（`SmallProjection.md:38–42`）与三个扩充类（44–50、62）。

### 1.2 外部原文（verbatim，v3 的 LaTeX 源码行号 / 论文页码）

来源：arXiv:2106.05916v3 的 e-print 源 `Revision.tex`（与已发表版同一文字；
已发表版 APAL 175 (2024) 103323 的结论句逐字相同）。

- **几乎超紧／rank Berkeley 定义**（源 348–351、493–495，第 5–6 页）：
  > “A cardinal $\lambda$ is *rank Berkeley* if for all $\alpha<\lambda\leq\beta$, there is an elementary embedding $j:V_\beta\to V_\beta$ with $\alpha<\mathrm{crit}(j)<\lambda$.”
  > “A cardinal $\eta$ is *almost supercompact* if it is $(\gamma,\infty)$-supercompact for all $\gamma<\eta$.”
- **命题 2.1**（源 360–362，第 5 页）：
  > “If $j:V\to V$ is a nontrivial elementary embedding, then $\kappa_\omega(j)$ is rank Berkeley.”
- **引理 2.7**（源 538–542，第 7 页）：
  > “If $\kappa$ is almost supercompact and $\lambda$ is the least rank Berkeley cardinal, then for any ordinal $\nu<\min(\kappa,\lambda)$, the almost supercompactness of $\kappa$ is witnessed by elementary embeddings with critical point greater than $\nu$.”
- **推论 2.18**（源 908–912，第 10 页）：
  > “If $\eta$ is almost supercompact, then every successor cardinal greater than or equal to $\eta$ has cofinality at least $\eta$.”
- **推论 2.22（wellordered collection lemma）**（源 994–1001，第 11 页）：
  > “Suppose $\eta$ is a cardinal that is $(\gamma,\infty)$-supercompact for all regular $\gamma\leq\beta$. Then for any sequence $\langle S_\xi:\xi<\beta\rangle$ of nonempty sets, there is a set $\tau$ such that $\mathrm{scott}^*(\tau)\leq\eta$ and $S_\xi\cap\tau\neq\emptyset$ for all $\xi<\beta$. If $\eta$ is inaccessible, one can find such a $\tau$ with $\mathrm{scott}(\tau)<\eta$.”
- **定理 3.3**（源 1106–1109，第 13 页）：
  > “Suppose $\eta$ is almost supercompact. Then for all ordinals $\delta$ of cofinality at least $\eta$, the closed unbounded filter on $\delta$ is $\eta$-complete.”
- **定理 3.3 的证明**（源 1110–1129）关键句：
  > “Suppose $X\in V_\eta$ and $\langle C_x:x\in X\rangle$ is a sequence of closed unbounded subsets of $\delta$. (...) Since $\mathrm{cf}(\delta)\geq\eta>\theta(X)$, $\alpha_n$ is defined for all $n<\omega$.”
- **定理 3.13**（源 1470–1473，第 16 页）：
  > “If there is a rank Berkeley cardinal, then there is a closed unbounded class of cardinals $\kappa$ such that either $\kappa$ or $\kappa^+$ is measurable.”
- **定理 3.13 的证明**（源 1474–1496，第 16 页）**逐字**：
  > “Let $\lambda$ be the least rank Berkeley cardinal and let $\kappa\geq\lambda$ be an almost
  > supercompact cardinal. Let $F$ be the $\omega$-closed unbounded filter on $\kappa^+$. By
  > Theorem 3.3, $F$ is $\kappa$-complete. **If $\alpha>\kappa$ and $j:V_\alpha\to V_\alpha$ is
  > an elementary embedding with $j(\kappa)=\kappa$ and $\mathrm{crit}(j)<\lambda$, then
  > $j[\kappa^+]$ is $\omega$-closed unbounded and hence $j[\kappa^+]\in F$.** Therefore $F$ is in
  > the normal fine ultrafilter $\mathcal U$ on $P(\kappa^+)$ derived from $j$ using $j[\kappa^+]$.
  > Since $\kappa$ is almost supercompact, Lemma 2.7 and Proposition 2.14 yield a
  > $\kappa_{\mathcal U}^+$-complete fine ultrafilter $\mathcal W$ as in the hypothesis of
  > Theorem 3.12, and so $F$ has an atom, which means that $F$ extends to a $\kappa$-complete
  > ultrafilter. Let $\delta$ be the completeness of $F$. Then $\delta$ is a measurable cardinal
  > and $\kappa\leq\delta\leq\kappa^+$.”

---

## 2　第 1 节逐行核查

记号：行号 `SP:n` 指 `01_主线/SmallProjection.md` 第 n 行。
结论列：**成立** / **条件成立** / **失效**。

| # | SP 行 | 断言 | 结论 | 理由（含引文位置） | 用选择？ |
|---|---|---|---|---|---|
| 2.1 | `SP:7` | 层 $\eta,\eta_n,\delta=\eta^+$、$j(\eta)=\eta$、$j(\delta)=\delta$、$\Theta(V_\eta)=\delta$ 取自 R33 §5 | **条件成立** | 上游构造（`01_主线/WellorderedBounds.md` 第 5 节）。其 $\Theta(V_\eta)=\delta$ 的论证只用定义与 $\Theta(V_{\eta_n})<\eta_{n+1}$：见本报告 2.12。 | 否 |
| 2.2 | `SP:14` | 「按 Goldberg 定义，$\eta$ 本身也 almost supercompact」 | **成立** | 定义在源 493–495：需对每个 $\gamma<\eta$、$\nu>\eta$ 取 $\bar\nu<\eta$ 和 $\pi:V_{\bar\nu}\to V_\nu$ 固定 $\gamma$。取 $n$ 使 $\gamma<\eta_n$；用 $\eta_n$ 的几乎超紧（此时 $\nu>\eta>\eta_n$）得 $\bar\nu<\eta_n<\eta$。**逐点存在，不需要同时选择一列见证**。 | 否 |
| 2.3 | `SP:14` | 「存在不超过 $\lambda$ 的 rank Berkeley 基数」 | **成立** | 命题 2.1：$\kappa_\omega(j)=\lambda$ 是 rank Berkeley（源 360–362）。故其最小者 $\lambda_0\leq\lambda$。下文 2.4 用 $\lambda_0$。 | 否 |
| 2.4 | `SP:16` | 「把定理 3.13 的证明代入 $\eta$，得 $\delta$ 上的 $\eta$-完备超滤子 $W$」 | **归约合并** | 见 §2.4a–§2.4c：证明链需要 $j:V_\alpha\to V_\alpha$，$j(\eta)=\eta$，$\mathrm{crit}(j)<\lambda_0$，**原文没有证明它存在**；项目不能直接从 J↾V_α 得到。 | 否（缺存在性，不是缺选择） |
| 2.5 | `SP:16` | 「先对每个 $\eta_n$ 长的初段取交，再对这些交取可数交，得 $W$ 对 $\eta$ 项的交也封闭」 | **成立** | 证明链见 §2.5。用的是 $\eta$-完备（即 $<\eta$ 交封闭）与 $\omega<\eta$；不需要 AC_ω。 | 否 |
| 2.6 | `SP:16` | 「重新编号可处理任意小于 $\delta$ 的序数长度」 | **成立** | 见 §2.5：对 $\gamma<\delta$ 取一张单射 $\gamma\to\eta$（存在即可，对单个 $\gamma$，不是全局选择），并把序列沿之拉成 $\eta$ 长。 | 否 |
| 2.7 | `SP:16` | 「所有尾段都属于 $W$，故每个 $W$ 成员都无界。由正则性，每个成员的基数都是 $\delta$」 | **成立** | $W$ 扩张闭无界滤子，故含全部尾段；$W$ 成员 $A$ 与每个尾段交，故无界。$\delta$ 正则（见 2.8）且 $A\subseteq\delta$：$A$ 的可数/任意增长枚举有序型 $\mathrm{cf}(\delta)=\delta$，故 $|A|=\delta$。 | 否 |
| 2.8 | `SP:16`（用到的）$\delta$ 正则 | **成立** | 推论 2.18（源 908–912）：$\mathrm{cf}(\eta^+)\geq\eta$。$\mathrm{cf}$ 在 ZF 中是正则基数；若 $\mathrm{cf}(\eta^+)=\eta$ 与 $\eta$ 奇异矛盾；余下的基数是 $\eta^+$，故 $\delta$ 正则。 | 否 |
| 2.9 | `SP:18` | 无 $\delta\to V_{\eta+1}$ 的单射 | **条件成立** | 见 §2.9；依赖 2.4 的 $W$ 与 $\Theta(V_\eta)=\delta$。 | 否 |
| 2.10 | `SP:18` | 每个可良序的 $V_{\eta+1}$ 子集都能单射到 $\eta$ | **条件成立** | 由 2.9：若可良序 $A\subseteq V_{\eta+1}$ 不可单射到 $\eta$，则其序数基数 $\geq\eta^+=\delta$，从而 $\delta$ 嵌入 $A\to V_{\eta+1}$。反向显然：$\delta$ 嵌入 $V_{\eta+1}$ 必违反 2.9。 | 否 |

### 2.4a　定理 3.13 证明的链条（代入 $\kappa=\eta$ 时要逐项对上的条件）

原文证明（源 1474–1496）的每一步对 $\kappa=\eta$、$\delta=\eta^+$ 如下：

1. 取 $\lambda=$ 最小 rank Berkeley，$\kappa\geq\lambda$ 几乎超紧。本项目取 $\kappa=\eta$：
   $\eta>\lambda=\kappa_\omega(j)\geq\lambda_0$，故 $\eta\geq\lambda_0$，且 $\eta$ 几乎超紧（2.2）。**满足**。
2. $F=$「$\kappa^+$ 上的 $\omega$-closed unbounded 滤子」；「By Theorem 3.3, $F$ is $\kappa$-complete」。
   定理 3.3（源 1106–1109）假设 $\mathrm{cf}(\kappa^+)\geq\kappa$；对 $\kappa=\eta$ 由推论 2.18 得
   $\mathrm{cf}(\eta^+)\geq\eta$。**满足**。
   （注：原文由「闭无界滤子 $\kappa$-完备」直接说 $\omega$-闭无界滤子 $F$ 也 $\kappa$-完备，这一步
   原文只用一句带过；同型的 $V_\kappa$-完备基论证对 $\omega$-闭无界集一样工作，可补。此点不影响
   下文的「包含尾段」。）
3. **原文假定**存在 $\alpha>\kappa$ 与初等 $j:V_\alpha\to V_\alpha$，使 $j(\kappa)=\kappa$ 且
   $\mathrm{crit}(j)<\lambda$。然后断言 $j[\kappa^+]$ 是 $\omega$-闭无界，因而 $j[\kappa^+]\in F$，
   从而 $F$ 属于用 $j$ 与 $j[\kappa^+]$ 导出的 $P(\kappa^+)$ 上的正规细超滤子 $\mathcal U$。
   **这一步的存在性原文没有论证**（见 2.4b）。
4. 「Since $\kappa$ is almost supercompact, Lemma 2.7 and Proposition 2.14 yield a
   $\kappa_{\mathcal U}^+$-complete fine ultrafilter $\mathcal W$」。
   $\kappa_{\mathcal U}$ 是 $\mathcal U$ 的完备度；用 Lemma 2.7 需要 $\kappa_{\mathcal U}<\lambda$。
   这就是 $\mathrm{crit}(j)<\lambda$ 的用处。原文未逐字写出 $\kappa_{\mathcal U}$ 与
   $\mathrm{crit}(j)$ 的关系；标准因子分解（$\mathcal U$ 的超幂嵌入因子化到 $j$）给
   $\kappa_{\mathcal U}\leq\mathrm{crit}(j)$，故 $\mathrm{crit}(j)<\lambda$ 推出
   $\kappa_{\mathcal U}<\lambda$，从而搭上 Lemma 2.7 的条件 $\nu<\min(\kappa,\lambda)$。
   本报告只把这一句标为「原文的省略步」，不影响 2.4 的结论（2.4 的问题是 $j$ 的存在）。
5. 定理 3.12 给 $F$ 有原子，$F$ 扩张为 $\kappa$-完备超滤子；接着「Let $\delta$ be the completeness
   of $F$. Then $\delta$ is a measurable cardinal and $\kappa\leq\delta\leq\kappa^+$」。
   对 $\kappa=\eta$：$F$ 的完备度不确定（可能 $=\eta$ 或 $\eta^+$），但**只要 $F$ 被扩张成
   $\eta$-完备超滤子**，取这个扩张作为 $W$ 即够 2.5–2.10 用；不需要原文最后那句结论。
   （原文用最后一句给定理 3.13 的「measurable successor」，那是另一回事项。）

### 2.4b　**关键失效/缺步**：原文让读者无从取得那个 $j$

原文原话（verbatim，源 1481）：
> “If $\alpha>\kappa$ and $j:V_\alpha\to V_\alpha$ is an elementary embedding with
> $j(\kappa)=\kappa$ and $\mathrm{crit}(j)<\lambda$, then (...)”

这是**条件句**，但原文随后的推理（“Therefore $F$ is in the ... ultrafilter $\mathcal U$
derived from $j$ ...”）**必须有一个这样的 $j$ 才能取出 $\mathcal U$**。原文全篇没有给出
此 $j$ 的存在性。核对可得的工具：

- rank Berkeley 的定义（源 348–351）只给：对 $\alpha_0<\lambda\le\beta$ 存在
  $j:V_\beta\to V_\beta$ 初等、$\alpha_0<\mathrm{crit}(j)<\lambda$。
  **它不控制 $j(\kappa)$**；且 $\alpha_0$ 须 $<\lambda$，当 $\kappa\ge\lambda$ 时不能用
  $\alpha_0=\kappa$。
- Lemma 2.7（源 538–552）给的是 $(\gamma,\infty)$-supercompactness 的见证
  $\pi:V_{\bar\nu}\to V_\nu$（**非自嵌入**，$\bar\nu<\kappa$），其临界点可以 $>\nu$；
  它并不给出 $V_\alpha\to V_\alpha$ 的自嵌入。
- 命题 2.1 的证明（源 363–372）用「最小反例 $\alpha$ 对 $\lambda$ 可定义故 $j(\alpha)=\alpha$」；
  那是对 $\kappa_\omega(j)$ 的论证，同样不产生任意 $\kappa$ 的固定嵌入。

因此该行在原文中是一处**未展开的假设**（可视为笔误/约定省略，但不能当已证）。它**不是**
选择公理问题：即便允许选择，rank Berkeley 定义也不会给 $j(\kappa)=\kappa$。

### 2.4c　本项目能提供什么？为什么是「归约」而不是「硬阻塞」

本项目手上有全局 $J$（就记为 $j:V\to V$）：
- $j(\eta)=\eta$（第 33 轮构造：每个 $\eta_n$ 是纯集合定义的最小见证，$j$ 固定其所用参数；
  `SmallProjection.md:7` 已声明 $j(\eta)=\eta$）。
- 取任意 $j$-固定的 $\alpha>\eta$（例如 $\alpha=\sup_m j^m(\eta+1)$，或任一更大的闭点），
  则 $j\restriction V_\alpha:V_\alpha\to V_\alpha$ 是初等自嵌入，且 $\mathrm{crit}=j$ 的 $\kappa_0$。
  于是**唯一缺的条件**是 $\kappa_0<\lambda_0$。

两种情形：
- 若 $\lambda_0=\kappa_\omega(j)=:\lambda$（GS 定理 6.4 表明这是相容的情形），
  则 $\kappa_0<\lambda=\lambda_0$，且 $j(\eta)=\eta$。此时 2.4 的 $j$ 直接取
  $j\restriction V_\alpha$ 即可，**W 的这一步闭合成「可突破」**。
- 若 $\lambda_0<\lambda$：项目文献（`work/ds_NS3_berkeley_hierarchy_gap.md` 转述的 GS 定理 6.3：
  「若最小 rank‑Berkeley $\delta<\lambda$，则 $\delta<\kappa$」）表明
  $\lambda_0<\kappa_0=\mathrm{crit}(j)$，于是 $j\restriction V_\alpha$ **不满足**
  $\mathrm{crit}<\lambda_0$。这时不能直接用全局 $j$ 的限制，且能否另找到
  $j:V_\alpha\to V_\alpha$（$j(\eta)=\eta$，$\mathrm{crit}<\lambda_0$）是一个**新的存在性问题**。

结论：把 $j$ 的存在性写成显式假设（H）：
> **(H)** $\exists\alpha>\eta\ \exists j:V_\alpha\to V_\alpha$ 初等，$j(\eta)=\eta$，
> $\mathrm{crit}(j)<\lambda_0$（$\lambda_0$ 为最小 rank Berkeley）。

则在 ZF(j) 中可完成 2.4 的全部推理。**（H）目前未证**；在 $\lambda_0=\lambda$ 的模型里它由
$J\restriction V_\alpha$ 满足。所以这不是「外部定理被错误套用导致失效」，
而是「原文这一步缺假设；缺的是一个可陈述的存在性假设」。按任务书三选一，判【归约合并】。

> 附带说明：即使只要求「某个 $\kappa$」（而非指定的 $\eta$）使 3.13 成立，原文的这条
> 条件句仍需对每个 $\kappa$ 给 $j$；而项目要的是**指定**的 $\eta$（`SmallProjection.md:16`
> 已明说「单凭定理标题所述的闭无界类不能指定本项目的 $\eta$」），所以不能绕开。
> 另：项目文献记录的 GS 定理 6.1（`work/ds_NS3_berkeley_hierarchy_gap.md` (B4)）给的
> $k:V_\alpha\to V_\alpha$ 只保证 $\mathrm{crit}(k)>\eta'$（$\eta'<\lambda$ 任取）与
> $\kappa_\omega(k)=\lambda$，**不保证 $k(\eta)=\eta$**，故也不能直接拿来补 (H)。

### 2.5　「先 $\eta_n$ 段交、再可数交」与重新编号（逐条验证）

**设定**（`SP:16`）：$W$ 是 $\delta=\eta^+$ 上的 $\eta$-完备超滤子。
Goldberg 的「$\kappa$-complete」意为 $X$-closed 对所有 $X\in\kappa$（源 1040–1045），
即对任意 $\alpha<\eta$ 长的族闭交。

(i) 给定 $\langle A_i:i<\eta\rangle\subseteq W$。对每个 $n<\omega$ 令
$B_n=\bigcap_{i<\eta_n}A_i$。因 $\eta_n<\eta$，且 $W$ 的 $\eta$-完备给 $<\eta$ 交封闭，
$B_n\in W$。又 $\eta=\sup_n\eta_n$ 故 $\bigcap_n B_n=\bigcap_{i<\eta}A_i$。
$\omega<\eta$（$\eta$ 无限），故 $\bigcap_n B_n\in W$。**得到对 $\eta$ 项交封闭**。
这里没有用 AC_ω：$\langle B_n:n<\omega\rangle$ 是**由给定的 ⟨A_i⟩ 用公式**
$B_n=\bigcap_{i<\eta_n}A_i$ 定义的，不需要选任何元素；可数交是 $\eta$-完备（$<\eta$ 交）
的特例，也没有用选择函数。

(ii) 对 $\gamma<\delta=\eta^+$：$\gamma$ 的基数 $<\eta^+$，故存在单射 $e:\gamma\to\eta$
（存在性对这一个 $\gamma$；不需要同时选所有单射）。把 $\langle A_i:i<\gamma\rangle\subseteq W$
沿 $e$ 拉成 $\eta$ 长的族：$\tilde A_\xi=A_i$ 若 $\xi=e(i)$，否则 $=\delta$（或任一 $W$ 成员）。
则 $\bigcap_\xi\tilde A_\xi=\bigcap_{i<\gamma}A_i$。用 (i) 的 $\eta$ 长交封闭得 $\in W$。
**故 $W$ 实际上 $\delta$-完备**（对任意 $<\delta$ 长的交闭）。这也正是 2.9 需要的强度。

(iii) 「由正则性每个成员的基数都是 $\delta$」：$A\in W$，$A\subseteq\delta$。由 2.7，$A$
与每个尾段相交，故无界；$\delta$ 正则基数。令 $f:\delta\to A$ 为 $A$ 的严格递增枚举；因
$A$ 无界，$f$ 共尾，$\mathrm{otp}(A)=\mathrm{cf}(\delta)=\delta$，故得双射 $\delta\to A$。
$A\subseteq\delta$ 给反向单射，$A$ 可良序，$|A|=\delta$。**成立**（只用 $\delta$ 正则；
$\delta$ 正则由 2.8 得到，未假定后继基数正则）。

### 2.9　无 $\delta\to V_{\eta+1}$ 单射（`SP:18`）逐句核对

设 $d:\delta\to\mathcal P(V_\eta)$（$V_{\eta+1}\subseteq\mathcal P(V_\eta)$）。

1. 对每个 $n$，值 $\sigma_n(i):=d(i)\cap V_{\eta_n}$ 落在 $P(V_{\eta_n})\subseteq V_\eta$。
2. 该列「可能的限制」的集合 $R_n=\{\sigma_n(i):i<\delta\}$ 可按首次出现的位置良序；
   其序型 $\theta_n<$ δ：否则得到单射 $\delta\to R_n\subseteq V_\eta$，取逆给出
   $V_\eta$ 子集到 $\delta$ 的部分满射，违 $\Theta(V_\eta)=\delta$（`SP:7`）。
3. $R_n$ 分成 $<\delta$ 个「$\sigma_n(i)=\sigma$」类，覆盖 $\delta$。由 $W$ 的
   $\delta$-完备（2.5(ii)），恰有一个类是 $W$ 成员。记 $C_n\in W$。
4. $\bigcap_{n<\omega}C_n\in W$（$\omega<\delta$，$W$ 对可数交封闭）。在其上
   $\sigma_n(i)$ 对每个 $n$ 恒定；因 $V_\eta=\bigcup_n V_{\eta_n}$（$\eta=\sup_n\eta_n$），
   $d(i)=\bigcup_n\sigma_n(i)$ 为常值，与单射矛盾。
5. 因此不存在 $\delta\to\mathcal P(V_\eta)$ 的单射；$V_{\eta+1}\subseteq\mathcal P(V_\eta)$
   给出「无 $\delta\to V_{\eta+1}$ 单射」。
6. 「每个可良序的 $V_{\eta+1}$ 子集都能单射到 $\eta$」：设 $A\subseteq V_{\eta+1}$ 可良序，
   其序数基数若不 $\le\eta$ 则 $\ge\eta^+=\delta$，于是 $\delta$ 单射入 $A\subseteq V_{\eta+1}$，
   矛盾；所以序数基数 $\le\eta$，有单射 $A\to\eta$。
7. 「此处只需一次处理一个子集」：对每个 $A$ 分别做，不需对族选单射。**成立**。

**注 2.11（小依赖，可补）**：定理 3.3 的证明用了一句「$\eta>\theta(X)$ for $X\in V_\eta$」。
原文未证明；在项目语境下可由 $\Theta(V_{\eta_n})<\eta_{n+1}$ 补：$X\in V_\eta$ 时取 $n$
使 $X\subseteq V_{\eta_n}$；任何 $X$ 上部分函数也是 $V_{\eta_n}$ 上部分函数，故
$\theta(X)\leq\theta(V_{\eta_n})=\Theta(V_{\eta_n})<\eta_{n+1}\leq\eta$。
（注意方向：$X\subseteq Y\Rightarrow\theta(X)\leq\theta(Y)$。）这也侧面说明本节
$\Theta(V_{\eta_n})<\eta_{n+1}$ 的假设并非只用来说 $\Theta(V_\eta)=\delta$。

**注 2.12（$\Theta(V_\eta)=\delta$，`SP:7` 上游）**：给定 $\Theta(V_{\eta_n})<\eta_{n+1}$。
下界：任意 $\alpha<\eta^+$ 单射入 $\eta\subseteq V_\eta$，反转得 $V_\eta$ 的部分满射到 $\alpha$，
故 $\Theta(V_\eta)\ge\eta^+$。上界：若 $p:V_\eta\rightharpoonup\eta^+$ 部分满射，则
$p[V_{\eta_n}]$ 的序型 $<\Theta(V_{\eta_n})<\eta_{n+1}$（否则逆枚举给 $V_{\eta_n}$ 到
$\ge\Theta(V_{\eta_n})$ 的部分满射），于是 $p[V_{\eta_n}]\subseteq\eta_{n+1}$；
故 $p[V_\eta]\subseteq\sup_n\eta_{n+1}=\eta$，与满射到 $\eta^+$ 矛盾。**成立（不用选择）**。

---

## 3　第 2 节逐行核查（两次 Goldberg 推论 2.22）

| # | SP 行 | 断言 | 结论 | 理由 | 用选择？ |
|---|---|---|---|---|---|
| 3.1 | `SP:22` | 目标：给定 $\langle A_i:i<\eta\rangle$ 非空，存在以 $V_\eta$ 子集为定义域的表命中所有 $A_i$ | 待证 | 由 3.2–3.7 完成 | — |
| 3.2 | `SP:24` | 定义 $T_n=$ 所有「定义域 $\subseteq V_{\eta_{n+1}}$、值域 $\subseteq\bigcup_iA_i$、命中每个 $i<\eta_n$ 的 $A_i$」的表 | 成立（定义） | 集合性：$T_n\subseteq\mathcal P(V_{\eta_{n+1}}\times\bigcup A_i)$，是集合 | 否 |
| 3.3 | `SP:24` | $T_n\neq\emptyset$（用推论 2.22：$\eta_{n+1}$ 处理长度 $\eta_n$） | **成立** | 推论 2.22 的假设：$\eta_{n+1}$ 是基数且 $(\gamma,\infty)$-supercompact 对所有正则 $\gamma\leq\eta_n$。由 $\eta_{n+1}$ almost supercompact（对所有 $\gamma<\eta_{n+1}$ 成立）与 $\eta_n<\eta_{n+1}$ 得。取 $\beta=\eta_n$、$S_\xi=A_\xi$（$\xi<\eta_n$），得 $\tau$ 使 $\mathrm{scott}^*(\tau)\leq\eta_{n+1}$ 且 $\tau\cap A_\xi\neq\emptyset$。由 $\mathrm{scott}^*(\tau)\leq\eta_{n+1}$ 取部分满射 $p:V_{\eta_{n+1}}\rightharpoonup\tau$，再限制到 $p^{-1}(\bigcup A_i)$ 上，即得一张表 $\in T_n$。 | 否（存在性陈述逐次实例化，不选序列） |
| 3.4 | `SP:24` | 「$\mathrm{scott}^*(T)\leq\xi$ 的用法是 $T$ 为 $V_\xi$ 的部分满射像」 | **成立** | Goldberg 记号：$|X|\leq^*|Y|$ 表示 $Y$ 有部分满射到 $X$；$\mathrm{scott}^*(X)\leq\xi$ 即 $|X|\leq^*|V_\xi|$（源 559–570 一带）。 | 否 |
| 3.5 | `SP:26` | 第二次用推论 2.22：$\eta_0$ 处理 $\langle T_n:n<\omega\rangle$ | **成立** | 假设：$\eta_0$ 几乎超紧 $\Rightarrow$ 对正则 $\gamma\leq\omega$ 有 $(\gamma,\infty)$-supercompact；每个 $T_n\neq\emptyset$（3.3）。得 $\tau'$ 使 $\mathrm{scott}^*(\tau')\leq\eta_0$ 且 $\tau'\cap T_n\neq\emptyset$（$\forall n$）。 | 否 |
| 3.6 | `SP:26` | 「得到一张定义域 $\subseteq V_{\eta_0}$、值域命中每个 $T_n$ 的表」 | **成立** | 由 $\mathrm{scott}^*(\tau')\leq\eta_0$ 取部分满射 $p':V_{\eta_0}\rightharpoonup\tau'$，把 $v\mapsto p'(v)$ 当「表」；$\tau'\cap T_n\ne\emptyset$ 即表列中某个 $v$ 关上 $T_n$。 | 否 |
| 3.7 | `SP:26` | 编码：若 $v$ 指向表 $t$，用 $(v,x)$ 输出 $t(x)$；$(v,x)\in V_\eta$；删去多余输出 | **成立** | $v\in V_{\eta_0}\subseteq V_\eta$，$x\in\mathrm{dom}(t)\subseteq V_{\eta_{n+1}}\subseteq V_\eta$；$\eta$ 极限，序对秩 $<\eta$，故 $(v,x)\in V_\eta$、$(v,x)$ 的集合 $\subseteq V_\eta$。「删去多余输出」是再用一次分离，属于定义域限制，不是选择。 | 否 |
| 3.8 | `SP:26` | 「两次命中足够，不需要一条同时选择各 $t_n$ 的序列」 | **成立** | 最终表用**全体** $v$（其 $t=p'(v)$）的 $(v,x)$ 定义：不需对每个 $i$ 或 $n$ 选 $t_n$，也不需选 $x$。对给定 $i$，取 $n$ 使 $i<\eta_n$；$\tau'\cap T_n\ne\emptyset$ 给某个 $v$ 与某个 $x$ 的存在，但最终表把这些全包含在定义域中。 | 否 |

**对 §2 的「可数选择」专项回答**（任务问题 2）：
- 「$T_n$ 的选取」：不是选取，而是**定义**（$T_n$ 是全体表的集合，由分离得到），
  所以 $n\mapsto T_n$ 由公式给出，无需 AC。
- 「$v$ 指向一张表 $t$」：$v$ 与 $t$ 的关系只来自**一次**部分满射 $p'$（对 $\tau'$ 存在，取一次），
  不需要逐 $n$ 选 $t_n$。
- 「是否需要选择一列 $t_n$ 或代表」：不需要。两次命中分别给 $\tau$（对每个 $n$ 的存在性）
  与 $\tau'$（对 $\langle T_n\rangle$ 的命中）；最后用 $\tau'$ 里的所有表，不取子列。
- **结论：§2 完全避开了 AC_ω。** 唯一的「选」是对一个给定 $\tau'$ 取一次部分满射 $p'$、
  对给定 $\gamma$ 取一张单射等单次存在实例化，属 ZF 允许的推理。

---

## 4　第 3 节逐行核查（投影定理）

| # | SP 行 | 断言 | 结论 | 理由 | 用选择？ |
|---|---|---|---|---|---|
| 4.1 | `SP:30–34` | $U=\{A\subseteq\gamma:\xi\in j(A)\}$ 是 $\gamma$ 上超滤子 | **成立** | $j(A)\subseteq j(\gamma)$，$\xi<j(\gamma)$，故 $A$ 与 $\gamma\setminus A$ 恰有一个在 $U$；$\gamma\in U$、$\varnothing\notin U$（因 $\xi\in j(\gamma)$）。 | 否 |
| 4.2 | `SP:36` | $U$ 可数完备（用 $j$ 固定 $\omega$ 且逐点固定自然数） | **成立** | 若 $\langle A_n:n<\omega\rangle\subseteq U$，则 $\xi\in j(A_n)$ 对所有 $n$；$j(\omega)=\omega$、$j(n)=n$，故 $j(\langle A_n\rangle)(n)=j(A_n)$，于是 $\xi\in\bigcap_n j(A_n)=j(\bigcap_nA_n)$，得 $\bigcap_nA_n\in U$。只用 $j$ 对纯集合公式的初等性；无需 Los。 | 否 |
| 4.3 | `SP:36` | $f=_U g$ 当且仅当 $j(f)(\xi)=j(g)(\xi)$（两张**给定**函数） | **成立** | $f=_Ug\iff \{i<\gamma:f(i)=g(i)\}\in U\iff \xi\in j(\{i<\gamma:f(i)=g(i)\})=\{i<j(\gamma):j(f)(i)=j(g)(i)\}\iff j(f)(\xi)=j(g)(\xi)$。该等式是纯集合公式的初等性实例。 | 否 |
| 4.4 | `SP:36` | 「没有使用无选择超积的一般初等性」 | **成立** | 只对给定 $f,g$ 比较；不构造 $V^I/U$、不用 Los。 | 否 |
| 4.5 | `SP:38–42` | 定理陈述：$\exists 0<\mu<\eta$ 与 $\pi:\gamma\to\mu$，使每个 $f:\gamma\to\eta$ 有 $a:\mu\to\eta$ 使 $f=_Ua\circ\pi$ | 条件成立 | 下述 4.6–4.13 完成证明；用 $\mu=\eta_n$，需 $n$ 由 4.9 选出。 | 否 |
| 4.6 | `SP:52` | 定义 $A_b$（$b<\eta$）：若 $\exists f:\gamma\to\eta$ 使 $j(f)(\xi)=b$，则 $A_b=\{f:j(f)(\xi)=b\}$；否则 $A_b=\{\text{常零函数}\}$ | 成立 | 这些 $A_b$ 非空；族 $\langle A_b:b<\eta\rangle$ 由含 $j$ 的分离/替代形成（ZF(j) 允许），亦可用集合参数 $j\restriction {}^\gamma\eta$ 统一形成。 | 否 |
| 4.7 | `SP:52` | 第 2 节给表 $\langle f_x:x\in L\rangle$，$L\subseteq V_\eta$，命中每个 $A_b$ | **成立（条件于 §2）** | §2 取 $\langle A_b:b<\eta\rangle$（长 $\eta$，非空），给表 $L\subseteq V_\eta$ 命中所有 $A_b$。删去不命中者。 | 否 |
| 4.8 | `SP:55` | $q(i)=\{\langle x,f_x(i)\rangle:x\in L\}\in V_{\eta+1}$ | **成立** | $x\in L\subseteq V_\eta$，$f_x(i)\in\eta$；$\eta$ 极限，序对 $\langle x,f_x(i)\rangle\in V_\eta$，故 $q(i)\subseteq V_\eta$，$q(i)\in V_{\eta+1}$。 | 否 |
| 4.9 | `SP:58` | $q$ 的值域可良序，由第 1 节取单射 $e:\mathrm{ran}(q)\to\eta$ | **条件成立（用 2.10）** | $\mathrm{ran}(q)$ 是 $\gamma$ 的像，故可良序；$\subseteq V_{\eta+1}$；由 2.10（依赖 2.4 的 $W$）得单射 $e$。对这一个 $q$ 取一次 $e$。 | 否 |
| 4.10 | `SP:58` | 存在 $\mu=\eta_n$ 使 $B=\{i:e(q(i))<\mu\}\in U$ | **成立** | 令 $B_n=\{i:e(q(i))<\eta_n\}$，$\bigcup_nB_n=\gamma\in U$（因 $e(q(i))<\eta=\sup\eta_n$）。若全 $B_n\notin U$，则 $\gamma\setminus B_n\in U$，可数完备给 $\bigcap_n(\gamma\setminus B_n)=\varnothing\in U$，矛盾。故某 $B_n\in U$；取 $\mu=\eta_n$。 | 否（用 4.2） |
| 4.11 | `SP:58` | 定义 $\pi(i)=e(q(i))$ 于 $B$，其余填 $0$（$\pi:\gamma\to\mu$） | 成立 | $\mu=\eta_n>0$（几乎超紧基数是极限基数）；$B$ 上值 $<\mu$，别处 $0<\mu$。 | 否 |
| 4.12 | `SP:60` | 对给定 $f:\gamma\to\eta$：$b=j(f)(\xi)<\eta$；命中得 $x$ 使 $f_x=_Uf$；解码 $\pi(i)$ 后求值，在 $B$ 上得 $f_x(i)$，于是 (1) | **成立** | $b<\eta$，$A_b$ 由 4.6 定义；表命中 $A_b$ 给 $f_x$ 使 $j(f_x)(\xi)=b=j(f)(\xi)$，由 4.3 $f_x=_Uf$。定义 $a(u)$：若 $u=e(q(i))\in\mathrm{ran}(e\circ q)$ 取 $a(u)=f_x(i)$（**良定**：$e$ 单射 $\Rightarrow q(i)$ 由 $u$ 唯一；$q(i)$ 含唯一 $\langle x,f_x(i)\rangle$），否则 $0$。则 $B$ 上 $a(\pi(i))=f_x(i)$，故 $f=_Ua\circ\pi$。 | 否（$a$ 的定义用 $e^{-1}$，不需要选 $i$：$e$ 单射） |
| 4.13 | `SP:62` | 三类：$f:\gamma\to\delta$；$f$ 的值域可单射进 $V_{\eta+1}$；在某 $U$ 成员上值域可单射进 $V_{\eta+1}$；且「同一个 $\pi$」；$a$ 取值可限于原 $f$ 的值域 | **条件成立（用 §1 与 2.10）** | (i) $f:\gamma\to\delta$：取 $b<\delta$ 使 $j(f)(\xi)<j(b)$（$j(f)(\xi)<\delta=j(\delta)$，取 $b$ 在它与 $\delta$ 之间）；则 $C=\{i:f(i)<b\}\in U$。取单射 $e_b:b\to\eta$（存在：$b<\eta^+$）。令 $g(i)=e_b(f(i))$ 于 $C$、别处 $0$；由 (4.5) 得 $a$ 使 $g=_Ua\circ\pi$；在 $C$ 上解码 $e_b^{-1}$ 得 $f=_Ua'\circ\pi$。(ii) 值域可单射 $V_{\eta+1}$：$\mathrm{ran}(f)$ 是序数 $\gamma$ 的像，可良序；由 2.10 取单射 $\mathrm{ran}(f)\to\eta$（先经给定单射进 $V_{\eta+1}$ 的像，再用 2.10），编码成 $g$，用 $\pi$ 解码。(iii) 在某 $C\in U$ 上可单射 $V_{\eta+1}$：同上在 $C$ 上做，例外处填固定值再解码。均只对给定 $f$ 选一次 $b$、$e_b$；**不需要对族同时选**。 | 否 |
| 4.14 | `SP:64` | 「借鉴 Goldberg 引理 8.1(1) 的证明；原文处理 rank reflecting；本篇没有假设 $\eta$ rank reflecting，也没有使用该引理第二部分的因子超滤子」 | 说明成立 | 只是方法来源说明，不作为证明前提；我未逐字复核 2201.11557 引理 8.1(1)，但正文不使用它（本节的证明是自足的）。 | 否 |

**对第 3 节的可数完备/等价/编码/取 $B$ 的专项回答**（任务问题 3）：
- $U$ 可数完备：用 $j(\omega)=\omega$、$j(n)=n$ 与初等性，成立（4.2），无选择。
- $f=_Ug\leftrightarrow j(f)(\xi)=j(g)(\xi)$：成立（4.3），只用对两给定函数的初等性。
- $q(i)\in V_{\eta+1}$：成立（4.8）。
- $e:\mathrm{ran}(q)\to\eta$ 的存在：经 §1 的「每个可良序 $V_{\eta+1}$ 子集单射到 $\eta$」，
  而后者依赖 2.4 的 $W$；**不用 AC**（对该单个良序集取单射只需一次存在实例化）。
- $\mu=\eta_n$ 的 $B\in U$：由 $U$ 可数完备（4.10），**不用 AC**。

---

## 5　隐藏选择公理 / 正则性 / I1 校准自检

### 5.1 逐项寻找隐藏选择

1. **$\eta_n$ 序列与 $n\mapsto\eta_n$**：第 33 轮固定构造（最小见证），不是选择；
   `SP:7` 只引用。
2. **几乎超紧的见证 $\pi$**：2.2 的论证是「$\forall\gamma<\eta\forall\nu>\eta\exists\cdots$」的逐点
   存在；为证明「$\eta$ 几乎超紧」不需要把这些 $\pi$ 选成函数。
3. **§2 第一次命中**：对每个 $n$ 得 $\exists\tau$；没有把这些 $\tau$ 选成序列——
   $T_n$ 本身是**全体**表的集合，不依赖选出的 $\tau$。
4. **§2 第二次命中**：$\tau'$ 由 Cor 2.22 的存在性得；取一次部分满射 $p'$（存在）。
   不做「对每个 $n$ 选 $t_n$」。
5. **§3 的 $e$**：对 $\mathrm{ran}(q)$ 这一个良序集取一次单射（存在）。
6. **§3 的 $B$**：可数完备给「$\exists n$」，取最小这样的 $n$（序数良序）。
7. **$a$ 的定义**：用 $e$ 的单射性做 $e^{-1}$，不需要选择 $i$。
8. **单射 $\gamma\to\eta$**（2.6 对 $\gamma<\delta$）：对给定的 $\gamma$ 存在；不选族。
9. **没有用 AC_ω**：所有可数操作要么是给定序列的公式化交集（2.5），要么是
   可数完备（4.2、4.10），要么是 $\omega<\eta$ 下 $\eta$-完备的特例。
10. **唯一真缺口**：2.4 的 $j$ 存在性。它**不是**选择公理问题（即使给 AC 也不由
    rank Berkeley 定义给出）；它是原文漏写的假设。

### 5.2 正则性/不可达性检查

- 3.13 的证明**不假设** $\eta$ 正则：它用 $\mathrm{cf}(\kappa^+)\geq\kappa$（来自 Cor 2.18）
  把 Theorem 3.3 用上。$\eta$ 奇异（$\mathrm{cf}(\eta)=\omega$）不影响。
- 3.13 的证明**不假设** $\eta$ 不可达：Theorem 3.3 不需要；Cor 2.22 的「inaccessible」
  附加结论未被使用（§2 只用 $\mathrm{scott}^*\le\eta$ 的那一半）。
- 「$\delta=\eta^+$ 正则」不是额外假设：由 Cor 2.18 + $\mathrm{cf}$ 正则 + $\eta$ 奇异推出（2.8）。
- 「每个 $W$ 成员基数 $\delta$」只用到 $\delta$ 正则（2.7），没有用 AC。
- **25 轮/33 轮用到的 $\Theta(V_\eta)=\delta$** 只用到 $\Theta(V_{\eta_n})<\eta_{n+1}$ 与
  $\Theta$ 定义；无 AC（见 2.12）。

### 5.3 I1 校准自检（对判「可突破」的部分）

- 本报告判「可突破」的步骤全部是**条件性推导**（从 ZF(j)+指定层+（若需要）$W$
  推出集合论命题），不产生「$\mathsf{ZF}(j)$ 不一致」或「I1 不一致」的断言；
  因而不能与 I1（$j:V_{\lambda+1}\to V_{\lambda+1}$）的已知模型冲突——I1 中本来就没有
  全局 $j:V\to V$，也没有本项目由 Reinhardt 假设造出的几乎超紧基数无界链
  （`WellorderedBounds.md:99–102` 用的是 Mohammd 4.3–4.5）。故不存在把 I1 当反例的情形。
- 对 2.4 的 $j$ 存在性：若在 I1 的某个标准模型上把 $\eta$ 解释成相应 $\kappa_\omega$ 上界，
  「$\exists j:V_\alpha\to V_\alpha$ 固定 $\eta$，$\mathrm{crit}<\lambda_0$」也不由 I1
  的公理直接给出；I1 不是此缺口的反例，也不是其证明。无 I1 障碍。
- 反向检查：若把「否定」当结论（例如断言「$\exists j$ 不存在」），也可能与 $\lambda_0=\lambda$
  的相容模型（GS 6.4）冲突——因此本报告**不**断言不存在，只把它列为未证假设。

---

## 6　影响范围（若 2.4 的 $j$ 存在性不补）

- **第 35 轮直接依赖**：
  - `SmallProjection.md` §1 的 $W$ 及 2.9（无 $\delta\to V_{\eta+1}$ 单射）、2.10；
  - `SmallProjection.md` §3 的 4.9 ($e$) 以及整条投影定理（4.5）——`SP:58` 的 $e$ 依赖 2.10；
  - `EventualClosure.md` 用 `SmallProjection` 式 (2)（`04…` 行 16）；
  - `LocalClubCodes.md`、`UnboundedPatterns.md`（§4，`UnboundedPatterns.md:83` 用
    「一张单射 $\alpha\to\eta$」）、`FixedGaps.md`、`ExactPatterns.md`、`BlockSpectrum.md`；
  - `CofinalTables.md:36`「由于 $\delta$ 不能单射进 $V_{\eta+1}$，它们的序型小于 $\delta$」；
  - `TraceReflection.md:108`（同型）、`:155`（小投影定理）；
  - `Round35Summary.md:23`（第 2 节第 1 步）、`:54`（外部输入）；`Round36Summary.md:9`
    （$\delta$ 完备超滤子与 $V_{\eta+1}$ 中可良序子集基数界）；`Round37…` 的 `ReflectedBounds.md:39`
    （引 命题 2.1 与 小投影第 1 节）。
- **若该步挂起，上述条目只能作为「（H）成立下的条件结论」**；其余已严格成立的部分
  （§2、§3 中不依赖 $W$ 的代数部分、$\Theta(V_\eta)=\delta$ 的推导、2.2、2.8）不受影响。
- 从**逻辑强度**看：2.4 的缺口可以写成一条明确的 $\Sigma$ 型存在假设 (H)，不是与
  「核心墙」（共同见证/低支撑覆盖）等价的命题；目前项目也没有证据 (H) 与既有封闭路线
  中的某一条等强。故本报告把它归入「归约合并」，而不是并入某个已知墙。

---

## 7　建议的修正/表述

1. 在 `SmallProjection.md:16`「文献使用范围」处加一段显式假设：(H) 如上。把
   「代入 $\eta$，得到 $\delta$ 上的 $\eta$-完备超滤子 $W$」改为
   「在 (H) 下，按 Goldberg 定理 3.13 的证明得到 …」。并说明 (H) 在 $\lambda_0=\lambda$
   时由 $J\restriction V_\alpha$（$\alpha$ 为 $J$-固定点 $>\eta$）满足，在 $\lambda_0<\lambda$
   时需另证（GS 6.3 使 $J\restriction V_\alpha$ 不满足 $\mathrm{crit}<\lambda_0$）。
2. Theorem 3.3 的引用在 `SP:16` 略显省略：原文由 3.3 直接给 $\omega$-闭无界滤子
   $\kappa$-完备；建议补一句「同型 $V_\kappa$-完备基论证对 $\omega$-闭无界集也成立」，
   或把「By Theorem 3.3, $F$ is $\kappa$-complete」读作原文的外部陈述（引用原文即可）。
3. 可补一处小注：原文 3.3 用的「$\theta(X)<\eta$ for $X\in V_\eta$」在项目语境下由
   $\Theta(V_{\eta_n})<\eta_{n+1}$ 给出（见本报告 2.11）。
4. 第 2 节、第 3 节无需改：它们严格成立且无 AC_ω；第 3 节应标明「$e$ 的存在依赖第 1 节
   的良序子集界（即依赖 $W$）」。

---

## 8　核查结论表（速览）

| 步骤 | 位置 | 结论 | 关键理由 | 引文 |
|---|---|---|---|---|
| η almost supercompact | SP:14 | 成立 | 逐点取 η_n 见证 | 2106 源 493–495 |
| λ₀≤λ、存在 rank Berkeley | SP:14 | 成立 | 命题 2.1（κ_ω(j) rank Berkeley） | 源 360–362 |
| 定理 3.13 证明代入 η 得 W | SP:16 | **归约合并** | 缺 j:V_α→V_α，j(η)=η，crit<λ₀（原文 1481 是条件句） | 源 1474–1496 |
| cf(η⁺)≥η、δ 正则 | SP:16（用 2.8） | 成立 | 推论 2.18 + cf 正则 + η 奇异 | 源 908–912 |
| W 对 η 长交封闭 | SP:16 | 成立 | η-完备 + η_n 共尾 + ω<η | 定义源 1040–1045 |
| 重新编号到 <δ 长 | SP:16 | 成立 | γ<η⁺ 单射 γ→η | — |
| 尾段∈W、成员基数 δ | SP:16 | 成立 | δ 正则、A 无界 | — |
| 无 δ→V_{η+1} 单射 | SP:18 | 条件成立（用 W+Θ） | 双列 + 计数完备 + Θ(V_η)=δ | — |
| 良序 V_{η+1} 子集→η | SP:18 | 条件成立 | 同上 | — |
| T_n≠∅ | SP:24 | 成立 | 推论 2.22，η_{n+1} 处理 η_n | 源 994–1001 |
| ⟨T_n⟩ 命中 | SP:26 | 成立 | 推论 2.22，η_0 处理 ω | 同上 |
| 编码 (v,x) | SP:26 | 成立 | η 极限 | — |
| 无 AC_ω | SP:22–26 | 成立 | 无序列选择；T_n 是定义而非选取 | — |
| U 可数完备 | SP:36 | 成立 | j(ω)=ω、j(n)=n | — |
| f=_Ug ↔ j(f)(ξ)=j(g)(ξ) | SP:36 | 成立 | 对所有给定函数的初等性 | — |
| q(i)∈V_{η+1} | SP:55 | 成立 | 序对秩 <η | — |
| e:ran(q)→η | SP:58 | 条件成立（用 2.10） | §1 良序子集界 | — |
| μ=η_n，B∈U | SP:58 | 成立 | U 可数完备 | — |
| π 与 a 的解码 | SP:58–60 | 成立 | e 单射保证 a 良定 | — |
| 三类扩充 | SP:62 | 条件成立 | §1 编码 + 同一 π | — |

---

**最终三选一**：对 `SmallProjection.md` 第 1–3 节整体，**归约合并**；
细分：§2 = **可突破**，§3（条件于 §1）= 成立，§1 除 3.13 代入步外 = 成立/可补，
§1 的 3.13 代入步 = **归约合并**（缺假设 (H)）。

*本文件只写 `work/ds_B5_small_projection.md`；未修改任何 canonical 文件；不写 Lean。*
