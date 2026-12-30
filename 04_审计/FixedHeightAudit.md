> **第十四轮勘误（2026-12-27）｜第十三轮结论已撤回，正文保留作历史记录**
>
> 本篇第 1–5 节关于“$Q_i$ 只保证固定 $\delta$ 以下序数”“$Q_i(\alpha)=j^{i+1}(\alpha)$”以及由此推出的高度固定性缺口，已被第十四轮复核撤回。错误来自把
> $$Q_i=j^i(j\restriction V_\Gamma)$$
> 误读为 $j^{i+1}\restriction V_\Gamma$。正确读法是令 $F=j\restriction V_\Gamma$，取值迭代 $Q_i=j^i(F)$。于是
> $$Q_i(j^i(x))=j^{i+1}(x),\qquad \operatorname{crit}(Q_i)=j^i(\kappa).$$
> 令 $s=\langle Q_i:i<\omega\rangle$，由 $j(s)$ 为 $s$ 的尾序列和最小反例论证，得到对每个 $\alpha<\Gamma$ 存在 $N$ 使所有 $i\ge N$ 满足 $Q_i(\alpha)=\alpha$。因此原第十三轮的“$Q_i$ 固定性缺口”不成立。
>
> 第十三轮的审计文本不删除，以保留审计过程。请以项目第十四轮简报和 `work/01_Qi_audit.md` 为当前结论依据。

> **第三十二轮补记。** 第三轮定义的最小无界高度 `h` 由 `δ` 和纯集合语言中的合格图谓词唯一确定，因此 `j(h)=h`。正文中“尚需另证 `j(h)=h`”的历史表述不再作为当前缺口。把 `h` 替换成任意更高固定点时的共同限制问题仍然独立存在，见正文第 6 节和 [第三十二轮核查](../work/33_height_definability_check.md)。

# 高度 $h$ 的固定性审计

[项目索引](../README.md) · [两图递归](../01_主线/AdaptiveCover.md) · [有限测试](../01_主线/TestChain.md) · [Reinhardt 桥接](ReinhardtBridge.md)

本篇记录一个具体的证明缺口。它影响第三轮的见证存在、可移动性引理以及后续固定参数计数。

## 1　高次限制的实际作用

设
$$
j:V\to V,\qquad \kappa=\operatorname{crit}(j),\qquad
\kappa_i=j^i(\kappa),\qquad
\delta=\sup_{i<\omega}\kappa_i .
$$
取 $j$ 的固定点 $\Gamma$，并令
$$
Q_i=j^i(j\restriction V_\Gamma).
$$
在 $V_\Gamma$ 内，$Q_i$ 的作用就是 $j^{i+1}$ 的限制。因此对任意 $\alpha<\Gamma$，
$$
Q_i(\alpha)=j^{i+1}(\alpha).
$$
特别地，如果 $\alpha>\delta$，临界点序列趋近 $\delta$ 并不能推出 $Q_i(\alpha)=\alpha$。

对 $\alpha<\delta$，确实存在 $m$ 使 $\alpha<\kappa_m$，所以所有 $i\ge m$ 都固定 $\alpha$。这个结论不能延伸到 $\alpha\ge\delta$。

## 2　项目中使用的句子

[第二轮](../01_主线/TestChain.md)第 5 节写道，选取 $\Gamma>h+\omega$ 后，“充分晚的 $Q_i$ 固定 $h$”，并由此得到每个 $h$ 以下序数最终固定。可是第三轮的高度满足
$$
h>\delta.
$$
除非另外证明 $j(h)=h$，否则
$$
Q_i(h)=j^{i+1}(h)
$$
没有理由等于 $h$。同样，若 $\alpha\in[\delta,h)$ 不是 $j$ 的固定点，则 $Q_i(\alpha)$ 不会因 $i$ 足够大而稳定为 $\alpha$。

这不是文字层面的细节。下面的步骤都使用了该断言。

* 用每个 $E_n$ 包含一个 $Q_i$ 的不动点尾交来证明有限测试非空。
* 在[第三轮 §3](../01_主线/AdaptiveCover.md)中固定 $h$、低秩关系和给定有限参数。
* 在[第五轮](../01_主线/FixedRanks.md)以及后续计数中，要求一张图逐点固定 $V_h$ 中的输入。
* 在[第十二轮](../02_覆盖与正规理想分支/UniversalTrace.md)中对所有 $V_h$ 截段和低参数同时取共同固定图。

## 3　可修复的部分

若把高度改为一个满足 $j(h)=h$ 的固定点，则 $Q_i(h)=h$。并且对每个 $\alpha<h$，只要 $\alpha<\delta$ 就最终固定。要得到“所有 $\alpha<h$ 最终固定”，还需
$$
h\le\delta
\quad\text{或}\quad
[\delta,h)\subseteq\operatorname{Fix}(j),
$$
而第三轮要求 $h>\delta$，所以后一条件必须单独证明。

另一种修复是为每个要固定的 $\alpha$ 选择一个高处自嵌入，其临界点大于 $\alpha$。现有 Reinhardt 嵌入只直接给出临界点 $\kappa_i<\delta$ 的高次限制，没有给出临界点任意高的嵌入。

还可以把每一步只需要固定的参数限制在 $V_\delta$，但当前递归必须固定 $h$、反射高度、秩图和一部分 $V_h$ 输入，不能直接这样改写。

## 4　对当前结论的影响

在修复前，以下结论不能作为 Reinhardt 下已完成的推导。

1. [TestChain.md](../01_主线/TestChain.md)第 5 节中“每个有限初段都有见证”的证明。
2. [AdaptiveCover.md](../01_主线/AdaptiveCover.md)第 3 节的可移动性引理。
3. [FixedRanks.md](../01_主线/FixedRanks.md)、[CofinalityMerge.md](../02_覆盖与正规理想分支/CofinalityMerge.md)和[UniversalTrace.md](../02_覆盖与正规理想分支/UniversalTrace.md)中依赖逐点固定 $V_h$ 输入的计数。

[第三轮](../01_主线/AdaptiveCover.md)关于合格图的最小无界高度本身仍可能成立，但它不能替代“同一高次限制最终固定 $h$”这一步。

## 5　下一步

当前最直接的两条路线是：

* 证明第三轮选出的 $h$ 可以同时取为 $j$ 的固定点，并重新检查最小无界高度论证；
* 重新设计见证非空和计数，使每张图只需固定低于 $\delta$ 的参数，并明确处理 $[\delta,h)$ 中可能被移动的输入。

在此缺口解决以前，继续加强正规理想分支只会叠加在未建立的共同固定图之上。

## 6　把 $h$ 换成更高固定点也不是自动修复

若“像高无界”按任意高源域的强形式定义，则它可能向上继承：若某个 $h$ 被送到任意高处，较大的 $\beta$ 也可由同一张图送到更高处。即使如此，不能直接把 $h$ 换成 $j$ 的固定点 $\beta$。

共同限制的证明使用了最小性，先得到每张见证图在 $V_h$ 上的像仍落在 $V_h$：
$$
q\restriction V_h:V_h\longrightarrow V_h .
$$
若换成较大的 $\beta$，最小性不再可用，见证图可能把某个 $\alpha<\beta$ 送到 $\beta$ 以上。于是所有限制不再属于一个固定的函数集合，替代不能直接选出一个在无界多个目标处重复的共同限制。

所以“先找无界高度，再取其上方的 $j$ 固定点”还缺一个新的共同限制引理。
