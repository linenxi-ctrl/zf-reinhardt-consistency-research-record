> **第十四轮勘误（2026-12-27）｜历史审计结论已撤回**
>
> 本篇第 2 节把 $Q_i(\alpha)$ 写成 $j^{i+1}(\alpha)$，并据此认为 $h$ 以上的固定性没有证明。这一公式错误，相关“关键限制”结论已撤回。正确读法为 $Q_i=j^i(F)$，其中 $F=j\restriction V_\Gamma$，并满足 $Q_i(j^i(x))=j^{i+1}(x)$。对序列 $\langle Q_i:i<\omega\rangle$ 应用尾序列最小反例论证，可得所有 $\alpha<\Gamma$ 最终被 $Q_i$ 固定。正文保留为第十三轮历史记录。

> **第三十二轮补记。** 按第三轮的实际定义，最小无界高度 `h` 是 `δ`-参数的纯集合语言唯一最小见证，所以 `j(h)=h`。这只修正高度参数的历史表述，不自动提供对 `V_h` 全部集合输入的固定性，也不解决共同限制和集合级打包问题。

# Reinhardt 嵌入与项目中局部自嵌入的关系

[项目索引](../README.md) · [原始递归](../01_主线/AdaptiveCover.md) · [有限测试](../01_主线/TestChain.md) · [高度审计](FixedHeightAudit.md)

本篇审计从一个 Reinhardt 类嵌入得到项目所需局部自嵌入的步骤。固定点高度确实提供高处自嵌入，但当前证明还不能把它们用作“最终固定 $h$ 以下全部序数”的图。

## 1　固定点高度

设
$$
j:V\longrightarrow V,\qquad \kappa=\operatorname{crit}(j).
$$
对任意 $a\ge\kappa$，令
$$
\lambda_a=\sup_{n<\omega}j^n(a).
$$
则
$$
j(\lambda_a)=\lambda_a,
$$
所以 $j\restriction V_{\lambda_a}$ 是集合大小的初等自嵌入，临界点为 $\kappa$。固定点高度在序数中无界。这足以说明 Reinhardt 假设能产生任意高的某些自嵌入。

## 2　关键限制

令
$$
\kappa_i=j^i(\kappa),\qquad
\delta=\sup_{i<\omega}\kappa_i,
$$
并取固定点 $\Gamma$。项目使用
$$
Q_i=j^i(j\restriction V_\Gamma).
$$
对 $\alpha<\Gamma$，
$$
Q_i(\alpha)=j^{i+1}(\alpha).
$$
因此 $Q_i$ 最终固定每个 $\alpha<\delta$，但对 $\alpha>\delta$ 没有这个结论。特别是第三轮选出的高度满足 $h>\delta$，所以
$$
Q_i(h)=j^{i+1}(h)
$$
只有在额外知道 $j(h)=h$ 时才等于 $h$。

项目现有文本在[TestChain.md](../01_主线/TestChain.md)第 5 节写成了“充分晚的 $Q_i$ 固定 $h$”，这一步目前没有证明。[高度审计](FixedHeightAudit.md)详细列出了受影响的地方。

## 3　两图构造目前能得到什么

[AdaptiveCover.md](../01_主线/AdaptiveCover.md)把合格图定义为固定 $\delta$、临界点小于 $\delta$ 的高秩段自嵌入，并用最小无界高度构造共同限制。若能证明所需合格图类的共同限制和见证非空，这一部分本身不要求 Berkeley 假设。

但是第三轮随后需要用高次限制 $Q_i$ 同时固定 $h$、反射高度和 $V_h$ 内的低参数，以证明有限测试非空及可移动性引理。由于 $h>\delta$，这个固定步骤不能从临界点趋近 $\delta$ 自动推出。

所以当前两图递归的正确状态是：

$$
\text{Reinhardt 固定点高度}
\Longrightarrow
\text{任意高处的部分自嵌入来源},
$$

而

$$
\text{部分自嵌入来源}
\Longrightarrow
\text{共同固定 }h\text{ 以下全部所需数据}
$$

仍需补证。

## 4　可能的修复

有三种明确方向。

1. 在最小无界高度构造中额外证明选出的 $h$ 是 $j$ 的固定点，并检查这是否和“像高无界”同时成立。
2. 只让测试使用 $V_\delta$ 中的参数，并重写递归，使不再需要固定 $[\delta,h)$ 的序数。
3. 证明存在临界点大于任意给定 $\alpha<h$ 的其他集合大小自嵌入。单个 Reinhardt 嵌入及其有限次迭代目前只直接给出临界点 $\kappa_i<\delta$，不能直接提供这一点。

在上述修复前，正规理想分支和统一覆盖分支都应标注为条件推导。
