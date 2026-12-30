# 无界分支中的读数层与同一批索引的同时排除

[有界性判据](BoundedCuts.md) · [首次缺失序号](RegularCuts.md) · [成功索引](SuccessIndices.md)

在项目的 $\mathsf{ZF}(j)$ 下，固定 $M=\mathrm{HOD}$、[全序读数](OrderedReadings.md)及同一对图。取 $M$ 中的单射 $q:\sigma\to P$，记 $R(t)=r(q(t))$。从前篇沿用
$$
B_\xi=R(i_\xi),\qquad
X_\xi=\{t<\sigma:R(t)>B_\xi\},\qquad
L_\xi=\{t<\sigma:R(t)=B_\xi\}.
$$
$B_\xi$ 严格下降且共初，$L_\xi$ 的最小元素为 $i_\xi$。不同的 $L_\xi$ 两两不交。以下把 $\sigma$ 中在 $M$ 内大小等于 $\sigma$ 的 HOD 子集称为大集。“最终”总指 $\nu$ 中有界初段之后，界可依赖所说的固定表或集合。

## 1　保留一个给定读数的编码

记 $\pi:\sigma^2\to\sigma$ 为按最大坐标再按字典序排列的序数配对。它在 $M$ 中为双射，且 $\pi(s,t)\ge s,t$。若 $e:\sigma\to\sigma$ 是任意固定 OD 单射，则在充分晚的所有 $\xi$，同时对所有 $t\in L_\xi$ 和 $s\in X_\xi$ 有
$$
\boxed{\quad e(\pi(s,t))\in L_\xi.\quad} \tag{1}
$$

证明。用 $q$ 将序号运算翻译为秩运算。对 $(s,t)\mapsto e(\pi(s,t))$ 和由其输出取回第二分量的部分逆运算，分别用[全序读数式 (3)](OrderedReadings.md)取界 $D_0,D_1$。若 $B_\xi$ 严格低于两界，令 $z=e(\pi(s,t))$，则
$$
R(z)\ge\min(D_0,R(s),R(t))=B_\xi,\qquad
B_\xi\ge\min(D_1,R(z)).
$$
第二式逼出 $R(z)\le B_\xi$。这也允许 $R(s)=B_\xi$。同样的证明对任意固定有限元数成立，只有需要读回的那个分量必须能从输出及其余高读数参数中复原。

若 $e$ 是大集 $A$ 的递增枚举，它的定义域确为 $\sigma$，因为在 $M$ 中 $\sigma$ 是初始序数且 $A\subseteq\sigma$。此时 $e(\pi(s,t))\ge s$。因而当 $X_\xi$ 无界时，仅用 $t=i_\xi$ 就能把整个 $X_\xi$ 按一一对应的方式送入 $L_\xi\cap A$ 的一个无界子集。若 $X_\xi$ 有一条固定共尾列，用同一公式逐项取像也共尾。

## 2　有界性精确等价于读数层不再无界

下列断言等价。

1. [条件 $(\mathrm B)$](BoundedCuts.md) 失败。
2. 最终每个 $L_\xi$ 都在 $\sigma$ 中无界。
3. 至少有一个 $L_\xi$ 在 $\sigma$ 中无界。
4. 对每个固定大集 $A$，最终 $A\cap L_\xi$ 与 $A\cap X_\xi$ 都无界。

由 1，最终所有 $X_\xi$ 都无界。式 (1) 使 $A\cap L_\xi$ 最终无界。又 $L_\eta\subseteq X_\xi$ 对所有 $\eta<\xi$ 成立，故稍后 $A\cap X_\xi$ 也无界。这样得到 4。取 $A=\sigma$ 得 2，2 推出 3。若有 3，则该层包含于下一行的 $X_{\xi+1}$，排除 $(\mathrm B)$。

有更精确的大小检验。若 $A\subseteq\sigma$ 属于 $M$ 且在 $M$ 内大小小于 $\sigma$，则它最终包含于 $X_\xi$，从而与 $L_\xi$ 不交。结合上段，在无界分支有
$$
\boxed{\quad
\forall A\in M\cap\mathcal P(\sigma)\quad
|A|^M=\sigma\ \Longleftrightarrow\
\text{最终 }A\cap L_\xi\text{ 在 }\sigma\text{ 中无界}.\quad} \tag{2}
$$
这是逐个 $A$ 的断言。不能固定一行，再让 $A$ 随意变化。特别地，$M$ 判断为正则的 $\sigma$ 上，每个固定 HOD 闭无界集在晚行同时与这两批序号共尾相交；这没有证明任何一行在外部 $V$ 中平稳。若 $\sigma$ 在 $M$ 中奇异，短闭无界集由小集一侧处理。

## 3　在一个给定族内同时成立

若 $\langle A_b:b<\gamma\rangle\in M$ 为一族大集且 $\gamma<\sigma$，则在无界分支中，(2) 的无界交结论可在**同一行号界**之后对全部 $b<\gamma$ 成立，即使 $\gamma\ge\nu$。令 $e_b$ 是各自的递增枚举。将 $(b,s,t)\mapsto e_b(\pi(s,t))$ 与 $(b,z)\mapsto$ 取回的 $t$ 用作两张固定表。因为 $[0,\gamma)$ 最终包含于 $X_\xi$，对 $b$ 的额外输入不影响 §1 的计算。不需要对 $\gamma$ 个行号界取上确界。

事实上，对一个按 $b<\sigma$ 一致 OD 给出的族，仍可在同一行上同时处理所有 $b\in X_\xi$。允许有限多个这样的参数。对按 $b$ 编号的大小小于 $\sigma$ 的集合族，若只有 $\gamma<\sigma$ 个且大小有同一个严格小于 $\sigma$ 的 HOD 界，则可先在 $M$ 中取并得到统一避开。若 $\sigma$ 奇异且各集合大小没有共同界，不能这样取并。

## 4　两两不交的读数层同时与大集相交

令 $\mathcal F$ 是 $M$ 中大小小于 $\sigma$ 的一族大集。在无界分支中，给定任何有限的正整数 $m$，可以在一段尾部中任取 $m$ 个不同的行号。相应的 $m$ 个读数层两两不交，且同时与 $\mathcal F$ 的每一项无界相交。实际上整个尾段的 $\nu$ 个层同时成立。该分解是在 $V$ 中构造的，未断言整个分解属于 HOD。

特别地，若一个 HOD 子集最终完全避开这些层，就必须在 HOD 中小于 $\sigma$。下一篇把这一点施用于真实历史，还要单独处理可能不在 HOD 的成功集合，见[同时预测](CrossRowExclusion.md)。
