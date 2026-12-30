# 路线 F　用序型和沿投影的选择代替秩层同构

2026-12-30 02:10 更新。**3 档，限下述序数层和投影选择理论。** [OrdinalEquivalence](../02_Lean库补充/prototype/OrdinalEquivalence.lean) 已证 $\mathrm{Con}(S_{\rm ord})\leftrightarrow\mathrm{Con}(T)$，且对每个结构 $A$，$A\models S_{\rm ord}$ 与 $A\models S_{\rm tower}$ 等价。见 [构建原始输出](../04_验证与日志/runs/20261230-021000-451-OrdinalEquivalence-4.36.0.log)。这个新刻画移除了 [路线 E](MeasureTower.md) 的秩层副本假设。不声称任一侧有无条件模型。

## 来源

保留 ZF 的 $U$ 模式、每个集合上的正规细超滤子、投影和非主层。取消共尾秩层同构要求。使用两个组合条件。具体闭句及语义证明在 [OrdinalSource](../02_Lean库补充/prototype/OrdinalSource.lean)。

1. 有共尾多个序数 $\lambda$，使 $U(\lambda)$ 几乎所有 $H\subseteq\lambda$ 的序型为 $\lambda$。
2. 对任意 $X$ 和集合关系 $R$，若 $U(X)$ 几乎每个 $H$ 都有某个 $a$ 满足 $R(H,a)$，则存在 $Y\supseteq X$ 和集合偏函数 $f$，使得 $U(Y)$ 几乎处处 $R(K\cap X,f(K))$。扩大支撑是必需允许的。此处没有要求在所有点选出值，亦未要求原支撑上存在选择函数。

第一条只关涉序数的良序型。第二条是沿塔投影的关系一致化。与 [Goldberg–Schlutzenberg §4.3](https://arxiv.org/pdf/2006.01103#page=21) 的单层一致化区分，并和 [Burke 的正规投影塔](https://arxiv.org/pdf/math/9503209#page=3) 对照。两者的这一具体组合是项目研究对象。

## 目标到序数来源

由 $j$ 取 $s_X=j\mathbin{“}X$，$U_j$ 定义同路线 E。取高于给定序数的固定序数 $\lambda$，$s_\lambda$ 与 $\lambda$ 同序给条件一。对条件二，从像关系取某个 $y$ 使 $j(R)(s_X,y)$。取足够高的固定秩层 $D$ 含 $X,y$，令 $f(K)$ 是 $y$ 在 $K$ 中的坍缩值，若 $K$ 有到 $D$ 的传递坍缩且含 $y$。这是单值偏函数。在种子 $s_D$ 上 $j(f)(s_D)=y$，且 $s_D\cap j(X)=s_X$，故得到所需事件。

实现见 [ProjectedChoice](../02_Lean库补充/prototype/ProjectedChoice.lean)。投影选择的偏函数只有在给定样本的坍缩确实存在且命中指定参数时才给出输出。故没有在对象理论中预设选择。

## 序数来源到目标

固定 $D=V_\lambda$ 和 $X\in D$。若大多数 $H\subseteq D$ 缺少某个 $A\subseteq H\cap X$ 的截面表示，即不存在 $B\in H$ 满足 $B\subseteq X$ 且 $A=B\cap H$，由条件二在更高层 $Y$ 选出一个缺失的 $f(K)$。令
$$
 B=\{x\in X:\text{在 }U(Y)\text{ 下几乎处处 }x\in f(K)\}.
$$
超滤二分和正规性使几乎处处每个 $x\in K\cap X$ 都满足 $x\in B\leftrightarrow x\in f(K)$。$B\subseteq X$ 保证 $B\in D$，细性使 $B\in K$。于是 $B\in H=K\cap D$，且 $B\cap H=f(K)$，矛盾。再作一次正规对角交就对 $H$ 的全部 $X$ 同时成立。

令 $H\subseteq V_\lambda$ 具有上述截面满性，成员结构外延，每个 $x\in H$ 的秩属于 $H$，每个 $\beta\in H\cap\lambda$ 对应的 $V_\beta\in H$。后三项由细性正规性导出。给定 $H\cap\lambda$ 到 $\lambda$ 的序同构 $e$，对 $H$ 作递归坍缩 $\pi$。沿 $\beta\in H\cap\lambda$ 证明
$$
 \pi\mathbin{“}(H\cap V_\beta)=V_{e(\beta)} .
$$
正向用低秩元素的秩在 $H$ 内及前驱方程。逆向对 $y\subseteq V_{e(\gamma)}$，$\gamma<\beta$，把 $y$ 在 $H\cap V_\gamma$ 上的原像由某个 $B\in H$ 截出，$\pi(B)=y$。相同论证在顶层得 $\pi\mathbin{“}H=V_\lambda$。从序数层投影得到条件一的高秩段，于是恢复路线 E。

下一步可把第一条进一步弱化为对每个序数 $\xi$ 存在层 $\lambda$，使样本序型几乎处处超过 $\xi$。若能利用塔的正规性取得内部可数交，再对层高迭代取上确界，应能恢复共尾多个原序型。尚未以此替代第一条。

## Lean 依赖与分档

[SampleTrace](../02_Lean库补充/prototype/SampleTrace.lean) 和 [FullTrace](../02_Lean库补充/prototype/FullTrace.lean) 在没有外部见证选择的情况下导出内部全部截面。使用 [SetRank](../02_Lean库补充/prototype/SetRank.lean) 确定集合的秩，在 [CollapseRecursion](../02_Lean库补充/prototype/CollapseRecursion.lean) 分层递归构造坍缩图，[CollapseTotal](../02_Lean库补充/prototype/CollapseTotal.lean) 证明总单值，[InternalCollapse](../02_Lean库补充/prototype/InternalCollapse.lean) 用基础和外延证明单射。无需外部良基性。[RankSample](../02_Lean库补充/prototype/RankSample.lean) 核对样本闭包，[LayerTransfer](../02_Lean库补充/prototype/LayerTransfer.lean) 的 lift_subset 是覆盖幂集的关键。[OrdinalLift](../02_Lean库补充/prototype/OrdinalLift.lean) 对样本的序数部分在模型内归纳，推出整个秩层的副本条件。最后使用已核验的相容塔双向模型变换，两个复合仍恢复原函数。

这是另一项 3 档的结构刻画。左边完全无需在合格支撑上预设任何秩段自嵌入。表述是本项目组合的集合论理论，不等于声称存在已知相容的文献大基数。尚无从无附加条件的单个 rank Berkeley 到它的桥。最小后续组件是从序型无界及内部可数交恢复共尾多个原序型，并去掉选择措辞，改用直接的截面条件。
