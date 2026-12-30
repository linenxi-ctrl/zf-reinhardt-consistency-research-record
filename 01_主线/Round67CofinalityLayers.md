# 第67轮　共尾度层族与平稳分割缺口

2026-12-29　[平稳原子修正](StationaryAtoms59.md) · [第59轮审计](../04_审计/Round59Audit.md) · [理论校准](../04_审计/ConsistencyCalibrationTheory.md)

## 1　纯定义的共尾度层族

固定一个 $j$-不动的正则基数 $\rho>\kappa_1$，并令
\[
 S_\tau^\rho=\{\beta<\rho:\operatorname{cf}(\beta)=\tau\}
 \qquad(\tau<\rho).
\]
整张序列 $\vec S=\langle S_\tau^\rho:\tau<\rho\rangle$ 由纯集合公式和参数 $\rho$ 唯一定义。因 $j(\rho)=\rho$，纯初等性给出
\[
 j(\vec S)=\vec S,
 \qquad j(S_\tau^\rho)=S_{j(\tau)}^\rho.
\tag{1}
\]
不同的正则 $\tau$ 给出不交层。若 $\tau<\rho$ 是正则，则 $S_\tau^\rho$ 的平稳性可以用最小下一点递归直接证明，不需要为每个闭集选择见证。这里特别包括 $S_\kappa^\rho$ 和 $S_{\kappa_1}^\rho$。

## 2　为什么这还不是平稳分割反证

设 $K=j\restriction V_\Delta$，其中 $\Delta$ 足够高。$K$ 的临界点为 $\kappa$。由于 $K(\vec S)=\vec S$，有
\[
 K(S_\kappa^\rho)=S_{\kappa_1}^\rho .
\tag{2}
\]
若能找到 $\beta\in S_\kappa^\rho$ 满足 $K``\beta\subseteq\beta$ 且 $K(\beta)=\beta$，则 (2) 立即给出
\[
 \beta\in S_\kappa^\rho\cap S_{\kappa_1}^\rho,
\]
矛盾。然而闭点条件本身在 $\operatorname{cf}(\beta)=\kappa=\operatorname{crit}(K)$ 时不能推出 $K(\beta)=\beta$。这是临界共尾度的标准不连续点，不能套用共尾度小于临界点时固定共尾列的论证。

若把 $S_\kappa^\rho$ 细分成 $\kappa$ 个由临界点索引的两两不交平稳集 $\langle T_\xi:\xi<\kappa\rangle$，那么在闭点 $\beta\in T_0$ 或任意 $T_\xi$ 上可以利用 $\operatorname{cf}(\beta)=\omega<\kappa$ 得到 $K(\beta)=\beta$，再由 $K(T_\xi)=T_{K(\xi)}$ 制造矛盾。可是这种平稳分割在当前理论中没有证明。

## 3　与第59轮原子结果的比较

第59轮修正版只给出固定共尾度层的平稳原子划分。对 $S_\kappa^B$（$B=r_a$）和 $S_{\kappa_1}^C$，原子数有严格的上界，并且每个原子对应一个闭无界滤子扩张。原子可能不可再分为两个平稳集。故不能把原子划分升级为所需的 $\kappa$ 或 $\rho$ 个平稳块。

尤其不能直接引用带选择假设的 Solovay 型分割定理。当前理论没有 AC、DC 或给每个非平稳集合选择闭无界见证的选择函数。若某个固定序数定义的分割后来被独立构造，本节的 (1)–(2) 会立即给出全局矛盾接口；现阶段它只是条件性路线。

## 4　可保留的条件性定理

若存在 $j$-不动正则 $\rho>\kappa_1$ 及一个纯参数定义的序列
\[
 \langle T_\xi:\xi<\rho\rangle
\]
满足每个 $T_\xi\subseteq S_\omega^\rho$ 平稳、两两不交，且 $j(T_\xi)=T_{j(\xi)}$，则取 $K=j\restriction V_\Delta$。在 $K``\beta\subseteq\beta$ 的闭无界集上，$\operatorname{cf}(\beta)=\omega<\kappa$ 保证 $K(\beta)=\beta$。任取 $\xi<\kappa$，平稳性给出 $\beta\in T_\xi$ 与闭点集的交，于是
\[
 \beta\in T_{\xi}\cap T_{K(\xi)},
\]
而 $K(\xi)=\xi$ 对 $\xi<\kappa$，不能产生分歧。真正有用的是取一个 $\xi\ge\kappa$ 且 $T_\xi$ 在闭点集上仍平稳。若这类 $\xi$ 存在，便有 $K(\xi)>\xi$ 且同一 $\beta$ 同时属于两个不交块，矛盾。

因此所需条件可精确表述为：存在一个纯定义、$j$-协变的平稳分割，并且至少一个移动指标对应平稳块。第59轮原子结论不提供这一条件。

## 5　本轮结论

纯定义的共尾度层族本身不足以完成 Reinhardt 不一致性证明。它把障碍定位为临界共尾度的固定失败，而不是平稳性本身。当前没有把原子划分升级成移动指标的平稳分割，也没有得到完整矛盾。
