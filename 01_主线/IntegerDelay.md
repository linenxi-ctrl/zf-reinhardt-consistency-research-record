# 相对恢复阶段最终每步恰增一

> 第二十六轮的[坐标恢复](ExactRecovery.md)把实际恢复也推进到最终与最早固定阶段相同。[等待次数](WaitingCount.md)在本篇假设下进一步计算全程的误差次数。下文保留原初段表程序的结论。

[星号历史与两处分界](SeedDecoder.md) · [宽度与统一时限](WidthDeadline.md) · [全序读数](OrderedReadings.md)

本篇保留 $\mu=(h^+)^{\rm HOD}$ 及[星号历史](SeedDecoder.md)的假设。在同一个 $P$ 上得到一个整数值函数。其定义和证明只涉及 $\Phi$、共同固定关系、星号历史与高源逃逸，不必使用读数商。

## 1　定义和有限性

对 $x\in P$ 定义
$$
\Delta(x)=\min\{d\in\mathbb Z:\exists j\ge0\quad j+d\ge0,\quad
\Phi^j(x)\le_*u^*_{j+d}\}. \tag{1}
$$
若某 $j$ 可用，则一切更大的 $j$ 也可用。对固定关系用定理 P，右侧的像 $w^*_{j+d}$ 被 $u^*_{j+d+1}$ 控制即可。每个 $x$ 都有候选值，因为[星号历史式 (2)](SeedDecoder.md)把 $\Phi(x)$ 放在某个 $u^*_{n+1}$ 以下。

**共同下界可以直接从一项 $z_N$ 得到。** 令 $z_j=\Phi^j(h)$。由[高源逃逸](HighTableEscape.md)，$q^{-1}(z_j)$（$j\ge1$）在 $\mu$ 中无界，否则一个 HOD 大小至多 $h$ 的初段像覆盖全部正步数值。选 $N\ge1$ 使 $q^{-1}(z_N)\ge\beta_0=q^{-1}(u^*_0)$。用星号行自带的枚举表和[提升引理](HitGaps.md)，得到
$$
\Phi(u^*_0)\le_*\{u^*_0,\Phi(z_N)\},\qquad
u^*_{n+1}\le_*\{u^*_n,z_{N+n+1}\}\quad(n\ge0).
$$
第二式由第一式施加 $\Phi^n$ 后补上 $u_n^*$，用定理 Q。若候选 $d\le -N-1$，取见证 $j$，置 $n=j+d\ge0$。则 $j\ge N+n+1$。由[下界轨道](RightMap.md)，$z_{N+n+1}\le_*\Phi^j(x)\le_*u^*_n$，从而 $u^*_{n+1}\le_*u^*_n$，违反定理 O。因此
$$
\boxed{\qquad\forall x\in P\quad\Delta(x)\ge -N.\qquad}
$$
同一自然数 $N$ 适用于全体 $P$。这里没有把 $h$ 本身当作 $P$ 的成员。

## 2　平移、合并与规范化

在 $P$ 上有
$$
\boxed{\quad \Delta(\Phi(x))=\Delta(x)+1,\qquad
\Delta(u_n^*)=n.\quad} \tag{2}
$$
第一式把 (1) 中见证下标错开一步，若原见证为零就先推到一步。第二式上界取 $j=0$。若 $d<n$ 可用，则 $\Phi^j(u_n^*)\le_*u^*_{n+j-1}$，可先增大 $j$ 使 $j\ge1$。由定理 Q，$u^*_{n+j}$ 与 $u^*_{n+j-1}$ 加上 $\Phi^j(u_n^*)$ 共同固定等价。于是 $u^*_{n+j}\le_*u^*_{n+j-1}$，违反定理 O 对上一父秩的结论。

若 $x\le_* A$ 且 $A$ 是非空有限 $P$ 子集，则
$$
\Delta(x)\le\max_{a\in A}\Delta(a).
$$
给所有成员取共同充分大的 $j$，把各个星号阶段提高到最大值，应用定理 P 并合并有限低标记。尤其 $J(A)$ 的值恰为这个最大值，见[合并真实起点](RestartRanks.md)。因而
$$
\Delta(u_m^t)=\Delta(a(t))+m,\qquad
\Delta(w_m^t)=\Delta(a(t))+m+1. \tag{3}
$$
第一式用 $u_m^t\equiv T_m(a(t))$，第二式用 (2)。同理 $\Delta(a(t))=\max(\Delta(v),\Delta(\Phi(h)),1+\Delta(q(t)))$。此处常量的秩都在 $P$，因为预先稳定过种子表。

## 3　每个标签有一个最终固定的整数差

记 $c(t,m)$ 为满足 $u_m^t\le_*u^*_n$ 的最小 $n$，$d_0(t,m)$ 为[指定的解码过程](SeedDecoder.md)首次恢复前缀的阶段。则
$$
\boxed{\quad
\forall t<\mu\ \exists m_t\ \forall m\ge m_t\qquad
c(t,m)=m+\Delta(a(t)),\qquad
d_0(t,m)\in\{c(t,m),c(t,m)+1\}.\quad} \tag{4}
$$
由 (2)、(3)，第一式的右边是下界。置 $d=\Delta(a(t))$，取 (1) 的一个见证 $j$。对全部 $i\ge j$ 都有 $\Phi^i(a(t))\le_*u^*_{i+d}$。有限多个更早项由 $u^t_j$ 一起控制，而 $u^t_j$ 在某个有限星号阶段已被控制。取 $m$ 足够大，使 $m\ge j$ 且 $m+d$ 已超过该阶段。则 $T_m(a(t))$ 的所有项均由 $u^*_{m+d}$ 控制，合并有限标记即可。第二式沿用星号历史式 (7)。

这里最终恰增一的是最小固定阶段 $c$。对确定性查表的阶段 $d_0$ 只给出相邻两值，未证明误差最后不再变化。

## 4　序号上的整数分界

若 $l\le t$，由星号行中的代码及[提升引理](HitGaps.md)有
$$
\Phi(q(l))\le_*\{u^*_0,\Phi(q(t))\}.
$$
因此 $\Delta(q(l))\le\max(-1,\Delta(q(t)))$。对每个 $n\ge0$，令
$$
\eta_n=\min\{t<\mu:\Delta(q(t))\ge n\}.
$$
由 $\Delta(q(\beta_n))=n$，其中 $\beta_n=q^{-1}(u_n^*)$，得
$$
\{t:\Delta(q(t))<n\}=[0,\eta_n),\qquad
\gamma_n\le\eta_n\le\beta_n<\gamma_{n+1}\le\eta_{n+1}. \tag{5}
$$
第一个不等式用 $t<\gamma_n$ 蕴涵 $\Phi(q(t))\le_*u^*_n$，故 $\Delta(q(t))+1\le n$。特别地，区间 $[\eta_n,\eta_{n+1})$ 上整数值恰为 $n$。

每个预先固定的 OD 表 $g:P^{<\omega}\times h\rightharpoonup P$ 有固定 $b_g\in P$ 使
$$
g(\vec x,i)=y\quad\Longrightarrow\quad
\Delta(y)\le \max\big(\{\Delta(b_g)-1\}\cup\{\Delta(x):x\in\operatorname{ran}\vec x\}\big). \tag{6}
$$
这是[有限元组提升](ShortRows.md)与 (2) 的直接组合。故对每个固定的 OD 部分函数 $f:\mu^{<\omega}\times V_h\rightharpoonup\mu$，所有充分大的 $\eta_n$ 都对 $f$ 封闭。将标签通过 $q$ 转译，低输入先分层再用 $h$ 编号即可。因而对每个 HOD 闭无界集 $C\subseteq\mu$，充分大的 $\eta_n$ 全在 $\operatorname{acc}(C)$。这次得到的是从星号历史定义的具体分界序列，不用先选择比较事件上的超滤子来定义它。

## 5　对命中时刻的显式限制

对读本行历史、步数及低输入的固定 OD 规则，先将一次未来右秩或下一父秩的命中化到当前目标，表的秩输入只用 $u_n^t$。式 (6) 所需的附加秩按这个化简后的表确定。命中时由 (3) 得
$$
\Delta(a(t))+n+1
\le\max(\Delta(b_g)-1,\Delta(a(t))+n).
$$
所以每一次命中都满足
$$
\boxed{\quad n+2\le\Delta(b_g)-\Delta(a(t)).\quad} \tag{7}
$$
同一整数下界让 (7) 对所有起点产生统一的有限时限。$\Delta$ 通过实际固定条件定义，没有给出从有限历史就能计算所有 $\Delta$ 值的 OD 算法。尚未将这里的后继基数假设消去。
