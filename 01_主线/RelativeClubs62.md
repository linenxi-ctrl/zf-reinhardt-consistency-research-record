# 第62轮续　带任意有限参数的相对闭点集

2026-12-29　[变长共尾列](VariableLadders62.md) · [单点求值和联合分量](TerminalProjection49.md) · [低共尾度等价](FibreCofinality57.md)

## 1　定义和精确判别

用完整 $T_{\rm set}^j$，另假设端点 $Q=j(C)$。令 $p$ 为 $C$ 以下任意有限序数元组，可为空。对 $v<z$ 定义
$$
  J_{p,z,v}=\{f(p,z,v): f\text{ 是相应元数的允许 }C\text{ 值函数}\},\qquad
  b_p(v)=\sup(J_{p,z,v}\cap z).
$$
无 $v$ 时记为 $J_{p,z}$。有限元组可用规范序数配对转成 $C$ 中单个点。记
$$
  D[p]=\{x<z:x\text{ 为非零极限序数},\
             \forall v<x\ (J_{p,z,v}\cap z\subseteq x)\}.
$$
这里 $\subseteq x$ 指每项严格小于 $x$。$D[p]$ 与 $b_p$ 按允许表族的集合定义形成，未断为允许对象。

**定理。** 高支 $a(F)<j(M)$ 时，对每个 $p$，
$$
 \begin{gathered}
   b_p:z\to z\text{ 非降},\qquad b_p(v)>v,\\
   D[p]\subseteq D_0\cap z,\qquad D[p]\text{ 在 }z\text{ 闭无界},
                       \qquad\operatorname{otp}D[p]=\kappa_1 ,\\
   \min D[p]=\sup(J_{p,z}\cap z),\qquad
   b_p(v)=\min\{x\in D[p]:v<x\}\quad(v<z).
 \end{gathered}\tag{1}
$$
低支 $a(F)=j(M)$ 时，每个 $D[p]$ 都空，因为 $J_z\cap z$ 本来就在 $z$ 内共尾。故高低两支恰由带参数相对闭点的存在性决定。

## 2　对比逐点有界和共同有界

高支下 $b_p(v)<z$ 由第57轮对联合编码点的结论。所有这些求值集在 $z$ 下无最后一项，因 $z$ 为极限序数且允许取后继。故 $b_p(v)>v$。还需要非降性以及对每个初段的共同界。为此用前篇的变长结论。

若 $h$ 为相应元数的允许函数且 $a<z$，则
$$
 \sup\{h(p,z,w)+1:w\le a,\ h(p,z,w)<z\}<z.\tag{2}
$$
否则在超出 $z$ 的位置补零，以 $a+1<z$ 为域，就从参数 $(p,z,a)$ 得到一条被[变长定理第4节](VariableLadders62.md)禁止的共尾映射。式 (2) 的左端由 $(p,z,a)$ 和 $h$ 唯一给出，故是 $J_{p,z,a}\cap z$ 的成员，严格小于 $b_p(a)$。对每个 $h$ 分别验证，可知 $v\le a$ 时 $J_{p,z,v}\cap z\subseteq b_p(a)$，得非降性。

进一步，对 $w<b_p(v)$，取一个 $a\in J_{p,z,v}\cap z$ 且 $w\le a$。再对 $h$ 用 (2)，其左端由合成落回 $J_{p,z,v}\cap z$，从而 $h(p,z,w)<z$ 时必小于 $b_p(v)$。因此
$$
                            b_p(v)\in D[p].
$$
这一步需要把初段上确界合成为一个求值，只知每个 $J_{p,z,v}\cap z$ 分别有界并不足够。

若 $x>v$ 属于 $D[p]$，则 $J_{p,z,v}\cap z\subseteq x$，即 $b_p(v)\le x$。故下一点公式成立。对 $\sup(J_{p,z}\cap z)$ 用完全相同的 (2) 合成论证，得它属于 $D[p]$。任何 $D[p]$ 的点至少这么大，因为可以忽略参数 $v$，得首点公式。

## 3　闭性、长度和附加参数

按定义 $D[p]$ 闭，下一个严格点已有构造，故无界。要证 $D[p]\subseteq D_0$，任取允许闭无界集 $D\subseteq C$，它含 $z$。需注意 $D\cap z$ 在 $z$ 下无界不能只由 $z\in D$ 得出。对任何 $v<z$，$v$ 后的首个 $D$ 点由允许函数给出，且严格小于 $z$，因为 $z$ 是该函数的极限闭合点。于是每个 $x\in D[p]$ 下的 $D$ 点共尾，$x\in D$。对所有允许 $D$ 成立即得包含。$D_0\cap z$ 序型为 $\kappa_1=\operatorname{cf}(z)$，上界与下界合给长度。

对同一 $x\in D[p]$，实际上可允许任意有限个额外参数都小于 $x$。有限元编码的值仍小于 $x$，因为 $x\in D_0$ 且对所有允许有限元函数闭合。故若 $q$ 为 $x$ 以下的有限元组，则 $x\in D[p,q]$。特别地
$$
                D[p,q]=D[p]\cap(\max q,z)
                       \qquad(q\ne\varnothing,\ \max q<z).\tag{3}
$$
逆包含已证，正包含由忽略新增参数及各取一个坐标的函数得到。若 $\max q\ge z$，本式不适用。没有对全部 $p<C$ 取共同闭点。

**检查。** $b_p$ 本身不可能由允许函数和有限个 $C$ 以下序数参数在 $z$ 处统一给出。若能，它的非零极限闭合点包含在 $D[p]$ 内且在 $z$ 内闭无界。这里可按最小递归取 $\omega$ 步极限，因为 $\operatorname{cf}(z)=\kappa_1>\omega$ 且 $b_p$ 非降。该闭无界集序型至多 $\kappa_1<z$，其唯一枚举给前篇禁止的短共尾表。特别是 (1) 的外部构造与高支相容性不能只凭这个序型反驳。

本篇没有使用 AC、DC、可数选择或长商截面。先用已证的变长判据控制一张允许函数，再用它来求每一有限元组的共同上界，没有把逐张取界误作取得全部允许函数的允许枚举。
