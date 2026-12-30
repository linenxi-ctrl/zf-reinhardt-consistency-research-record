# 临界序列给出的两个模型和一个失败的替代实例

2026-12-29　｜　相对一致性校准　｜　[理论与枚举](../04_审计/ConsistencyCalibrationTheory.md) · [文献与审计](../04_审计/ConsistencyCalibrationReport.md) · [截面](CalibrationSections.md)

**结论。** 从纯一阶来源 $S_2$ 出发，同一个见证给出两个不同的解释。环境宇宙带集合参数满足所有 $T_n^{\rm loc}$。截到 $V_\sigma$ 后，嵌入成为该小宇宙的总函数，满足所有 $G_n,T_n$，包括真正的全域初等性模式、纯 ZF、全部含 $j$ 分离和指定的替代。后一个结构在 $H_0=T_7$ 通过，在 $H_1$ 失败。这里的失败属于指定解释，不是 $H_1$ 的不可满足性。

## 1　把高度降到实际的临界序列上确界

本篇在任意满足 $S_2$ 的环境 $N$ 内作证明。暂略所有秩段的上标 $N$。取非恒等纯初等集合嵌入 $h:V_{\alpha+2}\to V_{\alpha+2}$。全篇只对纯公式用初等性。

**临界点存在。** 最大序数 $\alpha+1$ 及其前驱 $\alpha$ 固定。说明用到的秩段在这个较短的结构中确实可定义。写 $\alpha=\ell+m$，$\ell=0$ 或极限，$m<\omega$。有限秩情形由归纳逐点固定，故只需考虑无限极限 $\ell$。对 $\xi<\ell$，到 $\xi$ 的累积层级递归图有秩 $<\ell$，在结构中可正确计算 $V_\xi$。$V_\ell$ 由“属于某个这样的 $V_\xi$”刻画，不需把高度 $\ell$ 的整个递归图放进去。再逐次取有限次幂集，可正确刻画到 $V_{\alpha+1}$。$\ell$ 由 $\alpha$ 定义，因而固定。

若所有序数固定，上述各层都作为集合固定。逐秩归纳，已逐点固定 $V_\xi$ 时，对 $x\subseteq V_\xi$，$h(x)\subseteq V_\xi$，逐元素比较即得 $h(x)=x$。最后一层的 $x\subseteq V_{\alpha+1}$ 也一样。故存在首个移动序数 $\kappa$。保序给出 $\kappa<h(\kappa)$，且 $\omega<\kappa<\ell$。同一归纳给出 $h\restriction V_\kappa=\mathrm{id}$。

在 $N$ 中用集合参数 $h$ 递归
$$
\kappa_0=\kappa,\qquad \kappa_{n+1}=h(\kappa_n),\qquad
\sigma=\sup_{n<\omega}\kappa_n\le\ell .
$$
序列严格递增。若 $\sigma=\ell$，则已知固定。若 $\sigma<\ell$，序列图在 $V_\ell$ 中，对其取像，因 $\omega$ 逐点固定，像列是尾列，仍以上确界 $\sigma$ 结束。故 $h(\sigma)=\sigma$。对 $\kappa_n\le\xi<\kappa_{n+1}$，有 $h(\xi)\ge\kappa_{n+1}>\xi$。从 $\kappa$ 起首个不动序数正是 $\sigma$。

置 $D=V_{\sigma+2}$，$k=h\restriction D$，$B=V_\sigma$，$e=k\restriction B$。若 $\sigma=\alpha$，直接取 $k=h$。否则 $D$ 作为集合在大结构内由固定参数刻画，逐公式相对化给 $k:D\prec D$。同理 $e:B\prec B$，这里 $\prec$ 标在映射两侧表示初等嵌入。只在 $N$ 中形成这两张限制图。区别如下。

| 结构 | 嵌入的地位 | 可用的集合形成 |
|---|---|---|
| $N$ | $D,k,B,e$ 都是集合 | 环境 ZF 对所有这些集合参数生效 |
| $(D,\in)$ | $k$ 是外给的自嵌入 | 没把 $D$ 当 ZF 模型。它有最大序数，连该序数的单元素集也超出高度 |
| $\mathcal B=(B,\in,e)$ | 语言中的总函数，整图不属于 $B$ | 见下一节和第 5 节 |

例如 $\{\sigma+1\}$ 的秩为 $\sigma+2$。因此把 $D$ 本身当全域模型，连配对公理也过不了。文献参数 $\lambda$ 在来源为 $I_{0,\lambda}$ 时只保证 $\sigma\le\lambda$，这里从未把二者等同。

## 2　为什么 $B$ 满足纯 ZF

**有界性。** 对每个 $\xi<\kappa$ 及 $X\subseteq V_\xi$，不存在共尾的 $f:X\to\kappa$。否则 $X$ 逐点且整体固定，$k(f)$ 在同一域上逐点等于 $f$，却应共尾于 $k(\kappa)$。涉及的图和有界性判断全在 $V_\sigma$ 有限秩余量之内。这也排除了从短序数到 $\kappa$ 的共尾映射，故 $\kappa$ 是不可数正则初始序数。$\kappa$ 为极限序数，因为首个移动序数不可能是后继。

**严格的 $\Theta$ 界。** 只排除满射到 $\kappa$ 还不够。若 $\Theta(V_\xi)\ge\kappa$，则对每个 $0<\zeta<\kappa$，某个 $V_\xi$ 的子集有到 $\zeta$ 的满射。按值比较得到商序型为 $\zeta$ 的预良序。收集所有这类预良序码，定义域以关系的自反域读出，只保留序型小于 $\kappa$ 的码。码集包含于某个 $V_{\xi+d}$，其中 $d$ 是固定有限数，例如用 Kuratowski 对时取 $10$ 即够。把每个码送到其唯一商序型，得到与上一段冲突的共尾映射。因此
$$
\forall \xi<\kappa\quad \Theta(V_\xi)<\kappa.
$$
只用全体码，未选每个序型的代表。

**先证 $V_\kappa\models{\rm ZF}$。** 核心公理由极限高度和传递性给出。用集合结构满足关系在 $N$ 内对任一公式分离，所得子集秩仍低于 $\kappa$。对在 $V_\kappa$ 内定义的函数，若定义域 $a\in V_\kappa$，则 $a\subseteq V_\xi$ 对某个 $\xi<\kappa$ 成立。把每个输入送到唯一输出的秩，上一段的有界性使全部输出同在某个 $V_\nu$，$\nu<\kappa$。环境替代所得值域属于 $V_\kappa$。这证明纯替代。

**再过到并。** $e$ 逐点固定 $V_\kappa$，把集合 $V_\kappa$ 送到 $V_{\kappa_1}$。将纯公式量词限于这个集合，得 $V_\kappa\prec V_{\kappa_1}$，此处是包含映射。将这条逐公式的参数断言在 $B$ 中反复取像，得到
$$
V_{\kappa_0}\prec V_{\kappa_1}\prec V_{\kappa_2}\prec\cdots,
\qquad B=\bigcup_{n<\omega}V_{\kappa_n}.
$$
也可用各个小集合结构的满足关系。初等链的并定理给 $V_{\kappa_n}\prec B$，从而 $B\models{\rm ZF}$。在 $N$ 内可对公式码归纳完成并定理，每次只需处理一个存在见证。这里没有从“极限高度”直接推替代，也没有把含 $e$ 初等性用于这条链。

**含嵌入的模式。** 对 $a,\vec p\in B$，在 $N$ 中用 $(B,\in,e)$ 的满足关系取 $a$ 的子集，秩界保证它仍在 $B$。所以全部含 $j$ 分离成立。若替代公式要求 $y\in z$，其中 $z\in B$，用分离取输出集即可。对 $x\in a$ 有 $e(x)\in e(a)$，于是 $e\,''a\subseteq e(a)$，$e\restriction a\subseteq a\times e(a)$。这验证了 $G_n$ 的两条额外替代，且确实有每张集合限制图。

这些论证在 $N$ 内完成。即使外部只给一个非标准一阶模型，解释到其外部结构时也逐条保留每个标准公式，未把它当作外部良基模型。

## 3　七项结论在同一个结构中成立

以下在 $\mathcal B$ 中陈述，用 $e$ 代替全域读法的 $j$。也可在 $N$ 中把所有数据限制到 $B$、用 $k$ 求值。两者相符，因为对低于 $\sigma$ 的给定集合，所需子集、图、商和有限元组都仍低于 $\sigma$，无须整个 $B$ 的替代模式含 $e$。模式中用到 $\kappa$ 时，读成“对每个满足临界点公式的 $\kappa$”。$A_1$ 至 $A_7$ 采用[理论文件 §3.1](../04_审计/ConsistencyCalibrationTheory.md) 的顺序。

### $A_1,A_2$　种子

对序数 $0<\gamma<\sigma$ 及 $b<e(\gamma)$，置
$$
U_b^\gamma=\{X\subseteq\gamma:b\in e(X)\},\qquad U=U_\kappa^\kappa .
$$
含 $e$ 分离保证成集。补集和交的取像给超滤子。对一张给定长度 $\tau<\kappa$ 的大集列取像，各位置固定，故交仍大。单点取像给 $U_b^\gamma$ 为主当且仅当 $b=e(t)$ 对某个 $t<\gamma$ 成立。特别地 $U$ 非主。在 $U$ 大集上退缩的 $f:\kappa\to\kappa$ 满足 $e(f)(\kappa)=t<\kappa$，而 $e(t)=t$，故 $t$ 的纤维为大。只据此断言 $U$ 正规。

### $A_3$　序数乘积

给定 $\vec r=\langle r_i:i<\gamma\rangle\in B$，每个 $r_i$ 为非零序数，$P=\prod_{i<\gamma} r_i$。恒零函数在 $P$ 内。取 $U_b^\gamma$ 判断相等及小于的坐标集，得
$$
q_b:P/U_b^\gamma\longrightarrow e(\vec r)(b),\qquad
q_b([f])=e(f)(b).
$$
比较集的纯定义取像，给出等号和严格次序的双向保持。图是 $(P/U_b^\gamma)\times e(\vec r)(b)$ 的子集，用“存在属于该类的 $f$ 给出此值”分离。故商为良序，序型不超过显示的目标。没有从每个类取代表，没有诉诸一般 Łoś 定理。序型本身也在 $B$ 中。

### $A_4,A_5$　推前、最小行和反向恢复

给定 $0<\mu<\sigma$，$a:\mu\to\kappa$，$u<e(\mu)$，$W=U_u^\mu$，假定 $e(a)(u)=\kappa$。对 $X\subseteq\kappa$，
$$
a^{-1}[X]\in W\ \longleftrightarrow\ e(a)(u)\in e(X)
\ \longleftrightarrow\ X\in U .
$$
故 $a_*W=U$。对任意 $I\in W$，$I\subseteq a^{-1}[a\,''I]$，故 $a\,''I\in U$。对 $\alpha\in a\,''I$，$i_\alpha=\min(I\cap a^{-1}\{\alpha\})$ 由序数顺序唯一指定，整张图存在。若另有已给行表，才可据此读表。

对每个序数 $\mu\le\nu<\sigma$，令
$$
L_u^\nu=\{e(f)(u): f:\mu\to\nu\},\qquad
L_\kappa^\nu=\{e(h)(\kappa):h:\kappa\to\nu\}.
$$
两者均在 $e(\nu)$ 中作分离。下列四项等价。

1. 存在 $g:\kappa\to\mu$ 满足 $e(g)(\kappa)=u$。
2. 存在 $g:\kappa\to\mu$ 满足 $\{i<\mu:g(a(i))=i\}\in W$。
3. 在某个 $I\in W$ 上，$a$ 单射。
4. $L_u^\nu=L_\kappa^\nu$。

前两项按 $e(a)(u)=\kappa$ 展开即等价。左逆给单射，反过来逐纤维取唯一逆，空处填 $0$。复合 $h\circ a$ 给 $L_\kappa^\nu\subseteq L_u^\nu$，若有 $g$ 则 $f\circ g$ 给反向包含。最后 $u\in L_u^\nu$，用包含映射即可。若第四项成立，把命中 $u$ 的 $h$ 在值不小于 $\mu$ 处改为 $0$，因 $u<e(\mu)$ 仍命中。这就是第一项。

这是[第 44 轮 §3](RegularSeedRecovery.md)去掉上游投影后的版本。若另给 $\pi:\gamma\to\mu$、$t<e(\gamma)$，$u=e(\pi)(t)$，且每个 $\gamma\to\nu$ 的 $f$ 都模 $U_t^\gamma$ 形如 $q\circ\pi$，则复合和求值双向给 $L_t^\nu=L_u^\nu$，此时也恢复原来的第四项形式。没有宣称一切参数都存在这种投影。

**同一张标签表的正反例。** 取 $\mu=\kappa_1$，在 $B$ 中固定双射 $p:\kappa\times\mu\to\mu$，$a,d$ 为其两个解码函数。这里只用 ZF 中无限良序基数的平方等势定理。$\mu,e(\mu)$ 的正则性由 $\kappa$ 的正则性和纯初等性给出。于是
$$
v=\sup e\,''\mu<e(\mu),\qquad
u_0=e(p)(\kappa,0),\qquad u_1=e(p)(\kappa,v).
$$
两个种子都读出 $e(a)(u_i)=\kappa$。$g(t)=p(t,0)$ 恢复 $u_0$。若 $g$ 恢复 $u_1$，则 $e(d\circ g)(\kappa)=v$。但 $d\circ g:\kappa\to\mu$ 的值域严格有界于某个 $\zeta<\mu$，故其像值 $<e(\zeta)\le v$，矛盾。这两个例子在同一个 $B$ 内同时成立。它们不带 $\Gamma=R$ 或 $\Gamma=M$ 的假设。

### $A_6,A_7$　界和非支配

第 1、2 节已给临界点以上首个不动序数和低层 $\Theta$ 界。在 $B$ 内没有这个不动序数，只保留 $\kappa$ 正则及 $\Theta(V_\xi)<\kappa$。对 $\tau<\kappa$ 及已给的 $\langle f_i:i<\tau\rangle$，每个 $f_i:\kappa\to\kappa$，令
$$
g(\alpha)=\sup_{i<\tau}(f_i(\alpha)+1).
$$
由正则性 $g(\alpha)<\kappa$，逐点严格超过每个 $f_i$。空列取零。这是有给定函数列时的界，不能用于仅给商类列的情形。

## 4　相对一致性和紧致性的精确范围

若 $\operatorname{Con}(S_2)$，由可数一阶语言的完备性取一个模型 $N$。此处可用按自然数编码逐步取首个相容扩充的 Henkin 构造，不需对任意语言使用布尔素理想定理。在 $N$ 中取一个见证即可。

* 扩充 $N$ 的常元为 $\sigma,D,k,\kappa$，得 $T_\infty^{\rm loc}=\bigcup_n T_n^{\rm loc}$ 的模型。
* 取该模型内部 $B$ 的成员为论域，继承其成员关系及 $e$，得 $T_\infty=\bigcup_n T_n$ 的模型，也满足全部 $G_n$ 和 $H_0$。每条外部标准实例与其在 $N$ 内的相对化一致。若从实际传递来源环境出发，$B$ 是其中的传递集合模型。单凭语法一致性只保证一阶模型。

所以，同[文献来源](../04_审计/ConsistencyCalibrationReport.md)合用可得
$$
\operatorname{Con}(S_{\rm ev})\Rightarrow \operatorname{Con}(S_2)
\Rightarrow
\bigl(\operatorname{Con}(T_\infty^{\rm loc})\land\operatorname{Con}(T_\infty)\bigr).
$$
这里给出了两个解释，结论的合取不表示把两个不同论域混成一个模型。也可对每列分别用可数一阶紧致性，因为每个有限子集已在某一级内。两个并都没有覆盖 $T_{\rm set}^j$。若将来对[完整穷尽列](../04_审计/ConsistencyCalibrationTheory.md)中每个 $H_n$ 都有相对模型，才可对这列用一阶紧致性推出全理论相对一致性。不同 $n$ 的模型无须相互嵌套。完整二阶语义不在此推论内。

## 5　失败甚至可以用有界量词的函数图写出

记 $\operatorname{Tr}(n,y,p)$ 为下列公式。$n$ 是有限序数时，$y$ 是从 $0$ 到 $n$ 的有限轨道图，第一项 $p$，每个后继项等于前项的 $j$ 值。精确地说，要求 $y$ 为函数图，定义域恰由 $i\in n$ 或 $i=n$ 的指标组成，$y(0)=p$，且
$$
(\forall i\in n)\ y(i+1)=j(y(i)).
$$
公理实例取
$$
\operatorname{Rep}_{\rm iter}=\operatorname{Rep}_{\psi},\qquad
\psi(n,y,p,w)\equiv\operatorname{NatSet}(w)\land n\in w\land\operatorname{Tr}(n,y,p).
$$
$\operatorname{NatSet}(w)$ 表示“$w$ 是非零极限序数，且其每个非零成员均为后继序数”，这是刻画 $\omega$ 的有界公式。参数 $w$ 任意，反例代入 $w=a=\omega$，$a$ 是替代的输入集合。定义域的表述只需检查 $n$ 内各项和最后一项，图中每个条目的指标也必须满足该条件。用 Kuratowski 对，条目从 $y$ 中取，分量从条目的成员中取。$0$ 用“没有元素”的有界判断识别，$i+1$ 用后继关系识别。等值、函数性及 $j$ 作用都只检查这些分量。故可取 $\Delta_0(\in,j)$ 图公式。这里输出的是整段轨道，避免为寻找辅助轨道图引入无界存在量词。

令 $p=\kappa$。在 $\mathcal B$ 中每个 $n\in\omega$ 都有唯一的 $y_n$，因为每一段有限图秩低于 $\sigma$。在非标准来源中，这是在 $N$ 内对其自然数所作的归纳。若有 $b\in B$ 收集这些图，则 $\bigcup b$ 是一张函数图，值域是含所有 $\kappa_n$ 的集合。该值域秩至少为 $\sigma$，不可能属于 $B$。故
$$
\mathcal B\models T_\infty+\neg\operatorname{Rep}_{\rm iter}.
$$
若改为只输出末项，得到的替代实例同样失败。**有界量词**限制检查图的方法，**给定集合界** $y\in z$ 限制可能输出。前者不保证后者。

### 这一步在并理论中对应什么

在 $G_\infty=\bigcup_nG_n$ 上，以上带任意参数的实例等价于
$$
(\forall\alpha\in{\rm Ord})(\exists\rho\in{\rm Ord})\;
  [\alpha<\rho\land j(\rho)=\rho]. \tag{*}
$$
从替代到 $(*)$，取 $p=\alpha+1$，用含 $j$ 分离得到自然数归纳，逐个有限延伸。由替代及取并得到整列。序数上的 $j$ 严格递增且 $j(\xi)\ge\xi$，后者也可在一个集合初段内作归纳。整列取像是尾列，故上确界固定且高于 $\alpha$。

反过来，在替代前件为真的任意 $a,p,w$ 上，取固定极限序数 $\rho$ 足够大使 $p\in V_\rho$。由 $(*)$ 可先取足够大的固定序数，再加 $\omega$。纯初等性给 $j(V_\rho)=V_\rho$。若 $a\ne\varnothing$ 且前件真，则 $w=\omega$、$a\subseteq\omega$。每个输出图都在 $\mathcal P(\omega\times V_\rho)$ 中，在这个给定集合上用含 $j$ 分离即可。空输入直接取空集。这也证明 $(*)$ 的充分性。

这条等价只在 $G_\infty$ 上声称。不能把 $H_1$ 里的有限清单自动补成 $G_\infty$。对当前解释，具体反例已足以定位失败。当前秩段中甚至没有 $\kappa$ 以上的一个不动序数，故项目的 $\eta_n,\eta,\delta$ 这一整套指定高度无从放入。

### 如果要求补全全部替代

在 $G_\infty$ 上，对每条含 $j$ 的公式 $\varphi$，只要它在集合 $a$ 上唯一给出输出，就要求有序数 $\xi$ 使全部输出属于 $V_\xi$。给出这些界后，由分离得每条替代。反向用输出集合的秩即得。因此这是缺失模式的精确等价表述。$(*)$ 只处理有限迭代这一关，没有证明它提供所有这些界。

一个可供校验的**充分条件**是，在来源模型中另得极限高度 $\Omega$ 和非平凡纯初等 $t:V_\Omega\to V_\Omega$，并满足
$$
\forall\xi<\Omega\quad
\text{不存在从 $V_\xi$ 的子集到 $\Omega$ 的共尾函数}.
$$
在环境 ZF 中用集合参数 $t$ 计算每条函数公式的输出秩，正如第 2 节的有界性证明，即得 $(V_\Omega,\in,t)\models T_{\rm set}^j$。这是一个比当前构造更强的充分假设，未从 $S_2$ 推出，也未断言必要。实际 $\sigma$ 有从 $\omega$ 来的共尾序列，正好不满足这个条件。
