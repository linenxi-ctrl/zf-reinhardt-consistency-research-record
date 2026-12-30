# 第64轮　一次、二次分量表完全相同的精确初段

2026-12-29　[理论](../04_审计/ConsistencyCalibrationTheory.md) · [逐点判据](GlobalGap54.md) · [全部尾段的移秩](NormalRepetition55.md) · [联合求值](TerminalProjection49.md)

## 1　结论

使用完整 $T_{\rm set}^j$ 的指定层、序数输入、单个允许见证、函数商良序、精确二分和[最新独立复核](../04_审计/第48与49轮独立复核/03_公共闭点与精确二分.md)。$J=j\restriction V_L$，$k=j(J)$。$j^2$ 是普通复合，$\vec E^{(2)}$ 是用它重作定义的分量表，已经知道 $\vec E^{(2)}=k(\vec E)$ 且二次公共闭点集 $D^{(2)}=k(D_0)$。不用 AC、DC、可数选择、长商截面。文中只用对集合参数纯公式的初等性。

在内部情形，已有 $\vec E^{(2)}=\vec E$。下文假设端点 $Q=j(C)$，令
$$
             w=\min(k(D_0)\setminus(z+1)) .
$$
它存在且 $z<w<k(z)$，因为 $k(D_0)$ 的严格递增枚举在位置 $\kappa_1$ 处为 $z$，全长为 $\kappa_2+1$。这里 $w$ 特指最早的这个点，与第53轮任取的共同求值代表分开。则
$$
 \boxed{\quad x<w\quad\Longleftrightarrow\quad E_x^{(2)}=E_x
                      \quad\Longleftrightarrow\quad a(E_x)<j(s)
                      \qquad (x<C).\quad}\tag{1}
$$
而且
$$
 \boxed{\quad a(E_w)=j(s),\qquad
       \forall y\in[z,C)\quad v=L_y(j(s))
       \ \Longrightarrow\ v\in k(D_0)\setminus(z+1),\ a(E_v)=j(s).\quad}\tag{2}
$$
式 (1) 精确到末端，两个分量表在第一个分歧点以后不再重合。

## 2　两个方向

对 $y\ge z$，第55轮的移秩给 $L_y(j(s))\in k(D_0)$。又
$$
                 L_y(t(y))=z,\qquad t(y)\le j(M)<j(s).
$$
因此 $L_y(j(s))\ge w$。若 $z\le y<w$，由 $L_y(a(E_y))=y$ 以及严格保序性，$a(E_y)<j(s)$。对 $y<z$ 早已有 $\Lambda(E_y)<j(M)$。

反过来，假设 $y\ge w$ 且 $a(E_y)<j(s)$。由[第54轮式 (3)](GlobalGap54.md)，$E_y^{(2)}=E_y$。在二次定义上用[最近公共闭点判据](TerminalProjection49.md)，得
$$
             v=\max(k(D_0)\cap (y+1))\in J_y^{(2)} .
$$
此判据只需最早闭点 $s$、二次允许测试和闭集，或可如下直接核对。在 $J_y^{(2)}\cap[v,y]$ 取最小点 $x$，若 $x>v$，存在遗漏它的二次允许闭无界集。取该集在 $x$ 以下的上确界就得到不小于 $v$ 的更小成员，矛盾。

因 $J_y^{(2)}\subseteq J_y$，取 $r=L_y^{-1}(v)$。有 $r\le a(E_y)<j(s)$，且 $P_{E_y}(r)=E_v$。沿推前的商嵌入把 $a(E_v)$ 映到 $r$，故 $a(E_v)\le r<j(s)$。第54轮的同一判据使 $E_v=E_v^{(2)}$。后者含全部闭无界集，故 $v\in D_0$。但 $v\ge w>z$。这证明 (1)。这一步实际上只需 $a(E_y)<j(s)$ 以及两种允许函数的包含关系。

## 3　首个不重合的秩及其所有读数

在 $w$ 取当前点，由 (1) 有 $a(E_w)\ge j(s)$。另一方面 $L_w(j(s))\ge w=L_w(a(E_w))$，所以得等号。对任意 $y\ge z$，令 $v=L_y(j(s))$，则 $v\ge w$，$E_v=P_{E_y}(j(s))$。故
$$
                 j(s)\le a(E_v)\le j(s).
$$
这证 (2)。特别地
$$
 \begin{aligned}
  \{x<C:a(E_x)=j(s)\}
     &=\{L_y(j(s)):z\le y<C\}\\
     &\subseteq k(D_0)\setminus(z+1).
 \end{aligned}\tag{3}
$$
左至右对 $x$ 自身求值即可。若 $x_0<x_1$ 均属于 (3)，则 $x_0\notin J_{x_1}$，不然其投影秩严格小于 $a(E_{x_1})=j(s)$，却必须不小于 $a(E_{x_0})$。这并不排除两点在更大一个联合求值集中同时出现。

## 4　对实际值的推论

对 $z\le y<w$，
$$
 \boxed{\quad J_y^{(2)}
           =L_y\,''(\mathcal O\cap j(s))=J_y\cap w,\qquad
           \sup(J_y\cap w)=w.\quad}\tag{4}
$$
确实，$E_y^{(2)}=E_y$，且 $\mathcal O^{(2)}\cap j(C)=\mathcal O\cap j(s)$。在这些秩上二次允许代表也是一次允许代表，两个实际求值一致，得第一等式。$y$ 在二次相邻公共点 $z,w$ 之间，故 $J_y^{(2)}\subset w$，且其上确界为 $w$。可直接用二次允许闭无界集的严格下一点函数和闭合性检验，若上确界仍低于 $w$，将给出 $y$ 后一个更早的二次公共点。其余允许秩至少为 $j(s)$，实际值至少 $w$，证明 (4)。

特别对 $y=z$，$w=\sup J_z^{(2)}$。它无需等于 $L_z(j(s))$，这里没有把共尾度 $j(\theta)\ge\delta$ 的秩当作低共尾连续点。由 (4) 及 $h(x)=p(j(x))$ 在高共尾度的连续性，
$$
                   h(s)\le w,\qquad \operatorname{cf}(w)=\operatorname{cf}(h(s))
                                      =\operatorname{cf}(s)=\theta .
$$
$h(s)$ 是 $J_z^{(2)}$ 的序型。$h$ 严格递增，$\operatorname{cf}(s)\ge\delta$，任一允许 $t<j(s)$ 的源短支撑在 $s$ 内有界，故 $h(s)=\sup_{\xi<s}h(\xi)$。两边共尾度相同。没有使用 $j(s)$ 的连续性。

因此 $H=E_w^{(2)}$ 含全部闭无界集并集中于 $S_\theta^C$，从而 $k(H)=H$。$w<k(z)$，把非末点商长严格界用 $k$ 转移，得 $\Lambda(H)<k(j(M))$。因 $\Lambda(H)$ 被 $k$ 固定，必有
$$
 \Lambda_C(E_w^{(2)})<j(M)<j(C)=\Lambda_C(E_w).
$$
这在第一处分歧给出商长的严格分离。

## 5　有限参数和两层闭合

若 $p$ 是 $z+1$ 上的任意非空有限元组，编码 $y$ 必低于 $w$，因为 $w$ 对二次允许的规范有限元编码闭合。因此 $E_y^{(2)}=E_y$。对联合求值，
$$
              J_p^{(2)}=J_p\cap w .
$$
若 $p$ 含 $z$，就是 (4)。否则 $y<z$，$\Lambda(E_y)<j(M)$，允许秩全是二次允许，按同一比较得 $J_y^{(2)}=J_y\subset z$。所以第62轮高支中 $D[p]$ 对 $p$ 的全部坐标不超过 $z$ 时，在 $z$ 以内用二次允许函数重算，所得相对闭点不变。未将末点参数 $z$ 当作二次允许序数。

**范围。** (1) 与 (2) 不预设 $a(F)$ 的共尾度。$w$ 提供一种量化两张表差异的方式。$I(C)=s$ 和 $m_{G,F}(C)=C$ 仍没有由此得到。
