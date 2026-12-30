# 高临界点外移高度与共尾度（修订）

早稿对原高度全部合格图使用了只对特定见证成立的闭点条件，还把旧高度的共尾度与新高度的共尾度混用。以下取代原论证。记号见[第三轮 §2](../01_主线/AdaptiveCover.md)。

## 1　下界可取任意 $\gamma<\delta$

令 $\mathcal Q_\gamma$ 为固定 $\delta$、临界点在 $(\gamma,\delta)$ 内的极限基数高度上的初等自图。对每个 $\gamma<\delta$ 都存在最小的 $h_\gamma$，使源高于 $h_\gamma$ 的这类图的 $q(h_\gamma)$ 在序数中无界。无需 $j(\gamma)=\gamma$。

反设某个 $\gamma$ 失败。对每个失败的 $\gamma$，定义 $H_\gamma:\delta\to\mathrm{Ord}$，首项 $\delta+1$，后继项为严格超过前项和全部有定义的 $q(H_\gamma(\xi))$ 的最小序数，极限取上确界。失败意味着后继项存在。对未失败的 $\gamma$ 填入空集。整张表 $H=\langle H_\gamma:\gamma<\delta\rangle$ 由 $\delta$ 唯一定义，是集合，故 $j(H)=H$。

取高于该表秩且留有余量的 $j$ 不动极限基数 $\Gamma$。令 $Q_i=j^i(j\restriction V_\Gamma)$。由 $j(H)=H$ 得 $Q_i(H)=H$。取 $c=\operatorname{crit}(Q_i)>\gamma$，则 $Q_i$ 固定 $\gamma$ 和 $H_\gamma$，且 $Q_i\in\mathcal Q_\gamma$。于是
$$
Q_i(H_\gamma(c))=H_\gamma(Q_i(c))\ge H_\gamma(c+1)>Q_i(H_\gamma(c)),
$$
矛盾。所有图固定 $\delta$，因而 $h_\gamma>\delta$。$h_\gamma$ 对 $\gamma$ 单调不减，且 $j(h_\gamma)=h_{j(\gamma)}$。

## 2　严格分层的正确形式

与第三轮相同，最小性给出全部低限制的共同秩界。由替代可固定一张有无界多种延伸高度的低限制。这样的限制必把每个 $a<h_\gamma$ 送到 $h_\gamma$ 以下。否则对同一延伸图复合两次，有 $q^2(a)\ge q(h_\gamma)$ 无界，而 $q^2$ 仍属原图族。此论证只对有无界延伸的限制有效。

若 $q$ 是实际外移见证，$q[h_\gamma]\subseteq h_\gamma$ 且 $h_\gamma<q(h_\gamma)$，则
$$
\gamma<\operatorname{crit}(q)\le\nu_\gamma:=\operatorname{cf}^V(h_\gamma).
$$
否则对长度 $\nu_\gamma$ 的共尾列逐项取像，得到 $q(h_\gamma)$ 的共尾列全在 $h_\gamma$ 以下。故只要 $\nu_\gamma<\delta$ 就有
$$
h_{\nu_\gamma}>h_\gamma.
$$
若相等，就在新门槛下取上述具有无界延伸的低限制及一张外移延伸，得到临界点既大于又不超过 $\nu_\gamma$。此证明没有推出任意单独的高临界点图都固定旧高度。

## 3　完备性的极限

设 $e$ 的源有足够余量，$c=\operatorname{crit}(e)$，$b<e(a)$，$D=\{B\subseteq a:b\in e(B)\}$。对 $\lambda<c$，有 $e(\bigcap_{i<\lambda} B_i)=\bigcap_{i<\lambda}e(B_i)$，故 $D$ 对这些长度的交封闭。

若 $D$ 含 $a$ 的全部尾段，一条共尾列所对应的 $\operatorname{cf}^V(a)$ 个尾段的交为空。因而绝不可能用这种完备性直接合并新高度自身的全部共尾截段。换到 $h_{\nu_\gamma}$ 可保证长度为旧 $\nu_\gamma$ 的交封闭，新高度的共尾度则严格大于旧 $\nu_\gamma$。主线的直接限制改见[真实轮廓下界](../02_覆盖与正规理想分支/ProfileOrbits.md)。

