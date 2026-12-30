# 2026 年文献核查：McCallum 预印本

2026-12-29

公开检索到 Rupert McCallum 的 arXiv:2601.10231《Inconsistency of Reinhardt cardinals with ZF》。arXiv 页面显示该预印本已撤回，当前没有可下载 PDF。页面明确说明撤回原因是文末关于 Skolem 函数连续性的论断存在问题。其摘要声称 ZF 下不存在非平凡 $\Sigma_1$-elementary $j:V_{\lambda+3}\to V_{\lambda+3}$，但撤回状态使其不能作为已证文献使用。

通过 ar5iv 的缓存 HTML 读取到其最终部分。该论证需要把 $V_{\lambda+1}$ 上的 Skolem 函数选择为在由临界序列诱导的乘积拓扑下连续的函数，再用这些连续性把有限树分支拼成全局嵌入。这里同时需要在没有 $V_{\lambda+1}$ 良序的情况下，对任意所需见证取得一族连续 Skolem 函数。作者自己在 arXiv 页面承认这一步有错误。

与本项目的关系：项目一直禁止从逐个存在推出统一代表函数，且第52、58轮已反复记录完整商截面和全体函数代表的障碍。McCallum 论证中的连续 Skolem 函数正落在同一风险区域。不能将该预印本的结论作为外部定理，也不能把其构造直接移植为当前 ZF+$j$ 目标的矛盾证明。

## 补充文献核对：Jeon 2025

Hanul Jeon 的《On a cofinal Reinhardt embedding without Powerset》给出的是 \(\mathsf{ZF}^{-}\)（去掉幂集公理）中的相对一致性结果，来源强度为 \(\mathsf{ZFC}+I_0\)，并使用 \(V_{\lambda+2}\) 层上的嵌入。它不提供当前含完整幂集公理的 \(T_{\rm set}^j\) 的模型，也不反驳本项目的完整不一致性目标。该结果作为“去掉幂集后正面证据存在”的边界记录，不能移植为本项目的相对一致性模型。

## 2026 年补充状态：Mohammd 论文

Marwan Salam Mohammd 的 “Reinhardt Cardinals and Eventually Dominating Functions” 已在 Archive for Mathematical Logic 65(6) (2026), 691–699 发表，DOI 10.1007/S00153-026-01018-2。公开摘要与预印本的核心内容是固定正则 \(\delta>\lambda\) 上不存在 \((j,\delta)\)-small 集合，以及由此得到的根嵌入和最终支配结构。该结果与项目已有的 Reinhardt-rank-boundary.md 和 WellorderedBounds.md 路线相同，不能单独提供完整 ZF 不一致性证明。McCallum 的 arXiv:2601.10231 仍按项目记录视为撤回稿，不能用其结论覆盖这一边界。
