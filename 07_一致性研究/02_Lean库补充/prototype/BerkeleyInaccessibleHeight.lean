import BerkeleyHeight
import RankRegular
import ScaleRankSeparation
/- 两个已编码 rank Berkeley 见证在闭合高度上给出显式 RankInaccessible。
   该定理只连接已有结构，不把来源相容性或完整 V→V 嵌入写入结论。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {b d : M}

theorem RankBerkeley.closed_above_inaccessible
    (rd : RankBerkeley r d) (z : ZFBase r)
    (rb : RankBerkeley r b) (bd : r b d) :
    ∃ k, r b k ∧ r k d ∧ RankInaccessible r k := by
  obtain ⟨k,bk,kd,ch⟩ := rd.closed_above z rb bd
  obtain ⟨w,wb,ind⟩ := rb.1.2
  have wk : r w k := (ch.1.1 b bk) w wb
  exact ⟨k,bk,kd,ch.inaccessible z wk ind⟩

theorem RankBerkeley.closed_above_scale_separates
    (rd : RankBerkeley r d) (z : ZFBase r)
    (rb : RankBerkeley r b) (bd : r b d) :
    ∃ κ, r b κ ∧ r κ d ∧
      ∀ q t D, Long.Scale r q t κ → RankAt r κ D → ¬ r q D := by
  obtain ⟨κ,bκ,κd,ri⟩ := rd.closed_above_inaccessible z rb bd
  exact ⟨κ,bκ,κd,fun q t D s rank => s.noCofinal_separates_rank z ri rank⟩

#print axioms RankBerkeley.closed_above_inaccessible
#print axioms RankBerkeley.closed_above_scale_separates
#check RankBerkeley.closed_above_inaccessible
#check RankBerkeley.closed_above_scale_separates
end RJ
