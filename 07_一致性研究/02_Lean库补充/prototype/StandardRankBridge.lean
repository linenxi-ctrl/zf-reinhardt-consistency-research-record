import StandardRankAudit
import BerkeleyHeight
/- 将已编码的 RankBerkeley 见证显式接到同一 SelfGraph、Sat.InternalElem
   和外部标准纯公式保持。该定理不声明文献标准句子与编码句子的等价。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {b κ D : M}

theorem RankBerkeley.lowGraph_standard
    (rb : RankBerkeley r b) (lt : r b κ) (o : Ord r κ)
    {B : M} (rank : RankAt r κ B) (c : Core r) :
    ∃ p G, ∃ g : Inside r B → Inside r B,
      r p b ∧ SelfGraph r B G p ∧
      Sat.InternalElem r B G ∧
      Represents r B G g ∧
      StandardFormulaTransfer (r := r) B G g ∧
      Elementary (insideRel r B) g := by
  obtain ⟨p,G,pb,sg⟩ := rb.lowGraph lt o rank
  obtain ⟨g,cod,tf⟩ := sg.standard_formula_transfer c
  exact ⟨p,G,g,pb,sg,sg.2.2,cod,tf,tf⟩

#print axioms RankBerkeley.lowGraph_standard
#check RankBerkeley.lowGraph_standard
end RJ
