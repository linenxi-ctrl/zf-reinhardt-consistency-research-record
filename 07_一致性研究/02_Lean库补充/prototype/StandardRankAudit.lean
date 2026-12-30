import BerkeleyHeight
/- 将 SelfGraph 对外部标准公式的保持单独暴露为来源审计接口。
   这里量化全部有限赋值，不能替代来源模型内部的非标准公式码保真。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {D G k : M}

def StandardFormulaTransfer (D _G : M) (g : Inside r D → Inside r D) : Prop :=
  ∀ {n} (p : Formula Empty n) (ρ : Val (Inside r D) n),
    p.holds (pureStruct (insideRel r D)) (g ∘ ρ) ↔
      p.holds (pureStruct (insideRel r D)) ρ

theorem SelfGraph.standard_formula_transfer (s : SelfGraph r D G k) (c : Core r) :
    ∃ g, Represents r D G g ∧ StandardFormulaTransfer (r := r) D G g := by
  obtain ⟨g,code,el,_,_,_⟩ := s.decode c
  exact ⟨g,code,fun p ρ => el p ρ⟩

theorem SelfGraph.graph_total_unique (s : SelfGraph r D G k) :
    ∀ x, r x D → ∃ y, r y D ∧ Entry r G x y ∧
      ∀ z, r z D → Entry r G x z → z = y := by
  intro x hx
  obtain ⟨y,hy,ey,unique⟩ := s.1 x hx
  refine ⟨y,hy,ey,?_⟩
  intro z hz ez
  exact unique z hz ez

#print axioms StandardFormulaTransfer
#print axioms SelfGraph.standard_formula_transfer
#print axioms SelfGraph.graph_total_unique
#check SelfGraph.standard_formula_transfer
#check SelfGraph.graph_total_unique
end RJ
