import TowerTruth
import DefinedClass
/- 给定纯测度一侧的模型，在同一论域、同一成员关系上解释目标全部模式。 -/
set_option autoImplicit false
namespace RJ.UF
universe u
variable {M : Type u} {A : SetStructure M} {j : M → M}

theorem Reconstruct.defines (h : Reconstruct A.mem A.j j)
    (c : Coherent A.mem A.j) (z : ZFBase A.mem) :
    DefinesOp A (expand A.mem j) Q.gives :=
  ⟨rfl,fun x y => (Q.holds_gives A x y).trans (h.graph c z x y)⟩

theorem Reconstruct.model (h : Reconstruct A.mem A.j j)
    (c : Coherent A.mem A.j) (z : ZFExpansion A) :
    ModelOfZFJ (expand A.mem j) :=
  ((h.defines c z.base).expansion z).model (h.elementary c z.base) (h.moved c z.base)

theorem to_target (t : A.models S_tower) :
    ∃ j, Reconstruct A.mem A.j j ∧ DefinesOp A (expand A.mem j) Q.gives ∧
      ModelOfZFJ (expand A.mem j) := by
  obtain ⟨z,c⟩ := (models_tower A).mp t
  obtain ⟨j,h⟩ := c.function z.base
  exact ⟨j,h,h.defines c z.base,h.model c z⟩

theorem tower_relative (t : Y.Con S_tower) : Y.Con ZFJ := by
  obtain ⟨_,_,h⟩ := Y.completeness Y.unitCode t
  obtain ⟨_,_,_,m⟩ := to_target h
  exact Y.model_implies_consistent m

#print axioms Reconstruct.defines
#print axioms Reconstruct.model
#print axioms to_target
#print axioms tower_relative
#check to_target
#check tower_relative
end RJ.UF

