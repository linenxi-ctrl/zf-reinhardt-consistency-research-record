import TowerForward
import SeedCopies
/- 正反两个独立模型构造。两种理论共用一元函数签名，但额外公理与解释不同。
   一致性是 YesMetaZFC Hilbert 推导无矛盾，未将可满足性当作定义。 -/
set_option autoImplicit false
namespace RJ.UF
universe u
variable {M : Type u} {A : SetStructure M}

theorem to_tower (t : ModelOfZFJ A) :
    ∃ U, Derivation A.mem A.j U ∧ DefinesOp A (expand A.mem U) Q.derived ∧
      (expand A.mem U).models S_tower := by
  obtain ⟨U,h⟩ := derivation_exists t.expansion
  exact ⟨U,h,h.defines t.expansion,h.model t⟩

theorem reverse_relative (t : Y.Con ZFJ) : Y.Con S_tower := by
  obtain ⟨_,A,h⟩ := Y.completeness Y.unitCode t
  obtain ⟨_,_,_,m⟩ := to_tower ((models_iff A).mp h)
  exact Y.soundness m

theorem tower_equiconsistent : Y.Con S_tower ↔ Y.Con ZFJ :=
  ⟨tower_relative,reverse_relative⟩

theorem same_reduct (r : Rel M) :
    (∃ U, (expand r U).models S_tower) ↔ (∃ j, ModelOfZFJ (expand r j)) := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨j,_,_,m⟩ := to_target h
    exact ⟨j,m⟩
  · rintro ⟨_,h⟩
    obtain ⟨U,_,_,m⟩ := to_tower h
    exact ⟨U,m⟩

#print axioms to_target
#print axioms to_tower
#print axioms tower_relative
#print axioms reverse_relative
#print axioms tower_equiconsistent
#print axioms same_reduct
#check to_target
#check to_tower
#check tower_equiconsistent
#check same_reduct
end RJ.UF

