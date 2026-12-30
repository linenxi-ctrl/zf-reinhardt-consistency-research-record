import OrdinalLift
/- 原序型加投影选择与秩层副本在同一个 U 上等价。 -/
set_option autoImplicit false
namespace RJ.UF
universe u
variable {M : Type u} {r : Rel M} {U j : M → M} {A : SetStructure M}

theorem ord_iff_tower (A : SetStructure M) :
    A.models S_ord ↔ A.models S_tower := by
  constructor
  · intro m
    obtain ⟨z,c⟩ := (models_ord _).mp m
    exact (models_tower _).mpr ⟨z,c.coherent z.base⟩
  · intro m
    obtain ⟨z,c⟩ := (models_tower _).mp m
    obtain ⟨k,h,_,t⟩ := to_target m
    have u := h.derivation c z
    exact (models_ord _).mpr ⟨z,c.system,u.ordLayers (A := expand A.mem k) t,
      u.selection (A := expand A.mem k) t⟩

theorem ord_to_target (m : A.models S_ord) :
    ∃ j, Reconstruct A.mem A.j j ∧ DefinesOp A (expand A.mem j) Q.gives ∧
      ModelOfZFJ (expand A.mem j) :=
  to_target ((ord_iff_tower _).mp m)

theorem target_to_ord (t : ModelOfZFJ A) :
    ∃ U, Derivation A.mem A.j U ∧ DefinesOp A (expand A.mem U) Q.derived ∧
      (expand A.mem U).models S_ord := by
  obtain ⟨V,v,d,_⟩ := to_tower t
  exact ⟨V,v,d,v.ord_model t⟩

theorem ord_relative (h : Y.Con S_ord) : Y.Con ZFJ := by
  obtain ⟨_,_,m⟩ := Y.completeness Y.unitCode h
  obtain ⟨_,_,_,t⟩ := ord_to_target m
  exact Y.model_implies_consistent t

theorem ord_equiconsistent : Y.Con S_ord ↔ Y.Con ZFJ :=
  ⟨ord_relative,to_ord⟩

theorem ord_round_trip (m : (expand r U).models S_ord) :
    ∃ j, ModelOfZFJ (expand r j) ∧ Reconstruct r U j ∧ Derivation r j U ∧
      ∀ V, Derivation r j V → V = U :=
  round_trip_tower ((ord_iff_tower _).mp m)

theorem ord_round_trip_target (t : ModelOfZFJ (expand r j)) :
    ∃ U, (expand r U).models S_ord ∧ Derivation r j U ∧ Reconstruct r U j ∧
      ∀ k, Reconstruct r U k → k = j := by
  obtain ⟨V,m,v,c,d⟩ := round_trip_target t
  exact ⟨V,(ord_iff_tower _).mpr m,v,c,d⟩

#print axioms ord_iff_tower
#print axioms ord_to_target
#print axioms target_to_ord
#print axioms ord_equiconsistent
#print axioms ord_round_trip
#print axioms ord_round_trip_target
#check ord_iff_tower
#check ord_equiconsistent
end RJ.UF

