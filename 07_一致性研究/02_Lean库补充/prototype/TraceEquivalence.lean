import OrderLimit
/- 先前的秩层副本假设可完全替换成样本序型无界和子集截面齐全。
   S_height 另说明投影后的偏函数选择也足够。 -/
set_option autoImplicit false
namespace RJ.UF
open Formula
universe u
variable {M : Type u} {r : Rel M} {U j : M → M} {A : SetStructure M}

abbrev S_trace := Extra (conj Q.systemSentence (conj Q.unboundedOrder Q.traces))
abbrev S_height := Extra (conj Q.systemSentence (conj Q.unboundedOrder Q.selection))

theorem models_trace (A : SetStructure M) :
    A.models S_trace ↔ ZFExpansion A ∧ System A.mem A.j ∧
      UnboundedOrder A.mem A.j ∧ Traces A.mem A.j := by
  rw [S_trace,models_extra,holds,holds,Q.holds_systemSentence,Q.holds_unboundedOrder,Q.holds_traces]

theorem models_height (A : SetStructure M) :
    A.models S_height ↔ ZFExpansion A ∧ System A.mem A.j ∧
      UnboundedOrder A.mem A.j ∧ Selection A.mem A.j := by
  rw [S_height,models_extra,holds,holds,Q.holds_systemSentence,Q.holds_unboundedOrder,Q.holds_selection]

theorem height_iff_ord (A : SetStructure M) :
    A.models S_height ↔ A.models S_ord := by
  rw [models_height,models_ord]
  exact ⟨fun ⟨z,c,h,s⟩ => ⟨z,c,h.layers c z,s⟩,
    fun ⟨z,c,o,s⟩ => ⟨z,c,o.unbounded,s⟩⟩

theorem Derivation.trace_model (u : Derivation A.mem A.j U) (t : ModelOfZFJ A) :
    (expand A.mem U).models S_trace :=
  (models_trace _).mpr ⟨(u.defines t.expansion).expansion t.expansion,(u.coherent t).system,
    (u.ordLayers t).unbounded,u.traces t⟩

theorem trace_iff_tower (A : SetStructure M) :
    A.models S_trace ↔ A.models S_tower := by
  constructor
  · intro m
    obtain ⟨z,c,h,tr⟩ := (models_trace A).mp m
    exact (models_tower A).mpr ⟨z,c.trace_coherent tr (h.layers c z) z.base⟩
  · intro m
    obtain ⟨z,c⟩ := (models_tower A).mp m
    obtain ⟨k,h,_,t⟩ := to_target m
    have u := h.derivation c z
    exact (models_trace A).mpr ⟨z,c.system,
      (u.ordLayers (A := expand A.mem k) t).unbounded,u.traces (A := expand A.mem k) t⟩

theorem trace_iff_height (A : SetStructure M) :
    A.models S_trace ↔ A.models S_height := by
  rw [trace_iff_tower,height_iff_ord,ord_iff_tower]

theorem trace_to_target (m : A.models S_trace) :
    ∃ j, Reconstruct A.mem A.j j ∧ DefinesOp A (expand A.mem j) Q.gives ∧
      ModelOfZFJ (expand A.mem j) :=
  to_target ((trace_iff_tower A).mp m)

theorem target_to_trace (t : ModelOfZFJ A) :
    ∃ U, Derivation A.mem A.j U ∧ DefinesOp A (expand A.mem U) Q.derived ∧
      (expand A.mem U).models S_trace := by
  obtain ⟨V,v,d,_⟩ := to_tower t
  exact ⟨V,v,d,v.trace_model t⟩

theorem trace_equiconsistent : Y.Con S_trace ↔ Y.Con ZFJ := by
  constructor
  · intro h
    obtain ⟨_,_,m⟩ := Y.completeness Y.unitCode h
    obtain ⟨_,_,_,t⟩ := trace_to_target m
    exact Y.model_implies_consistent t
  · intro h
    obtain ⟨_,_,m⟩ := Y.completeness Y.unitCode h
    obtain ⟨_,_,_,t⟩ := target_to_trace ((models_iff _).mp m)
    exact Y.soundness t

theorem height_equiconsistent : Y.Con S_height ↔ Y.Con ZFJ := by
  constructor
  · intro h
    obtain ⟨_,_,m⟩ := Y.completeness Y.unitCode h
    exact ord_relative (Y.soundness ((height_iff_ord _).mp m))
  · intro h
    obtain ⟨_,_,m⟩ := Y.completeness Y.unitCode (to_ord h)
    exact Y.soundness ((height_iff_ord _).mpr m)

theorem trace_round_trip (m : (expand r U).models S_trace) :
    ∃ j, ModelOfZFJ (expand r j) ∧ Reconstruct r U j ∧ Derivation r j U ∧
      ∀ V, Derivation r j V → V = U :=
  round_trip_tower ((trace_iff_tower _).mp m)

theorem trace_round_trip_target (t : ModelOfZFJ (expand r j)) :
    ∃ U, (expand r U).models S_trace ∧ Derivation r j U ∧ Reconstruct r U j ∧
      ∀ k, Reconstruct r U k → k = j := by
  obtain ⟨V,m,v,c,d⟩ := round_trip_target t
  exact ⟨V,(trace_iff_tower _).mpr m,v,c,d⟩

#print axioms models_trace
#print axioms models_height
#print axioms trace_iff_tower
#print axioms trace_iff_height
#print axioms trace_to_target
#print axioms target_to_trace
#print axioms trace_equiconsistent
#print axioms height_equiconsistent
#print axioms trace_round_trip
#print axioms trace_round_trip_target
#check models_trace
#check trace_equiconsistent
#check height_equiconsistent
end RJ.UF

