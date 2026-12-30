import ReflectPair
/- 对任意含一个类函数的 ZF 加一条闭句，消去类函数得到纯成员语言的秩段反射模式。
   本项目把它用于正规细测度塔的组合条件。 -/
set_option autoImplicit false
namespace RJ.Reflection
open RJ.Q Formula
variable {M : Type} {r : Rel M} {A : SetStructure M} {ρ : Val M 5}
  {σ : Sentence Unit} {p : Formula Empty 5}

theorem support_one (h : Test σ p) :
    ∃ L : List TestFormula, ∀ ρ : Val M 5, PairData r σ ρ → Checks r ρ L →
      p.holds (pureStruct r) ρ := by
  cases h with
  | lower =>
    refine ⟨[],fun ρ d _ => ?_⟩
    simp only [holds,holds_rankAt,holds_lim]
    exact d.lower
  | upper =>
    refine ⟨[],fun ρ d _ => ?_⟩
    simp only [holds,holds_rankAt,holds_lim]
    exact d.upper
  | nested => exact ⟨[],fun _ d _ => d.nested⟩
  | inf =>
    refine ⟨[],fun ρ d _ => ?_⟩
    simp only [holds,holds_inductiveSet,Term.eval_up]
    exact d.inf
  | lowGraph => exact ⟨[],fun _ d _ => (holds_graphFn _ _ _ _).mpr d.low⟩
  | highGraph => exact ⟨[],fun _ d _ => (holds_graphFn _ _ _ _).mpr d.high⟩
  | law => exact ⟨[],fun _ d _ => d.law⟩
  | @same n q => exact ⟨[⟨n,q⟩],fun _ _ c => c ⟨n,q⟩ (by simp)⟩

theorem support (J : List (Formula Empty 5)) (h : ∀ p ∈ J, Test σ p) :
    ∃ L : List TestFormula, ∀ ρ : Val M 5, PairData r σ ρ → Checks r ρ L →
      ∀ p ∈ J, p.holds (pureStruct r) ρ := by
  induction J with
  | nil => exact ⟨[],by simp⟩
  | cons q J ih =>
    obtain ⟨L,s⟩ := support_one (r := r) (h q (by simp))
    obtain ⟨K,t⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    refine ⟨L ++ K,?_⟩
    intro ρ d c p hp
    rcases List.mem_cons.mp hp with rfl | h'
    · exact s ρ d (fun u hu => c u (List.mem_append.mpr (.inl hu)))
    · exact t ρ d (fun u hu => c u (List.mem_append.mpr (.inr hu))) p h'

theorem reduct (m : A.models (UF.Extra σ)) : (pureStruct A.mem).models (source ZF σ) := by
  obtain ⟨z,hs⟩ := (UF.models_extra _ _).mp m
  refine ⟨m.1,?_⟩
  rintro _ (h | ⟨J,hJ,rfl⟩) τ
  · exact (ZFBase.iff_models.mp z.base).2 _ h τ
  · obtain ⟨L,hL⟩ := support (r := A.mem) J hJ
    obtain ⟨x⟩ := m.1
    obtain ⟨ρ,_,d,c⟩ := realize_pair z hs L x
    exact (Diagram.holds_existential _ _ _).mpr ⟨ρ,
      (Diagram.holds_conjList _ _ _).mpr (hL ρ d c)⟩

theorem eliminate (σ : Sentence Unit) :
    Y.Con (source ZF σ) ↔ Y.Con (UF.Extra σ) := by
  constructor
  · exact fun c => forward (Y.con_mono c (fun _ h => h.imp (fun t => .base t) id))
  · intro h
    obtain ⟨_,_,m⟩ := Y.completeness Y.unitCode h
    exact Y.soundness (reduct m)

theorem eliminate_Zermelo (σ : Sentence Unit) :
    Y.Con (source Zermelo σ) ↔ Y.Con (UF.Extra σ) :=
  ⟨forward,fun h => Y.con_mono ((eliminate σ).mpr h)
    (fun _ c => c.imp (fun t => .base t) id)⟩

theorem target_reduct (t : ModelOfZFJ A) : (pureStruct A.mem).models (S_ref ZF) := by
  obtain ⟨U,_,_,m⟩ := UF.target_to_trace t
  exact reduct (A := expand A.mem U) m

theorem pure_equiconsistent : Y.Con (S_ref ZF) ↔ Y.Con ZFJ :=
  (eliminate traceLaw).trans UF.trace_equiconsistent

theorem pure_equiconsistent_Zermelo : Y.Con (S_ref Zermelo) ↔ Y.Con ZFJ :=
  (eliminate_Zermelo traceLaw).trans UF.trace_equiconsistent

#print axioms support
#print axioms reduct
#print axioms eliminate
#print axioms eliminate_Zermelo
#print axioms target_reduct
#print axioms pure_equiconsistent
#print axioms pure_equiconsistent_Zermelo
#check target_reduct
#check pure_equiconsistent
#check pure_equiconsistent_Zermelo
end RJ.Reflection
