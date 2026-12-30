import GuardRankModel
/- 对每个 Hilbert 有限支撑取同一批秩界和同一图。保留任意附加的纯理论。 -/
set_option autoImplicit false
namespace RJ.Long
open RJ.Q Formula SepFix
variable {B : Theory Empty}

def HasRep (P : List Test) (s : Sentence Unit) :=
  ∃ p ∈ P, ∃ n, ∃ q : Formula Unit (n+2), s = localRep p q

theorem split_local (L : List (Sentence Unit)) (h : ∀ p ∈ L, Local B p) :
    ∃ R : List (Sentence Unit), (∀ q ∈ R, Fragment B q) ∧
      ∃ P : List Test, ∀ p ∈ L, p ∈ R ∨ HasRep P p := by
  induction L with
  | nil => exact ⟨[],by simp,[],by simp⟩
  | cons p L ih =>
    obtain ⟨R,hR,P,test⟩ := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    cases h p (by simp) with
    | basic _ hq =>
      refine ⟨p :: R,?_,P,?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hv
        · exact hq
        · exact hR u hv
      · intro v hv
        rcases List.mem_cons.mp hv with eq | mem
        · exact .inl (List.mem_cons.mpr (.inl eq))
        exact (test v mem).imp (List.mem_cons_of_mem _) id
    | @rep n b q =>
      refine ⟨R,hR,b :: P,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with eq | mem
      · exact .inr ⟨b,by simp,_,q,eq⟩
      rcases test v mem with u | ⟨p,hp,n,t,eq⟩
      · exact .inl u
      · exact .inr ⟨p,List.mem_cons_of_mem _ hp,n,t,eq⟩

theorem finite_local {X : Type} {m : Rel X} (z : ZFBase m)
    (h : (pureStruct m).models (plusRB B)) (L : List (Sentence Unit))
    (hl : ∀ p ∈ L, Local B p) :
    ∃ (Y : Type) (A : SetStructure Y), A.models (fun p => p ∈ L) := by
  obtain ⟨t,rb⟩ := (models_plus _ _).mp h
  obtain ⟨J,hj,P,sel⟩ := split_local L hl
  obtain ⟨R,hr,test⟩ := split_finite J hj
  obtain ⟨a,_⟩ := z.core.empty
  obtain ⟨d,D,G,g,_,_,ad,_,data,rep,ref⟩ := realize_guard z rb (R.map asTest) P a
  refine ⟨Inside m D,func m D g,⟨⟨a,ad⟩⟩,?_⟩
  intro p hp τ
  rcases sel p hp with hj' | ⟨q,hq,n,u,rfl⟩
  · rcases test _ hj' with c | ⟨q,hq,rfl⟩
    · exact c _ _ data τ
    · exact (Pure.holds_raise _ _ _).mpr ((ref (asTest q)
        (List.mem_map.mpr ⟨q,hq,rfl⟩) τ).mpr (t.2 q (hr _ hq) (Subtype.val ∘ τ)))
  · exact (holds_localRep _ _ _ _).mpr (fun ρ x hx => rep q hq x hx u ρ)

theorem relative_iff (base : ∀ p, ZF p → B p) : Y.Con (plusRB B) ↔ Y.Con (Local B) := by
  constructor
  · intro c
    obtain ⟨X,A,m⟩ := Y.completeness Y.emptyCode c
    have eq : A = pureStruct A.mem := congrArg (Structure.mk A.mem)
      (show A.op = Empty.elim from funext fun i => nomatch i)
    have h : (pureStruct A.mem).models (plusRB B) := eq ▸ m
    have z : ZFBase A.mem := ZFBase.iff_models.mpr
      ⟨h.1,fun p hp => h.2 p (.inl (base _ hp))⟩
    refine Y.con_of_finite ?_
    intro L hl
    obtain ⟨_,_,w⟩ := finite_local z h L hl
    exact Y.soundness w
  · intro c
    exact (SepFix.relative_iff base).mpr (Y.con_mono c (fun p hp => .basic p hp))

theorem single_iff_local : Y.Con S_RB ↔ Y.Con T_local := relative_iff (B := ZF) (fun _ h => h)
theorem fixed_iff_local : Y.Con T_fixed ↔ Y.Con T_local :=
  single_iff_fixed.symm.trans single_iff_local

#print axioms split_local
#print axioms finite_local
#print axioms relative_iff
#print axioms single_iff_local
#print axioms fixed_iff_local
#check relative_iff
#check single_iff_local
#check fixed_iff_local
end RJ.Long

