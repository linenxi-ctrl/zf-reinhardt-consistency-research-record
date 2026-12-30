import ReflectLeast
import JCompact
/- 单个 rank Berkeley 给出保留任意附加纯理论的紧致性构造。
   每个有限片段只反射其中的纯句，扩展分离直接在同一低秩图上成立。 -/
set_option autoImplicit false
namespace RJ.SepFix
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {A : SetStructure M} {B : Theory Empty}

def FromData (p : Sentence Unit) :=
  ∀ (X : Type) (A : SetStructure X), Data A → ∀ τ : Val X 0, p.holds A τ

theorem split_finite (L : List (Sentence Unit)) (h : ∀ p ∈ L, Fragment B p) :
    ∃ R : List (Sentence Empty), (∀ q ∈ R, B q) ∧
      ∀ p ∈ L, FromData p ∨ ∃ q ∈ R, p = Pure.raise q := by
  induction L with
  | nil => exact ⟨[],by simp⟩
  | cons p L ih =>
    obtain ⟨R,hR,test⟩ := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    have push' (a : FromData p) : ∀ q ∈ p :: L, FromData q ∨ ∃ v ∈ R, q = Pure.raise v := by
      intro q hq
      rcases List.mem_cons.mp hq with eq | mem
      · exact .inl (eq.symm ▸ a)
      · exact test q mem
    cases h p (by simp) with
    | base q hq =>
      refine ⟨q :: R,?_,?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hv
        · exact hq
        · exact hR u hv
      · intro v hv
        rcases List.mem_cons.mp hv with eq | mem
        · exact .inr ⟨q,by simp,eq⟩
        rcases test v mem with a | ⟨u,hu,e⟩
        · exact .inl a
        · exact .inr ⟨u,List.mem_cons_of_mem _ hu,e⟩
    | sep q => exact ⟨R,hR,push' (fun _ _ d _ => (holds_sep _ _ _).mpr (d.sep q))⟩
    | elem q => exact ⟨R,hR,push' (fun _ _ d _ => (holds_elem _ _ _ _).mpr (d.elem q))⟩
    | bound => exact ⟨R,hR,push' (fun _ _ d _ => (holds_bound _ _).mpr d.bound)⟩

def asTest (p : Sentence Empty) : Pure.Test := ⟨0,p⟩

theorem finite_model {X : Type} {m : Rel X} (z : ZFBase m)
    (h : (pureStruct m).models (plusRB B)) (L : List (Sentence Unit))
    (hl : ∀ p ∈ L, Fragment B p) :
    ∃ (Y : Type) (A : SetStructure Y), A.models (fun p => p ∈ L) := by
  obtain ⟨t,rb⟩ := (models_plus _ _).mp h
  obtain ⟨R,hr,test⟩ := split_finite L hl
  obtain ⟨a,_⟩ := z.core.empty
  obtain ⟨d,D,G,g,_,_,ad,_,data,ref⟩ := realize_pure z rb (R.map asTest) a
  refine ⟨Inside m D,func m D g,⟨⟨a,ad⟩⟩,?_⟩
  intro p hp τ
  rcases test _ hp with c | ⟨q,hq,rfl⟩
  · exact c _ _ data τ
  · exact (Pure.holds_raise _ _ _).mpr ((ref (asTest q)
      (List.mem_map.mpr ⟨q,hq,rfl⟩) τ).mpr (t.2 q (hr _ hq) (Subtype.val ∘ τ)))

theorem forward {B : Theory Empty} (base : ∀ p, ZF p → B p) :
    Y.Con (plusRB B) → Y.Con (Fragment B) := by
  intro c
  obtain ⟨X,A,m⟩ := Y.completeness Y.emptyCode c
  have eq : A = pureStruct A.mem := congrArg (Structure.mk A.mem)
    (show A.op = Empty.elim from funext fun i => nomatch i)
  have h : (pureStruct A.mem).models (plusRB B) := eq ▸ m
  have z : ZFBase A.mem := ZFBase.iff_models.mpr
    ⟨h.1,fun p hp => h.2 p (.inl (base _ hp))⟩
  refine Y.con_of_finite ?_
  intro L hl
  obtain ⟨_,_,w⟩ := finite_model z h L hl
  exact Y.soundness w

theorem single_to_fixed : Y.Con S_RB → Y.Con T_fixed := forward (B := ZF) (fun _ h => h)

#print axioms split_finite
#print axioms finite_model
#print axioms forward
#print axioms single_to_fixed
#check forward
#check single_to_fixed
end RJ.SepFix

