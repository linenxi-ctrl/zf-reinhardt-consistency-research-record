import GraphInterpretation
import RankRestriction
/- 消去二重子类型，使用同一个由低层集合图解出的函数。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M N : Type u} {F : Type} {n : Nat} {A : Structure F M} {C : Structure F N}

structure IsoTo (A : Structure F M) (C : Structure F N) (e : M → N) : Prop where
  inj : Function.Injective e
  onto : ∀ y : N, ∃ x, e x = y
  mem : ∀ x y, A.mem x y ↔ C.mem (e x) (e y)
  op : ∀ f x, e (A.op f x) = C.op f (e x)

namespace IsoTo
variable {e : M → N} (i : IsoTo A C e)
include i
theorem term (t : Term F n) (ρ : Val M n) :
    e (t.eval A ρ) = t.eval C (e ∘ ρ) := by
  induction t with
  | var => rfl
  | app f t ih => rw [Term.eval, Term.eval, i.op, ih]

theorem truth (p : Formula F n) (ρ : Val M n) :
    p.holds A ρ ↔ p.holds C (e ∘ ρ) := by
  induction p with
  | bot => rfl
  | eq t u =>
    rw [Formula.holds, Formula.holds, ← i.term t, ← i.term u]
    exact ⟨congrArg e, fun h => i.inj h⟩
  | mem t u =>
    rw [Formula.holds, Formula.holds, ← i.term t, ← i.term u, i.mem]
  | conj p q ih jh | disj p q ih jh | imp p q ih jh | iff p q ih jh =>
    rw [Formula.holds, Formula.holds, ih, jh]
  | all p ih =>
    rw [Formula.holds, Formula.holds]
    constructor
    · intro f y
      obtain ⟨x,rfl⟩ := i.onto y
      rw [← push_map, ← ih]
      exact f x
    · intro f x
      rw [ih, push_map]
      exact f (e x)
  | ex p ih =>
    rw [Formula.holds, Formula.holds]
    constructor
    · rintro ⟨x,h⟩
      refine ⟨e x,?_⟩
      rw [← push_map, ← ih]
      exact h
    · rintro ⟨y,h⟩
      obtain ⟨x,rfl⟩ := i.onto y
      exact ⟨x, (ih _).mpr (by rw [push_map]; exact h)⟩

theorem sentence (p : Sentence F) (τ : Val M 0) (σ : Val N 0) :
    p.holds A τ ↔ p.holds C σ := by
  have t := i.truth p τ
  have eq : e ∘ τ = σ := funext fun j => Fin.elim0 j
  exact eq ▸ t

theorem models (T : Theory F) : A.models T ↔ C.models T := by
  constructor
  · rintro ⟨⟨x⟩,h⟩
    exact ⟨⟨e x⟩,fun p hp τ => (i.sentence p Fin.elim0 τ).mp (h p hp _)⟩
  · rintro ⟨⟨y⟩,h⟩
    obtain ⟨x,_⟩ := i.onto y
    exact ⟨⟨x⟩,fun p hp τ => (i.sentence p τ Fin.elim0).mpr (h p hp _)⟩
end IsoTo

variable {r : Rel M} {D b c : M} {f : Inside r b → Inside r b}

noncomputable def totalize (tr : Trans r D) (hb : r b D) (f : Inside r b → Inside r b) :
    Inside r D → Inside r D := by
  classical
  exact fun x => if t : r x.val b then
    ⟨(f ⟨x.val,t⟩).val,tr b hb _ (f ⟨x.val,t⟩).property⟩ else x

theorem totalize_in (tr : Trans r D) (hb : r b D) (x : Inside r D) (hx : r x.val b) :
    (totalize tr hb f x).val = (f ⟨x.val,hx⟩).val := by
  simp only [totalize,dite_eq_left hx]

theorem Represents.total_code (g : Represents r b c f) (tr : Trans r D) (hb : r b D) :
    CodeOn r D b c (totalize tr hb f) := by
  classical
  intro x y
  by_cases hx : r x.val b
  · have eq := totalize_in (f := f) tr hb x hx
    constructor
    · rintro (⟨_,hy,entry⟩ | ⟨e,_⟩)
      · exact Subtype.ext (eq.trans (congrArg Subtype.val
          ((g ⟨x.val,hx⟩ ⟨y.val,hy⟩).mp entry)))
      · exact (e hx).elim
    · intro e
      have e' : (f ⟨x.val,hx⟩).val = y.val := eq.symm.trans (congrArg Subtype.val e)
      have hy : r y.val b := e' ▸ (f ⟨x.val,hx⟩).property
      exact .inl ⟨hx,hy,(g _ ⟨y.val,hy⟩).mpr (Subtype.ext e')⟩
  · rw [totalize, dite_eq_right hx]
    constructor
    · rintro (⟨u,_⟩ | ⟨_,e⟩)
      · exact (hx u).elim
      · exact Subtype.ext e
    · exact fun e => .inr ⟨hx,congrArg Subtype.val e⟩

theorem total_stable (tr : Trans r D) (hb : r b D) (f : Inside r b → Inside r b) :
    Stable (func r D (totalize tr hb f)) ⟨b,hb⟩ := by
  intro _ x hx
  change r (totalize tr hb f x).val b
  rw [totalize_in tr hb x hx]
  exact (f _).property

def flatten (b : Inside r D) : Inside (insideRel r D) b → Inside r b.val :=
  fun x => ⟨x.val.val,x.property⟩

theorem flatten_iso (tr : Trans r D) (hb : r b D) (f : Inside r b → Inside r b) :
    IsoTo ((func r D (totalize tr hb f)).slice ⟨b,hb⟩ (total_stable tr hb f))
      (func r b f) (flatten (r := r) ⟨b,hb⟩) := by
  constructor
  · exact fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : Inside r b => z.val) he))
  · exact fun y => ⟨⟨⟨y.val,tr b hb y.val y.property⟩,y.property⟩,rfl⟩
  · exact fun _ _ => Iff.rfl
  · exact fun _ x => Subtype.ext (totalize_in tr hb x.val x.property)

theorem model_of_slice {A : SetStructure M} {C : SetStructure N} {e : M → N}
    (i : IsoTo A C e) (co : Core A.mem) (sep : Separation A) (rep : Replacement A)
    (eg : Elementary C.mem C.j) (crit : CriticalWitness C.mem C.j) : ModelOfZFJ C := by
  have h : Elementary A.mem A.j := by
    intro n p
    apply (Q.holds_elem A () p Fin.elim0).mp
    exact (i.sentence _ _ Fin.elim0).mpr ((Q.holds_elem C () p _).mpr (eg p))
  have cp := (critical_iff co h).mp ((Q.holds_crit A () Fin.elim0).mp
      ((i.sentence _ _ Fin.elim0).mpr ((Q.holds_crit C () _).mpr crit)))
  obtain ⟨k,hk⟩ := cp
  exact (models_iff C).mp ((i.models ZFJ).mp ((models_iff A).mpr
    ⟨⟨k⟩,co,sep,rep,h,⟨k,hk.moved⟩,⟨k,hk⟩⟩))

#print axioms IsoTo.truth
#print axioms Represents.total_code
#print axioms flatten_iso
#print axioms model_of_slice
end RJ
