import DomainReplacement
/- 对一元纯公式 p，用最小满足序数 α 作低域界。
   仅在 α 严格低于最小 rank Berkeley 时要求所有 a∈V_α 上的替代。 -/
set_option autoImplicit false
namespace RJ.Long
open RJ.Q Formula SepFix
universe u
variable {M : Type u} {r : Rel M} {A : SetStructure M} {n : Nat}
abbrev Test := Formula Empty 1

def At (r : Rel M) (p : Test) (x : M) := p.holds (pureStruct r) (push x Fin.elim0)
def one (p : Test) (t : Term Empty n) : Formula Empty n := p.subst id (push t Fin.elim0)
def Allowed (r : Rel M) (p : Test) (x : M) :=
  ∃ b, FirstRB r b ∧ ∃ i, r i b ∧ LeastOrd r (At r p) i ∧ ∃ V, RankAt r i V ∧ r x V

def guard (p : Test) : Test :=
  ex (conj (one leastTest v0) (ex (conj (mem v0 v1)
    (conj (one (leastOrd p) v0) (atRank v2 v0)))))

@[simp] theorem holds_one (r : Rel M) (p : Test) (t : Term Empty n) (ρ : Val M n) :
    (one p t).holds (pureStruct r) ρ ↔ At r p (t.eval (pureStruct r) ρ) := by
  simp only [one,holds_plug,val_push,val_nil]
  rfl

theorem holds_guard (r : Rel M) (p : Test) (x : M) :
    At r (guard p) x ↔ Allowed r p x := by
  unfold At
  simp only [guard,holds,holds_one,holds_atRank,At,SepFix.holds_first,holds_leastOrd]
  rfl

def body (q : Formula Unit (n+2)) : Formula Unit (n+1) :=
  imp (all (imp (mem v0 v1) (ex (conj
    (q.subst id (push v0 (push v1 (pars n 3))))
    (all (imp (q.subst id (push v0 (push v2 (pars n 4)))) (eq v0 v1)))))))
  (ex (all (iff (mem v0 v1)
    (ex (conj (mem v0 v3) (q.subst id (push v1 (push v0 (pars n 4)))))))))

theorem holds_body (A : SetStructure M) (q : Formula Unit (n+2)) (ρ : Val M n) (a : M) :
    (body q).holds A (push a ρ) ↔ Replaces A.mem a
      (fun x y => q.holds A (push y (push x ρ))) := by
  simp only [body,holds,holds_plug,val_push]
  rfl

def localRep (p : Test) (q : Formula Unit (n+2)) : Sentence Unit :=
  (all (imp (Pure.raise (one (guard p) v0)) (body q))).close

theorem holds_localRep (A : SetStructure M) (p : Test) (q : Formula Unit (n+2)) (τ : Val M 0) :
    (localRep p q).holds A τ ↔ ∀ (ρ : Val M n) (a : M), Allowed A.mem p a →
      Replaces A.mem a (fun x y => q.holds A (push y (push x ρ))) := by
  rw [localRep,holds_close]
  refine forall_congr' fun ρ => forall_congr' fun a => ?_
  rw [holds,Pure.holds_raise,holds_one,holds_guard,holds_body]
  rfl

inductive Local (B : Theory Empty) : Theory Unit where
  | basic (p : Sentence Unit) : Fragment B p → Local B p
  | rep {n : Nat} (p : Test) (q : Formula Unit (n+2)) : Local B (localRep p q)
abbrev T_local := Local ZF

theorem models_local (A : SetStructure M) (B : Theory Empty) :
    A.models (Local B) ↔ A.models (Fragment B) ∧ ∀ p a, Allowed A.mem p a → RepAt A a := by
  constructor
  · rintro ⟨ne,h⟩
    refine ⟨⟨ne,fun p hp => h p (.basic p hp)⟩,?_⟩
    intro p a ha n q ρ
    exact (holds_localRep _ _ _ _).mp (h _ (.rep p q) Fin.elim0) ρ a ha
  · rintro ⟨⟨ne,h⟩,s⟩
    refine ⟨ne,?_⟩
    intro p hp τ
    cases hp with
    | basic q hq => exact h _ hq τ
    | rep b q => exact (holds_localRep _ _ _ _).mpr (fun ρ a ha => s b a ha q ρ)

theorem target_local (m : ModelOfZFJ A) : A.models T_local :=
  (models_local _ _).mpr ⟨((exact_gap _).mp m).1,fun _ a _ {_} p ρ => m.replacement p ρ a⟩

#print axioms holds_one
#print axioms holds_guard
#print axioms holds_body
#print axioms holds_localRep
#print axioms models_local
#print axioms target_local
#check models_local
end RJ.Long

