import ReinhardtPrototype
/- 一般相对化。小论域不需要外部良基性，参数由任意元组表示。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {F : Type} {n m : Nat} {r : Rel M} {B : M}

abbrev Inside (r : Rel M) (B : M) := {x : M // r x B}
def insideRel (r : Rel M) (B : M) : Rel (Inside r B) := fun x y => r x.val y.val
def Stable (A : Structure F M) (B : M) :=
  ∀ (f : F) (x : M), A.mem x B → A.mem (A.op f x) B
def Structure.slice (A : Structure F M) (B : M) (s : Stable A B) :
    Structure F (Inside A.mem B) where
  mem := insideRel A.mem B
  op f x := ⟨A.op f x.val, s f x.val x.property⟩

theorem stable_of_elem (A : SetStructure M) (j : Elementary A.mem A.j)
    (fix : A.j B = B) : Stable A B := by
  intro f x hx
  have h := (j.embedding.map_mem x B).mpr hx
  rw [fix] at h
  exact h

def Formula.relativize {n m : Nat} (b : Term F m) (ts : Fin n → Term F m) :
    Formula F n → Formula F m
  | .bot => .bot
  | .eq t u => .eq (t.subst id ts) (u.subst id ts)
  | .mem t u => .mem (t.subst id ts) (u.subst id ts)
  | .conj p q => .conj (relativize b ts p) (relativize b ts q)
  | .disj p q => .disj (relativize b ts p) (relativize b ts q)
  | .imp p q => .imp (relativize b ts p) (relativize b ts q)
  | .iff p q => .iff (relativize b ts p) (relativize b ts q)
  | .all p => .all (.imp (.mem (.var 0) b.up) (relativize b.up (liftSub ts) p))
  | .ex p => .ex (.conj (.mem (.var 0) b.up) (relativize b.up (liftSub ts) p))

variable (A : Structure F M) (s : Stable A B)
theorem Term.eval_slice (t : Term F n) (ts : Fin n → Term F m)
    (ρ : Val M m) (η : Val (Inside A.mem B) n)
    (agree : ∀ i, (ts i).eval A ρ = (η i).val) :
    (t.subst id ts).eval A ρ = (t.eval (A.slice B s) η).val := by
  induction t with
  | var i => exact agree i
  | app a t ih =>
    rw [subst, eval, ih]
    rfl

theorem agree_under (ts : Fin n → Term F m) (ρ : Val M m) (η : Val (Inside A.mem B) n)
    (agree : ∀ i, (ts i).eval A ρ = (η i).val) (x : Inside A.mem B) :
    ∀ i, (liftSub ts i).eval A (push x.val ρ) = (push x η i).val := by
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact (Term.eval_up (ts i) A x.val ρ).trans (agree i)

theorem Formula.holds_relativize (p : Formula F n) (b : Term F m)
    (ts : Fin n → Term F m) (ρ : Val M m) (η : Val (Inside A.mem B) n)
    (hb : b.eval A ρ = B) (agree : ∀ i, (ts i).eval A ρ = (η i).val) :
    (p.relativize b ts).holds A ρ ↔ p.holds (A.slice B s) η := by
  induction p generalizing m with
  | bot => exact Iff.rfl
  | eq t u =>
    rw [relativize, holds, Term.eval_slice A s t ts ρ η agree,
      Term.eval_slice A s u ts ρ η agree, holds]
    exact ⟨Subtype.ext, congrArg Subtype.val⟩
  | mem t u =>
    rw [relativize, holds, Term.eval_slice A s t ts ρ η agree,
      Term.eval_slice A s u ts ρ η agree]
    rfl
  | conj p q hp hq | disj p q hp hq | imp p q hp hq | iff p q hp hq =>
    rw [relativize, holds, hp b ts ρ η hb agree, hq b ts ρ η hb agree]
    rfl
  | all p ih =>
    rw [relativize, holds, holds]
    constructor
    · intro h x
      refine (ih b.up (liftSub ts) (push x.val ρ) (push x η)
        ((Term.eval_up b A x.val ρ).trans hb) (agree_under A ts ρ η agree x)).mp (h x.val ?_)
      rw [holds, Term.eval_up, hb]
      exact x.property
    · intro h x hx
      rw [holds, Term.eval_up, hb] at hx
      let y : Inside A.mem B := ⟨x,hx⟩
      exact (ih b.up (liftSub ts) (push x ρ) (push y η)
        ((Term.eval_up b A x ρ).trans hb) (agree_under A ts ρ η agree y)).mpr (h y)
  | ex p ih =>
    rw [relativize, holds, holds]
    constructor
    · rintro ⟨x, hx, ht⟩
      rw [holds, Term.eval_up, hb] at hx
      let y : Inside A.mem B := ⟨x,hx⟩
      exact ⟨y, (ih b.up (liftSub ts) (push x ρ) (push y η)
        ((Term.eval_up b A x ρ).trans hb) (agree_under A ts ρ η agree y)).mp ht⟩
    · rintro ⟨x,hx⟩
      refine ⟨x.val, ?_, (ih b.up (liftSub ts) (push x.val ρ) (push x η)
        ((Term.eval_up b A x.val ρ).trans hb) (agree_under A ts ρ η agree x)).mpr hx⟩
      rw [holds, Term.eval_up, hb]
      exact x.property

def restrict (g : M → M) (B : M) (closed : ∀ x, r x B → r (g x) B) :
    Inside r B → Inside r B := fun x => ⟨g x.val, closed x.val x.property⟩

theorem pure_rel {n} (p : Formula Empty n) (ρ : Val (Inside r B) n) :
    (p.relativize Q.v0 (fun i => .var i.succ)).holds (pureStruct r)
      (push B (Subtype.val ∘ ρ)) ↔ p.holds (pureStruct (insideRel r B)) ρ := by
  have stable : Stable (pureStruct r) B := fun f => nomatch f
  have h := Formula.holds_relativize (pureStruct r) stable p Q.v0 (fun i => .var i.succ)
    (push B (Subtype.val ∘ ρ)) ρ rfl (fun i => rfl)
  have eq : (pureStruct r).slice B stable = pureStruct (insideRel r B) := by
    unfold Structure.slice pureStruct
    congr
    funext f
    cases f
  rw [eq] at h
  exact h

theorem Elementary.restrict_at {g : M → M} (e : Elementary r g) (fix : g B = B)
    (cl : ∀ x, r x B → r (g x) B) :
    Elementary (insideRel r B) (restrict g B cl) := by
  intro n p ρ
  rw [← pure_rel p (restrict g B cl ∘ ρ), ← pure_rel p ρ]
  have h := e (p.relativize Q.v0 (fun i => .var i.succ)) (push B (Subtype.val ∘ ρ))
  rw [push_map, fix] at h
  exact h

#print axioms Formula.holds_relativize
#print axioms Elementary.restrict_at
#print axioms stable_of_elem
end RJ
