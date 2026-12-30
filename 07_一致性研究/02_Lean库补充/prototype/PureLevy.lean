import ReflectTruth
import NormalizeTarget
/- 不带给定类函数的 ZF 模型中的有限公式反射。临时恒等操作仅用于已有
   反射构造，在语义证明后遗忘，后续局部嵌入来自 rank Berkeley。 -/
set_option autoImplicit false
namespace RJ.Pure
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {A : SetStructure M} {n : Nat}

def dummy (r : Rel M) : SetStructure M := ⟨r,fun _ => id⟩

def dropTerm : Term Unit n → Term Empty n
  | .var i => .var i
  | .app _ t => dropTerm t

def drop : {n : Nat} → Formula Unit n → Formula Empty n
  | _,.bot => .bot
  | _,.eq x y => .eq (dropTerm x) (dropTerm y)
  | _,.mem x y => .mem (dropTerm x) (dropTerm y)
  | _,.conj p q => .conj (drop p) (drop q)
  | _,.disj p q => .disj (drop p) (drop q)
  | _,.imp p q => .imp (drop p) (drop q)
  | _,.iff p q => .iff (drop p) (drop q)
  | _,.all p => .all (drop p)
  | _,.ex p => .ex (drop p)

theorem term_drop (r : Rel M) (t : Term Unit n) (ρ : Val M n) :
    (dropTerm t).eval (pureStruct r) ρ = t.eval (dummy r) ρ := by
  induction t with
  | var => rfl
  | app f t ih => exact ih

theorem holds_drop (r : Rel M) (p : Formula Unit n) (ρ : Val M n) :
    (drop p).holds (pureStruct r) ρ ↔ p.holds (dummy r) ρ := by
  induction p with
  | bot => rfl
  | eq t u | mem t u => rw [drop,holds,term_drop,term_drop]; rfl
  | conj p q a b | disj p q a b | imp p q a b | iff p q a b =>
    simp only [drop,holds,a,b]
  | all p h | ex p h => simp only [drop,holds,h]

theorem expansion (z : ZFBase r) : ZFExpansion (dummy r) := by
  refine ⟨z.core,?_,?_⟩
  · intro n p ρ a
    have e : (fun x => (drop p).holds (pureStruct r) (push x ρ)) =
        (fun x => p.holds (dummy r) (push x ρ)) := funext fun _ => propext (holds_drop _ _ _)
    exact e ▸ (z.sep (drop p) ρ a)
  · intro n p ρ a
    have e : (fun x y => (drop p).holds (pureStruct r) (push y (push x ρ))) =
        (fun x y => p.holds (dummy r) (push y (push x ρ))) :=
      funext fun _ => funext fun _ => propext (holds_drop _ _ _)
    exact e ▸ (z.rep (drop p) ρ a)

def raise (p : Formula Empty n) : Formula Unit n := p.subst Empty.elim Term.var

theorem holds_raise (A : SetStructure M) (p : Formula Empty n) (ρ : Val M n) :
    (raise p).holds A ρ ↔ p.holds (pureStruct A.mem) ρ := by
  rw [raise,holds_subst,reduct_empty]
  rfl

abbrev Test := Σ n, Formula Empty n

theorem levy (z : ZFBase r) (L : List Test) (x : M) :
    ∃ k D, RankAt r k D ∧ LimitHeight r k ∧ r x D ∧
    ∀ u ∈ L, ∀ ρ : Val (Inside r D) u.1,
      u.2.holds (pureStruct (insideRel r D)) ρ ↔ u.2.holds (pureStruct r) (Subtype.val ∘ ρ) := by
  let f : Test → Reflection.TestFormula := fun u => ⟨u.1,raise u.2⟩
  obtain ⟨k,D,h,lim',hx,s,g⟩ := Reflection.levy (expansion z) (L.map f) x
  refine ⟨k,D,h,lim',hx,?_⟩
  intro u hu ρ
  have t := g.correct (f u) (List.mem_map.mpr ⟨u,hu,rfl⟩) ρ
  exact ((holds_raise _ _ _).symm.trans t).trans (holds_raise _ _ _)

theorem wide_above (z : ZFBase r) (x : M) :
    ∃ i D, RankAt r i D ∧ LimitHeight r i ∧ r x D := by
  obtain ⟨i,D,d,l,h,_⟩ := levy z [] x
  exact ⟨i,D,d,l,h⟩

#print axioms term_drop
#print axioms holds_drop
#print axioms expansion
#print axioms holds_raise
#print axioms levy
#print axioms wide_above
#check levy
end RJ.Pure

