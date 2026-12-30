import HierarchyExists
/- 纯集合语言中的初等性。用对布尔运算与量词封闭的关系族代替引用外部真谓词。
   赋值用 Kuratowski 对逐个压栈。空上下文可以以任意栈为底。 -/
set_option autoImplicit false
namespace RJ
namespace Sat
universe u
variable {M : Type u} {r : Rel M} {D U P L G : M} {n : Nat}

def Stacks (r : Rel M) (D U : M) :=
  ∀ s, r s U → ∀ x, r x D → ∀ t, KPair r t x s → r t U
def Heads (r : Rel M) (D U P : M) :=
  ∃ p, r p P ∧ ∀ s, r s U → ∀ x, r x D → ∀ t, KPair r t x s →
    ∀ y, r y D → (Entry r p t y ↔ x = y)
def Shifts (r : Rel M) (D U P : M) :=
  ∀ p, r p P → ∃ q, r q P ∧ ∀ s, r s U → ∀ x, r x D → ∀ t, KPair r t x s →
    ∀ y, r y D → (Entry r q t y ↔ Entry r p s y)

def Start (r : Rel M) (U L : M) := ∃ s t, r s U ∧ r t U ∧ Entry r L s t
def Lift (r : Rel M) (D G U L : M) :=
  ∀ s t, r s U → r t U → Entry r L s t →
    ∀ x y, r x D → r y D → Entry r G x y →
    ∀ v w, KPair r v x s → KPair r w y t → Entry r L v w

inductive Stack (r : Rel M) (D U : M) : {n : Nat} → Val (Inside r D) n → M → Prop where
  | nil (ρ : Val (Inside r D) 0) {s : M} : r s U → Stack r D U ρ s
  | cons {n : Nat} {ρ : Val (Inside r D) n} {s t : M} (x : Inside r D) :
      Stack r D U ρ s → KPair r t x.val s → Stack r D U (push x ρ) t

theorem Stack.mem {ρ : Val (Inside r D) n} {s : M}
    (h : Stack r D U ρ s) (st : Stacks r D U) : r s U := by
  induction h with
  | nil _ hs => exact hs
  | cons x _ ht ih => exact st _ ih _ x.property _ ht

theorem Stack.split {ρ : Val (Inside r D) (n+1)} {t : M}
    (h : Stack r D U ρ t) :
    ∃ s, Stack r D U (fun i : Fin n => ρ i.succ) s ∧ KPair r t (ρ 0).val s := by
  cases h with
  | cons _ k ht => exact ⟨_,k,ht⟩

theorem Stack.project (st : Stacks r D U) (hd : Heads r D U P)
    (sh : Shifts r D U P) (i : Fin n) :
    ∃ p, r p P ∧ ∀ (ρ : Val (Inside r D) n) s, Stack r D U ρ s →
      ∀ y, r y D → (Entry r p s y ↔ (ρ i).val = y) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      obtain ⟨p,hp,h⟩ := hd
      refine ⟨p,hp,?_⟩
      intro ρ t ht
      obtain ⟨s,hs,ts⟩ := ht.split
      exact h s (hs.mem st) _ (ρ 0).property t ts
    | succ i =>
      obtain ⟨p,hp,proj⟩ := ih i
      obtain ⟨q,hq,h⟩ := sh p hp
      refine ⟨q,hq,?_⟩
      intro ρ t ht y hy
      obtain ⟨s,hs,ts⟩ := ht.split
      exact (h s (hs.mem st) _ (ρ 0).property t ts y hy).trans (proj _ s hs y hy)

theorem Stack.project_term (st : Stacks r D U) (hd : Heads r D U P)
    (sh : Shifts r D U P) (a : Term Empty n) :
    ∃ p, r p P ∧ ∀ (ρ : Val (Inside r D) n) s, Stack r D U ρ s →
      ∀ y, r y D → (Entry r p s y ↔
        (a.eval (pureStruct (insideRel r D)) ρ).val = y) := by
  cases a with
  | var i => exact project st hd sh i
  | app f _ => exact nomatch f

theorem matched (c : Core r) (st : Stacks r D U)
    (init : Start r U L) (lift : Lift r D G U L)
    {g : Inside r D → Inside r D} (hg : Represents r D G g)
    (ρ : Val (Inside r D) n) :
    ∃ s t, Stack r D U ρ s ∧ Stack r D U (g ∘ ρ) t ∧ Entry r L s t := by
  induction n with
  | zero =>
    obtain ⟨s,t,hs,ht,h⟩ := init
    exact ⟨s,t,.nil _ hs,.nil _ ht,h⟩
  | succ n ih =>
    let x := ρ 0
    let τ : Val (Inside r D) n := fun i => ρ i.succ
    obtain ⟨s,t,hs,ht,h⟩ := ih τ
    obtain ⟨v,hv⟩ := c.kpair x.val s
    obtain ⟨w,hw⟩ := c.kpair (g x).val t
    have eq : ρ = push x τ := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [eq,push_map]
    exact ⟨v,w,.cons x hs hv,.cons (g x) ht hw,lift s t (hs.mem st) (ht.mem st) h
      _ _ x.property (g x).property ((hg _ _).mpr rfl) v w hv hw⟩

#print axioms Stack.mem
#print axioms Stack.project
#print axioms Stack.project_term
#print axioms matched
end Sat
end RJ
