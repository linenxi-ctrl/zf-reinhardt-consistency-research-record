import ReflectLimit
/- 对全部给定公式作带任意低层赋值的真值归纳。全称量词用反例请求。 -/
set_option autoImplicit false
namespace RJ.Reflection
open RJ.Q RJ.UF Formula
universe u
variable {M : Type u} {A : SetStructure M} {n : Nat} {D : M}
  {L K : List Request}

theorem term_val (s : Stable A D) (t : Term Unit n) (ρ : Val (Inside A.mem D) n) :
    (t.eval (A.slice D s) ρ).val = t.eval A (Subtype.val ∘ ρ) := by
  induction t with
  | var => rfl
  | app f t ih => exact congrArg (A.op f) ih

theorem Covers.left (c : Covers A (L ++ K) D D) : Covers A L D D :=
  c.of_sub (fun _ h => List.mem_append.mpr (.inl h))
theorem Covers.right (c : Covers A (L ++ K) D D) : Covers A K D D :=
  c.of_sub (fun _ h => List.mem_append.mpr (.inr h))
theorem Covers.tail {u : Request} (c : Covers A (u :: L) D D) : Covers A L D D :=
  c.of_sub (fun _ h => List.mem_cons_of_mem _ h)
theorem Covers.head {u : Request} (c : Covers A (u :: L) D D) (ρ : Val (Inside A.mem D) u.1)
    (ex : ∃ y, u.2.holds A (push y (Subtype.val ∘ ρ))) :
    ∃ y : Inside A.mem D, u.2.holds A (push y.val (Subtype.val ∘ ρ)) := by
  obtain ⟨y,hy,py⟩ := c u (by simp) _ (fun i => (ρ i).property) ex
  exact ⟨⟨y,hy⟩,py⟩

theorem truth (s : Stable A D) (p : Formula Unit n) (c : Covers A (requests p) D D)
    (ρ : Val (Inside A.mem D) n) :
    p.holds (A.slice D s) ρ ↔ p.holds A (Subtype.val ∘ ρ) := by
  induction p with
  | bot => rfl
  | eq t u =>
    rw [holds,holds,← term_val s,← term_val s]
    exact ⟨congrArg Subtype.val,Subtype.ext⟩
  | mem t u =>
    rw [holds,holds,← term_val s,← term_val s]
    rfl
  | conj p q ih jh | disj p q ih jh | imp p q ih jh | iff p q ih jh =>
    rw [requests] at c
    rw [holds,holds,ih c.left,jh c.right]
  | @ex m p ih =>
    rw [requests] at c
    rw [holds,holds]
    constructor
    · rintro ⟨y,hy⟩
      have t := (ih c.tail _).mp hy
      rw [push_map] at t
      exact ⟨_,t⟩
    · intro h
      obtain ⟨y,hy⟩ := c.head ρ h
      refine ⟨y,(ih c.tail _).mpr ?_⟩
      rw [push_map]
      exact hy
  | @all m p ih =>
    rw [requests] at c
    rw [holds,holds]
    constructor
    · intro h y
      apply Classical.byContradiction
      intro bad
      obtain ⟨u,hu⟩ := c.head ρ ⟨y,bad⟩
      have t := (ih c.tail _).mp (h u)
      rw [push_map] at t
      exact hu t
    · intro h y
      apply (ih c.tail _).mpr
      rw [push_map]
      exact h _

abbrev TestFormula := Σ n, Formula Unit n
def needs (L : List TestFormula) : List Request :=
  closure :: L.flatMap (fun u => requests u.2)

structure Reflects (A : SetStructure M) (D : M) (s : Stable A D)
    (L : List TestFormula) : Prop where
  correct : ∀ u ∈ L, ∀ ρ : Val (Inside A.mem D) u.1,
    u.2.holds (A.slice D s) ρ ↔ u.2.holds A (Subtype.val ∘ ρ)

theorem levy (z : ZFExpansion A) (L : List TestFormula) (x : M) :
    ∃ k D, RankAt A.mem k D ∧ LimitHeight A.mem k ∧ A.mem x D ∧
      ∃ s : Stable A D, Reflects A D s L := by
  obtain ⟨k,D,d,lim',xd,cov⟩ := closed_level z (needs L) x
  have st := stable (cov.of_sub (by simp [needs]))
  refine ⟨k,D,d,lim',xd,st,⟨?_⟩⟩
  intro u hu ρ
  exact truth st u.2 (cov.tail.of_sub (fun v hv => List.mem_flatMap.mpr ⟨u,hu,hv⟩)) ρ

#print axioms term_val
#print axioms Covers.head
#print axioms truth
#print axioms levy
#check levy
end RJ.Reflection
