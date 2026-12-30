import InternalRecursion
/- 只用来源的分离、替代与基础组合部分递归图。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {F : Type} {n : Nat} {A : Structure F M}
  {P : M → M → M → Prop} {k i : M}

theorem RecursiveRule.join (rule : RecursiveRule A.mem k P)
    (c : Core A.mem) (sep : Separation A) (rep : Replacement A)
    (o : Ord A.mem k) (p : Formula F (n+3)) (ρ : Val M n)
    (spec : ∀ t i y, p.holds A (push y (push i (push t ρ))) ↔ P t i y)
    (sub : Sub A.mem i k) (tr : Trans A.mem i)
    (ih : ∀ j, A.mem j i → ∃ y, RecValue A.mem P j y) :
    ∃ t, Walk A.mem P i t ∧ ∀ j y, Entry A.mem t j y ↔ A.mem j i ∧ RecValue A.mem P j y := by
  have fn : Functional A.mem i (RecValue A.mem P) := by
    intro j hj
    obtain ⟨y,hy⟩ := ih j hj
    exact ⟨y,hy,fun _ hz => rule.unique c sep o (sub j hj) hz hy⟩
  obtain ⟨t,ht⟩ := collect_function c sep rep (Q.recValue p) ρ (Q.holds_recValue p ρ spec) i fn
  refine ⟨t,⟨?_,?_⟩,ht⟩
  · intro j hj y z hy hz
    exact rule.unique c sep o (sub j hj) ((ht j y).mp hy).2 ((ht j z).mp hz).2
  · intro j hj
    obtain ⟨y,u,walk,hy⟩ := ih j hj
    refine ⟨y,(ht j y).mpr ⟨hj,u,walk,hy⟩,?_⟩
    have ag : AgreeOn A.mem j t u := by
      intro a ha w
      obtain ⟨v,hv,pv⟩ := walk.2 a ha
      have val : RecValue A.mem P a v :=
        ⟨u,walk.lower ((o.member (sub j hj)).1 a ha),pv⟩
      have ai := tr j hj a ha
      rw [ht]
      constructor
      · rintro ⟨_,h⟩
        exact (rule.unique c sep o (sub a ai) val h) ▸ hv
      · intro hw
        exact ⟨ai,(walk.1 a ha v w hv hw) ▸ val⟩
    exact (rule.congr j (sub j hj) t u ag y).mpr hy

theorem RecursiveRule.build (rule : RecursiveRule A.mem k P)
    (c : Core A.mem) (sep : Separation A) (rep : Replacement A)
    (o : Ord A.mem k) (p : Formula F (n+3)) (ρ : Val M n)
    (spec : ∀ t i y, p.holds A (push y (push i (push t ρ))) ↔ P t i y) :
    ∃ t, Walk A.mem P k t ∧ ∀ j y, Entry A.mem t j y ↔ A.mem j k ∧ RecValue A.mem P j y := by
  apply rule.join c sep rep o p ρ spec (fun _ h => h) o.1
  refine internal_induction c sep o.1 (.ex (Q.recValue p)) ρ ?_ ?_
  · intro i
    exact exists_congr fun y => Q.holds_recValue p ρ spec i y
  · intro i hi ih
    obtain ⟨t,walk,_⟩ := rule.join c sep rep o p ρ spec (o.1 i hi) (o.2 i hi) ih
    obtain ⟨y,hy⟩ := rule.total i hi t walk
    exact ⟨y,t,walk,hy⟩

#print axioms RecursiveRule.join
#print axioms RecursiveRule.build
#check RecursiveRule.build
end RJ
