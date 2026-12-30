import CriticalBound
/- 任何来源模型都可能外部不良基。只对可定义性质在一个内部集合上作基础归纳。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {F : Type} {A : Structure F M} {n : Nat}
  {t s α β D E : M}

structure ZFBase (r : Rel M) : Prop where
  core : Core r
  sep : Separation (pureStruct r)
  rep : Replacement (pureStruct r)

theorem ZFBase.iff_models : ZFBase r ↔ (pureStruct r).models ZF := by
  constructor
  · intro z
    obtain ⟨e,_⟩ := z.core.empty
    refine ⟨⟨e⟩,?_⟩
    intro p h τ
    cases h with
    | base h =>
      cases h with
      | core => exact (Q.holds_core _ _).mpr z.core
      | sep p => exact (Q.holds_sep _ p _).mpr (z.sep p)
    | rep p => exact (Q.holds_rep _ p _).mpr (z.rep p)
  · intro h
    exact ⟨(Q.holds_core _ _).mp (h.2 _ (.base .core) Fin.elim0),
      fun p => (Q.holds_sep _ p _).mp (h.2 _ (.base (.sep p)) Fin.elim0),
      fun p => (Q.holds_rep _ p _).mp (h.2 _ (.rep p) Fin.elim0)⟩

theorem ZFBase.zermelo (z : ZFBase r) : (pureStruct r).models Zermelo :=
  ⟨(iff_models.mp z).1,fun p h => (iff_models.mp z).2 p (.base h)⟩

theorem internal_induction (c : Core A.mem) (sep : Separation A)
    {d : M} (tr : Trans A.mem d) {P : M → Prop} (p : Formula F (n+1)) (ρ : Val M n)
    (spec : ∀ x, p.holds A (push x ρ) ↔ P x)
    (step : ∀ x, A.mem x d → (∀ y, A.mem y x → P y) → P x) :
    ∀ x, A.mem x d → P x := by
  classical
  obtain ⟨b,hb⟩ := sep (.imp p .bot) ρ d
  have bad (x : M) : A.mem x b ↔ A.mem x d ∧ ¬ P x :=
    (hb x).trans (and_congr_right fun _ => not_congr (spec x))
  intro x hx
  apply Classical.byContradiction
  intro h
  obtain ⟨a,ha,least⟩ := c.foundation b ⟨x,(bad x).mpr ⟨hx,h⟩⟩
  obtain ⟨hd,no⟩ := (bad a).mp ha
  exact no (step a hd (fun y hy => Classical.byContradiction
    (fun err => least y ((bad y).mpr ⟨tr a hd y hy,err⟩) hy)))

theorem Tower.agree (a : Tower r t α D) (b : Tower r s α E)
    (c : Core r) (sep : Separation (pureStruct r)) :
    ∀ i, r i α → ∀ v, Entry r t i v ↔ Entry r s i v := by
  let p : Formula Empty 3 := .all (.iff (Q.entry Q.v2 Q.v1 Q.v0) (Q.entry Q.v3 Q.v1 Q.v0))
  refine internal_induction c sep a.1.1 p (push t (push s Fin.elim0)) ?_ ?_
  · intro i
    simp only [p, Formula.holds,Q.holds_entry]
    rfl
  · intro i hi ih v
    obtain ⟨X,hX,lX⟩ := a.2.1.2 i hi
    obtain ⟨Y,hY,lY⟩ := b.2.1.2 i hi
    have eq := Level.congr_on c lX lY ih
    subst Y
    exact ⟨fun h => (a.2.1.1 i hi X v hX h) ▸ hY,
      fun h => (b.2.1.1 i hi X v hY h) ▸ hX⟩

theorem Tower.unique (a : Tower r t α D) (b : Tower r s α E)
    (c : Core r) (sep : Separation (pureStruct r)) : D = E :=
  Level.congr_on c a.2.2 b.2.2 (a.agree b c sep)

theorem Tower.ordinal_subset (a : Tower r t α D) (c : Core r)
    (sep : Separation (pureStruct r)) : Sub r α D := by
  let p : Formula Empty 2 := .all (.imp (Q.entry Q.v2 Q.v1 Q.v0) (Q.sub Q.v1 Q.v0))
  have all : ∀ i, r i α → ∀ v, Entry r t i v → Sub r i v := by
    refine internal_induction c sep a.1.1 p (push t Fin.elim0) ?_ ?_
    · intro i
      simp only [p, Formula.holds,Q.holds_entry,Q.holds_sub]
      rfl
    · intro i hi ih V hv j hj
      obtain ⟨W,hw,_⟩ := a.2.1.2 j (a.1.1 i hi j hj)
      exact ((a.2.1.level hi hv) j).mpr ⟨j,hj,W,hw,ih j hj W hw⟩
  intro i hi
  obtain ⟨V,hv,_⟩ := a.2.1.2 i hi
  exact (a.2.2 i).mpr ⟨i,hi,V,hv,all i hi V hv⟩

#print axioms ZFBase.iff_models
#print axioms internal_induction
#print axioms Tower.agree
#print axioms Tower.unique
#print axioms Tower.ordinal_subset
end RJ
