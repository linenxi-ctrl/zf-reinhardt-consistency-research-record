import InternalCollapse
/- 正规性和细性使高层样本对秩及其层级值封闭。截面满性另由投影选择给出。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {U : M → M} {D k H m : M}

structure Sample (r : Rel M) (k D H : M) : Prop where
  sub : Sub r H D
  ext : Extensional r H
  ranks : ∀ x, r x H → ∀ i, RankOf r x i → r i H
  levels : ∀ i, r i H → r i k → ∀ V, RankAt r i V → r V H
  trace : ∀ X, r X H → Trace r X H

theorem Measure.ranks (q : Measure r D m) (z : ZFBase r) (s : RankAt r k D) :
    Large r m (fun H => ∀ x, r x H → ∀ i, RankOf r x i → r i H) := by
  let p : Formula Empty 2 := .all (.imp (rankOf v2 v0) (.mem v0 v1))
  refine q.diag z.expansion p Fin.elim0 ?_ ?_
  · intro x H
    simp only [p,Formula.holds,holds_rankOf]
    rfl
  · intro x hx
    obtain ⟨i,ri⟩ := z.rankOf x
    obtain ⟨_,t⟩ := s
    have id' := t.ordinal_subset z.core z.sep i ((ri.mem_iff z ⟨_,t⟩).mp hx)
    exact (q.fine i id').mono fun _ h j rj => (ri.unique rj z) ▸ h

theorem Measure.levels (q : Measure r D m) (z : ZFBase r) (s : RankAt r k D) :
    Large r m (fun H => ∀ i, r i H → r i k → ∀ V, RankAt r i V → r V H) := by
  let p : Formula Empty 3 := .imp (.mem v1 v2) (.all (.imp (rankAt v2 v0) (.mem v0 v1)))
  refine q.diag z.expansion p (push k Fin.elim0) ?_ ?_
  · intro i H
    simp only [p,Formula.holds,holds_rankAt]
    rfl
  · intro i _
    rcases Classical.em (r i k) with ik | no
    · obtain ⟨V,hv⟩ := z.hierarchy (s.ord.member ik)
      exact (q.fine _ (hv.mem s z ik)).mono fun _ h _ W hw => (hv.unique hw z) ▸ h
    · exact q.always fun _ _ h => (no h).elim

theorem System.samples (c : System r U) (sel : Selection r U) (z : ZFBase r)
    (s : RankAt r k D) : Large r (U D) (Sample r k D) := by
  have q := c.measure D
  have all := (((q.univ.and q (q.extensional z s.trans)).and q (q.ranks z s)).and q
    (q.levels z s))
  obtain ⟨_,t⟩ := s
  refine (all.and q (c.full_trace sel z t.2.2.subsets)).mono ?_
  rintro _ ⟨⟨⟨⟨a,b⟩,d⟩,e⟩,f⟩
  exact ⟨a,b,d,e,f⟩

#print axioms Measure.ranks
#print axioms Measure.levels
#print axioms System.samples
end RJ.UF

