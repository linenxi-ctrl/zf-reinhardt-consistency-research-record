import CriticalHeight
/- 临界轨道逐项不可达，首个高固定序数是不可达基数的奇异极限。
   另给秩段中序数的精确上界，以便在较低模型找出严格较低的高度。 -/
set_option autoImplicit false
namespace RJ
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {A : SetStructure M} {k b w t D α : M}

theorem Elementary.map_inaccessible {j : M → M} (e : Elementary r j) (a : M) :
    RankInaccessible r (j a) ↔ RankInaccessible r a := by
  have im := e (RJ.Q.inaccessible v0) (push a Fin.elim0)
  rw [holds_inaccessible,holds_inaccessible] at im
  exact im

theorem Iterates.inaccessible (it : Iterates A w k t) (z : ZFExpansion A)
    (e : Elementary A.mem A.j) (o : Omega A.mem w) (ik : RankInaccessible A.mem k) :
    ∀ n, A.mem n w → ∀ x, Entry A.mem t n x → RankInaccessible A.mem x := by
  let p : Formula Empty 2 := all (imp (entry v2 v1 v0) (RJ.Q.inaccessible v0))
  refine Omega.induct (A := pureStruct A.mem) o z.base.expansion p (push t Fin.elim0) ?_ ?_ ?_
  · intro n
    simp only [p,holds,holds_entry,holds_inaccessible]
    rfl
  · intro n em x hx
    exact (it.single _ (o.1.zero z.core em) k x (it.zero n em) hx) ▸ ik
  · intro n hn ih m su y hy
    obtain ⟨x,hx⟩ := it.total n hn
    have eq : y = A.j x := it.next _ hn _ su _ _ hx hy
    rw [eq]
    exact (e.map_inaccessible _).mpr (ih x hx)

def InaccessibleLimit (r : Rel M) (b : M) :=
  ∀ a, r a b → ∃ x, r a x ∧ r x b ∧ RankInaccessible r x

theorem FirstFixed.limit_inaccessible (b0 : FirstFixed A.mem A.j k b)
    (cp : CriticalPoint A.mem A.j k) (z : ZFExpansion A) (e : Elementary A.mem A.j) :
    InaccessibleLimit A.mem b := by
  obtain ⟨w,o⟩ := z.base.naturals
  obtain ⟨t,it⟩ := z.iterates o k
  obtain ⟨R,ran⟩ := it.range z.base
  have u := b0.orbit_sup cp z e o it ran
  intro a ha
  obtain ⟨x,hx,ax⟩ := (u a).mp ha
  obtain ⟨n,hn,nx⟩ := (ran x).mp hx
  exact ⟨x,ax,it.below_fixed z e o b0.above b0.fixed n hn x nx,
    it.inaccessible z e o (cp.inaccessible z e) n hn x nx⟩

theorem Tower.ordinal_bound (s : Tower r t α D) (z : ZFBase r) :
    ∀ x, r x D → Ord r x → r x α := by
  let p : Formula Empty 2 := all (imp (entry v2 v1 v0)
    (all (imp (mem v0 v1) (imp (ord v0) (mem v0 v2)))))
  have step {i B : M} (oi : Ord r i) (l : Level r t i B)
      (ih : ∀ j, r j i → ∀ V, Entry r t j V → ∀ x, r x V → Ord r x → r x j) :
      ∀ x, r x B → Ord r x → r x i := by
    intro x hx ox
    obtain ⟨j,hj,V,hv,sub⟩ := (l x).mp hx
    have le : Sub r x j := fun y hy => ih _ hj _ hv y (sub _ hy) (ox.member hy)
    rcases ox.le_of_sub (oi.member hj) z le with eq | lt
    · exact eq.symm ▸ hj
    · exact oi.1 _ hj _ lt
  apply step s.1 s.2.2
  refine internal_induction z.core z.sep s.1.1 p (push t Fin.elim0) ?_ ?_
  · intro i
    simp only [p,holds,holds_entry,holds_ord]
    rfl
  · intro i hi ih V hv
    exact step (s.1.member hi) (s.2.1.level hi hv) ih

theorem RankAt.ord_exact (s : RankAt r α D) (z : ZFBase r) {x : M} (ox : Ord r x) :
    r x D ↔ r x α := by
  obtain ⟨t,v⟩ := s
  exact ⟨fun h => v.ordinal_bound z x h ox,v.ordinal_subset z.core z.sep x⟩

#print axioms Elementary.map_inaccessible
#print axioms Iterates.inaccessible
#print axioms FirstFixed.limit_inaccessible
#print axioms Tower.ordinal_bound
#print axioms RankAt.ord_exact
#check FirstFixed.limit_inaccessible
end RJ

