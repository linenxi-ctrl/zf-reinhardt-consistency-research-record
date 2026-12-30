import TargetBerkeley
/- 从目标本身导出临界点不可达，首个更高不动序数恰为内部临界轨道上确界。
   所有有限与 ω 的量化都在结构内进行。 -/
set_option autoImplicit false
namespace RJ
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {A : SetStructure M} {k b w t R : M}

theorem CriticalPoint.closed_height (cp : CriticalPoint A.mem A.j k)
    (z : ZFExpansion A) (e : Elementary A.mem A.j) : ClosedHeight A.mem k := by
  refine ⟨cp.ordinal,e.limit cp.fixedBelow cp.higher,?_⟩
  rintro B ⟨t,s⟩
  have a := (s.cut z.core e cp.fixedBelow cp.higher (badSet_of_separation () z.sep t k)).1
  intro x hx g f
  exact e.bound_graph cp.fixedBelow cp.higher (a.fix x hx)
    (fun y hy => a.fix y (a.trans _ hx _ hy)) f

theorem CriticalPoint.inaccessible (cp : CriticalPoint A.mem A.j k)
    (z : ZFExpansion A) (e : Elementary A.mem A.j) : RankInaccessible A.mem k := by
  obtain ⟨w,o⟩ := z.base.naturals
  exact (cp.closed_height z e).inaccessible z.base (cp.above_omega e z o) o.1

theorem Iterates.below_fixed (it : Iterates A w k t) (z : ZFExpansion A)
    (e : Elementary A.mem A.j) (o : Omega A.mem w) (kb : A.mem k b) (fb : A.j b = b) :
    ∀ n, A.mem n w → ∀ x, Entry A.mem t n x → A.mem x b := by
  let p : Formula Unit 3 := all (imp (entry v2 v1 v0) (mem v0 v3))
  refine o.induct z p (push t (push b Fin.elim0)) ?_ ?_ ?_
  · intro n
    simp only [p,holds,holds_entry]
    rfl
  · intro n em x hx
    exact (it.single _ (o.1.zero z.core em) k x (it.zero n em) hx) ▸ kb
  · intro n hn ih m su y hy
    obtain ⟨x,hx⟩ := it.total n hn
    have eq : y = A.j x := it.next _ hn _ su _ _ hx hy
    rw [eq,← fb]
    exact (e.embedding.map_mem _ _).mpr (ih x hx)

theorem FirstFixed.orbit_sup (b0 : FirstFixed A.mem A.j k b)
    (cp : CriticalPoint A.mem A.j k) (z : ZFExpansion A) (e : Elementary A.mem A.j)
    (o : Omega A.mem w) (it : Iterates A w k t) (ran : RangeOn A.mem t w R) :
    UnionSet A.mem b R := by
  obtain ⟨u,U⟩ := z.core.union R
  obtain ⟨ou,ku,fu⟩ := it.fixed_union z e o cp.ordinal ran U
  have le : Sub A.mem u b := by
    intro y hy
    obtain ⟨x,hx,yx⟩ := (U y).mp hy
    obtain ⟨n,hn,nx⟩ := (ran x).mp hx
    exact b0.ord.1 _ (it.below_fixed z e o b0.above b0.fixed n hn x nx) y yx
  rcases ou.le_of_sub b0.ord z.base le with eq | ub
  · exact eq ▸ U
  · exact (z.core.irrefl u (ku _ (b0.gap _ ub fu))).elim

theorem Iterates.ascending (it : Iterates A w k t) (z : ZFExpansion A)
    (e : Elementary A.mem A.j) (o : Omega A.mem w) (up : A.mem k (A.j k)) :
    ∀ n, A.mem n w → ∀ x, Entry A.mem t n x → A.mem x (A.j x) := by
  let p : Formula Unit 2 := all (imp (entry v2 v1 v0) (mem v0 (.app () v0)))
  refine o.induct z p (push t Fin.elim0) ?_ ?_ ?_
  · intro n
    simp only [p,holds,holds_entry]
    rfl
  · intro n em x hx
    exact (it.single _ (o.1.zero z.core em) k x (it.zero n em) hx) ▸ up
  · intro n hn ih m su y hy
    obtain ⟨x,hx⟩ := it.total n hn
    have eq : y = A.j x := it.next _ hn _ su _ _ hx hy
    rw [eq]
    exact (e.embedding.map_mem _ _).mpr (ih x hx)

theorem FirstFixed.cofinal_orbit (b0 : FirstFixed A.mem A.j k b)
    (cp : CriticalPoint A.mem A.j k) (z : ZFExpansion A) (e : Elementary A.mem A.j)
    (o : Omega A.mem w) (it : Iterates A w k t) :
    ToHeight A.mem w t b ∧ ¬BoundedOn A.mem w t b := by
  obtain ⟨R,ran⟩ := it.range z.base
  have u := b0.orbit_sup cp z e o it ran
  refine ⟨⟨it.single,?_⟩,?_⟩
  · intro n hn
    obtain ⟨x,hx⟩ := it.total n hn
    exact ⟨x,hx,it.below_fixed z e o b0.above b0.fixed n hn x hx⟩
  · rintro ⟨a,ha,h⟩
    obtain ⟨x,hx,ax⟩ := (u a).mp ha
    obtain ⟨n,hn,nx⟩ := (ran x).mp hx
    exact z.core.irrefl a ((b0.ord.member ha).1 x (h n hn x nx) _ ax)

theorem FirstFixed.singular (b0 : FirstFixed A.mem A.j k b)
    (cp : CriticalPoint A.mem A.j k) (z : ZFExpansion A) (e : Elementary A.mem A.j) :
    ¬ OrdRegular A.mem b := by
  obtain ⟨w,o⟩ := z.base.naturals
  obtain ⟨t,it⟩ := z.iterates o k
  have h := b0.cofinal_orbit cp z e o it
  exact fun reg => h.2 (reg w (b0.ord.1 _ b0.above _ (cp.above_omega e z o)) t h.1)

#print axioms CriticalPoint.closed_height
#print axioms CriticalPoint.inaccessible
#print axioms Iterates.below_fixed
#print axioms FirstFixed.orbit_sup
#print axioms Iterates.ascending
#print axioms FirstFixed.cofinal_orbit
#print axioms FirstFixed.singular
#check FirstFixed.orbit_sup
#check FirstFixed.singular
end RJ

