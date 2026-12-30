import RankCoverage
/- 在模型内部由非平凡和纯初等性推出首个移动序数。只用含函数的分离识别坏点。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {A : SetStructure M} {i x : M}

theorem ZFExpansion.ordinal_sub_image (z : ZFExpansion A) (el : Elementary A.mem A.j)
    (o : Ord A.mem i) : Sub A.mem i (A.j i) := by
  obtain ⟨s,su⟩ := z.core.successor i
  have os : Ord A.mem s := o.succ_properties su
  have le : ∀ a, A.mem a s → Sub A.mem a (A.j a) := by
    refine internal_induction z.core z.sep os.1
      (Q.sub Q.v0 (.app () Q.v0)) Fin.elim0 (fun _ => Q.holds_sub _ _ _ _) ?_
    intro a ha ih b hb
    have ob := (os.member ha).member hb
    have e := ob.le_of_sub ((el.map_ord b).mpr ob) z.base (ih b hb)
    have im := (el.embedding.map_mem b a).mpr hb
    rcases e with eq | lt
    · exact eq.symm ▸ im
    · exact ((el.map_ord a).mpr (os.member ha)).1 _ im _ lt
  exact le _ ((su i).mpr (.inr rfl))

theorem ZFExpansion.moved_ordinal (z : ZFExpansion A) (el : Elementary A.mem A.j)
    (mv : A.j x ≠ x) : ∃ i, Ord A.mem i ∧ A.j i ≠ i := by
  obtain ⟨k,V,⟨t,h⟩,hx⟩ := z.base.ranked x
  apply Classical.byContradiction
  intro no
  have fix : FixesBelow A.mem A.j k :=
    fun i hi => Classical.byContradiction (fun ne => no ⟨i,h.1.member hi,ne⟩)
  obtain ⟨i,hi,W,hw,sub⟩ := (h.2.2 x).mp hx
  obtain ⟨fw,pw⟩ := h.fixed_levels z.core el fix
    (badSet_of_separation () z.sep t k) i hi W hw
  exact mv (fixed_subset z.core el fw pw sub)

theorem ZFExpansion.critical (z : ZFExpansion A) (el : Elementary A.mem A.j)
    (mv : ∃ x, A.j x ≠ x) : ∃ k, CriticalPoint A.mem A.j k := by
  obtain ⟨x,hx⟩ := mv
  obtain ⟨i,oi,ne⟩ := z.moved_ordinal el hx
  let p : Formula Unit 1 := .imp (.eq (.app () Q.v0) Q.v0) .bot
  obtain ⟨k,ok,nk,below⟩ := z.leastOrd p Fin.elim0 ⟨i,oi,ne⟩
  have fix : FixesBelow A.mem A.j k := fun a ha => Classical.byContradiction (below a ha)
  have le := ok.le_of_sub ((el.map_ord k).mpr ok) z.base (z.ordinal_sub_image el ok)
  have up : A.mem k (A.j k) := le.resolve_left (fun e => nk e.symm)
  exact ⟨k,critical_of_witness z.core el ok fix up⟩

theorem ZFExpansion.model (z : ZFExpansion A) (el : Elementary A.mem A.j)
    (mv : ∃ x, A.j x ≠ x) : ModelOfZFJ A :=
  ⟨⟨mv.choose⟩,z.core,z.sep,z.rep,el,mv,z.critical el mv⟩

#print axioms ZFExpansion.ordinal_sub_image
#print axioms ZFExpansion.moved_ordinal
#print axioms ZFExpansion.critical
#print axioms ZFExpansion.model
end RJ

