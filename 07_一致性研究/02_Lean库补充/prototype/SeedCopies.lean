import SeedProjection
/- 在传递集合 D 上，从集合限制图构造种子到 D 的坍缩。
   固定秩层的共尾性来自目标模型内部的 ω 轨道。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {A : SetStructure M} {D s d x : M} {U : M → M}

theorem Seed.collapse (h : Seed A.mem A.j D s) (z : ZFExpansion A)
    (el : Elementary A.mem A.j) (tr : Trans A.mem D) :
    ∃ g, Collapse A.mem D s g ∧
      ∀ u x, Entry A.mem g u x ↔ A.mem u s ∧ A.mem x D ∧ A.j x = u := by
  obtain ⟨g,hg⟩ := record_by_separation z.core z.sep (.eq (.app () v0) v1) Fin.elim0 s D
  have eq (u x : M) : Entry A.mem g u x ↔ A.mem u s ∧ A.mem x D ∧ A.j x = u := hg u x
  have im (x : M) (hx : A.mem x D) : A.mem (A.j x) s := (h _).mpr ⟨x,hx,rfl⟩
  refine ⟨g,⟨?_,?_,?_,?_⟩,eq⟩
  · intro u _ x y hx hy
    exact el.embedding.injective
      ((((eq u x).mp hx).2.2).trans (((eq u y).mp hy).2.2).symm)
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := (h u).mp hu
    refine ⟨x,(eq _ _).mpr ⟨hu,hx,rfl⟩,?_⟩
    intro a
    constructor
    · intro ax
      have ad := tr x hx a ax
      exact ⟨A.j a,im a ad,(el.embedding.map_mem a x).mpr ax,
        (eq _ _).mpr ⟨im a ad,ad,rfl⟩⟩
    · rintro ⟨v,_,vx,va⟩
      apply (el.embedding.map_mem a x).mp
      rw [((eq v a).mp va).2.2]
      exact vx
  · intro u _ v _ x ux vx
    exact (((eq u x).mp ux).2.2).symm.trans (((eq v x).mp vx).2.2)
  · intro x
    exact ⟨fun hx => ⟨_,im x hx,(eq _ _).mpr ⟨im x hx,hx,rfl⟩⟩,
      fun ⟨u,_,ux⟩ => ((eq u x).mp ux).2.1⟩

theorem Derived.good (a : Derived A.mem A.j D d) (z : ZFExpansion A)
    (el : Elementary A.mem A.j) {i : M} (rank : RankAt A.mem i D)
    (fixed : A.j D = D) : Good A.mem D d := by
  obtain ⟨s,hs,m⟩ := a
  obtain ⟨g,hg,_⟩ := hs.collapse z el rank.trans
  have e := m.event hs z.base el (Q.isCopy v1 v0) (push D Fin.elim0)
  have copy : IsCopy A.mem (A.j D) s := fixed.symm ▸ (show IsCopy A.mem D s from ⟨g,hg⟩)
  have hit := e.mpr ((Q.holds_isCopy _ _ _ _).mpr copy)
  exact ⟨⟨i,rank⟩,hit.mono (fun _ h => (Q.holds_isCopy _ _ _ _).mp h)⟩

theorem Derivation.coherent (u : Derivation A.mem A.j U) (t : ModelOfZFJ A) :
    Coherent A.mem U := by
  have z := t.expansion
  have el : Elementary A.mem A.j := t.elementary
  refine ⟨fun X => (u X).measure z.base el,
    fun X Y sub => (u X).project (u Y) z.base el sub,?_,?_⟩
  · obtain ⟨k,cp⟩ := t.critical
    exact ⟨k,(u k).properLevel z.base el cp⟩
  · intro a
    obtain ⟨i,D,rank,ad,fix⟩ := z.fixed_rank_cover el a
    exact ⟨D,ad,(u D).good z el rank fix⟩

theorem Derivation.model (u : Derivation A.mem A.j U) (t : ModelOfZFJ A) :
    (expand A.mem U).models S_tower :=
  (models_tower _).mpr ⟨(u.defines t.expansion).expansion t.expansion,u.coherent t⟩

#print axioms Seed.collapse
#print axioms Derived.good
#print axioms Derivation.coherent
#print axioms Derivation.model
end RJ.UF

