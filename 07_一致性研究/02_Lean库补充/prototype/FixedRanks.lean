import MovedOrdinal
/- 内部 ω 轨道及其上确界。固定的秩层共尾，未要求固定序数类对任意长度的并封闭。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {A : SetStructure M} {w a t b : M}

def Iterates (A : SetStructure M) (w a t : M) :=
  Orbit A.mem w a (fun x y => y = A.j x) t

theorem ZFExpansion.iterates (z : ZFExpansion A) (o : Omega A.mem w) (a : M) :
    ∃ t, Iterates A w a t :=
  z.orbit o a (.eq Q.v0 (.app () Q.v1)) (fun _ _ => Iff.rfl)
    (fun x => ⟨A.j x,rfl,fun _ h => h⟩)

theorem Iterates.ordinal (it : Iterates A w a t) (z : ZFExpansion A)
    (el : Elementary A.mem A.j) (o : Omega A.mem w) (oa : Ord A.mem a) :
    ∀ i, A.mem i w → ∀ x, Entry A.mem t i x → Ord A.mem x := by
  let p : Formula Unit 2 := .all (.imp (Q.entry Q.v2 Q.v1 Q.v0) (Q.ord Q.v0))
  refine o.induct z p (push t Fin.elim0) ?_ ?_ ?_
  · intro i
    simp only [p,Formula.holds,Q.holds_entry,Q.holds_ord]
    rfl
  · intro i em x hx
    exact (it.single _ (o.1.zero z.core em) a x (it.zero i em) hx) ▸ oa
  · intro i hi ih j su y hy
    obtain ⟨x,hx⟩ := it.total i hi
    have eq : y = A.j x := it.next _ hi _ su x y hx hy
    rw [eq]
    exact (el.map_ord x).mpr (ih x hx)

theorem Iterates.shifted (it : Iterates A w a t) (z : ZFExpansion A)
    (el : Elementary A.mem A.j) (o : Omega A.mem w) (ran : RangeOn A.mem t w b)
    (y : M) : A.mem y (A.j b) ↔ ∃ x, A.mem x b ∧ y = A.j x := by
  have fw := el.fix_omega z.core o
  have point := o.fixed z () el
  have im := (el.map_rangeOn t w b).mpr ran
  have si := (el.map_singleOn t w).mpr it.single
  rw [fw] at im si
  have map (i x : M) (hi : A.mem i w) (hx : Entry A.mem t i x) :
      Entry A.mem (A.j t) i (A.j x) := by
    have h := (el.map_entry t i x).mpr hx
    have fi : A.j i = i := point i hi
    rw [fi] at h
    exact h
  rw [im y]
  constructor
  · rintro ⟨i,hi,hy⟩
    obtain ⟨x,hx⟩ := it.total i hi
    exact ⟨x,(ran x).mpr ⟨i,hi,hx⟩,si i hi y (A.j x) hy (map i x hi hx)⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hi,ix⟩ := (ran x).mp hx
    exact ⟨i,hi,map i x hi ix⟩

theorem Iterates.fixed_union (it : Iterates A w a t) (z : ZFExpansion A)
    (el : Elementary A.mem A.j) (o : Omega A.mem w) (oa : Ord A.mem a)
    (ran : RangeOn A.mem t w b) {u : M} (un : UnionSet A.mem u b) :
    Ord A.mem u ∧ Sub A.mem a u ∧ A.j u = u := by
  have all (x : M) (hx : A.mem x b) : Ord A.mem x := by
    obtain ⟨i,hi,ix⟩ := (ran x).mp hx
    exact it.ordinal z el o oa i hi x ix
  have step (x : M) (hx : A.mem x b) : A.mem (A.j x) b := by
    obtain ⟨i,hi,ix⟩ := (ran x).mp hx
    obtain ⟨j,hj,su⟩ := o.1.2 i hi
    obtain ⟨y,jy⟩ := it.total j hj
    have eq : y = A.j x := it.next i hi j su x y ix jy
    exact (ran _).mpr ⟨j,hj,eq ▸ jy⟩
  obtain ⟨e,he,em⟩ := o.1.1
  have ab := (ran a).mpr ⟨e,he,it.zero _ em⟩
  refine ⟨Ord.union all un,fun x hx => (un x).mpr ⟨a,ab,hx⟩,?_⟩
  have ju := (el.map_union u b).mpr un
  apply z.core.ext
  intro v
  rw [ju v,un v]
  constructor
  · rintro ⟨y,hy,vy⟩
    obtain ⟨x,hx,rfl⟩ := (it.shifted z el o ran y).mp hy
    exact ⟨_,step x hx,vy⟩
  · rintro ⟨x,hx,vx⟩
    exact ⟨A.j x,(it.shifted z el o ran _).mpr ⟨x,hx,rfl⟩,
      z.ordinal_sub_image el (all x hx) v vx⟩

theorem ZFExpansion.fixed_ordinal_above (z : ZFExpansion A) (el : Elementary A.mem A.j)
    (oa : Ord A.mem a) : ∃ i, Ord A.mem i ∧ A.mem a i ∧ A.j i = i := by
  obtain ⟨s,su⟩ := z.core.successor a
  obtain ⟨w,o⟩ := z.base.naturals
  obtain ⟨t,it⟩ := z.iterates o s
  obtain ⟨b,hb⟩ := it.range z.base
  obtain ⟨u,hu⟩ := z.core.union b
  obtain ⟨ou,sub,eq⟩ := it.fixed_union z el o (oa.succ_properties su) hb hu
  exact ⟨u,ou,sub a ((su a).mpr (.inr rfl)),eq⟩

theorem ZFExpansion.fixed_rank_cover (z : ZFExpansion A) (el : Elementary A.mem A.j)
    (x : M) : ∃ i D, RankAt A.mem i D ∧ A.mem x D ∧ A.j D = D := by
  obtain ⟨k,V,hv,xv⟩ := z.base.ranked x
  obtain ⟨i,oi,ki,fi⟩ := z.fixed_ordinal_above el hv.ord
  obtain ⟨D,t,h⟩ := z.base.hierarchy oi
  have im := (el.map_tower t i D).mpr h
  rw [fi] at im
  exact ⟨i,D,⟨t,h⟩,hv.mono ⟨t,h⟩ z.base (.inr ki) x xv,im.unique h z.core z.base.sep⟩

#print axioms ZFExpansion.iterates
#print axioms Iterates.ordinal
#print axioms Iterates.shifted
#print axioms Iterates.fixed_union
#print axioms ZFExpansion.fixed_ordinal_above
#print axioms ZFExpansion.fixed_rank_cover
#check ZFExpansion.fixed_rank_cover
end RJ

