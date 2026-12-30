import CofinalSurjection
/- 明确区分所有小集合与仅较小序数。由正则性和各 V_i 不满射导出 NoCofinal。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {k a V g i B t : M}

def NoRankSurjection (r : Rel M) (k : M) :=
  ∀ i, r i k → ∀ V, RankAt r i V → ∀ q, ¬ Onto r q V k

def RankInaccessible (r : Rel M) (k : M) :=
  UncountableCard r k ∧ OrdRegular r k ∧ NoRankSurjection r k

theorem Onto.unbounded (h : Onto r g a k) (c : Core r) :
    ToHeight r a g k ∧ ¬ BoundedOn r a g k := by
  constructor
  · refine ⟨h.1,?_⟩
    intro x hx
    obtain ⟨y,hy⟩ := h.2.2.1 x hx
    exact ⟨y,hy,(h.2.1 y).mpr ⟨x,hx,hy⟩⟩
  · rintro ⟨b,hb,bd⟩
    obtain ⟨x,hx,xb⟩ := (h.2.1 b).mp hb
    exact c.irrefl b (bd x hx b xb)

theorem OrdRegular.cardinal (reg : OrdRegular r k) (c : Core r) (o : Ord r k) :
    IsCardinal r k := by
  refine ⟨o,?_⟩
  intro i _ hi g onto
  have h := onto.unbounded c
  exact h.2 (reg i hi g h.1)

theorem OrdRegular.limit (reg : OrdRegular r k) (z : ZFBase r) (o : Ord r k)
    {w : M} (wk : r w k) (ind : InductiveSet r w) : LimitHeight r k := by
  obtain ⟨e,he,_⟩ := ind.1
  have step (x : M) (hx : r x k) : ∃ y, r y k ∧ r x y := by
    obtain ⟨q,hq⟩ := record_by_separation z.core z.sep (.eq Q.v0 Q.v2) (push x Fin.elim0) w k
    have entry (u v : M) : Entry r q u v ↔ r u w ∧ r v k ∧ v = x := hq u v
    have fn : ToHeight r w q k := by
      exact ⟨fun u _ v t hv ht =>
        ((entry u v).mp hv).2.2.trans ((entry u t).mp ht).2.2.symm,
        fun u hu => ⟨x,(entry u x).mpr ⟨hu,hx,rfl⟩,hx⟩⟩
    obtain ⟨y,hy,h⟩ := reg w wk q fn
    exact ⟨y,hy,h e he x ((entry e x).mpr ⟨he,hx,rfl⟩)⟩
  intro x y hx hy
  rcases ordinal_compare z.core z.sep (o.member hx) (o.member hy) with eq | lt | gt
  · obtain ⟨v,hv,t⟩ := step x hx
    exact ⟨v,hv,t,eq ▸ t⟩
  · obtain ⟨v,hv,t⟩ := step y hy
    exact ⟨v,hv,o.2 v hv y t x lt,t⟩
  · obtain ⟨v,hv,t⟩ := step x hx
    exact ⟨v,hv,t,o.2 v hv x t y gt⟩

theorem bound_from_larger (z : ZFBase r) {e : M} (he : r e k)
    (sub : Sub r a V) (fn : ToHeight r a g k)
    (bound : ∀ q, ToHeight r V q k → BoundedOn r V q k) :
    BoundedOn r a g k := by
  let p : Formula Empty 5 := .disj (.conj (.mem Q.v1 Q.v2) (Q.entry Q.v3 Q.v1 Q.v0))
    (.conj (.imp (.mem Q.v1 Q.v2) .bot) (.eq Q.v0 Q.v4))
  let ρ := push a (push g (push e Fin.elim0))
  obtain ⟨q,hq⟩ := record_by_separation z.core z.sep p ρ V k
  have spec (x y : M) : Entry r q x y ↔ r x V ∧ r y k ∧
      ((r x a ∧ Entry r g x y) ∨ (¬r x a ∧ y = e)) := by
    refine (hq x y).trans ?_
    simp only [p,Formula.holds,Q.holds_entry]
    rfl
  have lift (x y : M) (hx : r x a) (hy : Entry r g x y) : Entry r q x y :=
    (spec x y).mpr ⟨sub x hx,fn.values hx hy,.inl ⟨hx,hy⟩⟩
  have total : ToHeight r V q k := by
    constructor
    · intro x _ u v hu hv
      rcases ((spec x u).mp hu).2.2 with ⟨hx,h⟩ | ⟨hx,h⟩ <;>
        rcases ((spec x v).mp hv).2.2 with ⟨hy,t⟩ | ⟨hy,t⟩
      · exact fn.1 x hx u v h t
      · exact (hy hx).elim
      · exact (hx hy).elim
      · exact h.trans t.symm
    · intro x hx
      rcases Classical.em (r x a) with ha | ha
      · obtain ⟨y,hy,yk⟩ := fn.2 x ha
        exact ⟨y,lift x y ha hy,yk⟩
      · exact ⟨e,(spec x e).mpr ⟨hx,he,.inr ⟨ha,rfl⟩⟩,he⟩
  obtain ⟨b,hb,bd⟩ := bound q total
  exact ⟨b,hb,fun x hx y hy => bd x (sub x hx) y (lift x y hx hy)⟩

theorem RankInaccessible.closed (h : RankInaccessible r k) (z : ZFBase r) :
    ClosedHeight r k := by
  obtain ⟨⟨card,w,wk,ind⟩,reg,no⟩ := h
  refine ⟨card.1,reg.limit z card.1 wk ind,?_⟩
  rintro B ⟨t,s⟩
  apply s.noCofinal_iff.mpr
  intro i hi V hv a sub g fn
  apply bound_from_larger z wk sub fn
  intro q hq
  apply Classical.byContradiction
  intro bad
  obtain ⟨u,onto⟩ := reg.to_surjection z card.1 wk hq bad
  exact no i hi V ⟨t,s.lower hi hv⟩ u onto

theorem ClosedHeight.inaccessible (h : ClosedHeight r k) (z : ZFBase r)
    {w : M} (wk : r w k) (ind : InductiveSet r w) : RankInaccessible r k := by
  obtain ⟨D,t,s⟩ := z.hierarchy h.1
  have no := h.2.2 D ⟨t,s⟩
  have reg : OrdRegular r k :=
    fun i hi => no i (s.ordinal_subset z.core z.sep i hi)
  refine ⟨⟨reg.cardinal z.core h.1,w,wk,ind⟩,reg,?_⟩
  intro i hi V rank q onto
  obtain ⟨U,hu,_⟩ := s.2.1.2 i hi
  have eq := rank.unique ⟨t,s.lower hi hu⟩ z
  have hv : r V D := eq.symm ▸ s.level_mem hi hu
  have bad := onto.unbounded z.core
  exact bad.2 (no V hv q bad.1)

#print axioms Onto.unbounded
#print axioms OrdRegular.cardinal
#print axioms OrdRegular.limit
#print axioms bound_from_larger
#print axioms RankInaccessible.closed
#print axioms ClosedHeight.inaccessible
end RJ
