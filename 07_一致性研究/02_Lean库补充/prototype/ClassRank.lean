import ClassAbsolute
/- 传递内模型中若幂集没有遗漏，则整个累积层级向上绝对。
   直接转移内部递归表，不对模型内部序数作外部良基递归。 -/
set_option autoImplicit false
namespace RJ.Inner
universe u
variable {M : Type u} {r : Rel M} {H : M → Prop} {t i V : Dom H}

theorem Down.level (d : Down r H) (s : Subsets r H)
    (l : Level (relation r H) t i V) : Level r t.val i.val V.val := by
  intro x
  constructor
  · intro hx
    let u : Dom H := ⟨x,d _ V.property _ hx⟩
    obtain ⟨j,hj,W,hw,sub⟩ := (l u).mp hx
    exact ⟨j.val,hj,W.val,d.entry.mp hw,d.sub.mp sub⟩
  · rintro ⟨j,hj,W,hw,sub⟩
    have mW := (d.entry_args t.property hw).2
    let u : Dom H := ⟨x,s W mW x sub⟩
    exact (l u).mpr ⟨⟨j,d _ i.property _ hj⟩,hj,⟨W,mW⟩,d.entry.mpr hw,d.sub.mpr sub⟩

theorem Down.tower (d : Down r H) (s : Subsets r H)
    (a : Tower (relation r H) t i V) : Tower r t.val i.val V.val := by
  refine ⟨d.ord.mp a.1,⟨?_,?_⟩,d.level s a.2.2⟩
  · intro j hj x y hx hy
    let u : Dom H := ⟨j,d _ i.property _ hj⟩
    let v : Dom H := ⟨x,(d.entry_args t.property hx).2⟩
    let w : Dom H := ⟨y,(d.entry_args t.property hy).2⟩
    exact congrArg Subtype.val (a.2.1.1 u hj v w (d.entry.mpr hx) (d.entry.mpr hy))
  · intro j hj
    let u : Dom H := ⟨j,d _ i.property _ hj⟩
    obtain ⟨v,hv,l⟩ := a.2.1.2 u hj
    exact ⟨v.val,d.entry.mp hv,d.level s l⟩

theorem Down.rank (d : Down r H) (s : Subsets r H) (a : RankAt (relation r H) i V) :
    RankAt r i.val V.val := by
  obtain ⟨t,ht⟩ := a
  exact ⟨t.val,d.tower s ht⟩

theorem Down.exhaust (d : Down r H) (s : Subsets r H)
    (o : AllOrd r H) (z : ZFBase r) (m : ZFBase (relation r H)) : ∀ x, H x := by
  intro x
  obtain ⟨k,D,hD,hx⟩ := z.ranked x
  let i : Dom H := ⟨k,o k hD.ord⟩
  have oi : Ord (relation r H) i := d.ord.mpr hD.ord
  obtain ⟨V,hV⟩ := m.hierarchy oi
  have eq := (d.rank s hV).unique hD z
  exact d V.val V.property x (eq.symm ▸ hx)

#print axioms Down.level
#print axioms Down.tower
#print axioms Down.rank
#print axioms Down.exhaust
#check Down.exhaust
end RJ.Inner
