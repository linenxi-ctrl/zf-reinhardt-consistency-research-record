import RankCoverage
/- 内模型使用任意类谓词 H。下面只假定沿成员关系向下封闭。
   在原模型外部不良基时同样能把图条目、子集和序数判定在两层间转换。 -/
set_option autoImplicit false
namespace RJ.Inner
universe u
variable {M : Type u} {r : Rel M} {H : M → Prop}

abbrev Dom (H : M → Prop) := {x : M // H x}
def relation (r : Rel M) (H : M → Prop) : Rel (Dom H) := fun x y => r x.val y.val
def Down (r : Rel M) (H : M → Prop) := ∀ a, H a → ∀ x, r x a → H x
def Subsets (r : Rel M) (H : M → Prop) := ∀ a, H a → ∀ x, Sub r x a → H x
def AllOrd (r : Rel M) (H : M → Prop) := ∀ a, Ord r a → H a

namespace Down
variable (d : Down r H) {x y a p : Dom H}
include d

theorem sub : Sub (relation r H) x y ↔ Sub r x.val y.val :=
  ⟨fun h t ht => h ⟨t,d _ x.property _ ht⟩ ht,fun h t ht => h t.val ht⟩

theorem trans : Trans (relation r H) x ↔ Trans r x.val := by
  constructor
  · exact fun h t ht => (d.sub (x := ⟨t,d _ x.property _ ht⟩) (y := x)).mp (h _ ht)
  · exact fun h t ht => d.sub.mpr (h t.val ht)

theorem ord : Ord (relation r H) x ↔ Ord r x.val := by
  refine and_congr d.trans ⟨?_,?_⟩
  · intro h t ht
    exact (d.trans (x := ⟨t,d _ x.property _ ht⟩)).mp (h _ ht)
  · exact fun h t ht => d.trans.mpr (h t.val ht)

theorem pair : Pair (relation r H) p x y ↔ Pair r p.val x.val y.val := by
  constructor
  · intro h z
    constructor
    · intro hz
      exact ((h ⟨z,d _ p.property _ hz⟩).mp hz).imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl | rfl)
      · exact (h x).mpr (.inl rfl)
      · exact (h y).mpr (.inr rfl)
  · intro h z
    exact (h z.val).trans
      (or_congr ⟨Subtype.ext,congrArg Subtype.val⟩ ⟨Subtype.ext,congrArg Subtype.val⟩)

theorem kpair : KPair (relation r H) p x y ↔ KPair r p.val x.val y.val := by
  constructor
  · rintro ⟨s,t,a,b,c⟩
    exact ⟨s.val,t.val,d.pair.mp a,d.pair.mp b,d.pair.mp c⟩
  · rintro ⟨s,t,a,b,c⟩
    have hs := d _ p.property _ ((c s).mpr (.inl rfl))
    have ht := d _ p.property _ ((c t).mpr (.inr rfl))
    exact ⟨⟨s,hs⟩,⟨t,ht⟩,d.pair.mpr a,d.pair.mpr b,d.pair.mpr c⟩

theorem entry : Entry (relation r H) a x y ↔ Entry r a.val x.val y.val := by
  constructor
  · rintro ⟨p,hp,k⟩
    exact ⟨p.val,hp,d.kpair.mp k⟩
  · rintro ⟨p,hp,k⟩
    exact ⟨⟨p,d _ a.property _ hp⟩,hp,d.kpair.mpr k⟩

theorem entry_args {g x y : M} (hg : H g) (h : Entry r g x y) : H x ∧ H y := by
  obtain ⟨p,hp,s,t,_,pair,k⟩ := h
  have ht := d _ (d _ hg _ hp) _ ((k t).mpr (.inr rfl))
  exact ⟨d _ ht _ ((pair x).mpr (.inl rfl)),d _ ht _ ((pair y).mpr (.inr rfl))⟩

theorem power_sub (h : Power (relation r H) p a) (u : M) (hu : r u p.val) :
    Sub r u a.val := by
  let v : Dom H := ⟨u,d _ p.property _ hu⟩
  exact (d.sub (x := v) (y := a)).mp ((h v).mp hu)

theorem ext (z : Core r) (a : Dom H) (b : M)
    (h : ∀ x : Dom H, r x.val a.val ↔ r x.val b) (hb : ∀ x, r x b → H x) : a.val = b := by
  refine z.ext _ _ ?_
  intro x
  exact ⟨fun hx => (h ⟨x,d _ a.property _ hx⟩).mp hx,fun hx => (h ⟨x,hb _ hx⟩).mpr hx⟩

#print axioms sub
#print axioms ord
#print axioms entry
#print axioms entry_args
#print axioms power_sub
#print axioms ext
end Down
end RJ.Inner
