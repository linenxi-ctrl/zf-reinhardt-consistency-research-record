import RankTower
/- 极限层有通常的有限秩余量。引理不使用环境选择或替代。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {δ t D B κ : M}

def LimitHeight (r : Rel M) (δ : M) :=
  ∀ α β, r α δ → r β δ → ∃ γ, r γ δ ∧ r α γ ∧ r β γ

namespace Q
open Formula
def lim {F : Type} {n : Nat} (d : Term F n) : Formula F n :=
  all (all (imp (mem v1 d.up.up) (imp (mem v0 d.up.up)
    (ex (conj (mem v0 d.up.up.up) (conj (mem v2 v0) (mem v1 v0)))))))
@[simp] theorem holds_lim {F : Type} {n : Nat} (A : Structure F M) (ρ : Val M n) (d : Term F n) :
    (lim d).holds A ρ ↔ LimitHeight A.mem (d.eval A ρ) := by
  simp only [lim,holds,Term.eval_up]
  rfl
end Q

structure Wide (r : Rel M) (D : M) : Prop where
  trans : Trans r D
  subsets : SubsetClosed r D
  pair : ∀ x y p, r x D → r y D → Pair r p x y → r p D
  union : ∀ x u, r x D → UnionSet r u x → r u D
  power : ∀ x p, r x D → Power r p x → r p D

theorem Tower.lower (s : Tower r t δ D) (hk : r κ δ)
    (hb : Entry r t κ B) : Tower r t κ B := by
  have o : Ord r κ :=
    ⟨s.1.2 κ hk,fun x hx => s.1.2 x (s.1.1 κ hk x hx)⟩
  exact ⟨o,⟨fun α hα => s.2.1.1 α (s.1.1 κ hk α hα),
      fun α hα => s.2.1.2 α (s.1.1 κ hk α hα)⟩,s.2.1.level hk hb⟩

theorem Tower.wide (s : Tower r t δ D) (lim : LimitHeight r δ) : Wide r D := by
  refine ⟨s.trans,s.2.2.subsets,?_,?_,?_⟩
  · intro x y p hx hy hp
    obtain ⟨α,hα,V,hv,sx⟩ := (s.2.2 x).mp hx
    obtain ⟨β,hβ,W,hw,sy⟩ := (s.2.2 y).mp hy
    obtain ⟨γ,hγ,ag,bg⟩ := lim α β hα hβ
    obtain ⟨U,hu,lu⟩ := s.2.1.2 γ hγ
    refine (s.2.2 p).mpr ⟨γ,hγ,U,hu,?_⟩
    intro z hz
    rcases (hp z).mp hz with rfl | rfl
    · exact (lu _).mpr ⟨α,ag,V,hv,sx⟩
    · exact (lu _).mpr ⟨β,bg,W,hw,sy⟩
  · intro x u hx hu
    obtain ⟨α,hα,V,hv,sx⟩ := (s.2.2 x).mp hx
    refine (s.2.2 u).mpr ⟨α,hα,V,hv,?_⟩
    intro z hz
    obtain ⟨y,hy,hzy⟩ := (hu z).mp hz
    exact (s.lower hα hv).trans y (sx y hy) z hzy
  · intro x p hx hp
    obtain ⟨α,hα,V,hv,sx⟩ := (s.2.2 x).mp hx
    obtain ⟨γ,hγ,ag,_⟩ := lim α α hα hα
    obtain ⟨U,hu,lu⟩ := s.2.1.2 γ hγ
    refine (s.2.2 p).mpr ⟨γ,hγ,U,hu,?_⟩
    intro z hz
    exact (lu z).mpr ⟨α,ag,V,hv,fun w hw => sx w ((hp z).mp hz w hw)⟩

theorem InductiveSet.down {w : Inside r D} (tr : Trans r D) (i : InductiveSet r w.val) :
    InductiveSet (insideRel r D) w := by
  obtain ⟨⟨e,he,em⟩,hs⟩ := i
  refine ⟨⟨⟨e,tr w.val w.property e he⟩,he,fun z hz => em z.val hz⟩, ?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hs x.val hx
  refine ⟨⟨y,tr w.val w.property y hy⟩,hy,?_⟩
  intro z
  exact (hxy z.val).trans (or_congr Iff.rfl ⟨Subtype.ext,congrArg Subtype.val⟩)

theorem Sub.absolute {x y : Inside r D} (tr : Trans r D) :
    Sub (insideRel r D) x y ↔ Sub r x.val y.val :=
  ⟨fun s z hz => s ⟨z,tr x.val x.property z hz⟩ hz,fun s => Sub.down s⟩

theorem Pair.absolute {p x y : Inside r D} (tr : Trans r D) :
    Pair (insideRel r D) p x y ↔ Pair r p.val x.val y.val := by
  constructor
  · intro hp z
    constructor
    · intro hz
      let w : Inside r D := ⟨z,tr p.val p.property z hz⟩
      exact ((hp w).mp hz).imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl | rfl)
      · exact (hp x).mpr (.inl rfl)
      · exact (hp y).mpr (.inr rfl)
  · intro hp z
    exact (hp z.val).trans
      (or_congr ⟨Subtype.ext,congrArg Subtype.val⟩ ⟨Subtype.ext,congrArg Subtype.val⟩)

theorem KPair.absolute {p x y : Inside r D} (tr : Trans r D) :
    KPair (insideRel r D) p x y ↔ KPair r p.val x.val y.val := by
  constructor
  · rintro ⟨s,d,hs,hd,hp⟩
    exact ⟨s.val,d.val,(Pair.absolute tr).mp hs,(Pair.absolute tr).mp hd,(Pair.absolute tr).mp hp⟩
  · rintro ⟨s,d,hs,hd,hp⟩
    have sm := tr p.val p.property s ((hp s).mpr (.inl rfl))
    have dm := tr p.val p.property d ((hp d).mpr (.inr rfl))
    exact ⟨⟨s,sm⟩,⟨d,dm⟩,(Pair.absolute tr).mpr hs,(Pair.absolute tr).mpr hd,
      (Pair.absolute tr).mpr hp⟩

theorem Entry.absolute {c x y : Inside r D} (tr : Trans r D) :
    Entry (insideRel r D) c x y ↔ Entry r c.val x.val y.val := by
  constructor
  · rintro ⟨p,hp,k⟩
    exact ⟨p.val,hp,(KPair.absolute tr).mp k⟩
  · rintro ⟨p,hp,k⟩
    exact ⟨⟨p,tr c.val c.property p hp⟩,hp,(KPair.absolute tr).mpr k⟩

theorem Wide.core (w : Wide r D) (c : Core r) (inf : ∃ z, r z D ∧ InductiveSet r z) :
    Core (insideRel r D) := by
  constructor
  · intro x y e
    apply Subtype.ext
    refine c.ext _ _ ?_
    intro z
    exact ⟨fun hz => (e ⟨z,w.trans x.val x.property z hz⟩).mp hz,
      fun hz => (e ⟨z,w.trans y.val y.property z hz⟩).mpr hz⟩
  · obtain ⟨z,hz,⟨e,he,em⟩,_⟩ := inf
    exact ⟨⟨e,w.trans z hz e he⟩,fun y => em y.val⟩
  · intro x y
    obtain ⟨p,hp⟩ := c.pair x.val y.val
    exact ⟨⟨p,w.pair _ _ _ x.property y.property hp⟩,(Pair.absolute w.trans).mpr hp⟩
  · intro a
    obtain ⟨b,hb⟩ := c.union a.val
    refine ⟨⟨b,w.union _ _ a.property hb⟩,?_⟩
    intro x
    refine (hb x.val).trans ?_
    exact ⟨fun ⟨z,hz,hxz⟩ => ⟨⟨z,w.trans a.val a.property z hz⟩,hz,hxz⟩,
      fun ⟨z,hz,hxz⟩ => ⟨z.val,hz,hxz⟩⟩
  · intro a
    obtain ⟨b,hb⟩ := c.power a.val
    refine ⟨⟨b,w.power _ _ a.property hb⟩,?_⟩
    intro x
    exact (hb x.val).trans (Sub.absolute w.trans).symm
  · obtain ⟨z,hz,hi⟩ := inf
    exact ⟨⟨z,hz⟩,InductiveSet.down w.trans hi⟩
  · rintro a ⟨x,hx⟩
    obtain ⟨z,hz,hmin⟩ := c.foundation a.val ⟨x.val,hx⟩
    exact ⟨⟨z,w.trans a.val a.property z hz⟩,hz,fun y => hmin y.val⟩

#print axioms Tower.lower
#print axioms Tower.wide
#print axioms Entry.absolute
#print axioms Wide.core
end RJ
