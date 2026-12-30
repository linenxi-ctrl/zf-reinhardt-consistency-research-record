import RankRestriction
/- 内部序数比较只用真正的分离实例和基础，不假设外部良基性。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {a b : M}

def ComparableOrd (r : Rel M) (a b : M) := a = b ∨ r a b ∨ r b a

theorem Core.successor (c : Core r) (a : M) : ∃ s, Succ r s a := by
  obtain ⟨u,hu⟩ := c.pair a a
  obtain ⟨p,hp⟩ := c.pair a u
  obtain ⟨s,hs⟩ := c.union p
  refine ⟨s,?_⟩
  intro x
  refine (hs x).trans ?_
  constructor
  · rintro ⟨z,hz,hx⟩
    rcases (hp z).mp hz with rfl | rfl
    · exact .inl hx
    · exact .inr (((hu x).mp hx).elim id id)
  · rintro (hx | hx)
    · exact ⟨a,(hp a).mpr (.inl rfl),hx⟩
    · exact ⟨u,(hp u).mpr (.inr rfl),(hu x).mpr (.inl hx)⟩

theorem Ord.succ_properties {s : M} (o : Ord r a) (hs : Succ r s a) :
    Trans r s ∧ ∀ z, r z s → Trans r z := by
  constructor
  · intro x hx y hy
    apply (hs y).mpr
    apply Or.inl
    rcases (hs x).mp hx with h | rfl
    · exact o.1 x h y hy
    · exact hy
  · intro z hz
    rcases (hs z).mp hz with h | rfl
    · exact o.2 z h
    · exact o.1

namespace Q
open Formula
def cmp {F : Type} {n : Nat} (a b : Term F n) :=
  disj (eq a b) (disj (mem a b) (mem b a))

def badLeft : Formula Empty 2 :=
  ex (conj (mem v0 v2) (imp (cmp v1 v0) bot))
def badRight : Formula Empty 2 := imp (cmp v1 v0) bot

theorem holds_badLeft (r : Rel M) (x b : M) :
    badLeft.holds (pureStruct r) (push x (push b Fin.elim0)) ↔
      ∃ y, r y b ∧ ¬ ComparableOrd r x y := Iff.rfl

theorem holds_badRight (r : Rel M) (y x : M) :
    badRight.holds (pureStruct r) (push y (push x Fin.elim0)) ↔
      ¬ ComparableOrd r x y := Iff.rfl
end Q

theorem ordinal_compare (c : Core r) (sep : Separation (pureStruct r))
    (oa : Ord r a) (ob : Ord r b) : ComparableOrd r a b := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨s,hs⟩ := c.successor a
  obtain ⟨t,ht⟩ := c.successor b
  obtain ⟨trs,ts⟩ := oa.succ_properties hs
  obtain ⟨trt,tt⟩ := ob.succ_properties ht
  obtain ⟨l,hl⟩ := sep Q.badLeft (push t Fin.elim0) s
  have left (x : M) : r x l ↔ r x s ∧ ∃ y, r y t ∧ ¬ ComparableOrd r x y :=
    (hl x).trans (and_congr_right fun _ => Q.holds_badLeft r x t)
  obtain ⟨x,hx,mx⟩ := c.foundation l
    ⟨a,(left a).mpr ⟨(hs a).mpr (.inr rfl),b,(ht b).mpr (.inr rfl),bad⟩⟩
  obtain ⟨xs,y,yt,xy⟩ := (left x).mp hx
  obtain ⟨d,hd⟩ := sep Q.badRight (push x Fin.elim0) t
  have right (z : M) : r z d ↔ r z t ∧ ¬ ComparableOrd r x z :=
    (hd z).trans (and_congr_right fun _ => Q.holds_badRight r z x)
  obtain ⟨z,hz,mz⟩ := c.foundation d ⟨y,(right y).mpr ⟨yt,xy⟩⟩
  obtain ⟨zt,xz⟩ := (right z).mp hz
  apply xz
  apply Or.inl
  refine c.ext x z ?_
  intro w
  constructor
  · intro wx
    have cmp : ComparableOrd r w z := Classical.byContradiction fun no =>
      mx w ((left w).mpr ⟨trs x xs w wx,z,zt,no⟩) wx
    rcases cmp with rfl | yes | zw
    · exact (xz (.inr (.inr wx))).elim
    · exact yes
    · exact (xz (.inr (.inr (ts x xs w wx z zw)))).elim
  · intro wz
    have cmp : ComparableOrd r x w := Classical.byContradiction fun no =>
      mz w ((right w).mpr ⟨trt z zt w wz,no⟩) wz
    rcases cmp with rfl | xw | yes
    · exact (xz (.inr (.inl wz))).elim
    · exact (xz (.inr (.inl (tt z zt w wz x xw)))).elim
    · exact yes

theorem CriticalPoint.least {e : M → M} {κ : M} (p : CriticalPoint r e κ)
    (c : Core r) (sep : Separation (pureStruct r)) (μ : M)
    (o : Ord r μ) (mv : e μ ≠ μ) : κ = μ ∨ r κ μ := by
  rcases ordinal_compare c sep p.ordinal o with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  · exact (p.minimal μ o mv gt).elim

theorem ModelOfZFJ.pure_sep {A : SetStructure M} (m : ModelOfZFJ A) :
    Separation (pureStruct A.mem) := by
  intro n p ρ a
  obtain ⟨b,hb⟩ := m.separation (p.subst Empty.elim Term.var) ρ a
  refine ⟨b,?_⟩
  intro x
  refine (hb x).trans (and_congr_right fun _ => ?_)
  have t := p.holds_subst A Empty.elim Term.var (push x ρ)
  rw [Q.reduct_empty] at t
  exact t

theorem ModelOfZFJ.unique_critical {A : SetStructure M} (m : ModelOfZFJ A) :
    ∃ κ, CriticalPoint A.mem A.j κ ∧ ∀ μ, CriticalPoint A.mem A.j μ → μ = κ := by
  obtain ⟨κ,hκ⟩ := m.critical
  exact ⟨κ,hκ,fun μ hμ => critical_unique hμ hκ
    (ordinal_compare m.core m.pure_sep hμ.ordinal hκ.ordinal)⟩

#print axioms ordinal_compare
#print axioms CriticalPoint.least
#print axioms ModelOfZFJ.unique_critical
end RJ
