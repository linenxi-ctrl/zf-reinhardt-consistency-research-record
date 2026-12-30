import JSet
/- 由纯初等性转移集合图公式。临界点基数性由证明给出。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {e : M → M}
namespace Elementary
open Q

theorem map_sub (h : Elementary r e) (x y : M) :
    Sub r (e x) (e y) ↔ Sub r x y := by
  have t := h (sub v0 v1) (push x (push y Fin.elim0))
  rw [holds_sub, holds_sub] at t
  exact t

theorem map_trans (h : Elementary r e) (x : M) :
    Trans r (e x) ↔ Trans r x := by
  have t := h (trans v0) (push x Fin.elim0)
  rw [holds_trans, holds_trans] at t
  exact t

theorem map_ord (h : Elementary r e) (x : M) :
    Ord r (e x) ↔ Ord r x := by
  have t := h (ord v0) (push x Fin.elim0)
  rw [holds_ord, holds_ord] at t
  exact t

theorem map_empty (h : Elementary r e) (x : M) :
    EmptySet r (e x) ↔ EmptySet r x := by
  have t := h (empty v0) (push x Fin.elim0)
  rw [holds_empty, holds_empty] at t
  exact t

theorem map_pair (h : Elementary r e) (p x y : M) :
    Pair r (e p) (e x) (e y) ↔ Pair r p x y := by
  have t := h (pair v0 v1 v2) (push p (push x (push y Fin.elim0)))
  rw [holds_pair, holds_pair] at t
  exact t

theorem map_union (h : Elementary r e) (b a : M) :
    UnionSet r (e b) (e a) ↔ UnionSet r b a := by
  have t := h (union v0 v1) (push b (push a Fin.elim0))
  rw [holds_union, holds_union] at t
  exact t

theorem map_power (h : Elementary r e) (b a : M) :
    Power r (e b) (e a) ↔ Power r b a := by
  have t := h (power v0 v1) (push b (push a Fin.elim0))
  rw [holds_power, holds_power] at t
  exact t

theorem map_inductiveSet (h : Elementary r e) (w : M) :
    InductiveSet r (e w) ↔ InductiveSet r w := by
  have t := h (inductiveSet v0) (push w Fin.elim0)
  rw [holds_inductiveSet, holds_inductiveSet] at t
  exact t

theorem map_kpair (h : Elementary r e) (p x y : M) :
    KPair r (e p) (e x) (e y) ↔ KPair r p x y := by
  have t := h (kpair v0 v1 v2) (push p (push x (push y Fin.elim0)))
  rw [holds_kpair, holds_kpair] at t
  exact t

theorem map_entry (h : Elementary r e) (c x y : M) :
    Entry r (e c) (e x) (e y) ↔ Entry r c x y := by
  have t := h (entry v0 v1 v2) (push c (push x (push y Fin.elim0)))
  rw [holds_entry, holds_entry] at t
  exact t

theorem map_rangeOn (h : Elementary r e) (c a b : M) :
    RangeOn r (e c) (e a) (e b) ↔ RangeOn r c a b := by
  have t := h (rangeOn v0 v1 v2) (push c (push a (push b Fin.elim0)))
  rw [holds_rangeOn, holds_rangeOn] at t
  exact t

theorem map_singleOn (h : Elementary r e) (c a : M) :
    SingleOn r (e c) (e a) ↔ SingleOn r c a := by
  have t := h (singleOn v0 v1) (push c (push a Fin.elim0))
  rw [holds_singleOn, holds_singleOn] at t
  exact t

theorem map_onto (h : Elementary r e) (c a b : M) :
    Onto r (e c) (e a) (e b) ↔ Onto r c a b := by
  have t := h (onto v0 v1 v2) (push c (push a (push b Fin.elim0)))
  rw [holds_onto, holds_onto] at t
  exact t
end Elementary

theorem Core.irrefl (c : Core r) (x : M) : ¬ r x x := by
  obtain ⟨p, hp⟩ := c.pair x x
  have hx : r x p := (hp x).mpr (.inl rfl)
  obtain ⟨z, hz, h⟩ := c.foundation p ⟨x,hx⟩
  have ez : z = x := ((hp z).mp hz).elim id id
  subst z
  exact h x hx

def FixesBelow (r : Rel M) (e : M → M) (κ : M) := ∀ x, r x κ → e x = x

structure CriticalPoint (r : Rel M) (e : M → M) (κ : M) : Prop where
  higher : r κ (e κ)
  moved : e κ ≠ κ
  fixedBelow : FixesBelow r e κ
  ordinal : Ord r κ
  cardinal : IsCardinal r κ
  minimal : ∀ μ, Ord r μ → e μ ≠ μ → ¬ r μ κ

def CriticalWitness (r : Rel M) (e : M → M) :=
  ∃ κ, Ord r κ ∧ FixesBelow r e κ ∧ r κ (e κ)

theorem critical_of_witness (c : Core r) (h : Elementary r e) {κ : M}
    (ord : Ord r κ) (fix : FixesBelow r e κ) (up : r κ (e κ)) :
    CriticalPoint r e κ := by
  have mv : e κ ≠ κ := fun eq => c.irrefl κ (by rw [eq] at up; exact up)
  refine ⟨up, mv, fix, ord, ⟨ord, ?_⟩, fun μ _ ne lt => ne (fix μ lt)⟩
  intro μ _ lt g onto
  have mapped := (h.map_onto g μ κ).mpr onto
  rw [fix μ lt] at mapped
  obtain ⟨x, hx, hxκ⟩ := (mapped.2.1 κ).mp up
  obtain ⟨y, hy⟩ := onto.2.2.1 x hx
  have hyκ := (onto.2.1 y).mpr ⟨x, hx, hy⟩
  have hh := (h.map_entry g x y).mpr hy
  rw [fix x (ord.1 μ lt x hx), fix y hyκ] at hh
  have heq := mapped.1 x hx y κ hh hxκ
  exact c.irrefl κ (heq ▸ hyκ)

theorem critical_iff (c : Core r) (h : Elementary r e) :
    CriticalWitness r e ↔ ∃ κ, CriticalPoint r e κ := by
  constructor
  · rintro ⟨κ, ord, fix, up⟩
    exact ⟨κ, critical_of_witness c h ord fix up⟩
  · rintro ⟨κ, cp⟩
    exact ⟨κ, cp.ordinal, cp.fixedBelow, cp.higher⟩

/- 加强到扩展语言的初等性会使临界点矛盾，故只取纯语言模式。 -/
theorem critical_unique {κ μ : M} (hk : CriticalPoint r e κ)
    (hm : CriticalPoint r e μ) (cmp : κ = μ ∨ r κ μ ∨ r μ κ) : κ = μ := by
  rcases cmp with he | lt | lt
  · exact he
  · exact (hk.moved (hm.fixedBelow κ lt)).elim
  · exact (hm.moved (hk.fixedBelow μ lt)).elim

#print axioms critical_of_witness
#print axioms critical_iff
#print axioms Elementary.map_onto
#print axioms critical_unique
end RJ
