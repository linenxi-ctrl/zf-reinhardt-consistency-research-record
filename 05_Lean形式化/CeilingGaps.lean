import Init
set_option autoImplicit false

/- Round 35. Minimum ceilings, order adjoints and preservation on a gap.
   The hypotheses explicitly supply the order, the rows and their closure.
   There are no embedding, cardinal or ultrafilter axioms here. -/
namespace CeilingGaps
universe u v
variable {O : Type u} {B : Type v}

structure Rows (O : Type u) (B : Type v) where
  le : O → O → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  antisymm : ∀ {x y}, le x y → le y x → x = y
  member : B → O → Prop
  ceil : B → O → O
  present : ∀ i x, member i (ceil i x)
  above : ∀ i x, le x (ceil i x)
  minimum : ∀ i x y, member i y → le x y → le (ceil i x) y

variable (R : Rows O B)

theorem fixed (i : B) (x : O) (mem : R.member i x) : R.ceil i x = x :=
  R.antisymm (R.minimum i x x mem (R.refl x)) (R.above i x)

theorem monotone (i : B) {x y : O} (xy : R.le x y) :
    R.le (R.ceil i x) (R.ceil i y) :=
  R.minimum i _ _ (R.present i y) (R.trans xy (R.above i y))

/-- For a continuous enumeration, d is its downward inverse.
    Only the implication on nonempty initial segments is needed. -/
theorem byAdjoint (i : B) (h d : O → O)
    (mono : ∀ {x y}, R.le x y → R.le (h x) (h y))
    (forward : ∀ y, R.member i y → R.member i (h y))
    (back : ∀ y, R.member i y → R.member i (d y))
    (adj : ∀ x y, R.le (h x) y → R.le x (d y) ∧ R.le (h (d y)) y)
    (x : O) : R.ceil i (h x) = h (R.ceil i x) := by
  apply R.antisymm
  · exact R.minimum i _ _ (forward _ (R.present _ _)) (mono (R.above _ _))
  · obtain ⟨a,b⟩ := adj x (R.ceil i (h x)) (R.above _ _)
    exact R.trans (mono (R.minimum i _ _ (back _ (R.present _ _)) a)) b

/-- A quotient operation recovers the first coefficient from each candidate.
    The interval bounds are the arithmetic part of the block construction. -/
theorem blockCeiling (i : B) (x q cap : O) (quot : O → O)
    (top : R.member i cap) (upper : R.le x cap)
    (closed : ∀ y, R.member i y → R.member i (quot y))
    (lower : ∀ y, R.le x y → R.le q (quot y))
    (rebuild : ∀ y, R.le x y → R.le (R.ceil i q) (quot y) → R.le cap y) :
    R.ceil i x = cap := by
  apply R.antisymm (R.minimum i x cap top upper)
  apply rebuild _ (R.above _ _)
  exact R.minimum i _ _ (closed _ (R.present _ _)) (lower _ (R.above _ _))

/-- Replacing the input by its first smaller ceiling gives a single drop. -/
theorem singleDrop (sample : Nat → B) (x top : O) (r : Nat)
    (early : ∀ i, i < r → R.ceil (sample i) x = top)
    (nest : ∀ i, r ≤ i → ∀ y, R.member (sample r) y → R.member (sample i) y)
    (smaller : R.le (R.ceil (sample r) x) top)
    (cap : ∀ i, R.member (sample i) top) (i : Nat) :
    R.ceil (sample i) (R.ceil (sample r) x) =
      if i < r then top else R.ceil (sample r) x := by
  by_cases ir : i < r
  · rw [if_pos ir]
    apply R.antisymm (R.minimum _ _ _ (cap i) smaller)
    have e := monotone R (sample i) (R.above (sample r) x)
    rw [early i ir] at e
    exact e
  · rw [if_neg ir]
    exact fixed R _ _ (nest i (Nat.le_of_not_gt ir) _ (R.present _ _))

section Interval
variable (h : O → O) (gate : B) (a b : O)

theorem rightFixed (left : h a = a) (gap : R.ceil gate a = b)
    (comm : R.ceil gate (h a) = h (R.ceil gate a)) : h b = b := by
  rw [left, gap] at comm
  exact comm.symm

theorem constantBelow (i : B) (incl : ∀ y, R.member i y → R.member gate y)
    (gap : R.ceil gate a = b) (cap : R.member i b)
    (x : O) (ax : R.le a x) (xb : R.le x b) : R.ceil i x = b := by
  apply R.antisymm (R.minimum i x b cap xb)
  have lower := R.minimum gate a _ (incl _ (R.present i x)) (R.trans ax (R.above i x))
  rw [gap] at lower
  exact lower

/-- At the gate, commutation only has to hold at the left endpoint.
    Earlier rows need no closure under h or its inverse. -/
theorem allRowsInGap (left : h a = a) (gap : R.ceil gate a = b)
    (gateComm : R.ceil gate (h a) = h (R.ceil gate a))
    (mono : ∀ {x y}, R.le x y → R.le (h x) (h y))
    (caps : ∀ i, R.member i b)
    (split : ∀ i, (∀ y, R.member i y → R.member gate y) ∨
      (∀ y, R.ceil i (h y) = h (R.ceil i y)))
    (x : O) (ax : R.le a x) (xb : R.le x b) (i : B) :
    R.ceil i (h x) = h (R.ceil i x) := by
  obtain incl | later := split i
  · have right := rightFixed R h gate a b left gap gateComm
    have low := mono ax
    have high := mono xb
    rw [left] at low
    rw [right] at high
    rw [constantBelow R gate a b i incl gap (caps i) _ low high,
        constantBelow R gate a b i incl gap (caps i) x ax xb, right]
  · exact later x
end Interval

def Drop (i k : B) (x : O) : Prop :=
  R.le (R.ceil k x) (R.ceil i x) ∧ ¬ R.le (R.ceil i x) (R.ceil k x)

theorem transport (h : O → O) (x : O) (i k : B)
    (embed : ∀ y z, R.le (h y) (h z) ↔ R.le y z)
    (atX : ∀ row, R.ceil row (h x) = h (R.ceil row x)) :
    Drop R i k (h x) ↔ Drop R i k x := by
  unfold Drop
  rw [atX i, atX k]
  constructor
  · intro p
    exact ⟨(embed _ _).mp p.1, fun hle => p.2 ((embed _ _).mpr hle)⟩
  · intro p
    exact ⟨(embed _ _).mpr p.1, fun hle => p.2 ((embed _ _).mp hle)⟩

#print axioms fixed
#print axioms monotone
#print axioms byAdjoint
#print axioms blockCeiling
#print axioms singleDrop
#print axioms rightFixed
#print axioms constantBelow
#print axioms allRowsInGap
#print axioms transport
end CeilingGaps
