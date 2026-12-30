import Init
set_option autoImplicit false

/- Round 33. Abstract consequences of the transferred relative splitting
   assertion, monotonicity, and the supplied bounds. This file does not
   construct an inner model or an ultrapower, or axiomatize ZF(j).
   In particular the image family is a separate predicate, not a pointwise
   map on the source family. -/
namespace WellorderedBounds

universe u v w z
variable {O : Type u} {A : Type v} {Y : Type w} {I : Type z}

def EventuallyBelow (lt : O → O → Prop) (f g : O → O) : Prop :=
  ∃ cutoff, ∀ x, lt cutoff x → ¬ lt (g x) (f x)

section Colour
variable (lt : O → O → Prop) (j : O → O) (k : O)
    (S : O → Prop) (c cImage : O → O)

theorem movedAtMissingColour
    (missing : ∀ x, j x ≠ k)
    (transport : ∀ b, S b → cImage (j b) = j (c b))
    {b : O} (hb : S b) (hcol : cImage b = k) :
    j b ≠ b := by
  intro fixed
  apply missing (c b)
  calc
    j (c b) = cImage (j b) := (transport b hb).symm
    _ = cImage b := congrArg cImage fixed
    _ = k := hcol

/-- The split hypothesis applies to every member of the image family,
    including new indices. The last two order laws encode linearity
    and monotonicity without importing an order library. -/
theorem imageFamilyEscapes
    (Fimage : (O → O) → Prop)
    (split : ∀ g, Fimage g → ∀ i floor, ∃ b, S b ∧ lt floor b ∧
      cImage b = i ∧ ∀ x, lt x b → lt (g x) b)
    (missing : ∀ x, j x ≠ k)
    (transport : ∀ b, S b → cImage (j b) = j (c b))
    (continuous : ∀ b, S b → (∀ x, lt x b → lt (j x) b) → j b = b)
    (compare : ∀ x y, lt x y ∨ ¬ lt x y)
    (mono : ∀ x y b, ¬ lt y x → lt (j y) b → lt (j x) b)
    (down : ∀ x y b, ¬ lt y x → lt y b → lt x b) :
    ∀ g, Fimage g → ¬ EventuallyBelow lt j g := by
  intro g hg h
  obtain ⟨cutoff, tail⟩ := h
  obtain ⟨b, hb, above, colour, closed⟩ := split g hg k (j cutoff)
  apply movedAtMissingColour j k S c cImage missing transport hb colour
  apply continuous b hb
  intro x hx
  cases compare cutoff x with
  | inl late => exact down (j x) (g x) b (tail x late) (closed x hx)
  | inr early => exact mono x cutoff b early above

end Colour

section Cover
variable (lt : O → O → Prop) (value : A → O → O)

/-- Compress a supplied two-index table of pointwise bounded pieces
    to one bound per row. Both layers of bounds are explicit. -/
theorem escapesEveryCell
    (trans : ∀ x y z, lt x y → lt y z → lt x z)
    (irrefl : ∀ x, ¬ lt x x)
    (cell : I → Y → A → Prop)
    (inner : I → Y → O → O) (outer : I → O → O)
    (localBound : ∀ i y a, cell i y a → ∀ x, lt (value a x) (inner i y x))
    (rowBound : ∀ i y x, lt (inner i y x) (outer i x))
    (a : A) (escape : ∀ i, ¬ EventuallyBelow lt (value a) (outer i))
    (zero : O) :
    ¬ ∃ i y, cell i y a := by
  rintro ⟨i, y, member⟩
  apply escape i
  refine ⟨zero, ?_⟩
  intro x _ above
  have strict := trans _ _ _ (localBound i y a member x) (rowBound i y x)
  exact irrefl _ (trans _ _ _ strict above)

/-- One common coordinate works in all nonempty groups. -/
theorem commonCoordinate
    (up : ∀ x y z, lt x y → ¬ lt z y → lt x z)
    (cell : I → A → Prop) (localCoord : I → O) (a : O)
    (atLocal : ∀ i k, cell i k → ∀ b, ∃ l, cell i l ∧ lt b (value l (localCoord i)))
    (higher : ∀ i l, ¬ lt (value l a) (value l (localCoord i))) :
    ∀ i k, cell i k → ∀ b, ∃ l, cell i l ∧ lt b (value l a) := by
  intro i k hk b
  obtain ⟨l, hl, high⟩ := atLocal i k hk b
  exact ⟨l, hl, up _ _ _ high (higher i l)⟩

/-- The loss at a cutoff is tested at its image, not at the original
    coordinate. -/
theorem imageTailCriterion
    (j : O → O) (a b : O)
    (reflect : ∀ x y, lt (j x) (j y) ↔ lt x y) :
    lt (j b) (j (j a)) ↔ lt b (j a) :=
  reflect b (j a)

end Cover

/-- For a set of fixed points, the new index at the critical point
    must give a moved element if it is outside the old enumeration. -/
theorem newIndexMoved
    (j : O → O) (C Cimage : O → Prop)
    (transfer : ∀ x, Cimage (j x) ↔ C x)
    {p : O} (member : Cimage p) (fresh : ¬ C p) :
    j p ≠ p := by
  intro fixed
  apply fresh
  apply (transfer p).mp
  rw [fixed]
  exact member

/-- A cutoff above all readings of bounded groups leaves every group
    that it meets unbounded. No enumeration of the groups is required. -/
theorem uniformTail
    (lt : O → O → Prop)
    (larger : ∀ b d, ∃ t, ∀ x, lt t x → lt b x ∧ lt d x)
    (value : A → O) (group : I → A → Prop) (d : O)
    (dichotomy : ∀ i, (∀ k, group i k → ¬ lt d (value k)) ∨
      (∀ t, ∃ l, group i l ∧ lt t (value l))) :
    ∀ i k, group i k → lt d (value k) → ∀ b,
      ∃ l, group i l ∧ lt d (value l) ∧ lt b (value l) := by
  intro i k hk high b
  cases dichotomy i with
  | inl small => exact False.elim (small k hk high)
  | inr big =>
    obtain ⟨t, ht⟩ := larger b d
    obtain ⟨l, hl, over⟩ := big t
    obtain ⟨aboveB, aboveD⟩ := ht (value l) over
    exact ⟨l, hl, aboveD, aboveB⟩

/-- An actual infinite descending sequence precludes a common ordinal
    realization. There is no inference from non-well-foundedness to a path. -/
theorem descendingObstructsExtension
    (r : A → A → Prop) (s : Nat → A)
    (desc : ∀ n, r (s (n + 1)) (s n))
    (lt : O → O → Prop) (wf : WellFounded lt)
    (rank : A → O) (preserve : ∀ x y, r x y → lt (rank x) (rank y)) :
    False := by
  have noHit : ∀ x, (∃ n, rank (s n) = x) → False := by
    intro x
    induction x using wf.induction with
    | h x ih =>
      rintro ⟨n, rfl⟩
      exact ih _ (preserve _ _ (desc n)) ⟨n + 1, rfl⟩
  exact noHit _ ⟨0, rfl⟩

section OrdinalCut
variable {W : Type w} (lt : O → O → Prop) (prior : W → W → Prop)
    (read : A → W → O) (cut : W)

/-- If the readings of an element are bounded, then it lies below
    the first unbounded reading. -/
theorem boundedIsEarlier
    (reflect : ∀ i p q, lt (read i p) (read i q) → prior p q)
    (cross : ∀ b, ∃ i, ∀ t, lt t b → lt t (read i cut))
    (p : W) (bound : O) (bounded : ∀ i, lt (read i p) bound) :
    prior p cut := by
  obtain ⟨i, beyond⟩ := cross bound
  exact reflect i p cut (beyond _ (bounded i))

/-- Binary instance of the closure argument. The operation on readings
    can depend on the embedding. Its bound must be uniform in that index. -/
theorem cutClosed
    (reflect : ∀ i p q, lt (read i p) (read i q) → prior p q)
    (cross : ∀ b, ∃ i, ∀ t, lt t b → lt t (read i cut))
    (b d : O) (early : ∀ i p, prior p cut → lt (read i p) b)
    (op : W → W → W) (imageOp : A → O → O → O)
    (transport : ∀ i p q,
      read i (op p q) = imageOp i (read i p) (read i q))
    (uniform : ∀ i x y, lt x b → lt y b → lt (imageOp i x y) d)
    {p q : W} (hp : prior p cut) (hq : prior q cut) :
    prior (op p q) cut := by
  apply boundedIsEarlier lt prior read cut reflect cross (op p q) d
  intro i
  rw [transport]
  exact uniform i _ _ (early i p hp) (early i q hq)

/-- The intervals carrying two jumps are separated whenever the second
    starting point is closed under the common length function. -/
theorem separatedJumps
    (trans : ∀ x y z, lt x y → lt y z → lt x z)
    (T : O → O) (start jump : A → O)
    (closed : ∀ i x, lt x (start i) → lt (T x) (start i))
    (inside : ∀ i, lt (start i) (jump i) ∧ lt (jump i) (T (start i)))
    {i k : A} (earlier : lt (start i) (start k)) :
    lt (T (start i)) (start k) ∧ lt (jump i) (jump k) := by
  have gap := closed k _ earlier
  exact ⟨gap, trans _ _ _ (inside i).2 (trans _ _ _ gap (inside k).1)⟩

end OrdinalCut

#print axioms movedAtMissingColour
#print axioms imageFamilyEscapes
#print axioms escapesEveryCell
#print axioms commonCoordinate
#print axioms imageTailCriterion
#print axioms newIndexMoved
#print axioms uniformTail
#print axioms descendingObstructsExtension
#print axioms boundedIsEarlier
#print axioms cutClosed
#print axioms separatedJumps
end WellorderedBounds
