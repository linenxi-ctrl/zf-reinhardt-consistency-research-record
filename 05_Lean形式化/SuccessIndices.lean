import Init
set_option autoImplicit false

/- The integer lemmas below are pointwise. In the paper a finite
   intersection in the chosen filter supplies simultaneous comparisons.
   No construction of the embeddings or of HOD is assumed formalized. -/
namespace SuccessIndices
universe u v
variable {X : Type u} {J : Type v}

-- Deciding one set by the finite intersection property:
-- W is a family of nonempty old finite intersections, closed under
-- refinement of pairs. A witness disjoint from B forces its complement.
theorem complement (W : (X → Prop) → Prop)
    (nonempty : ∀ U, W U → ∃ x, U x)
    (refine : ∀ U V, W U → W V → ∃ R, W R ∧ ∀ x, R x → U x ∧ V x)
    (B : X → Prop) (bad : ∃ U, W U ∧ ∀ x, U x → ¬ B x) :
    ∀ V, W V → ∃ x, V x ∧ ¬ B x := by
  obtain ⟨U, hu, dis⟩ := bad
  intro V hv
  obtain ⟨R, hr, sub⟩ := refine U V hu hv
  obtain ⟨x, hx⟩ := nonempty R hr
  exact ⟨x, (sub x hx).2, dis x (sub x hx).1⟩

-- The least index which crosses a cut gives a strict record.
theorem recordLow (value : J → Int) (lt : J → J → Prop) (i : J)
    (cut : Int) (cross : value i < cut)
    (first : ∀ j, lt j i → ¬ value j < cut) :
    ∀ j, lt j i → value i < value j := by
  intro j hj
  have := first j hj
  omega

theorem reindex (x y d : Int)
    (forward : min x d ≤ y) (backward : min y d ≤ x)
    (low : x < d ∨ y < d) : x = y := by omega

theorem padded (x a b : Int) (ha : x < a) (hb : x < b) :
    min a (min b (x-1)) = x-1 := by omega

-- A common lower bound passes through an arbitrary surjective table.
theorem imageBound (f : X → J) (onto : ∀ j, ∃ x, f x = j)
    (r : X → Int) (s : J → Int) (a d : Int)
    (lower : ∀ x, a ≤ r x)
    (lift : ∀ x, min d (r x) ≤ s (f x)) :
    ∀ j, min d a ≤ s j := by
  intro j
  obtain ⟨x, rfl⟩ := onto j
  have := lower x
  have := lift x
  omega

theorem earlier (past now : Int) (m n : Nat)
    (chain : now < past) (length : m ≤ n+1) :
    now - n - 1 ≤ past - m - 1 := by omega

theorem noFirst (label d y : Int) (input : X → Int)
    (late : label < d) (other : ∀ x, label ≤ input x)
    (lift : ∀ c, c ≤ d → (∀ x, c ≤ input x) → c ≤ y)
    (hit : y = label-1) : False := by
  have := lift label (by omega) other
  omega

theorem tagBound (label d tag : Int) (n : Nat) (input : X → Int)
    (late : label < d) (other : ∀ x, label-n-1 ≤ input x)
    (lift : ∀ c, c ≤ d → c ≤ tag → (∀ x, c ≤ input x) → c ≤ label-n-2) :
    tag ≤ label-n-2 := by
  have := lift (min (label-n-1) tag) (by omega) (by omega)
    (fun x => by have := other x; omega)
  omega

theorem leastAnswer (label d tag : Int) (n : Nat)
    (late : label < d) (necessary : tag ≤ label-n-2)
    (reverse : min d (label-n-2) ≤ tag) :
    tag = label-n-2 := by omega

theorem laterIndex (le : J → J → Prop) (r : J → Int) (i t : J)
    (first : ∀ j, le j i → r i ≤ r j) (n : Nat)
    (success : r t ≤ r i - n - 2) : ¬ le t i := by
  intro h
  have := first t h
  omega

-- A prediction of the record index itself from strictly earlier
-- indices is forbidden by the strict inequalities.
theorem noRecord (label d : Int) (input : X → Int)
    (late : label < d) (other : ∀ x, label < input x)
    (lift : ∀ c, c ≤ d → (∀ x, c ≤ input x) → c ≤ label) : False := by
  have := lift (label+1) (by omega) (fun x => by have := other x; omega)
  omega

theorem closed (lt : J → J → Prop) (i : J) (f : X → J)
    (decode : X → J → J)
    (noRecordHit : ∀ x l, lt l i → decode x l ≠ i)
    (enumerate : ∀ x, ¬ lt (f x) i → ∃ l, lt l i ∧ decode x l = i)
    (dne : ∀ p : Prop, (¬ ¬ p) → p) :
    ∀ x, lt (f x) i := by
  intro x
  apply dne
  intro h
  obtain ⟨l, hl, eq⟩ := enumerate x h
  exact noRecordHit x l hl eq

end SuccessIndices

#print axioms SuccessIndices.complement
#print axioms SuccessIndices.recordLow
#print axioms SuccessIndices.reindex
#print axioms SuccessIndices.padded
#print axioms SuccessIndices.imageBound
#print axioms SuccessIndices.earlier
#print axioms SuccessIndices.noFirst
#print axioms SuccessIndices.tagBound
#print axioms SuccessIndices.leastAnswer
#print axioms SuccessIndices.laterIndex
#print axioms SuccessIndices.noRecord
#print axioms SuccessIndices.closed
