import Init
set_option autoImplicit false

/- Hypothetical cuts in an ordered set. Closure, the enumeration maps
   and cofinality witnesses must be supplied separately. Integer lemmas
   are pointwise consequences used in the filter quotient. -/
namespace RegularCuts
universe u

section Cut
variable {A : Type u} (lt : A → A → Prop) (X : A → Prop) (i θ : A)

theorem marker (split : ∀ x, lt x θ → (X x ↔ lt x i))
    (f : A → A) (closed : ∀ a, X a → X (f a))
    (a : A) (ha : X a) (range : lt (f a) θ) : lt (f a) i :=
  (split _ range).mp (closed a ha)

-- If a smaller cofinality belongs to the cut, all its indices
-- belong there as well. The cofinal map would have bounded image.
theorem regular (split : ∀ x, lt x θ → (X x ↔ lt x i))
    (down : ∀ x y, lt x y → lt y i → lt x i)
    (below : ∀ x, lt x i → lt x θ)
    (γ : A) (smaller : lt γ θ) (belongs : X γ)
    (f : A → A) (into : ∀ x, lt x γ → lt (f x) θ)
    (closed : ∀ x, lt x γ → X x → X (f x))
    (cofinal : ∃ x, lt x γ ∧ ¬ lt (f x) i) : False := by
  have gi := (split γ smaller).mp belongs
  obtain ⟨x, hx, high⟩ := cofinal
  have low := down _ _ hx gi
  have mem := (split x (below x low)).mpr low
  exact high ((split _ (into x hx)).mp (closed x hx mem))

theorem club (split : ∀ x, lt x θ → (X x ↔ lt x i))
    (below : ∀ x, lt x i → lt x θ) (C : A → Prop)
    (step : A → A) (closed : ∀ x, X x → X (step x))
    (next : ∀ x, lt x i → lt x (step x) ∧ C (step x) ∧ lt (step x) θ) :
    ∀ x, lt x i → ∃ y, lt x y ∧ C y ∧ lt y i := by
  intro x hx
  obtain ⟨h, c, small⟩ := next x hx
  have mem := (split _ (below _ hx)).mpr hx
  exact ⟨step x, h, c, (split _ small).mp (closed _ mem)⟩

theorem avoids (split : ∀ x, lt x θ → (X x ↔ lt x i))
    (C : A → Prop) (included : ∀ x, C x → X x) :
    ∀ x, ¬ lt x i → lt x θ → ¬ C x := by
  intro x high low hx
  exact high ((split x low).mp (included x hx))

end Cut

theorem monotoneTail (rd d rs rt : Int) (start : rd < d)
    (first : min d rt ≤ rd) (second : min d rt ≤ rs) :
    rt ≤ rd ∧ rt ≤ rs := by
  have h : rt ≤ d := by omega
  rw [Int.min_eq_right h] at first second
  exact ⟨first, second⟩

theorem dominates (rt rf rs rg d : Int) (later : rt < d)
    (mono : rt ≤ rs) (shift : rf = rt-1)
    (lift : min d rs ≤ rg) : rf < rg := by omega

theorem indexBeyond {A : Type u} (le : A → A → Prop) (r : A → Int)
    (t f g : A) (mono : ∀ z, le t z → ∀ s, le s z → r z ≤ r s)
    (total : ∀ x y, le x y ∨ le y x) (refl : le t t)
    (trans : ∀ x y z, le x y → le y z → le x z)
    (shift : r f < r t) (gap : r f < r g) : ¬ le f g := by
  intro h
  cases total t g with
  | inl hg => exact (Int.not_le.mpr gap) (mono g hg f h)
  | inr hg => exact (Int.not_le.mpr shift) (mono t refl f (trans f g t h hg))

theorem deadline (a b d : Int) (n N : Nat)
    (lower : b ≤ a) (limit : a-N < d) (late : N ≤ n)
    (hit : min d (b-n) ≤ b-n-1) : False := by omega

theorem project (floorValue d r y : Int)
    (input : floorValue ≤ r) (lift : min d r ≤ y) :
    min d floorValue ≤ y := by omega

theorem allSteps (a x d : Int) (n : Nat)
    (initial : x ≤ a) (lower : d ≤ x-n) : d ≤ a-n := by omega

-- No arithmetic on the quotient is required for these two transfers.
theorem unboundedImage {A B : Type u}
    (below : A → A → Prop) (lower : B → B → Prop) (r : A → B)
    (tail : ∀ b, ∃ t, ∀ s, below t s → lower (r s) b)
    (f : Nat → A) (unbounded : ∀ t, ∃ n, below t (f n)) :
    ∀ b, ∃ n, lower (r (f n)) b := by
  intro b
  obtain ⟨t, ht⟩ := tail b
  obtain ⟨n, hn⟩ := unbounded t
  exact ⟨n, ht _ hn⟩

theorem smallerWidth {A : Type u} (le : A → A → Prop)
    (W σ ρ : A) (alternative : W = σ ∨ le W ρ)
    (common : Prop) (top : W = σ → common)
    (failure : ¬ common) : le W ρ := by
  cases alternative with
  | inl h => exact False.elim (failure (top h))
  | inr h => exact h

end RegularCuts

#print axioms RegularCuts.marker
#print axioms RegularCuts.regular
#print axioms RegularCuts.club
#print axioms RegularCuts.avoids
#print axioms RegularCuts.monotoneTail
#print axioms RegularCuts.dominates
#print axioms RegularCuts.indexBeyond
#print axioms RegularCuts.deadline
#print axioms RegularCuts.project
#print axioms RegularCuts.allSteps
#print axioms RegularCuts.unboundedImage
#print axioms RegularCuts.smallerWidth
