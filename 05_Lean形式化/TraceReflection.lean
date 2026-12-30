import Init
set_option autoImplicit false

/- Round 36. Membership, records, and the quantifier structure of
   reflection to one fixed regular layer. Existence of maps and the
   filter and cardinal facts are external hypotheses. -/
namespace TraceReflection
universe u v w z
variable {I : Type u} {K : Type v} {O : Type w} {B : Type z}

def Changes (lt : O → O → Prop) (s : B → O → O) (x : O) (i k : B) :=
  lt (s k x) (s i x)

theorem mapRecord (lt : O → O → Prop) (s : B → O → O)
    (h : O → O) (x : O) (comm : ∀ i, s i (h x) = h (s i x))
    (ord : ∀ i k, lt (h (s i x)) (h (s k x)) ↔ lt (s i x) (s k x)) :
    ∀ i k, Changes lt s (h x) i k ↔ Changes lt s x i k := by
  intro i k
  unfold Changes
  rw [comm, comm]
  exact ord k i

theorem pullIntersection (h : O → O) (member trace : I → O → Prop)
    (rule : ∀ i x, trace i x ↔ member i (h x)) (x : O) :
    (∀ i, trace i x) ↔ (∀ i, member i (h x)) :=
  ⟨fun hx i => (rule i x).mp (hx i), fun hx i => (rule i x).mpr (hx i)⟩

theorem missingPull (h : O → O) (member trace : I → O → Prop)
    (rule : ∀ i x, trace i x ↔ member i (h x))
    (target localTest : O → Prop)
    (forward : ∀ x, localTest x → target (h x))
    (miss : ∀ y, target y → (∀ i, member i y) → False) :
    ∀ x, localTest x → (∀ i, trace i x) → False :=
  fun x hx all => miss _ (forward x hx) ((pullIntersection h member trace rule x).mp all)

structure Layer (I : Type u) (K : Type v) (O : Type w) where
  trace : K → I → O → Prop
  wanted : K → O → Prop
  good : K → I → Prop
  miss : ∀ k x, wanted k x → (∀ i, trace k i x) → False
  intersect : ∀ k, (∀ i, good k i) → ∃ x, wanted k x ∧ ∀ i, trace k i x

variable (L : Layer I K O)

theorem notAll (k : K) : ¬ (∀ i, L.good k i) := by
  intro allGood
  obtain ⟨x, w, all⟩ := L.intersect k allGood
  exact L.miss k x w all

theorem noShortBase (k : K) (short : Prop)
    (transfer : short → ∀ i, L.good k i) : ¬ short :=
  fun h => notAll L k (transfer h)

theorem outside (low : I → Prop) (k : K) (solve : ∀ i, low i → L.good k i)
    (split : (∀ i, L.good k i) ∨ ∃ i, ¬ L.good k i) :
    ∃ i, ¬ low i ∧ ¬ L.good k i := by
  cases split with
  | inl all => exact False.elim (notAll L k all)
  | inr bad =>
    obtain ⟨i, hi⟩ := bad
    exact ⟨i, fun h => hi (solve i h), hi⟩

/-- The map k can depend on the degree of local support a.
    The index i need not be the same at different degrees. -/
theorem highBad (low : B → I → Prop) (solve : ∀ a, ∃ k, ∀ i, low a i → L.good k i)
    (split : ∀ k, (∀ i, L.good k i) ∨ ∃ i, ¬ L.good k i) :
    ∀ a, ∃ i, ¬ low a i ∧ ∃ k, ¬ L.good k i := by
  intro a
  obtain ⟨k, ok⟩ := solve a
  obtain ⟨i, high, bad⟩ := outside L (low a) k ok (split k)
  exact ⟨i, high, k, bad⟩

theorem projectionNecessary (low : B → I → Prop)
    (solve : ∀ a, ∃ k, ∀ i, low a i → L.good k i)
    (split : ∀ k, (∀ i, L.good k i) ∨ ∃ i, ¬ L.good k i)
    (projects : I → Prop) (extract : ∀ k i, ¬ L.good k i → projects i) :
    ∀ a, ∃ i, ¬ low a i ∧ projects i := by
  intro a
  obtain ⟨i, high, k, bad⟩ := highBad L low solve split a
  exact ⟨i, high, extract k i bad⟩

theorem boundedExcludes (low : B → I → Prop)
    (solve : ∀ a, ∃ k, ∀ i, low a i → L.good k i)
    (split : ∀ k, (∀ i, L.good k i) ∨ ∃ i, ¬ L.good k i)
    (projects : I → Prop) (extract : ∀ k i, ¬ L.good k i → projects i)
    (bound : ∃ a, ∀ i, projects i → low a i) : False := by
  obtain ⟨a, small⟩ := bound
  obtain ⟨i, high, p⟩ := projectionNecessary L low solve split projects extract a
  exact high (small i p)

#print axioms mapRecord
#print axioms pullIntersection
#print axioms missingPull
#print axioms notAll
#print axioms noShortBase
#print axioms outside
#print axioms highBad
#print axioms projectionNecessary
#print axioms boundedExcludes
end TraceReflection
