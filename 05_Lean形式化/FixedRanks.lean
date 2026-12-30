import Init
set_option autoImplicit false

/- Conditional checks only. Ordinals, elementary maps, satisfaction,
   the rank protection lemma and the two-map construction are external. -/
namespace FixedRanks
universe u v w
variable {O : Type u} {P : Type v} {X : Type w}

-- An invariant injective enumeration of pointwise fixed values cannot
-- contain the critical index. The length cannot equal it either.
theorem lengthBound (lt : O → O → Prop) (q f : O → O) (c len : O)
    (tri : lt len c ∨ len = c ∨ lt c len)
    (moved : q c ≠ c) (stable : q len = len)
    (image : lt c len → lt (q c) len)
    (comm : lt c len → q (f c) = f (q c))
    (point : lt c len → q (f c) = f c)
    (inj : ∀ i j, lt i len → lt j len → f i = f j → i = j) :
    lt len c := by
  rcases tri with h | h | h
  · exact h
  · subst len
    exact False.elim (moved stable)
  · exact False.elim (moved (inj _ _ (image h) h ((comm h).symm.trans (point h))))

theorem strictLower (lt : O → O → Prop) (q : O → O) (a c : O)
    (weak : lt a c ∨ a = c) (fixA : q a = a) (moveC : q c ≠ c) : lt a c := by
  rcases weak with h | h
  · exact h
  · subst a
    exact False.elim (moveC fixA)

def common (fixes : P → O → Prop) (a x : O) := ∀ p, fixes p a → fixes p x

theorem commonJoint (F : P → O → Prop) (a b z x : O)
    (joint : ∀ p, F p z ↔ F p a ∧ F p b) :
    common F z x ↔ ∀ p, F p a → F p b → F p x := by
  constructor
  · exact fun h p ha hb => h p ((joint p).mpr ⟨ha,hb⟩)
  · intro h p hz
    exact h p ((joint p).mp hz).1 ((joint p).mp hz).2

theorem newRight (F : P → O → Prop) (a b z x : O)
    (joint : ∀ p, F p z ↔ F p a ∧ F p b)
    (old : ¬common F a x) (fresh : common F z x) : ¬common F a b := by
  intro h
  exact old fun p ha => (commonJoint F a b z x joint).mp fresh p ha (h p ha)

-- Target predicates express partial functions via their ranges.
-- One additional index enumerates all outputs with the same rank and input.
theorem eliminatePrefix {I : Type} (rank : X → O) (G : X → I → O → Prop)
    (codes : O → I → I → O → Prop) (pack : I → I → I) (l r : I → I)
    (left : ∀ i j, l (pack i j) = i) (right : ∀ i j, r (pack i j) = j)
    (slice : ∀ a i y, (∃ j, codes a i j y) ↔ ∃ v, rank v = a ∧ G v i y)
    (a y : O) :
    (∃ k, codes a (l k) (r k) y) ↔ ∃ v, rank v = a ∧ ∃ i, G v i y := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨v,e,g⟩ := (slice a (l k) y).mp ⟨r k,h⟩
    exact ⟨v,e,l k,g⟩
  · rintro ⟨v,e,i,g⟩
    obtain ⟨j,h⟩ := (slice a i y).mpr ⟨v,e,g⟩
    exact ⟨pack i j, by rw [left,right]; exact h⟩

theorem boundedGeneration (stage : Nat → X → Prop) (t : Nat → X)
    (inc : ∀ n m, n ≤ m → ∀ x, stage n x → stage m x)
    (step : ∀ n, stage n (t n) → ∀ x, stage (n+1) x → stage n x)
    (all : ∀ x, ∃ m, stage m x) (k : Nat)
    (seen : ∀ i, k ≤ i → stage k (t i)) : ∀ x, stage k x := by
  have back : ∀ m, k ≤ m → ∀ x, stage m x → stage k x := by
    intro m hm
    induction hm with
    | refl => exact fun _ h => h
    | @step i hi ih =>
      exact fun x hx => ih x (step i (inc k i hi _ (seen i hi)) x hx)
  intro x
  obtain ⟨m,h⟩ := all x
  rcases Nat.le_total k m with hkm | hmk
  · exact back m hkm x h
  · exact inc m k hmk x h

def Tail (F : Nat → O → Prop) (a : O) (s : Nat) :=
  ∀ i, s ≤ i → F i a

theorem thresholdMax (F : Nat → O → Prop) (N : O → Nat)
    (threshold : ∀ x s, N x ≤ s ↔ Tail F x s) (a b z : O)
    (joint : ∀ i, F i z ↔ F i a ∧ F i b) : N z = max (N a) (N b) := by
  apply Nat.le_antisymm
  · apply (threshold _ _).mpr
    intro i hi
    exact (joint i).mpr ⟨(threshold _ _).mp (Nat.le_max_left _ _) i hi,
      (threshold _ _).mp (Nat.le_max_right _ _) i hi⟩
  · have hz := (threshold z (N z)).mp (Nat.le_refl _)
    exact Nat.max_le.mpr ⟨(threshold _ _).mpr fun i hi => ((joint i).mp (hz i hi)).1,
      (threshold _ _).mpr fun i hi => ((joint i).mp (hz i hi)).2⟩

theorem unboundedThreshold (F : Nat → O → Prop) (N : O → Nat)
    (threshold : ∀ x s, N x ≤ s ↔ Tail F x s)
    (a : Nat → O) (fails : ∀ i, ∃ n, ¬F i (a n)) (s : Nat) :
    ∃ n, s < N (a n) := by
  obtain ⟨n,h⟩ := fails s
  exact ⟨n,Nat.lt_of_not_ge fun lo => h ((threshold _ _).mp lo s (Nat.le_refl _))⟩

theorem laterRecord (a b : Nat → Nat)
    (step : ∀ n, a (n+1) = max (a n) (b n))
    (unbounded : ∀ s, ∃ n, s < a n) (k : Nat) :
    ∃ n, k ≤ n ∧ a n < a (n+1) ∧ b n = a (n+1) := by
  have mono : ∀ i j, i ≤ j → a i ≤ a j := by
    intro i j h
    induction h with
    | refl => exact Nat.le_refl _
    | @step j _ ih => rw [step]; exact Nat.le_trans ih (Nat.le_max_left _ _)
  obtain ⟨n,hn⟩ := unbounded (a k)
  induction n with
  | zero => exact False.elim (Nat.not_lt_of_ge (mono 0 k (Nat.zero_le k)) hn)
  | succ i ih =>
    by_cases hi : a k < a i
    · exact ih hi
    · have hki : k ≤ i :=
        Nat.le_of_not_lt fun h => Nat.not_lt_of_ge (mono (i+1) k h) hn
      have hs := step i
      change a k < a (i+1) at hn
      exact ⟨i,hki,by omega,by omega⟩

theorem escape (a b : Nat → Nat)
    (step : ∀ n, a (n+1) = max (a n) (b n))
    (small : Nat → Prop) (bound : Nat) (low : ∀ n, small n → b n ≤ bound)
    (k : Nat) (high : bound < a k) :
    ∀ n, k ≤ n → a n < a (n+1) → ¬small n := by
  intro n h
  have hn : bound < a n := by
    induction h with
    | refl => exact high
    | @step i _ ih => rw [step]; exact Nat.lt_of_lt_of_le ih (Nat.le_max_left _ _)
  intro rise hit
  have hs := step n
  have hl := low n hit
  omega

#print axioms lengthBound
#print axioms strictLower
#print axioms commonJoint
#print axioms newRight
#print axioms eliminatePrefix
#print axioms boundedGeneration
#print axioms thresholdMax
#print axioms unboundedThreshold
#print axioms laterRecord
#print axioms escape
end FixedRanks
