import Init
set_option autoImplicit false

/- Numerical and order-theoretic consequences only.
   The seed realization and ordinal closure in ZF(j) are external. -/
namespace ExactRecovery

theorem reaches (L m n : Nat) (c : Nat → Nat)
    (closed : ∀ i j, i ≤ j → c i ≤ c j) :
    (L ≤ n ∧ ∀ j, j ≤ m → c j + 1 ≤ n) ↔ max L (c m+1) ≤ n := by
  constructor
  · intro h
    have hm := h.2 m (Nat.le_refl _)
    have hl := h.1
    omega
  · intro h
    refine ⟨by omega, fun j hj => ?_⟩
    have := closed j m hj
    omega

theorem delay (L p q : Nat) (started : L ≤ p+1)
    (low : p ≤ q) (high : q ≤ p+1) :
    max L (1+p) - q = 1-(q-p) := by omega

theorem exactTail (L : Nat) (c : Nat → Nat) (d : Int) (m₀ : Nat)
    (linear : ∀ m, m₀ ≤ m → (c m : Int) = m+d) :
    ∃ M, ∀ m, M ≤ m → max L (1+c m) = c (m+1) := by
  refine ⟨m₀+L+(-d).toNat, fun m hm => ?_⟩
  have h := linear m (by omega)
  have k := linear (m+1) (by omega)
  omega

theorem fullSpeed (a b : Nat → Nat)
    (first : ∀ m n, m ≤ n → a m < m → a n < n)
    (second : ∀ m n, m ≤ n → b m < m → b n < n)
    (joint : ∀ n, ¬ (a n < n ∧ b n < n))
    (i : Nat) (save : a i < i) : ∀ j, ¬ b j < j := by
  intro j hj
  exact joint (i+j) ⟨first i _ (by omega) save, second j _ (by omega) hj⟩

theorem plateau (c : Nat → Nat) (r : Nat)
    (mono : ∀ m n, m ≤ n → c m ≤ c n)
    (propagate : ∀ j, c (r+1+j) ≤ max (c r) j) :
    ∀ j, j ≤ c r → c (r+1+j) = c r := by
  intro j hj
  have lo := mono r (r+1+j) (by omega)
  have hi := propagate j
  omega

theorem jump (s prev r now : Nat)
    (above : prev < r) (hold : r+1+s ≤ now) :
    prev+s+2 ≤ now := by omega

theorem offsets (C P : Nat → Nat → Prop)
    (reverse : ∀ i j, P i j → C i j)
    (next : ∀ i j, C i j → P (i+1) (j+1)) (k : Int) :
    (∃ i j : Nat, C i j ∧ (i : Int)+1-j = k) ↔
    (∃ i j : Nat, P i j ∧ (i : Int)+1-j = k) := by
  constructor
  · intro h
    obtain ⟨i,j,good,eq⟩ := h
    exact ⟨i+1, j+1, next i j good, by omega⟩
  · intro h
    obtain ⟨i,j,good,eq⟩ := h
    exact ⟨i,j,reverse i j good,eq⟩

theorem squeeze (f g : Nat → Nat) (i : Nat) (k : Int)
    (one : f (i+1) ≤ g (i+1)) (two : g (i+1) ≤ f i+1)
    (left : (i : Int)+1-f i = k) (right : (i : Int)+2-f (i+1) = k) :
    (g (i+1) : Int) = i+2-k := by omega

theorem reverseBlock (i j s t : Nat)
    (cycle : (i : Int)+1-j+(s+1-t) ≤ 0) :
    (j : Int) ≥ i+1+(s+1-t : Int) := by omega

theorem depthEqual (U V : Nat → Nat) (n k : Nat)
    (sandwich : U n ≤ V (n+1)) (back : V (n+1) ≤ U (n+1))
    (left : U n = k) (right : U (n+1) = k) :
    V (n+1) = k := by omega

-- If every helper has been predicted late enough, the target
-- would have a positive cycle. Includes the empty helper case.
theorem relativeBlock {X : Type} (p t : X → Nat) (k : Nat)
    (cycle : ∀ d : Int, d ≤ 0 →
      (∀ i, d ≤ (p i : Int) - t i) → (k : Int)+1+d ≤ 0)
    (available : ∀ i, t i ≤ p i+k) : False := by
  have := cycle (-(k : Int)) (by omega) (fun i => by have := available i; omega)
  omega

def Unlimited (D : Int → Prop) : Prop := ∀ k, D k

theorem transfer {X : Type} (D : Int → Prop) (F : X → Int → Prop)
    (t : X → Nat) (k : Nat)
    (add : ∀ d : Int, d ≤ 0 → (∀ i, F i (d + t i + 1)) → D (k+1+d))
    (helpers : ∀ i, Unlimited (F i)) : D (k+1) := by
  have := add 0 (by omega) (fun i => helpers i _)
  simpa using this

theorem closure (D : Int → Prop)
    (down : ∀ i j, i ≤ j → D j → D i)
    (hit : Nat → Prop)
    (late : ∀ N, ∃ k, N ≤ k ∧ hit k)
    (transferHit : ∀ k, hit k → D ((k : Int)+1)) :
    Unlimited D := by
  intro i
  obtain ⟨k,hk,h⟩ := late i.toNat
  exact down _ _ (by omega) (transferHit k h)

-- The initial-segment startup has L ≤ c 0 + 1.  At positive
-- depths the exact formula reduces to d(m+1) = c(m)+1.
def waits (L : Nat) (c : Nat → Nat) : Nat → Nat
  | 0 => L - c 0
  | m+1 => waits L c m + (if c (m+1) = c m then 1 else 0)

theorem totalWaits (L : Nat) (c : Nat → Nat) (start : c 0 ≤ L)
    (increments : ∀ m, c m ≤ c (m+1) ∧ c (m+1) ≤ c m + 1) :
    ∀ m, waits L c m + c m = L + m := by
  intro m
  induction m with
  | zero => rw [waits]; omega
  | succ m ih =>
    rw [waits]
    obtain ⟨lo, hi⟩ := increments m
    split <;> omega

theorem finalCount (L m : Nat) (c : Nat → Nat) (D : Int)
    (count : waits L c m + c m = L + m)
    (linear : (c m : Int) = m + D) :
    (waits L c m : Int) = L - D := by omega

theorem oneWait (n L count : Nat) (D : Int) (stage : L = n+1)
    (lower : (n : Int) ≤ D) (formula : (count : Int) = L-D) :
    count ≤ 1 := by omega

end ExactRecovery

#print axioms ExactRecovery.reaches
#print axioms ExactRecovery.delay
#print axioms ExactRecovery.exactTail
#print axioms ExactRecovery.fullSpeed
#print axioms ExactRecovery.plateau
#print axioms ExactRecovery.jump
#print axioms ExactRecovery.offsets
#print axioms ExactRecovery.squeeze
#print axioms ExactRecovery.reverseBlock
#print axioms ExactRecovery.depthEqual
#print axioms ExactRecovery.relativeBlock
#print axioms ExactRecovery.transfer
#print axioms ExactRecovery.closure
#print axioms ExactRecovery.totalWaits
#print axioms ExactRecovery.finalCount
#print axioms ExactRecovery.oneWait
