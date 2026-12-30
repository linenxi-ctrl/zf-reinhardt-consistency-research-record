import Init
set_option autoImplicit false

/- First-movement arithmetic. The set-theoretic lift, critical point
   estimates, and construction of the ordinal chain are external. -/
namespace FirstMovement
universe u
variable {X : Type u}

-- A fixed set of marks is used throughout the induction.
theorem propagate (R : X → X → Prop) (plus : X → X → X)
    (A B : Nat → X) (m : Nat)
    (start : R (A (m+1)) (plus (A m) (B 0)))
    (shift : ∀ n k j, R (A n) (plus (A k) (B j)) →
      R (A (n+1)) (plus (A (k+1)) (B (j+1))))
    (subst : ∀ x y z j, R x (plus y (B j)) → R y (plus z (B 0)) →
      R x (plus z (B j))) : ∀ j, R (A (m+1+j)) (plus (A m) (B j)) := by
  intro j
  induction j with
  | zero => exact start
  | succ j ih => exact subst _ _ _ (j+1) (shift _ _ _ ih) start

theorem movement (a b m : Nat) (initial : m < a)
    (fixing : ∀ j, j < b → m+1+j < a) : m+1+b ≤ a := by
  cases b with
  | zero => omega
  | succ j => have := fixing j (Nat.lt_succ_self j); omega

theorem localConverse (a b m : Nat)
    (bound : m < a → m+1+b ≤ a)
    (initial : m < a) (fixedB : 0 < b) : m+1 < a := by
  have := bound initial
  omega

def Before (L : Nat → X → Nat) (a b : X) : Prop :=
  ∃ N, ∀ i, N ≤ i → L i b < L i a

theorem trans (L : Nat → X → Nat) (a b c : X)
    (ab : Before L a b) (bc : Before L b c) : Before L a c := by
  obtain ⟨n, hn⟩ := ab
  obtain ⟨m, hm⟩ := bc
  refine ⟨n+m, fun i hi => ?_⟩
  exact Nat.lt_trans (hm i (by omega)) (hn i (by omega))

-- Double negation elimination is explicit. No choice of witnesses
-- for an infinite family is needed.
theorem often (dne : ∀ p : Prop, (¬ ¬ p) → p) (L : Nat → X → Nat) (a b : X)
    (h : ¬ Before L a b) : ∀ N, ∃ i, N ≤ i ∧ L i a ≤ L i b := by
  intro N
  apply dne
  intro fail
  apply h
  refine ⟨N, fun i hi => ?_⟩
  exact Nat.lt_of_not_ge (fun bad => fail ⟨i, hi, bad⟩)

theorem hitBound (A B : Nat → Nat) (n r : Nat)
    (hit : ∃ N, ∀ i, N ≤ i → B i+n+2 ≤ A i)
    (late : ∀ N, ∃ i, N ≤ i ∧ A i ≤ B i+r) : n+2 ≤ r := by
  obtain ⟨N, h⟩ := hit
  obtain ⟨i, hi, hr⟩ := late N
  have := h i hi
  omega

theorem divergent (A B : Nat → Nat) (hit : Nat → Prop)
    (late : ∀ k, ∃ n, k ≤ n ∧ hit n)
    (gain : ∀ n, hit n → ∃ N, ∀ i, N ≤ i → B i+n+2 ≤ A i) :
    ∀ k, ∃ N, ∀ i, N ≤ i → B i+k ≤ A i := by
  intro k
  obtain ⟨n, hn, yes⟩ := late k
  obtain ⟨N, h⟩ := gain n yes
  refine ⟨N, fun i hi => ?_⟩
  have := h i hi
  omega

-- Any transitive strict chain without an upper bound works here.
theorem tail {J : Type} (dne : ∀ p : Prop, (¬ ¬ p) → p)
    (le : J → J → Prop) (L : Nat → X → Nat)
    (a : J → X)
    (chain : ∀ j k, le j k → a j = a k ∨ Before L (a j) (a k))
    (unbounded : ∀ b, ¬ ∀ j, Before L (a j) b) (b : X) :
    ∃ j, ∀ k, le j k → ∀ N, ∃ i, N ≤ i ∧ L i (a k) ≤ L i b := by
  have witness : ∃ j, ¬ Before L (a j) b := by
    apply dne
    intro no
    exact unbounded b (fun j => dne _ (fun bad => no ⟨j,bad⟩))
  obtain ⟨j, hj⟩ := witness
  refine ⟨j, fun k hk => often dne L _ _ (fun bad => hj ?_)⟩
  cases chain j k hk with
  | inl eq => rw [eq]; exact bad
  | inr lt => exact trans L _ _ _ lt bad

-- Conditional form of (2). To bound y below by t, compare every
-- input with t and the extra seed with t-1.
theorem table (y b t : Nat) (x : X → Nat)
    (lift : ∀ j, j < b → (∀ k, j+1 < x k) → j+1 < y)
    (positive : 0 < y) (seed : t ≤ b+1)
    (inputs : ∀ k, t ≤ x k) : t ≤ y := by
  by_cases h : t ≤ 1
  · omega
  · have := lift (t-2) (by omega) (fun k => by have := inputs k; omega)
    omega

theorem missStart (a b : Nat) (x : X → Nat) (late : a ≤ b)
    (past : ∀ k, a < x k)
    (lift : ∀ t, t ≤ b+1 → (∀ k, t ≤ x k) → t ≤ a) : False := by
  have := lift (a+1) (by omega) past
  omega

theorem missRow (a b n : Nat) (x m : X → Nat) (late : a ≤ b)
    (room : n < a) (past : ∀ k, a+m k ≤ x k+n)
    (lift : ∀ t, t ≤ b+1 → t ≤ a-n → (∀ k, t ≤ x k-m k) →
      t ≤ a-n-1) : False := by
  have := lift (a-n) (by omega) (by omega) (fun k => by have := past k; omega)
  omega

theorem pastStep (a x m n : Nat) (earlier : a < x) (limit : m ≤ n+1) :
    a+m ≤ x+n := by omega

end FirstMovement

#print axioms FirstMovement.propagate
#print axioms FirstMovement.movement
#print axioms FirstMovement.localConverse
#print axioms FirstMovement.trans
#print axioms FirstMovement.often
#print axioms FirstMovement.hitBound
#print axioms FirstMovement.divergent
#print axioms FirstMovement.tail
#print axioms FirstMovement.table
#print axioms FirstMovement.missStart
#print axioms FirstMovement.missRow
#print axioms FirstMovement.pastStep
