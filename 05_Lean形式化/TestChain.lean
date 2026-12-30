import Init
set_option autoImplicit false

/- Logical consequences of a supplied family of tests.
   Embeddings, ordinals, and the rank lemma are NOT formalized here. -/
namespace TestChain
universe u v
variable {X : Type u} {A : Type v}

def Prefix (P : X → Nat → Prop) (x : X) (n : Nat) : Prop :=
  ∀ i, i < n → P x i

def Eventually (p : Nat → Prop) : Prop := ∃ N, ∀ i, N ≤ i → p i

theorem tails (P : X → Nat → Prop) (s : Nat → X)
    (event : ∀ n, Eventually (fun i => P (s i) n)) (m : Nat) :
    Eventually (fun i => Prefix P (s i) m) := by
  induction m with
  | zero => exact ⟨0, fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := event m
    refine ⟨max a b, ?_⟩
    intro i hi n hn
    have hn' := Nat.le_of_lt_succ hn
    rcases Nat.eq_or_lt_of_le hn' with e | h
    · exact e.symm ▸ hb i (Nat.le_trans (Nat.le_max_right a b) hi)
    · exact ha i (Nat.le_trans (Nat.le_max_left a b) hi) n h

structure Chain (X : Type u) where
  pass : X → Nat → Prop
  back : ∀ x n, pass x (n+1) → pass x n
  blocked : ∀ x, ¬ (∀ n, pass x n)

namespace Chain
variable (C : Chain X)

theorem down (x : X) {m n : Nat} (h : m ≤ n) (p : C.pass x n) :
    C.pass x m := by
  induction h with
  | refl => exact p
  | step _ ih => exact ih (C.back x _ p)

theorem last (x : X) (n : Nat) :
    Prefix C.pass x (n+1) ↔ C.pass x n :=
  ⟨fun h => h n (Nat.lt_succ_self n),
   fun h _ hi => C.down x (Nat.le_of_lt_succ hi) h⟩

theorem cut (x : X) : ∃ m, ∀ i, C.pass x i ↔ i < m := by
  classical
  have ex : ∃ n, ¬ C.pass x n := by
    apply Classical.byContradiction; intro no
    exact C.blocked x (fun n => by
      apply Classical.byContradiction; intro hn
      exact no ⟨n, hn⟩)
  obtain ⟨n, hn⟩ := ex
  suffices ∀ k, ¬ C.pass x k → ∃ m, ∀ i, C.pass x i ↔ i < m from this n hn
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro fail
    by_cases earlier : ∃ j, j < k ∧ ¬ C.pass x j
    · obtain ⟨j, hj, bad⟩ := earlier
      exact ih j hj bad
    · refine ⟨k, fun i => ⟨fun yes => Nat.lt_of_not_ge (fun le => fail (C.down x le yes)), ?_⟩⟩
      intro hi
      apply Classical.byContradiction; intro no
      exact earlier ⟨i, hi, no⟩

theorem unboundedFails (x : X) (indices : Nat → Prop)
    (unbounded : ∀ m, ∃ n, m ≤ n ∧ indices n) :
    ¬ (∀ n, indices n → C.pass x n) := by
  intro h
  exact C.blocked x (fun m => by
    obtain ⟨n, le, mem⟩ := unbounded m
    exact C.down x le (h n mem))

-- 'above' expresses the least-critical-point argument for one extra test.
theorem exactSpectrum (lt : A → A → Prop) (irrefl : ∀ a, ¬ lt a a)
    (crit : X → A) (c : Nat → A)
    (attain : ∀ n, ∃ x, Prefix C.pass x n ∧ crit x = c n)
    (above : ∀ x n, C.pass x n → lt (c n) (crit x)) :
    (∀ n, lt (c n) (c (n+1))) ∧
    (∀ n, ∃ x, ∀ i, C.pass x i ↔ i < n) := by
  constructor
  · intro n
    obtain ⟨x, p, e⟩ := attain (n+1)
    exact e ▸ above x n ((C.last x n).mp p)
  · intro n
    obtain ⟨x, p, e⟩ := attain n
    refine ⟨x, fun i => ⟨?_, p i⟩⟩
    intro h
    apply Nat.lt_of_not_ge
    intro le
    have bad := above x n (C.down x le h)
    rw [e] at bad
    exact irrefl _ bad

-- If one tail member fixes a whole set, that set contains only boundedly
-- many test indices. No injectivity assumption on 'seed' is needed.
theorem avoidance (seed : Nat → A) (fixes : X → A → Prop)
    (test : ∀ x i, C.pass x i ↔ fixes x (seed i))
    (B : A → Prop) (x : X) (held : ∀ a, B a → fixes x a) :
    ∃ m, ∀ i, m ≤ i → ¬ B (seed i) := by
  obtain ⟨m, hm⟩ := C.cut x
  exact ⟨m, fun i le h =>
    Nat.not_lt_of_ge le ((hm i).mp ((test x i).mpr (held _ h)))⟩
end Chain

-- Abstract reconstruction of an earlier measure from a later measure.
-- push U b decodes the ultrafilter at ordinal position b in the quotient.
theorem readPrefix {U : Type u} {O : Type v}
    (r : U → U) (s : O → O) (rank : U → O) (push : U → O → U)
    (commRank : ∀ d, s (rank d) = rank (r d))
    (commPush : ∀ d b, r (push d b) = push (r d) (s b))
    (D : Nat → U) (b : Nat → O) (step : ∀ i, b (i+1) = rank (D i))
    (base : s (b 0) = b 0) (W : U) (hw : r W = W) (n : Nat)
    (decode : ∀ i, i ≤ n → push W (b i) = D i) :
    s (b (n+1)) = b (n+1) := by
  suffices ∀ i, i ≤ n+1 → s (b i) = b i from this _ (Nat.le_refl _)
  intro i
  induction i with
  | zero => exact fun _ => base
  | succ i ih =>
    intro h
    have hi := Nat.le_of_succ_le_succ h
    have prev := ih (Nat.le_trans hi (Nat.le_succ _))
    rw [step, commRank, ← decode i hi, commPush, hw, prev]

-- For eta in block n, being fixed at its derived rank is equivalent
-- to being fixed both at eta and at the next boundary. The hypotheses
-- explicitly isolate the set-theoretic part of the proof.
theorem blockTest {U : Type u} {O : Type v}
    (r : U → U) (s : O → O) (rank : U → O) (push : U → O → U)
    (commRank : ∀ d, s (rank d) = rank (r d))
    (commPush : ∀ d b, r (push d b) = push (r d) (s b))
    (D : Nat → U) (b : Nat → O) (step : ∀ i, b (i+1) = rank (D i))
    (W : U) (eta : O) (n : Nat)
    (protect : ∀ d, s (rank d) = rank d → r d = d)
    (base : r W = W → s (b 0) = b 0)
    (position : r W = W → s eta = eta)
    (decode : ∀ i, i ≤ n → push W (b i) = D i)
    (reverseRead : push (D n) eta = W) :
    s (rank W) = rank W ↔ s eta = eta ∧ s (b (n+1)) = b (n+1) := by
  constructor
  · intro p
    have hw := protect W p
    exact ⟨position hw, readPrefix r s rank push commRank commPush D b step
      (base hw) W hw n decode⟩
  · rintro ⟨he, hb⟩
    rw [step] at hb
    have hd := protect (D n) hb
    rw [commRank, ← reverseRead, commPush, hd, he]

-- Filter argument after the membership-diagonal set A has been built.
-- On each moved point B = r(A) has the opposite bit from A.
theorem fixedSetLarge (large : (X → Prop) → Prop)
    (decideSide : ∀ A, large A ∨ large (fun x => ¬ A x))
    (combine : ∀ A B F, large A → large B → (∀ x, A x → B x → F x) → large F)
    (A B F : X → Prop) (invariant : large A ↔ large B)
    (disagree : ∀ x, ¬ F x → (A x ↔ ¬ B x)) : large F := by
  rcases decideSide A with yes | no
  · apply combine A B F yes (invariant.mp yes)
    intro x ha hb
    exact Classical.byContradiction (fun h => (disagree x h).mp ha hb)
  · rcases decideSide B with yesB | noB
    · apply combine A (fun x => ¬ A x) F (invariant.mpr yesB) no
      exact fun _ ha hna => False.elim (hna ha)
    · apply combine (fun x => ¬ A x) (fun x => ¬ B x) F no noB
      intro x ha hb
      exact Classical.byContradiction (fun h => ha ((disagree x h).mpr hb))

#print axioms blockTest
#print axioms fixedSetLarge
#print axioms tails
#print axioms Chain.last
#print axioms Chain.cut
#print axioms Chain.unboundedFails
#print axioms Chain.exactSpectrum
#print axioms Chain.avoidance
#print axioms readPrefix
end TestChain


