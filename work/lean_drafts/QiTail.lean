import Init
set_option autoImplicit false

/-!
QiTail: abstract tail-sequence minimal-counterexample lemma (task F).

Only the abstract logic is checked here.  There is no ordinal, no `V`, no
`ZF(j)`, no `j : V -> V`, no `Q_i`, no `Γ`, `h`, `HOD` or ultrafilter.

The fourteenth-round statement T (work/01_Qi_audit.md) and lemma F
(work/02_repair_direction1.md) have the following abstract shape:

* a sequence of self-maps `s : Nat → O → O` (the analogue of `i ↦ Q_i`);
* a transport `sm : (O → O) → (O → O)` on maps with `sm (s i) = s (i+1)`
  (the analogue of `j(Q_i) = Q_{i+1}`);
* the predicate `Moved s x := ∀ N, ∃ i ≥ N, s i x ≠ x` (not eventually fixed);
* an elementary-transport hypothesis `Moved s x → Moved (Tail s) (j x)`
  (the analogue of transporting the formula `C(α, s, Γ)` along `j`, using
  `j(Γ) = Γ`, `j(s) = Tail s` and the tail-invariance of `Moved`);
* a minimality-transport hypothesis (minimal counterexamples are carried to
  minimal counterexamples);
* the identity `s i (j^i x) = j^{i+1}(x)` (the corrected evaluation formula
  `Q_i(j^i x) = j^{i+1}(x)`);
* the well-founded minimum principle and linearity of the order.

Then every controlled element is eventually fixed.  The hypotheses are
assumptions, not theorems about `ZF(j)`.
-/

namespace QiTail
universe u

variable {O : Type u}

/-- Tail shift of a sequence of self-maps: index `i` sees the old `i+1`. -/
def Tail (s : Nat → O → O) : Nat → O → O := fun i => s (i + 1)

/-- `x` is moved infinitely often by `s`: no tail fixes `x`. -/
def Moved (s : Nat → O → O) (x : O) : Prop :=
  ∀ N, ∃ i, N ≤ i ∧ s i x ≠ x

/-- `x` is eventually fixed by `s`. -/
def EventuallyFixed (s : Nat → O → O) (x : O) : Prop :=
  ∃ N, ∀ i, N ≤ i → s i x = x

/-- Iterates of a self-map, defined inside `Init` only. -/
def iterate (j : O → O) : Nat → O → O
  | 0 => fun x => x
  | n + 1 => fun x => j (iterate j n x)

/-- "The tail and the original sequence have the same moved infinitely often
predicate."  This is line (3.3) of work/01_Qi_audit.md. -/
theorem tail_moved (s : Nat → O → O) (x : O) :
    Moved (Tail s) x ↔ Moved s x := by
  constructor
  · intro h N
    obtain ⟨i, hi, hne⟩ := h (N + 1)
    exact ⟨i + 1, by omega, hne⟩
  · intro h N
    obtain ⟨i, hi, hne⟩ := h (N + 1)
    refine ⟨i - 1, by omega, ?_⟩
    have hi1 : i - 1 + 1 = i := by omega
    simpa [Tail, hi1] using hne

/-- If a transport on single maps sends `s i` to `s (i+1)`, then the
pointwise transport of the sequence is exactly the tail. -/
theorem tail_transport
    (sm : (O → O) → (O → O)) (s : Nat → O → O)
    (hsm : ∀ i, sm (s i) = s (i + 1)) :
    (fun i => sm (s i)) = Tail s := by
  funext i
  exact hsm i

/-- If the predicate `Moved` is transported along `j` after applying the
pointwise map transport, then it is transported to the tail sequence. -/
theorem moved_transport_to_tail
    (sm : (O → O) → (O → O)) (s : Nat → O → O) (j : O → O)
    (hsm : ∀ i, sm (s i) = s (i + 1))
    (hP : ∀ x, Moved s x → Moved (fun i => sm (s i)) (j x)) :
    ∀ x, Moved s x → Moved (Tail s) (j x) := by
  intro x hx
  have h := hP x hx
  rwa [tail_transport sm s hsm] at h

/-- A `j`-fixed point is fixed by every iterate of `j`. -/
theorem iterate_fixed (j : O → O) {x : O} (h : j x = x) :
    ∀ n, iterate j n x = x := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show j (iterate j n x) = x
    rw [ih, h]

/-- The corrected evaluation formula `Q_i(j^i x) = j^{i+1}(x)` implies that
a `j`-fixed point is fixed by every `Q_i`.  This is (1.2) of
work/01_Qi_audit.md in abstract form. -/
theorem fixed_of_j_fixed (j : O → O) (s : Nat → O → O)
    (hiter : ∀ i x, s i (iterate j i x) = iterate j i (j x))
    {x : O} (h : j x = x) :
    ∀ i, s i x = x := by
  intro i
  have hx : iterate j i x = x := iterate_fixed j h i
  calc
    s i x = s i (iterate j i x) := by rw [hx]
    _ = iterate j i (j x) := hiter i x
    _ = x := by rw [h, hx]

/-- Classical bridge from "not moved infinitely often" to "eventually
fixed".  (ZF is classical; in Lean this uses the classical decisions.) -/
theorem eventuallyFixed_of_not_moved (s : Nat → O → O) (x : O)
    (h : ¬ Moved s x) : EventuallyFixed s x :=
  Classical.byContradiction fun hno =>
    h fun N =>
      Classical.byContradiction fun hex =>
        hno ⟨N, fun i hi =>
          Classical.byContradiction fun hne => hex ⟨i, hi, hne⟩⟩

/-- The abstract main theorem.

`K` is the class of controlled elements (the analogue of `x < Γ`).
`lt` is the order on them.  `minp` is the minimum principle on `K`
(the ordinal well-order restricted to `Γ`).  `hK` is the analogue of
`j(Γ) = Γ` on the controlled class.  `hmin` transports minimal
counterexamples along `j`; `hiter` is the corrected evaluation formula.
The conclusion is the pointwise (not uniform in `x`) eventual fixedness. -/
theorem controlled_eventuallyFixed
    (lt : O → O → Prop) (j : O → O) (s : Nat → O → O) (K : O → Prop)
    (hlin : ∀ a b, lt a b ∨ a = b ∨ lt b a)
    (minp : ∀ p : O → Prop,
      (∃ x, K x ∧ p x) →
      ∃ x, K x ∧ p x ∧ ∀ y, K y → lt y x → ¬ p y)
    (hK : ∀ x, K x → K (j x))
    (htrans : ∀ x, Moved s x → Moved (Tail s) (j x))
    (hmin : ∀ x, K x → Moved s x →
      (∀ y, K y → lt y x → ¬ Moved s y) →
      ∀ y, K y → lt y (j x) → ¬ Moved s y)
    (hiter : ∀ i x, s i (iterate j i x) = iterate j i (j x)) :
    ∀ x, K x → EventuallyFixed s x := by
  intro x Kx
  apply eventuallyFixed_of_not_moved
  intro hx
  obtain ⟨m, Km, hm, hminimal⟩ := minp (Moved s) ⟨x, Kx, hx⟩
  have hjm : Moved s (j m) := by
    have h0 : Moved (Tail s) (j m) := htrans m hm
    exact (tail_moved s (j m)).mp h0
  rcases hlin m (j m) with hlt | heq | hgt
  · exact hmin m Km hm hminimal m Km hlt hm
  · have hfix : ∀ i, s i m = m := fixed_of_j_fixed j s hiter heq.symm
    obtain ⟨i, _, hne⟩ := hm 0
    exact hne (hfix i)
  · exact hminimal (j m) (hK m Km) hgt hjm

/-- Packaged form: the hypotheses mention explicitly a transport on maps
`sm` with `sm (s i) = s (i+1)` (the "j carries s to its tail" clause) and
the transported predicate on the sequence `fun i => sm (s i)`. -/
theorem controlled_eventuallyFixed_transport
    (lt : O → O → Prop) (j : O → O) (s : Nat → O → O) (K : O → Prop)
    (sm : (O → O) → (O → O))
    (hlin : ∀ a b, lt a b ∨ a = b ∨ lt b a)
    (minp : ∀ p : O → Prop,
      (∃ x, K x ∧ p x) →
      ∃ x, K x ∧ p x ∧ ∀ y, K y → lt y x → ¬ p y)
    (hK : ∀ x, K x → K (j x))
    (hsm : ∀ i, sm (s i) = s (i + 1))
    (hP : ∀ x, Moved s x → Moved (fun i => sm (s i)) (j x))
    (hmin : ∀ x, K x → Moved s x →
      (∀ y, K y → lt y x → ¬ Moved s y) →
      ∀ y, K y → lt y (j x) → ¬ Moved s y)
    (hiter : ∀ i x, s i (iterate j i x) = iterate j i (j x)) :
    ∀ x, K x → EventuallyFixed s x :=
  controlled_eventuallyFixed lt j s K hlin minp hK
    (moved_transport_to_tail sm s j hsm hP) hmin hiter

/-- The transport hypotheses (tail-invariance of `Moved` together with
minimality preservation) imply that every least counterexample is `j`-fixed.
This is the step that the task book calls `h_min`. -/
theorem min_fixed_of_transport
    (lt : O → O → Prop) (j : O → O) (s : Nat → O → O) (K : O → Prop)
    (hlin : ∀ a b, lt a b ∨ a = b ∨ lt b a)
    (hKj : ∀ x, K x → K (j x))
    (htrans : ∀ x, Moved s x → Moved (Tail s) (j x))
    (hmin : ∀ x, K x → Moved s x →
      (∀ y, K y → lt y x → ¬ Moved s y) →
      ∀ y, K y → lt y (j x) → ¬ Moved s y)
    {m : O} (Km : K m) (hm : Moved s m)
    (hminimal : ∀ y, K y → lt y m → ¬ Moved s y) :
    j m = m := by
  have hjm : Moved s (j m) :=
    (tail_moved s (j m)).mp (htrans m hm)
  rcases hlin m (j m) with hlt | heq | hgt
  · exact False.elim (hmin m Km hm hminimal m Km hlt hm)
  · exact heq.symm
  · exact False.elim (hminimal (j m) (hKj m Km) hgt hjm)

/-- Variant with the collapsed hypothesis `minimal counterexamples are
already fixed by j` (the task-book's `h_min`).  This is exactly what the
transport argument above establishes before the trichotomy comparison. -/
theorem controlled_eventuallyFixed_of_min_fixed
    (lt : O → O → Prop) (j : O → O) (s : Nat → O → O) (K : O → Prop)
    (minp : ∀ p : O → Prop,
      (∃ x, K x ∧ p x) →
      ∃ x, K x ∧ p x ∧ ∀ y, K y → lt y x → ¬ p y)
    (hminfix : ∀ x, K x → Moved s x →
      (∀ y, K y → lt y x → ¬ Moved s y) → j x = x)
    (hiter : ∀ i x, s i (iterate j i x) = iterate j i (j x)) :
    ∀ x, K x → ¬ Moved s x := by
  intro x Kx hx
  obtain ⟨m, Km, hm, hminimal⟩ := minp (Moved s) ⟨x, Kx, hx⟩
  have hfixm : j m = m := hminfix m Km hm hminimal
  have hall : ∀ i, s i m = m := fixed_of_j_fixed j s hiter hfixm
  obtain ⟨i, _, hne⟩ := hm 0
  exact hne (hall i)

/-! ### Sharpness: the quantifier order `∀x ∃N` cannot become `∃N ∀x`.

The following concrete structure satisfies all hypotheses of
`controlled_eventuallyFixed` (with `K = True`, `lt = Nat.lt`), its pointwise
conclusion holds, but the uniform-in-`x` conclusion fails.  Hence the
pointwise form is the strongest statement available from these hypotheses. -/

namespace Model

/-- `s i y = y+1` when `i ≤ y`, and `y` otherwise. -/
def s (i y : Nat) : Nat := if i ≤ y then y + 1 else y

/-- `j y = y+1`. -/
def j (y : Nat) : Nat := y + 1

theorem s_of_le {i y : Nat} (h : i ≤ y) : s i y = y + 1 := by
  simp [s, h]

theorem s_of_not_le {i y : Nat} (h : ¬ i ≤ y) : s i y = y := by
  simp [s, h]

theorem not_moved (x : Nat) : ¬ Moved s x := by
  intro h
  obtain ⟨i, hi, hne⟩ := h (x + 1)
  have hgt : ¬ i ≤ x := by omega
  exact hne (s_of_not_le hgt)

theorem iterate_j (i x : Nat) : iterate j i x = x + i := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    show j (iterate j i x) = x + (i + 1)
    rw [ih x]
    simp [j]
    omega

theorem hiter : ∀ i x, s i (iterate j i x) = iterate j i (j x) := by
  intro i x
  rw [iterate_j i x, iterate_j i (j x)]
  have hle : i ≤ x + i := by omega
  rw [s_of_le hle]
  simp [j]
  omega

theorem hlin : ∀ a b : Nat, a < b ∨ a = b ∨ b < a := by
  intro a b
  omega

theorem hK : ∀ (_ : Nat), True → True := fun _ _ => trivial

theorem htrans : ∀ x, Moved s x → Moved (Tail s) (j x) :=
  fun x hx => False.elim (not_moved x hx)

theorem hmin :
    ∀ x, True → Moved s x →
      (∀ y, True → y < x → ¬ Moved s y) →
      ∀ y, True → y < j x → ¬ Moved s y :=
  fun x _ hx => False.elim (not_moved x hx)

/-- The minimum principle on `Nat.lt`. -/
theorem nat_min (p : Nat → Prop) (h : ∃ n, p n) :
    ∃ n, p n ∧ ∀ m, m < n → ¬ p m := by
  obtain ⟨x, hx⟩ := h
  have key : ∀ n, p n → ∃ m, p m ∧ ∀ k, k < m → ¬ p k :=
    fun n => Nat.strongRecOn n (fun n ih hn => by
      rcases Classical.em (∃ m, m < n ∧ p m) with hex | hex
      · obtain ⟨m, hm, hpm⟩ := hex
        exact ih m hm hpm
      · exact ⟨n, hn, fun k hk hpk => hex ⟨k, hk, hpk⟩⟩)
  exact key x hx

/-- The minimum principle on `Nat.lt`, with the trivial controlled class. -/
theorem minp :
    ∀ p : Nat → Prop,
      (∃ x, True ∧ p x) →
      ∃ x, True ∧ p x ∧ ∀ y, True → y < x → ¬ p y := by
  intro p h
  obtain ⟨x, _, hx⟩ := h
  obtain ⟨m, hm, hmin⟩ := nat_min p ⟨x, hx⟩
  exact ⟨m, trivial, hm, fun y _ hy => hmin y hy⟩

/-- No uniform threshold exists. -/
theorem no_uniform :
    ¬ (∃ N, ∀ x : Nat, True → ∀ i : Nat, N ≤ i → s i x = x) := by
  rintro ⟨N, hN⟩
  have h := hN N trivial N (Nat.le_refl N)
  have hs : s N N = N + 1 := s_of_le (Nat.le_refl N)
  omega

/-- The model satisfies the pointwise conclusion but not its uniform
strengthening. -/
theorem sharpness :
    (∀ x : Nat, True → EventuallyFixed s x) ∧
    ¬ (∃ N, ∀ x : Nat, True → ∀ i : Nat, N ≤ i → s i x = x) := by
  constructor
  · intro x _
    exact eventuallyFixed_of_not_moved s x (not_moved x)
  · exact no_uniform

/-- All hypotheses of `controlled_eventuallyFixed`, instantiated at
`K = True`, `lt = Nat.lt`, are satisfied by the model. -/
theorem model_hypotheses :
    (∀ a b : Nat, a < b ∨ a = b ∨ b < a) ∧
    (∀ p : Nat → Prop, (∃ x, True ∧ p x) →
      ∃ x, True ∧ p x ∧ ∀ y, True → y < x → ¬ p y) ∧
    (∀ (_ : Nat), True → True) ∧
    (∀ x, Moved s x → Moved (Tail s) (j x)) ∧
    (∀ x, True → Moved s x →
      (∀ y, True → y < x → ¬ Moved s y) →
      ∀ y, True → y < j x → ¬ Moved s y) ∧
    (∀ i x, s i (iterate j i x) = iterate j i (j x)) :=
  ⟨hlin, minp, hK, htrans, hmin, hiter⟩

end Model

#print axioms tail_moved
#print axioms tail_transport
#print axioms moved_transport_to_tail
#print axioms iterate_fixed
#print axioms fixed_of_j_fixed
#print axioms eventuallyFixed_of_not_moved
#print axioms controlled_eventuallyFixed
#print axioms controlled_eventuallyFixed_transport
#print axioms min_fixed_of_transport
#print axioms controlled_eventuallyFixed_of_min_fixed
#print axioms Model.sharpness
#print axioms Model.no_uniform
#print axioms Model.model_hypotheses
end QiTail
