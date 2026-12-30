import Init
set_option autoImplicit false

/-!
CommonWitnessCriteria: abstract versions of three lemmas from the DeepSeek
parallel reports (tasks B and D).

This file checks only abstract combinatorics.  There is no `V`, no `ZF(j)`,
no `h`, no `HOD`, no cardinal, no ultrafilter on an ordinal, no `B_*` of the
project.  Every set-theoretic object is an arbitrary type and an arbitrary
predicate; the set-theoretic content is carried by explicit hypotheses.

Contents

1. `decreasing_intersection_nonempty`: the abstract D1 criterion.  A
   decreasing family of nonempty subsets indexed by a linear order `I` has
   nonempty intersection if every map from the base type `W` to `I` is
   bounded (this is the abstract form of `Θ(W) ≤ cf(θ)`).
2. `d2_*`: the abstract D2' counterexample.  The finite-support 0/1 functions
   on `Nat` have a witness matching the zero function below every stage,
   but there is no common witness; the stage sets are decreasing, nonempty,
   and have empty intersection.
3. `weakNormal_equivalence`: the abstract theorem 5.1 of DeepSeek B.  For an
   ultrafilter-like `N`, `m ≤ id`, and the BP equivalence
   `A ∈ B_* ↔ E_A ∉ N`, one gets `A ∈ B_* ↔ S_A ∈ N ↔ E_A ∉ N`.
   Only the ultrafilter algebra and BP are used; weak normality is inside BP.
4. `separated_E_mem` / `separated_strict_descent_not_large`: the abstract
   form of corollary 5.2 (a separating set for two ultra-like objects that
   agree on `B_*` cannot be in `B_*`, hence has `E_A ∈ N` and not `S_A ∈ N`).
-/

namespace CommonWitnessCriteria
universe u v

/-! ## 1. Abstract D1: decreasing nonempty family with nonempty intersection -/

section DecreasingFamily

variable {W : Type u} {I : Type v}

/-- Non-strict order associated to `lt`. -/
def LeRel (lt : I → I → Prop) (a b : I) : Prop := lt a b ∨ a = b

/-- D1, abstract cofinal-bound form.

`bounded` says `∀ f : W → I, f` is bounded in `I`; for an ordinal index
`I = θ` this is the combinatorial content of `Θ(W) ≤ cf(θ)` (no cofinal map
from `W` into `θ`, equivalently no surjection from `W` onto `cf(θ)`).
`minI` is the minimum principle of the well-ordered index type. -/
theorem decreasing_intersection_nonempty
    (lt : I → I → Prop)
    (hlin : ∀ a b : I, lt a b ∨ a = b ∨ lt b a)
    (hirr : ∀ a : I, ¬ lt a a)
    (htrans : ∀ a b c : I, lt a b → lt b c → lt a c)
    (minI : ∀ p : I → Prop, (∃ a, p a) →
      ∃ a, p a ∧ ∀ b, lt b a → ¬ p b)
    (A : I → W → Prop)
    (dec : ∀ a b : I, LeRel lt a b → ∀ w : W, A b w → A a w)
    (nonempty : ∀ a : I, ∃ w : W, A a w)
    (bounded : ∀ f : W → I, ∃ a : I, ∀ w : W, LeRel lt (f w) a) :
    ∃ w : W, ∀ a : I, A a w := by
  apply Classical.byContradiction
  intro hno
  -- Every `w` leaves the family at some first stage.
  have hexit : ∀ w : W, ∃ a : I, ¬ A a w := by
    intro w
    apply Classical.byContradiction
    intro hw
    apply hno
    refine ⟨w, ?_⟩
    intro a
    apply Classical.byContradiction
    intro ha
    exact hw ⟨a, ha⟩
  -- Choose the exit stage of each `w` using the minimum principle.
  let f : W → I := fun w =>
    Classical.choose (minI (fun a => ¬ A a w) (hexit w))
  have hfmin : ∀ w : W,
      ¬ A (f w) w ∧ ∀ b : I, lt b (f w) → A b w := by
    intro w
    have hs := Classical.choose_spec (minI (fun a => ¬ A a w) (hexit w))
    exact ⟨hs.1, fun b hb =>
      Classical.byContradiction fun hbA => hs.2 b hb hbA⟩
  -- The exit map is unbounded: at stage `a`, a member of `A a` still
  -- exits strictly above `a`, by decreasingness of the family.
  have hunbounded : ∀ a : I, ∃ w : W, lt a (f w) := by
    intro a
    obtain ⟨w, hw⟩ := nonempty a
    rcases hlin a (f w) with hlt | heq | hgt
    · exact ⟨w, hlt⟩
    · exact False.elim ((hfmin w).1 (heq ▸ hw))
    · exact False.elim ((hfmin w).1
        (dec (f w) a (Or.inl hgt) w hw))
  -- Boundedness of `f` contradicts its unboundedness.
  obtain ⟨a0, ha0⟩ := bounded f
  obtain ⟨w0, hw0⟩ := hunbounded a0
  rcases ha0 w0 with hle | heq
  · exact hirr (f w0) (htrans (f w0) a0 (f w0) hle hw0)
  · rw [heq] at hw0
    exact hirr a0 hw0

end DecreasingFamily

/-! ## 2. Abstract D2': finite-support 0/1 functions match below every
stage but have no common witness -/

section FiniteSupportCounterexample

/-- The zero 0/1 function. -/
def s0 : Nat → Bool := fun _ => false

/-- Finite support: eventually `false`. -/
def FinSupp (f : Nat → Bool) : Prop := ∃ N, ∀ n, N ≤ n → f n = false

/-- Nonempty support: some value is `true`. -/
def NonemptySupp (f : Nat → Bool) : Prop := ∃ n, f n = true

/-- The analogue of the set `S` of D2'. -/
def S (f : Nat → Bool) : Prop := FinSupp f ∧ NonemptySupp f

/-- `f` matches `s0` on the initial segment `{0, ..., n-1}`. -/
def Stage (f : Nat → Bool) (n : Nat) : Prop := ∀ k, k < n → f k = s0 k

/-- The indicator function of `{n}`. -/
def indicator (n : Nat) : Nat → Bool := fun k => decide (k = n)

theorem indicator_S (n : Nat) : S (indicator n) := by
  constructor
  · refine ⟨n + 1, ?_⟩
    intro m hm
    have hne : m ≠ n := by omega
    have h : decide (m = n) = false :=
      (decide_eq_false_iff_not (p := m = n)).mpr hne
    simpa [indicator] using h
  · exact ⟨n, by simp [indicator]⟩

theorem indicator_stage (n : Nat) : Stage (indicator n) n := by
  intro k hk
  have hne : k ≠ n := by omega
  have h : decide (k = n) = false :=
    (decide_eq_false_iff_not (p := k = n)).mpr hne
  simp [indicator, s0, h]

/-- Every stage has a witness, but there is no witness at all stages. -/
theorem d2_stage_matching :
    (∀ n, ∃ f : Nat → Bool, S f ∧ Stage f n) ∧
    ¬ (∃ f : Nat → Bool, S f ∧ ∀ k, f k = s0 k) := by
  constructor
  · intro n
    exact ⟨indicator n, indicator_S n, indicator_stage n⟩
  · rintro ⟨f, hS, hf⟩
    obtain ⟨⟨_, _⟩, ⟨m, hm⟩⟩ := hS
    have hfalse : f m = false := by simpa [s0] using hf m
    rw [hm] at hfalse
    exact Bool.noConfusion hfalse

/-- The stage sets `A n = {f ∈ S : f matches zero below n}` are nonempty,
decreasing, and have empty intersection. -/
def A (n : Nat) (f : Nat → Bool) : Prop := S f ∧ Stage f n

theorem d2_family :
    (∀ n, ∃ f : Nat → Bool, A n f) ∧
    (∀ n m, n ≤ m → ∀ f : Nat → Bool, A m f → A n f) ∧
    ¬ (∃ f : Nat → Bool, ∀ n, A n f) := by
  constructor
  · intro n
    exact ⟨indicator n, indicator_S n, indicator_stage n⟩
  constructor
  · intro n m hnm f hf
    exact ⟨hf.1, fun k hk => hf.2 k (Nat.lt_of_lt_of_le hk hnm)⟩
  · rintro ⟨f, hf⟩
    have hS : S f := (hf 0).1
    have hall : ∀ k, f k = s0 k := by
      intro k
      exact (hf (k + 1)).2 k (Nat.lt_succ_self k)
    obtain ⟨⟨_, _⟩, ⟨m, hm⟩⟩ := hS
    have hfalse : f m = false := by simpa [s0] using hall m
    rw [hm] at hfalse
    exact Bool.noConfusion hfalse

/-- The subtype of D2' witnesses, used to show that the D1 boundedness
hypothesis really fails for this example: the first-true-index map is
unbounded. -/
abbrev SType : Type := { f : Nat → Bool // S f }

/-- A minimum principle for predicates on `Nat`, proved from strong
recursion. -/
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

/-- The least index where an `S`-witness is true. -/
noncomputable def firstTrue (f : SType) : Nat :=
  Classical.choose (nat_min (fun n => f.1 n = true) f.2.2)

theorem firstTrue_spec (f : SType) : f.1 (firstTrue f) = true :=
  (Classical.choose_spec (nat_min (fun n => f.1 n = true) f.2.2)).1

theorem firstTrue_indicator (n : Nat) :
    firstTrue ⟨indicator n, indicator_S n⟩ = n := by
  have h := firstTrue_spec ⟨indicator n, indicator_S n⟩
  simp [indicator] at h
  exact h

theorem d1_boundedness_fails :
    ∃ g : SType → Nat, ∀ N : Nat, ∃ f : SType, N < g f := by
  refine ⟨firstTrue, fun N => ⟨⟨indicator (N + 1), indicator_S (N + 1)⟩, ?_⟩⟩
  show N < firstTrue ⟨indicator (N + 1), indicator_S (N + 1)⟩
  rw [firstTrue_indicator]
  omega

end FiniteSupportCounterexample

/-! ## 3. Abstract theorem 5.1 (DeepSeek B) -/

section WeakNormalEquivalence

/-- The part of "ultrafilter-like" used by the proof of theorem 5.1:
extensionality for predicate membership and complement duality. -/
def IsUltrafilter {I : Type v} (N : (I → Prop) → Prop) : Prop :=
  (∀ A B : I → Prop, (∀ x : I, A x ↔ B x) → (N A ↔ N B)) ∧
  (∀ A : I → Prop, N A ↔ ¬ N (fun x => ¬ A x))

/-- Abstract theorem 5.1.

`E = {a : m a = a}` is the analogue of `E_A`, and
`S = {a : m a < a}` is the analogue of `S_A`.  `hle` is `m_A(ξ) ≤ ξ`.
`BP` is the BP equivalence `A ∈ B_* ↔ E_A ∉ N`.
The proof uses only `hle`, the ultrafilter complement duality, and `BP`;
weak normality enters only through `BP`. -/
theorem weakNormal_equivalence
    {I : Type v}
    (lt : I → I → Prop) (irrefl : ∀ a : I, ¬ lt a a)
    (m : I → I)
    (hle : ∀ a : I, lt (m a) a ∨ m a = a)
    (N : (I → Prop) → Prop) (hN : IsUltrafilter N)
    (Bstar : Prop)
    (BP : Bstar ↔ ¬ N (fun a => m a = a)) :
    (Bstar ↔ N (fun a => lt (m a) a)) ∧
    (Bstar ↔ ¬ N (fun a => m a = a)) ∧
    (N (fun a => lt (m a) a) ↔ ¬ N (fun a => m a = a)) := by
  -- `m ≤ id` turns `¬ (m a < a)` into `m a = a`.
  have hcomp : ∀ a : I, (¬ lt (m a) a) ↔ (m a = a) := by
    intro a
    constructor
    · intro hn
      rcases hle a with hlt | heq
      · exact False.elim (hn hlt)
      · exact heq
    · intro heq hlt
      rw [heq] at hlt
      exact irrefl a hlt
  have hExt : N (fun a => ¬ lt (m a) a) ↔ N (fun a => m a = a) :=
    hN.1 _ _ hcomp
  have hS : N (fun a => lt (m a) a) ↔ ¬ N (fun a => m a = a) := by
    rw [hN.2 (fun a => lt (m a) a)]
    rw [hExt]
  exact ⟨BP.trans hS.symm, BP, hS⟩

/-- If two ultra-like predicates agree on `B_*` and `A` separates them,
then `A ∉ B_*`.  This is the abstract form of corollary 5.2(1). -/
theorem not_Bstar_of_separated
    {I : Type v}
    (Bstar : (I → Prop) → Prop)
    (P Q : (I → Prop) → Prop) (A : I → Prop)
    (agree : ∀ B : I → Prop, Bstar B → (P B ↔ Q B))
    (sep : (P A ∧ ¬ Q A) ∨ (Q A ∧ ¬ P A)) :
    ¬ Bstar A := by
  intro hBA
  have h := agree A hBA
  rcases sep with ⟨hP, hQ⟩ | ⟨hQ, hP⟩
  · exact hQ (h.mp hP)
  · exact hP (h.mpr hQ)

/-- `E_A ∈ N` for a separating set (corollary 5.2(2), first half). -/
theorem separated_E_mem
    {I : Type v}
    (m : I → I) (N : (I → Prop) → Prop)
    (Bstar : (I → Prop) → Prop)
    (P Q : (I → Prop) → Prop) (A : I → Prop)
    (agree : ∀ B : I → Prop, Bstar B → (P B ↔ Q B))
    (sep : (P A ∧ ¬ Q A) ∨ (Q A ∧ ¬ P A))
    (BP : Bstar A ↔ ¬ N (fun a => m a = a)) :
    N (fun a => m a = a) := by
  have hnot : ¬ Bstar A := not_Bstar_of_separated Bstar P Q A agree sep
  have hn : ¬ ¬ N (fun a => m a = a) := fun hE => hnot (BP.mpr hE)
  exact Classical.not_not.mp hn

/-- `S_A ∉ N` for a separating set (corollary 5.2(2), second half):
the abstract form of "there is no weak-normal `N` on which `m_A(ξ) < ξ`
holds `N`-a.e. for a separating set". -/
theorem separated_strict_descent_not_large
    {I : Type v}
    (lt : I → I → Prop) (irrefl : ∀ a : I, ¬ lt a a)
    (m : I → I)
    (hle : ∀ a : I, lt (m a) a ∨ m a = a)
    (N : (I → Prop) → Prop) (hN : IsUltrafilter N)
    (Bstar : (I → Prop) → Prop)
    (P Q : (I → Prop) → Prop) (A : I → Prop)
    (agree : ∀ B : I → Prop, Bstar B → (P B ↔ Q B))
    (sep : (P A ∧ ¬ Q A) ∨ (Q A ∧ ¬ P A))
    (BP : Bstar A ↔ ¬ N (fun a => m a = a)) :
    N (fun a => m a = a) ∧ ¬ N (fun a => lt (m a) a) := by
  have hE : N (fun a => m a = a) :=
    separated_E_mem m N Bstar P Q A agree sep BP
  have hS : N (fun a => lt (m a) a) ↔ ¬ N (fun a => m a = a) :=
    (weakNormal_equivalence lt irrefl m hle N hN (Bstar A) BP).2.2
  exact ⟨hE, fun hNS => (hS.mp hNS) hE⟩

end WeakNormalEquivalence

#print axioms decreasing_intersection_nonempty
#print axioms d2_stage_matching
#print axioms d2_family
#print axioms d1_boundedness_fails
#print axioms weakNormal_equivalence
#print axioms not_Bstar_of_separated
#print axioms separated_E_mem
#print axioms separated_strict_descent_not_large
end CommonWitnessCriteria
