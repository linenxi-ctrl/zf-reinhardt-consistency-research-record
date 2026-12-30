import Init
set_option autoImplicit false

/- Round 34. Ordinal cutoffs, common records, and diagonal rows.
   The choice of a least ordinal on a nonempty subclass is supplied
   only for the two ordered types. In particular Y has no selector.
   No club theorem, ordinal arithmetic, or elementarity is axiomatized. -/
namespace ClubPatterns
universe u v w z
variable {O : Type u} {I : Type v} {Y : Type w} {A : Type z}

abbrev Tail (lt : O → O → Prop) (P : O → Prop) : Prop :=
  ∃ b, ∀ x, lt b x → P x

abbrev Often (lt : O → O → Prop) (P : O → Prop) : Prop :=
  ∀ b, ∃ x, lt b x ∧ P x

structure Selector (I : Type v) where
  take : (P : I → Prop) → (∃ i, P i) → I
  valid : ∀ (P : I → Prop) (h : ∃ i, P i), P (take P h)

structure Bounds (O : Type u) where
  lt : O → O → Prop
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  later : ∀ a b, ∃ c, lt a c ∧ lt b c
  countable : ∀ f : Nat → O, ∃ b, ∀ n, lt (f n) b
  first : Selector O

variable (R : Bounds O)

theorem tailsTogether {P : Nat → O → Prop}
    (hp : ∀ n, Tail R.lt (P n)) :
    Tail R.lt (fun x => ∀ n, P n x) := by
  let B := fun n b => ∀ x, R.lt b x → P n x
  let cut := fun n => R.first.take (B n) (hp n)
  obtain ⟨b, bound⟩ := R.countable cut
  exact ⟨b, fun x lt n =>
    R.first.valid (B n) (hp n) x (R.trans (bound n) lt)⟩

theorem oftenAfter {P Q : O → Prop} (freq : Often R.lt P)
    (tail : Tail R.lt Q) : Often R.lt (fun x => P x ∧ Q x) := by
  obtain ⟨a, ha⟩ := tail
  intro b
  obtain ⟨c, ac, bc⟩ := R.later a b
  obtain ⟨x, cx, px⟩ := freq c
  exact ⟨x, R.trans bc cx, px, ha x (R.trans ac cx)⟩

/-- A single meeting set replaces a sequence of chosen witnesses.
    Its intersection gives a common witness after taking one cutoff. -/
theorem mergeWitnesses (C : Nat → O → Prop) (W : Nat → A → Prop)
    (D : A → O → Prop) (T : A → Prop)
    (hit : ∀ n, ∃ a, T a ∧ W n a)
    (works : ∀ n a, W n a → Tail R.lt (fun x => D a x → C n x)) :
    Tail R.lt (fun x => (∀ a, T a → D a x) → ∀ n, C n x) := by
  have step : ∀ n, Tail R.lt (fun x => (∀ a, T a → D a x) → C n x) := by
    intro n
    obtain ⟨a, ha, ok⟩ := hit n
    obtain ⟨b, bound⟩ := works n a ok
    exact ⟨b, fun x lt all => bound x lt (all a ha)⟩
  obtain ⟨b, hb⟩ := tailsTogether R
    (P := fun n x => (∀ a, T a → D a x) → C n x) step
  exact ⟨b, fun x lt all n => hb x lt n all⟩

section Records
variable (C : I → O → Prop) (high : O → Prop) (code : O → Nat)

/-- Each large record is eventually missing in some column.
    Pick only a column index for each natural number. -/
theorem badSequence (firstIndex : Selector I)
    (miss : ∀ k, ∃ i, Tail R.lt
      (fun x => high x → code x = k → ¬ C i x)) :
    ∃ s : Nat → I, Tail R.lt (fun x => (∀ k, C (s k) x) → ¬ high x) := by
  let W := fun k i => Tail R.lt (fun x => high x → code x = k → ¬ C i x)
  let s := fun k => firstIndex.take (W k) (miss k)
  obtain ⟨b, hb⟩ := tailsTogether R
    (P := fun k x => high x → code x = k → ¬ C (s k) x)
    (fun k => firstIndex.valid (W k) (miss k))
  exact ⟨s, b, fun x lt all hx => hb x lt (code x) hx rfl (all (code x))⟩

/-- Only the ordered column number is selected. Different rows can
    use different Y-witnesses, without a function Nat → Y. -/
theorem diagonalTail (s : Nat → I) (row : O → Y → I)
    (cover : ∀ k, ∃ c y, row c y = s k) :
    Tail R.lt (fun x => (∀ c, R.lt c x → ∀ y, C (row c y) x) →
      ∀ k, C (s k) x) := by
  let P := fun k c => ∃ y, row c y = s k
  let col := fun k => R.first.take (P k) (cover k)
  obtain ⟨b, hb⟩ := R.countable col
  refine ⟨b, ?_⟩
  intro x lt diagonal k
  obtain ⟨y, hy⟩ := R.first.valid (P k) (cover k)
  rw [← hy]
  exact diagonal (col k) (R.trans (hb k) lt) y

theorem noCover (s : Nat → I)
    (avoid : Tail R.lt (fun x => (∀ k, C (s k) x) → ¬ high x))
    (row : O → Y → I)
    (freq : Often R.lt (fun x => high x ∧
      ∀ c, R.lt c x → ∀ y, C (row c y) x)) :
    ¬ ∀ k, ∃ c y, row c y = s k := by
  intro cover
  obtain ⟨b, hb⟩ := avoid
  obtain ⟨x, lt, ⟨hx, diag⟩, join⟩ :=
    oftenAfter R freq (diagonalTail R C s row cover) b
  exact hb x lt (join diag) hx

/-- A failure to obtain a common record has one escaping sequence,
    which works against every admissible row. -/
theorem escapesEveryRow (firstIndex : Selector I)
    (miss : ∀ k, ∃ i, Tail R.lt (fun x => high x → code x = k → ¬ C i x))
    (rows : A → O → Y → I)
    (freq : ∀ a, Often R.lt (fun x => high x ∧
      ∀ c, R.lt c x → ∀ y, C (rows a c y) x)) :
    ∃ s : Nat → I, ∀ a, ¬ ∀ k, ∃ c y, rows a c y = s k := by
  obtain ⟨s, avoid⟩ := badSequence R C high code firstIndex miss
  exact ⟨s, fun a => noCover R C high s avoid (rows a) (freq a)⟩
end Records

section Functions
variable (g b : O → O) (C : O → Prop)

theorem boundFromClub (closed : ∀ x, C x → ∀ y, R.lt y x → R.lt (g y) x)
    (above : ∀ y, R.lt y (b y)) (inside : Tail R.lt (fun y => C (b y))) :
    Tail R.lt (fun y => R.lt (g y) (b y)) := by
  obtain ⟨a, ha⟩ := inside
  exact ⟨a, fun y lt => closed (b y) (ha y lt) y (above y)⟩

theorem clubFromBound (next : ∀ y, C (g y) ∧ R.lt y (g y))
    (closed : ∀ x, (∀ a, R.lt a x → ∃ z, C z ∧ R.lt a z ∧ R.lt z x) → C x)
    (upper : Tail R.lt (fun y => ∀ t, R.lt (b y) t → R.lt (g y) t)) :
    Tail R.lt (fun x => (∀ a, R.lt a x → ∀ d, R.lt d x →
      ∃ y, R.lt a y ∧ R.lt d y ∧ R.lt y x) →
      (∀ y, R.lt y x → R.lt (b y) x) → C x) := by
  obtain ⟨d, hd⟩ := upper
  refine ⟨d, ?_⟩
  intro x dx limit stable
  apply closed
  intro a ax
  obtain ⟨y, ay, dy, yx⟩ := limit a ax d dx
  exact ⟨g y, (next y).1, R.trans ay (next y).2, hd y dy x (stable y yx)⟩
end Functions

#print axioms tailsTogether
#print axioms oftenAfter
#print axioms mergeWitnesses
#print axioms badSequence
#print axioms diagonalTail
#print axioms noCover
#print axioms escapesEveryRow
#print axioms boundFromClub
#print axioms clubFromBound
end ClubPatterns
