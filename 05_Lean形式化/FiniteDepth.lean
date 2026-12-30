import Init
set_option autoImplicit false

/- Round 34. A compressed trace records each strict drop, including
   its stage and position in that row. The order on traces puts the
   end marker last. No ordinal arithmetic or embeddings are assumed. -/
namespace FiniteDepth
universe u v
variable {O : Type u} {W : Type v}

inductive Trace (W : Type v) where
  | done
  | step (stage : Nat) (pos : W) (tail : Trace W)

def Trace.depth : Trace W → Nat
  | .done => 0
  | .step _ _ t => t.depth + 1

def Earlier (lt : W → W → Prop) : Trace W → Trace W → Prop
  | .done, _ => False
  | .step _ _ _, .done => True
  | .step i p t, .step j q s =>
    i < j ∨ (i = j ∧ (lt p q ∨ (p = q ∧ Earlier lt t s)))

structure Rows (O : Type u) (W : Type v) where
  lt : O → O → Prop
  posLt : W → W → Prop
  value : Nat → O → O
  pos : Nat → O → W
  irrefl : ∀ x, ¬ lt x x
  asymm : ∀ x y, lt x y → ¬ lt y x
  above : ∀ i x, ¬ lt (value i x) x
  order : ∀ i x y, lt x y →
    lt (value i x) (value i y) ∨ value i x = value i y
  down : ∀ i x, lt (value (i+1) x) (value i x) ∨
    value (i+1) x = value i x
  position : ∀ i x y, lt (value i x) (value i y) → posLt (pos i x) (pos i y)
  same : ∀ i x y, value i x = value i y → pos i x = pos i y

inductive Valid (R : Rows O W) (x : O) : Nat → Trace W → Prop
  | finish {i} (atEnd : R.value i x = x) : Valid R x i .done
  | more {i k t} (later : i < k) (drop : R.lt (R.value k x) (R.value i x))
      (first : ∀ j, i ≤ j → j < k → R.value j x = R.value i x)
      (tail : Valid R x k t) : Valid R x i (.step k (R.pos k x) t)

variable {R : Rows O W} {x y : O}

theorem skip {i : Nat} {t : Trace W}
    (unchanged : R.value (i+1) x = R.value i x)
    (tail : Valid R x (i+1) t) : Valid R x i t := by
  cases tail with
  | finish h => exact .finish (unchanged.symm.trans h)
  | more later drop first rest =>
    apply Valid.more (Nat.lt_trans (Nat.lt_succ_self i) later) _ _ rest
    · rw [← unchanged]
      exact drop
    · intro j low high
      cases Nat.eq_or_lt_of_le low with
      | inl e => rw [e]
      | inr h => exact (first j h high).trans unchanged

/-- An actual trace exists up to any supplied stage that reaches x. -/
theorem recordUntil (R : Rows O W) (x : O) (i n : Nat)
    (hit : R.value (i+n) x = x) : ∃ t, Valid R x i t ∧ t.depth ≤ n := by
  induction n generalizing i with
  | zero => exact ⟨.done, .finish hit, Nat.le_refl 0⟩
  | succ n ih =>
    rw [Nat.add_comm n 1, ← Nat.add_assoc] at hit
    obtain ⟨t, ok, limit⟩ := ih (i+1) hit
    cases R.down i x with
    | inr same => exact ⟨t, skip same ok, Nat.le_succ_of_le limit⟩
    | inl lower =>
      refine ⟨.step (i+1) (R.pos (i+1) x) t,
        .more (Nat.lt_succ_self i) lower ?_ ok, Nat.succ_le_succ limit⟩
      intro j low high
      rw [Nat.le_antisymm (Nat.le_of_lt_succ high) low]

theorem recordUnique {i : Nat} {s t : Trace W}
    (hs : Valid R x i s) (ht : Valid R x i t) : s = t := by
  induction hs generalizing t with
  | finish hx =>
    cases ht with
    | finish _ => rfl
    | more _ less _ _ =>
      rw [hx] at less
      exact False.elim (R.above _ _ less)
  | @more i k s ik less first _ ih =>
    cases ht with
    | finish hx =>
      rw [hx] at less
      exact False.elim (R.above _ _ less)
    | @more _ l _ il lower prev rest =>
      cases Nat.lt_trichotomy k l with
      | inl kl =>
        rw [prev k (Nat.le_of_lt ik) kl] at less
        exact False.elim (R.irrefl _ less)
      | inr h =>
        cases h with
        | inl e =>
          subst l
          rw [ih rest]
        | inr lk =>
          rw [first l (Nat.le_of_lt il) lk] at lower
          exact False.elim (R.irrefl _ lower)

/-- At a common ceiling the smaller input must drop no later.
    The first difference gives the lexicographic comparison. -/
theorem compareTails {i : Nat} {s t : Trace W}
    (xy : R.lt x y) (common : R.value i x = R.value i y)
    (hs : Valid R x i s) (ht : Valid R y i t) :
    Earlier R.posLt s t := by
  induction hs generalizing t with
  | finish hx =>
    rw [← hx, common] at xy
    exact False.elim (R.above _ _ xy)
  | @more i k s ik _ first _ ih =>
    cases ht with
    | finish _ => exact True.intro
    | @more _ l t il lower _ rest =>
      change k < l ∨ (k = l ∧ (R.posLt (R.pos k x) (R.pos l y) ∨
        (R.pos k x = R.pos l y ∧ Earlier R.posLt s t)))
      cases Nat.lt_trichotomy k l with
      | inl kl => exact Or.inl kl
      | inr h =>
        cases h with
        | inl e =>
          subst l
          refine Or.inr ⟨rfl, ?_⟩
          cases R.order k x y xy with
          | inl less => exact Or.inl (R.position k x y less)
          | inr tie => exact Or.inr ⟨R.same k x y tie, ih tie rest⟩
        | inr lk =>
          have eq := (first l (Nat.le_of_lt il) lk).trans common
          rw [← eq] at lower
          cases R.order l x y xy with
          | inl less => exact False.elim (R.asymm _ _ less lower)
          | inr tie =>
            rw [tie] at lower
            exact False.elim (R.irrefl _ lower)

theorem compareRecords {s t : Trace W} (xy : R.lt x y)
    (hs : Valid R x 0 s) (ht : Valid R y 0 t) :
    R.posLt (R.pos 0 x) (R.pos 0 y) ∨
      (R.pos 0 x = R.pos 0 y ∧ Earlier R.posLt s t) := by
  cases R.order 0 x y xy with
  | inl less => exact Or.inl (R.position 0 x y less)
  | inr tie => exact Or.inr ⟨R.same 0 x y tie, compareTails xy tie hs ht⟩

theorem earlierIrrefl {lt : W → W → Prop} (irrefl : ∀ w, ¬ lt w w)
    (t : Trace W) : ¬ Earlier lt t t := by
  induction t with
  | done => exact fun h => h
  | step i p t ih =>
    intro h
    rcases h with bad | ⟨_, bad | ⟨_, bad⟩⟩
    · exact Nat.lt_irrefl i bad
    · exact irrefl p bad
    · exact ih bad

theorem differentRecords {s : Trace W}
    (irr : ∀ w, ¬ R.posLt w w) (xy : R.lt x y)
    (hs : Valid R x 0 s) (ht : Valid R y 0 s) :
    R.pos 0 x ≠ R.pos 0 y := by
  intro e
  cases compareRecords xy hs ht with
  | inl less =>
    rw [e] at less
    exact irr _ less
  | inr pair => exact earlierIrrefl irr s pair.2

/-- Count all adjacent strict drops in a specified finite window. -/
inductive Count (R : Rows O W) (x : O) : Nat → Nat → Nat → Prop
  | empty {i} : Count R x i 0 0
  | flat {i n d} (eq : R.value (i+1) x = R.value i x)
      (next : Count R x (i+1) n d) : Count R x i (n+1) d
  | strict {i n d} (lt : R.lt (R.value (i+1) x) (R.value i x))
      (next : Count R x (i+1) n d) : Count R x i (n+1) (d+1)

theorem counted {i n d : Nat} (cnt : Count R x i n d)
    (hit : R.value (i+n) x = x) :
    ∃ t, Valid R x i t ∧ t.depth = d := by
  induction cnt with
  | empty => exact ⟨.done, .finish hit, rfl⟩
  | @flat i n d eq _ ih =>
    rw [Nat.add_comm n 1, ← Nat.add_assoc] at hit
    obtain ⟨t, ok, depth⟩ := ih hit
    exact ⟨t, skip eq ok, depth⟩
  | @strict i n d lt _ ih =>
    rw [Nat.add_comm n 1, ← Nat.add_assoc] at hit
    obtain ⟨t, ok, depth⟩ := ih hit
    refine ⟨.step (i+1) (R.pos (i+1) x) t,
      .more (Nat.lt_succ_self i) lt ?_ ok, congrArg Nat.succ depth⟩
    intro j low high
    rw [Nat.le_antisymm (Nat.le_of_lt_succ high) low]

theorem countIndependent {i m n a b : Nat}
    (ca : Count R x i m a) (ha : R.value (i+m) x = x)
    (cb : Count R x i n b) (hb : R.value (i+n) x = x) :
    a = b := by
  obtain ⟨s, hs, sa⟩ := counted ca ha
  obtain ⟨t, ht, tb⟩ := counted cb hb
  exact sa.symm.trans ((congrArg Trace.depth (recordUnique hs ht)).trans tb)

section Interior
variable {A : Type u} {P : Type v}

/-- A bounded left endpoint and continuity at an unbounded right
    endpoint force the first unbounded reading into the open interval. -/
theorem insideGap (before : P → P → Prop) (lt : O → O → Prop)
    (trans : ∀ a b c, lt a b → lt b c → lt a c)
    (irrefl : ∀ a, ¬ lt a a)
    (read : A → P → O) (left right first : P)
    (leRead : ∀ i p q b, (before p q ∨ p = q) →
      lt (read i q) b → lt (read i p) b)
    (compare : ∀ p q, before p q ∨ p = q ∨ before q p)
    (leftBound : ∃ b, ∀ i, lt (read i left) b)
    (firstHigh : ∀ b, ∃ i, lt b (read i first))
    (priorBound : ∃ b, ∀ i p, before p first → lt (read i p) b)
    (rightHigh : ∀ b, ∃ i, lt b (read i right))
    (continuous : ∀ i b, lt b (read i right) →
      ∃ p, before p right ∧ lt b (read i p)) :
    before left first ∧ before first right := by
  have bad : ∀ p b, lt p b → lt b p → False :=
    fun p b h k => irrefl p (trans p b p h k)
  constructor
  · obtain ⟨b, bound⟩ := leftBound
    obtain ⟨i, high⟩ := firstHigh b
    rcases compare left first with h | eq | h
    · exact h
    · exact False.elim (bad _ _ high (leRead i _ _ _ (.inr eq.symm) (bound i)))
    · exact False.elim (bad _ _ high (leRead i _ _ _ (.inl h) (bound i)))
  · obtain ⟨b, bound⟩ := priorBound
    obtain ⟨i, high⟩ := rightHigh b
    rcases compare first right with h | eq | h
    · exact h
    · obtain ⟨p, earlier, over⟩ := continuous i b high
      rw [← eq] at earlier
      exact False.elim (bad _ _ over (bound i p earlier))
    · exact False.elim (bad _ _ high (bound i right h))

/-- Successive refinements cannot share one infinite realization. -/
theorem noCommonWitness (lt : O → O → Prop) (wf : WellFounded lt)
    (valid : Nat → A → Prop) (read : Nat → A → O)
    (drop : ∀ n a, valid (n+1) a → lt (read (n+1) a) (read n a)) :
    ¬ ∃ a, ∀ n, valid n a := by
  rintro ⟨a, ha⟩
  have noValue : ∀ p, (∃ n, read n a = p) → False := by
    intro p
    induction p using wf.induction with
    | h p ih =>
      rintro ⟨n, rfl⟩
      exact ih _ (drop n a (ha _)) ⟨n+1, rfl⟩
  exact noValue _ ⟨0, rfl⟩

end Interior

#print axioms skip
#print axioms recordUntil
#print axioms recordUnique
#print axioms compareTails
#print axioms compareRecords
#print axioms earlierIrrefl
#print axioms differentRecords
#print axioms counted
#print axioms countIndependent
#print axioms insideGap
#print axioms noCommonWitness
end FiniteDepth
