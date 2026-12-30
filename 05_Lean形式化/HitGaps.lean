import Init
set_option autoImplicit false

/- Logical implications only.  The embedding lift, rank bounds, and
   definability of the tables are external hypotheses. -/
namespace HitGaps
universe u v
variable {X : Type u} {P : Type v}

-- Fixing the two marginal ranks fixes the projected answer.
theorem push (F : P → X → Prop) (b x y joint : X)
    (pairFix : ∀ p, F p b → F p x → F p joint)
    (projection : ∀ p, F p joint → F p y) :
    ∀ p, F p b → F p x → F p y :=
  fun p hb hx => projection p (pairFix p hb hx)

-- The finite-set obstruction is used at {t, step t}, without assuming
-- that fixing step t would suffice to fix t.
theorem escapeCone (F : P → X → Prop) (step : X → X) (b t : X)
    (onCone : ∀ p, F p t → F p b)
    (obstruction : ∃ p, F p t ∧ F p (step t) ∧ ¬ F p (step (step t)))
    (hit : Prop)
    (lift : hit → ∀ p, F p b → F p (step t) → F p (step (step t))) :
    ¬ hit := by
  obtain ⟨p, ht, hs, hn⟩ := obstruction
  exact fun h => hn (lift h p (onCone p ht) hs)

theorem notCofinal (le : X → X → Prop)
    (trans : ∀ x y z, le x y → le y z → le x z)
    (a b : X) (upper : ∃ s, le a s ∧ le b s)
    (hit : X → Prop) (miss : ∀ t, le b t → ¬ hit t) :
    ¬ ∀ s, le a s → ∃ t, le s t ∧ hit t := by
  intro cofinal
  obtain ⟨s, ha, hb⟩ := upper
  obtain ⟨t, hst, yes⟩ := cofinal s ha
  exact miss t (trans b s t hb hst) yes

theorem propagate (hit : Nat → Prop) (ctrl : Nat → X → Prop)
    (b : X) (step : X → X)
    (first : ∀ n, hit n → ctrl (n+1) b)
    (next : ∀ n x, ctrl n x → ctrl (n+1) (step x))
    (orb : Nat → X) (start : orb 0 = b)
    (rec : ∀ j, orb (j+1) = step (orb j)) :
    ∀ n j, hit n → ctrl (n+1+j) (orb j) := by
  intro n j h
  induction j with
  | zero => rw [start]; exact first n h
  | succ j ih => rw [rec]; exact next _ _ ih

-- No finite family of extra ranks supplies all transitions on a tail.
theorem jointMiss (ctrl : Nat → Nat → Prop)
    (inside : Nat → Nat → Nat → Prop)
    (start : ∀ k N, inside k N N)
    (extend : ∀ k N n j, j < k → inside k N n → ctrl n j → inside k N (n+1))
    (escape : ∀ k N, ∃ m, N ≤ m ∧ ¬ inside k N m) :
    ∀ k N, ¬ ∀ m, N ≤ m → ∃ j, j < k ∧ ctrl m j := by
  intro k N h
  obtain ⟨m,hm,out⟩ := escape k N
  apply out
  clear out
  induction hm with
  | refl => exact start k N
  | @step n hn ih =>
    obtain ⟨j,hj,hc⟩ := h n hn
    exact extend k N n j hj ih hc

-- The witness for an arbitrarily late miss can be supplied by the
-- ordinal escape theorem; classical logic is not needed here.
theorem gap (hit : Nat → Prop) (ctrl : Nat → Nat → Prop)
    (shift : ∀ n j, hit n → ctrl (n+1+j) j)
    (miss : ∀ k N, ∃ m, N ≤ m ∧ ∀ j, j < k → ¬ ctrl m j) :
    ∀ k N, ∃ a, N ≤ a ∧ ∀ n, a ≤ n → n < a+k → ¬ hit n := by
  intro k N
  obtain ⟨m, hm, out⟩ := miss k (N+k)
  refine ⟨m-k, by omega, ?_⟩
  intro n hlo hhi yes
  have h := shift n (m-(n+1)) yes
  rw [show n+1+(m-(n+1)) = m by omega] at h
  exact out _ (by omega) h

theorem replay (predicts : Nat → Nat → Prop)
    (hit : Nat → Prop)
    (simulate : ∀ i n m, i ≤ n → n ≤ m → predicts i m → hit n)
    (n : Nat) (miss : ¬ hit n) :
    ∀ i m, i ≤ n → n ≤ m → ¬ predicts i m :=
  fun i m hi hm h => miss (simulate i n m hi hm h)

-- Integer lags compose by addition. A reverse lag bounds the hit time.
theorem boundHit (lag : X → X → Int → Prop)
    (compose : ∀ a b c i j, lag a b i → lag b c j → lag a c (i+j))
    (diag : ∀ a i, lag a a i → i ≤ 0)
    (a b : X) (r : Nat) (reverse : lag b a (-(r : Int)))
    (hit : Nat → Prop) (forward : ∀ n, hit n → lag a b ((n : Int)+2)) :
    ∀ n, hit n → n+2 ≤ r := by
  intro n h
  have hh := diag a _ (compose a b a _ _ (forward n h) reverse)
  omega

-- Composing infinitely many possible gains never admits a reverse edge.
theorem noReverse (lag : X → X → Int → Prop)
    (compose : ∀ a b c i j, lag a b i → lag b c j → lag a c (i+j))
    (diag : ∀ a i, lag a a i → i ≤ 0)
    (a b : X) (unbounded : ∀ k : Int, ∃ j, k ≤ j ∧ lag a b j) :
    ∀ i, ¬ lag b a i := by
  intro i h
  obtain ⟨j,hj,hf⟩ := unbounded (1-i)
  have hh := diag a _ (compose a b a j i hf h)
  omega

-- Derive the actual interval conclusion from the forward recurrence.
-- Decidability is passed explicitly for the finite test at each time.
theorem consecutive (hit : Nat → Prop) (ctrl : Nat → X → Prop)
    (orb : Nat → X) (step : X → X)
    (first : ∀ n, hit n → ctrl (n+1) (orb 0))
    (next : ∀ n x, ctrl n x → ctrl (n+1) (step x))
    (rec : ∀ i, orb (i+1) = step (orb i))
    (inside : Nat → Nat → Nat → Prop)
    (base : ∀ k a, inside k a a)
    (extend : ∀ k a n j, j < k → inside k a n → ctrl n (orb j) → inside k a (n+1))
    (escape : ∀ k a, ∃ m, a ≤ m ∧ ¬ inside k a m)
    (dec : ∀ k m, Decidable (∃ j, j < k ∧ ctrl m (orb j))) :
    ∀ k N, ∃ a, N ≤ a ∧ ∀ n, a ≤ n → n < a+k → ¬ hit n := by
  apply gap hit (fun m j => ctrl m (orb j))
    (propagate hit ctrl (orb 0) step first next orb rfl rec)
  intro k a
  obtain ⟨m,hm,out⟩ := escape k a
  have aux : ∀ i, a ≤ i → inside k a i ∨
      ∃ n, a ≤ n ∧ ∀ j, j < k → ¬ ctrl n (orb j) := by
    intro i hi
    induction hi with
    | refl => exact .inl (base k a)
    | @step n hn ih =>
      cases ih with
      | inr miss => exact .inr miss
      | inl h =>
        cases dec k n with
        | isTrue ok =>
          obtain ⟨j,hj,yes⟩ := ok
          exact .inl (extend k a n j hj h yes)
        | isFalse no =>
          exact .inr ⟨n,hn,fun j hj yes => no ⟨j,hj,yes⟩⟩
  exact (aux m hm).resolve_left out

end HitGaps

#print axioms HitGaps.push
#print axioms HitGaps.escapeCone
#print axioms HitGaps.notCofinal
#print axioms HitGaps.propagate
#print axioms HitGaps.jointMiss
#print axioms HitGaps.gap
#print axioms HitGaps.replay
#print axioms HitGaps.boundHit
#print axioms HitGaps.noReverse
#print axioms HitGaps.consecutive
