import Init
set_option autoImplicit false

/- Conditional order arguments. No model of ZF, HOD, rank, or embeddings. -/
namespace RegularGaps
universe u v
variable {O : Type u} {X : Type v}

inductive Path (step : X → X → Prop) : X → X → Prop where
  | nil (x : X) : Path step x x
  | cons {x y z : X} : step x y → Path step y z → Path step x z

theorem appendPath {step : X → X → Prop} {x y z : X}
    (a : Path step x y) (b : Path step y z) : Path step x z := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact Path.cons h (ih b)

-- In a singular gap, first generate the index, then the remaining value.
-- Both calls have a smaller ordinal bound.
theorem finiteDecomposition (lt : O → O → Prop) (wf : WellFounded lt)
    (task : O → X → X → Prop) (step : X → X → Prop)
    (split : ∀ b x y, task b x y →
       x = y ∨ step x y ∨
       ∃ k m, lt k b ∧ task k x m ∧
         (m = y ∨ ∃ v, lt v b ∧ task v m y)) :
    ∀ b x y, task b x y → Path step x y := by
  intro b
  induction b using wf.induction with
  | h b ih =>
    intro x y t
    rcases split b x y t with e | h | ⟨k,m,lk,t1,t2⟩
    · subst y
      exact Path.nil x
    · exact Path.cons h (Path.nil y)
    · have left := ih k lk x m t1
      rcases t2 with e | ⟨v,lv,t3⟩
      · subst y
        exact left
      · exact appendPath left (ih v lv m y t3)

theorem missingIndex (M : O → Prop) (f : O → O) (i : O)
    (closed : ∀ j, M j → M (f j)) (missing : ¬M (f i)) : ¬ M i :=
  fun hi => missing (closed i hi)

theorem noSmallCofinality (M : O → Prop) (f : O → O) (lt : O → O → Prop)
    (g k y : O) (gap : ∀ z, lt z g → ¬lt z y → ¬M z)
    (cofinal : ∃ i, lt i k ∧ lt (f i) g ∧ ¬lt (f i) y)
    (closed : ∀ i, lt i k → M i → M (f i)) : ¬∀ i, lt i k → M i := by
  intro all
  obtain ⟨i,hi,hg,hy⟩ := cofinal
  exact gap _ hg hy (closed i hi (all i hi))

theorem tailMiss (M : O → Prop) (w : Nat → O) (n : Nat)
    (read : ∀ m, n ≤ m → M (w m) → M (w n))
    (miss : ¬M (w n)) : ∀ m, n ≤ m → ¬M (w m) :=
  fun m h hm => miss (read m h hm)

theorem stableCeiling (lt : O → O → Prop) (g : Nat → O)
    (k : Nat) (down : ∀ n, k ≤ n → g (n+1) = g n ∨ lt (g (n+1)) (g n))
    (least : ∃ m, k ≤ m ∧ ∀ i, k ≤ i → ¬lt (g i) (g m)) :
    ∃ m, k ≤ m ∧ ∀ i, m ≤ i → g i = g m := by
  obtain ⟨m,hm,minimal⟩ := least
  refine ⟨m,hm,?_⟩
  intro i hi
  induction hi with
  | refl => rfl
  | @step j hj ih =>
    have kj := Nat.le_trans hm hj
    rcases down j kj with he | hl
    · exact he.trans ih
    · rw [ih] at hl
      exact False.elim (minimal _ (Nat.le.step kj) hl)

theorem cutInterlace (lt : O → O → Prop) (M N : O → Prop)
    (b next i k : O) (inside : lt i k) (included : N i)
    (noHigher : ∀ j, M j → lt j k → lt j i)
    (sup : (∀ j, M j → lt j k → lt j i) → ¬lt i b)
    (limit : ∀ j, N j → lt j k → lt j next) :
    ¬lt i b ∧ lt i next :=
  ⟨sup noHigher,limit i included inside⟩

theorem sameBlock (M : O → Prop) (pack : O → O → O) (a i : O)
    (known : M a) (closed : ∀ x y, M x → M y → M (pack x y))
    (fresh : ¬M (pack a i)) : ¬M i :=
  fun hi => fresh (closed a i known hi)

-- A club point between the old and new cuts for each selected index.
theorem clubCofinal (lt : O → O → Prop)
    (trans : ∀ x y z, lt x y → lt y z → lt x z)
    (a d : Nat → O) (good : Nat → Prop) (K : O → Prop) (limit : O)
    (often : ∀ i, ∃ n, i ≤ n ∧ good n)
    (cof : ∀ x, lt x limit → ∃ i, ∀ n, i ≤ n → lt x (a n))
    (between : ∀ n, good n → lt (a n) (d n) ∧ K (d n) ∧ lt (d n) (a (n+1)))
    (upper : ∀ x n, lt x (a n) → lt x limit) :
    ∀ x, lt x limit → ∃ y, K y ∧ lt x y ∧ lt y limit := by
  intro x hx
  obtain ⟨i,hi⟩ := cof x hx
  obtain ⟨n,hn,gn⟩ := often i
  obtain ⟨ad,mem,da⟩ := between n gn
  exact ⟨d n,mem,trans _ _ _ (hi n hn) ad,upper _ _ da⟩

theorem clubPrediction (lt : O → O → Prop) (K : O → Prop) (limit : O)
    (hit : Nat → Prop)
    (missImplies : (∀ n, ¬hit n) → ∀ x, lt x limit → ∃ y, K y ∧ lt x y ∧ lt y limit)
    (closed : (∀ x, lt x limit → ∃ y, K y ∧ lt x y ∧ lt y limit) → K limit)
    (avoids : ¬K limit) : ¬(∀ n, ¬hit n) :=
  fun missed => avoids (closed (missImplies missed))

#print axioms appendPath
#print axioms finiteDecomposition
#print axioms missingIndex
#print axioms noSmallCofinality
#print axioms tailMiss
#print axioms stableCeiling
#print axioms cutInterlace
#print axioms sameBlock
#print axioms clubCofinal
#print axioms clubPrediction
end RegularGaps
