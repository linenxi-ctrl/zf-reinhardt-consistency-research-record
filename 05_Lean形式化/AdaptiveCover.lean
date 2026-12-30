import Init
set_option autoImplicit false

/- Conditional logical checks only. Ordinal heights, elementary embeddings,
   the rank lemma, and existence of the transfinite recursion are external. -/
namespace Adaptive
universe u v w z
variable {O : Type u} {U : Type v}

-- The last rank is forced to move by the least critical point.
theorem lastMoves (n : Nat) (r : O → O) (act : U → U)
    (D : Nat → U) (rank : U → O) (c : O)
    (protect : ∀ i, r (rank (D i)) = rank (D i) → act (D i) = D i)
    (readBack : ∀ i, i < n → r (rank (D i)) = rank (D i))
    (leastFixed : (∀ i, i ≤ n → act (D i) = D i) → r c = c)
    (moves : r c ≠ c) : r (rank (D n)) ≠ rank (D n) := by
  intro last
  apply moves
  apply leastFixed
  intro i hi
  apply protect
  rcases Nat.eq_or_lt_of_le hi with eq | lt
  · exact eq.symm ▸ last
  · exact readBack i lt

-- Projecting a later ultrafilter repeatedly recovers the earlier ones.
theorem propagate (n : Nat) (r : O → O) (act : U → U)
    (D : Nat → U) (rank : U → O) (proj : U → U)
    (links : ∀ i, proj (D (i+1)) = D i)
    (comm : ∀ d, act (proj d) = proj (act d))
    (rankComm : ∀ d, r (rank d) = rank (act d))
    (protect : ∀ d, r (rank d) = rank d → act d = d)
    (moves : r (rank (D n)) ≠ rank (D n)) :
    ∀ m, n ≤ m → r (rank (D m)) ≠ rank (D m) := by
  intro m h
  induction h with
  | refl => exact moves
  | @step i _ ih =>
    intro fixed
    have hd := protect (D (i+1)) fixed
    apply ih
    rw [rankComm, ← links i, comm, hd]

-- An arbitrary low input need not be fixed. Encode the output instead
-- by its slice number and its position in that slice.
theorem noCover {I : Type w} {X : Type z} (target : O)
    (predict : X → O → Prop) (atPos : I → I → O → Prop)
    (index : ∀ x a, predict x a → ∃ i b, atPos i b a)
    (unique : ∀ i b a a', atPos i b a → atPos i b a' → a = a')
    (move : ∀ i b, ∃ p : O → O,
       p target ≠ target ∧ ∀ a, atPos i b a → atPos i b (p a)) :
    ∀ x, ¬ predict x target := by
  intro x predicted
  obtain ⟨i, b, h⟩ := index x target predicted
  obtain ⟨p, moved, keep⟩ := move i b
  exact moved (unique i b _ _ (keep target h) h)

-- X indexes actual infinite sequences, P indexes complete finite histories.
-- Stages may be any ordinal interval. No choice of a branch through a tree.
structure Pruning (X : Type u) (P : Type v) (S : Type w) (A : Type z) where
  hist : X → Nat → P
  value : X → Nat → A
  live : S → X → Prop
  before : S → S → Prop
  thin : P → (A → Prop) → Prop
  terminal : S

namespace Pruning
variable {X : Type u} {P : Type v} {S : Type w} {A : Type z}
variable (T : Pruning X P S A)

def nextSet (s : S) (p : P) (a : A) : Prop :=
  ∃ x n, T.live s x ∧ T.hist x n = p ∧ T.value x n = a

def fires (s : S) (p : P) : Prop :=
  (∃ a, T.nextSet s p a) ∧ T.thin p (T.nextSet s p)

def rule (p : P) (a : A) : Prop :=
  ∃ s, T.fires s p ∧ (∀ t, T.before t s → ¬ T.fires t p) ∧ T.nextSet s p a

-- In the paper the first effective covering code enumerates this relation.
theorem recorded (x : X) (s : S) (n : Nat)
    (alive : T.live s x)
    (noEarlier : ∀ t, T.before t s → ∀ i, ¬ T.fires t (T.hist x i))
    (narrow : T.thin (T.hist x n) (T.nextSet s (T.hist x n))) :
    T.rule (T.hist x n) (T.value x n) := by
  have seen : T.nextSet s (T.hist x n) (T.value x n) := ⟨x,n,alive,rfl,rfl⟩
  exact ⟨s, ⟨⟨_,seen⟩,narrow⟩, fun t h => noEarlier t h n, seen⟩

theorem survivors
    (history : ∀ s x, T.live s x → ∀ t, T.before t s → ∀ i, ¬ T.fires t (T.hist x i))
    (removed : ∀ x, ¬ T.live T.terminal x →
      ∃ s n, T.live s x ∧ T.thin (T.hist x n) (T.nextSet s (T.hist x n)))
    (stable : ∀ x, T.live T.terminal x → ∀ n, ¬ T.fires T.terminal (T.hist x n))
    (escape : ∃ x, ∀ n, ¬ T.rule (T.hist x n) (T.value x n)) :
    (∃ x, T.live T.terminal x) ∧
    (∀ x, T.live T.terminal x → ∀ n,
      ¬ T.thin (T.hist x n) (T.nextSet T.terminal (T.hist x n))) := by
  constructor
  · obtain ⟨x,hx⟩ := escape
    refine ⟨x, Classical.byContradiction ?_⟩
    intro dead
    obtain ⟨s,n,alive,narrow⟩ := removed x dead
    exact hx n (T.recorded x s n alive (history s x alive) narrow)
  · intro x alive n narrow
    exact stable x alive n ⟨⟨_,x,n,alive,rfl,rfl⟩,narrow⟩

end Pruning

theorem notRealized {X : Type v} (value : X → Nat → O) (b : Nat → O)
    (finite : ∀ n, ∃ x, ∀ i, i < n → value x i = b i)
    (avoid : ∀ x, ∃ n, ∀ i, n ≤ i → ∀ j, value x i ≠ b j) :
    (∀ n, ∃ x, ∀ i, i < n → value x i = b i) ∧
    ¬ (∃ x, ∀ i, value x i = b i) := by
  refine ⟨finite, ?_⟩
  rintro ⟨x,h⟩
  obtain ⟨n,hn⟩ := avoid x
  exact hn n (Nat.le_refl n) n (h n)

-- Function recovery. push D f is the image ultrafilter; no choices of
-- quotient representatives are made. The fixed-point property is the
-- separate colouring argument of Projection.md.
def push {I : Type u} (D : (I → Prop) → Prop) (f : I → I) :
    (I → Prop) → Prop := fun A => D (fun i => A (f i))

theorem rightInverse {I : Type u} (D W : (I → Prop) → Prop) (l g : I → I)
    (projection : push W l = D) (recover : push D g = W)
    (colour : ∀ f : I → I, push W f = W → W (fun i => f i = i)) :
    W (fun i => g (l i) = i) := by
  apply colour (fun i => g (l i))
  change push (push W l) g = W
  rw [projection, recover]

theorem recoveryUnique {I : Type u} (D W : (I → Prop) → Prop) (l g f : I → I)
    (projection : push W l = D) (hg : push D g = W) (hf : push D f = W)
    (colour : ∀ a : I → I, push W a = W → W (fun i => a i = i))
    (combine : ∀ A B C : I → Prop, W A → W B →
      (∀ i, A i → B i → C i) → W C) :
    D (fun i => g i = f i) := by
  have left := rightInverse D W l g projection hg colour
  have right := rightInverse D W l f projection hf colour
  rw [← projection]
  exact combine _ _ (fun i => g (l i) = f (l i)) left right
    (fun _ a b => a.trans b.symm)

#print axioms rightInverse
#print axioms recoveryUnique
#print axioms lastMoves
#print axioms propagate
#print axioms noCover
#print axioms Pruning.recorded
#print axioms Pruning.survivors
#print axioms notRealized
end Adaptive


