import Init
set_option autoImplicit false

/- Conditional logic for the trajectory argument.  No formalization of
   elementary embeddings, ultrafilter ranks or HOD is assumed here. -/
namespace TableEscape
universe u v w r
variable {X : Type u} {C : Type v} {P : Type w} {U : Type r}

-- A single decoder reads each coordinate from the fixed parameter.
theorem decodeFix (fx : P → X → Prop) (fc : P → C → Prop)
    (fu : P → U → Prop) (code : X → C) (decode : U → C → X)
    (inside : X → Prop) (step : X → X) (seed : U) (p : P)
    (seedFix : fu p seed)
    (codeFix : ∀ x, inside x → fx p x → fc p (code x))
    (applyFix : ∀ c, fu p seed → fc p c → fx p (decode seed c))
    (correct : ∀ x, inside x → decode seed (code x) = step x) :
    ∀ x, inside x → fx p x → fx p (step x) := by
  intro x hx h
  rw [← correct x hx]
  exact applyFix _ seedFix (codeFix x hx h)

-- The test p is chosen once, before the induction on n.
theorem cannotContain (z : Nat → X) (step : X → X)
    (rec : ∀ n, z (n+1) = step (z n))
    (fx : P → X → Prop) (inside : X → Prop)
    (noTest : ∀ p, ¬ ∀ n, fx p (z n))
    (witness : ∃ p, fx p (z 0) ∧ ∀ x, inside x → fx p x → fx p (step x)) :
    ¬ ∀ n, inside (z n) := by
  rintro allIn
  obtain ⟨p,h0,propagate⟩ := witness
  apply noTest p
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [rec n]
    exact propagate (z n) (allIn n) ih

-- A single missing point excludes all subsequent orbit images, for
-- every starting point, if the table has been closed downwards.
theorem escape (z : Nat → X) (orbit : Nat → X → X)
    (rel : X → X → Prop) (table down : X → Prop)
    (lower : ∀ i n, i ≤ n → ∀ x, rel (z i) (orbit n x))
    (closure : ∀ a b, rel a b → table b → down a)
    (omitted : ∃ i, ¬ down (z i)) :
    ∃ i, ∀ n, i ≤ n → ∀ x, ¬ table (orbit n x) := by
  obtain ⟨i,miss⟩ := omitted
  exact ⟨i,fun n h x hit => miss (closure _ _ (lower i n h x) hit)⟩

theorem noUpper (z : Nat → X) (rel : X → X → Prop)
    (missing : ∀ s, ¬ ∀ n, rel (z n) s) :
    ¬ ∃ s, ∀ n, rel (z n) s := by
  rintro ⟨s,h⟩
  exact missing s h

-- The remaining local-table claim is the equality of two pushforwards.
theorem projected (mem : X → U → Prop) (act : U → U) (pre : U → U)
    (eval : X → X) (s y : X)
    (preimage : ∀ b A, mem b (act (pre A)) ↔ mem (eval b) (act A))
    (atSeed : eval s = y) : ∀ A, mem s (act (pre A)) ↔ mem y (act A) := by
  intro A
  subst y
  exact preimage s A

theorem impossibleTail (z : Nat → X) (reachable : X → Prop)
    (step : X → X → Prop) (closed : ∀ x y, reachable x → step x y → reachable y)
    (n : Nat) (start : reachable (z n))
    (escapes : ∃ m, n ≤ m ∧ ¬ reachable (z m)) :
    ¬ ∀ m, n ≤ m → step (z m) (z (m+1)) := by
  intro hits
  obtain ⟨m,h,miss⟩ := escapes
  apply miss
  clear miss
  induction h with
  | refl => exact start
  | step h ih => exact closed _ _ ih (hits _ h)

end TableEscape

#print axioms TableEscape.decodeFix
#print axioms TableEscape.cannotContain
#print axioms TableEscape.escape
#print axioms TableEscape.noUpper
#print axioms TableEscape.projected
#print axioms TableEscape.impossibleTail
