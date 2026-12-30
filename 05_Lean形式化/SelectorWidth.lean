import Init
set_option autoImplicit false

/- Round 39. A finite pre-given family of candidate second-side rules
   concentrates on one rule. The first side is the canonical row set
   determined by that rule. No choice function is inferred from separate
   local existence. -/
namespace SelectorWidth
universe u v w
variable {X : Type u} {O : Type v} {I : Type w}

abbrev Family (T : Type _) := (T → Prop) → Prop

structure Proper {T : Type _} (D : Family T) : Prop where
  top : D (fun _ => True)
  mono : ∀ {A B : T → Prop}, D A → (∀ x, A x → B x) → D B
  meet : ∀ {A B : T → Prop}, D A → D B → D (fun x => A x ∧ B x)
  point : ∀ {A : T → Prop}, D A → ∃ x, A x

structure Ultra {T : Type _} (N : Family T) : Prop extends Proper N where
  decide : ∀ A, N A ∨ N (fun x => ¬ A x)
  disjoint : ∀ A, N A → N (fun x => ¬ A x) → False

structure CompleteFor {T : Type _} (N : Family T) (I : Type _) : Prop where
  meet : ∀ P : I → T → Prop, (∀ i, N (P i)) →
    N (fun x => ∀ i, P i x)

def Swap (D : Family X) (N : Family O) : Prop :=
  ∀ R : X → O → Prop, D (fun x => N (R x)) ↔ N (fun a => D (fun x => R x a))

def Normal (lt : O → O → Prop) (N : Family O) : Prop :=
  ∀ (S : O → Prop) (p : O → O), N S → (∀ a, S a → lt (p a) a) →
    ∃ z, N (fun a => S a ∧ p a = z)

def Cofinal (lt : O → O → Prop) (H : O → Prop) : Prop :=
  ∀ l, ∃ z, lt l z ∧ H z

def Pool {T : Type u} (N : Family O) (S : O → Prop) (F : O → T → Prop) (x : T) : Prop :=
  N (fun a => S a ∧ F a x)

def Next (lt : O → O → Prop) (S : O → Prop) (H : O → O → Prop) : Prop :=
  ∀ l, ∃ p : O → O, ∀ a, S a → lt l a →
    lt l (p a) ∧ lt (p a) a ∧ H a (p a)

def Global (lt : O → O → Prop) (D : Family X) (R : X → O → Prop) : Prop :=
  ∃ A H, D A ∧ Cofinal lt H ∧ ∀ x z, A x → H z → R x z

variable {D : Family X} {N : Family O} {lt : O → O → Prop}

theorem concentrateFin (n : Ultra N)
    (k : Nat) (S : O → Prop) (hs : N S) (good : Fin k → O → Prop)
    (cover : ∀ a, S a → ∃ i, good i a) :
    ∃ i, N (fun a => S a ∧ good i a) := by
  induction k generalizing S with
  | zero =>
      obtain ⟨a, sa⟩ := n.toProper.point hs
      obtain ⟨i, gi⟩ := cover a sa
      exact Fin.elim0 i
  | succ k ih =>
      cases n.decide (fun a => S a ∧ good 0 a) with
      | inl h0 => exact ⟨0, h0⟩
      | inr h0 =>
          let S' : O → Prop := fun a => S a ∧ ¬ good 0 a
          have hs' : N S' := n.toProper.mono (n.toProper.meet hs h0) (by
            intro a ha
            exact ⟨ha.1, fun hg => ha.2 ⟨ha.1, hg⟩⟩)
          have cover' : ∀ a, S' a → ∃ i : Fin k, good i.succ a := by
            intro a ha
            obtain ⟨i, hi⟩ := cover a ha.1
            cases i using Fin.cases with
            | zero => exact (ha.2 hi).elim
            | succ j => exact ⟨j, hi⟩
          obtain ⟨i, hi⟩ := ih (good := fun j a => good j.succ a)
            (S := S') (hs := hs') (cover := cover')
          exact ⟨i.succ, n.toProper.mono hi (by
            intro a ha
            exact ⟨ha.1.1, ha.2⟩)⟩

theorem firstSide (d : Proper D) (n : Proper N) (sw : Swap D N)
    (S : O → Prop) (hs : N S) (A : O → X → Prop)
    (ha : ∀ a, S a → D (A a)) :
    D (Pool N S A) := by
  apply (sw (fun x a => S a ∧ A a x)).mpr
  exact n.mono hs (fun a sa => d.mono (ha a sa) (fun _ h => ⟨sa, h⟩))

theorem secondSide (n : Proper N) (norm : Normal lt N) (tail : ∀ l, N (lt l))
    (S : O → Prop) (hs : N S) (H : O → O → Prop) (next : Next lt S H) :
    Cofinal lt (Pool N S H) := by
  intro l
  obtain ⟨p, hp⟩ := next l
  obtain ⟨z, hz⟩ := norm _ p (n.meet hs (tail l))
    (fun a ha => (hp a ha.1 ha.2).2.1)
  obtain ⟨a, ⟨sa, la⟩, eq⟩ := n.point hz
  refine ⟨z, eq ▸ (hp a sa la).1, n.mono hz ?_⟩
  rintro b ⟨⟨sb, lb⟩, eb⟩
  exact ⟨sb, eb ▸ (hp b sb lb).2.2⟩

theorem commonHit (n : Proper N) (R : X → O → Prop) (S : O → Prop)
    (A : O → X → Prop) (H : O → O → Prop)
    (localHit : ∀ a, S a → ∀ x z, A a x → H a z → R x z) :
    ∀ x z, Pool N S A x → Pool N S H z → R x z := by
  intro x z hx hz
  obtain ⟨a, ⟨sa, xa⟩, _, za⟩ := n.point (n.meet hx hz)
  exact localHit a sa x z xa za

theorem candidateGlue (d : Proper D) (n : Ultra N)
    (sw : Swap D N) (norm : Normal lt N) (tail : ∀ l, N (lt l))
    (k : Nat) (R : X → O → Prop) (S : O → Prop) (hs : N S)
    (H : Fin k → O → O → Prop) (P : Fin k → O → O → O)
    (step : ∀ i l a, S a → lt l a →
      lt l (P i l a) ∧ lt (P i l a) a ∧ H i a (P i l a))
    (cover : ∀ a, S a → ∃ i, D (fun x => ∀ z, H i a z → R x z)) :
    Global lt D R := by
  have picked := concentrateFin n k S hs
    (fun i a => D (fun x => ∀ z, H i a z → R x z)) cover
  obtain ⟨i, hi⟩ := picked
  let S' : O → Prop := fun a => S a ∧ D (fun x => ∀ z, H i a z → R x z)
  let H' : O → O → Prop := fun a z => H i a z
  let A' : O → X → Prop := fun a x => ∀ z, H' a z → R x z
  have hs' : N S' := hi
  have ha' : ∀ a, S' a → D (A' a) := by
    intro a ha
    exact ha.2
  have next' : Next lt S' H' := by
    intro l
    refine ⟨fun a => P i l a, ?_⟩
    intro a ha
    exact step i l a ha.1
  refine ⟨Pool N S' A', Pool N S' H', firstSide d n.toProper sw S' hs' A' ha',
    secondSide n.toProper norm tail S' hs' H' next', ?_⟩
  exact commonHit n.toProper R S' A' H' (fun a ha => fun x z hx hz => hx z hz)

theorem noFiniteCover (d : Proper D) (n : Ultra N)
    (sw : Swap D N) (norm : Normal lt N) (tail : ∀ l, N (lt l))
    (k : Nat) (R : X → O → Prop) (S : O → Prop) (hs : N S)
    (H : Fin k → O → O → Prop) (P : Fin k → O → O → O)
    (step : ∀ i l a, S a → lt l a →
      lt l (P i l a) ∧ lt (P i l a) a ∧ H i a (P i l a))
    (bad : ¬ Global lt D R) :
    ¬ (∀ a, S a → ∃ i, D (fun x => ∀ z, H i a z → R x z)) := by
  intro cover
  exact bad (candidateGlue d n sw norm tail k R S hs H P step cover)

#print axioms concentrateFin
#print axioms firstSide
#print axioms secondSide
#print axioms commonHit
#print axioms candidateGlue
#print axioms noFiniteCover
end SelectorWidth
