import Init
set_option autoImplicit false

/- Abstract logical core of the second-ninth-round escape-coordinate argument.
   This file does not formalize ZF, elementary embeddings, regularity,
   ordinal suprema, or the Reinhardt eventually-dominating theorem.
   Those ingredients appear as explicit hypotheses below. -/
namespace RootEscape

def CofinalAt (X : Nat → Prop) (value : Nat → Nat → Nat) (a : Nat) : Prop :=
  ∀ b, a < b → ∃ k, X k ∧ b < value k a

def PointwiseBound (X : Nat → Prop) (value : Nat → Nat → Nat)
    (bound : Nat → Nat) : Prop :=
  ∀ k, X k → ∀ a, value k a ≤ bound a

def EventuallyLE (f g : Nat → Nat) : Prop :=
  ∃ n, ∀ m, n ≤ m → f m ≤ g m

theorem escapeCoordinate
    (X : Nat → Prop) (value : Nat → Nat → Nat)
    (target : Nat → Nat) (lift : (Nat → Nat) → Nat → Nat)
    (noDominating : ∀ g, ¬ EventuallyLE target (lift g))
    (dominatesFromBound : ∀ g, PointwiseBound X value g →
      EventuallyLE target (lift g)) :
    ∃ a, CofinalAt X value a := by
  apply Classical.byContradiction
  intro noEscape
  have boundAt : ∀ a, ∃ b, ∀ k, X k → value k a ≤ b := by
    intro a
    apply Classical.byContradiction
    intro noBound
    apply noEscape
    refine ⟨a, ?_⟩
    intro b _
    apply Classical.byContradiction
    intro noWitness
    apply noBound
    refine ⟨b, ?_⟩
    intro k hk
    apply Nat.le_of_not_gt
    intro hlt
    apply noWitness
    exact ⟨k, hk, hlt⟩
  let bound : Nat → Nat := fun a => Classical.choose (boundAt a)
  have bound_spec : ∀ a, ∀ k, X k → value k a ≤ bound a := by
    intro a k hk
    exact Classical.choose_spec (boundAt a) k hk
  have pointwise : PointwiseBound X value bound := by
    intro k hk a
    exact bound_spec a k hk
  exact (noDominating bound) (dominatesFromBound bound pointwise)

#print axioms escapeCoordinate

end RootEscape
