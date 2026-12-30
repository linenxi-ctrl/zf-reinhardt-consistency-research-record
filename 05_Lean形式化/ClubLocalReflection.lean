import Init
set_option autoImplicit false

/- Round 41. The colouring, reflection and pointwise closure arguments.
   Club, stationarity and measure existence are explicit hypotheses. -/
namespace ClubLocalReflection
universe u v w
variable {X : Type u} {O : Type v} {I : Type w}

abbrev Family (T : Type _) := (T → Prop) → Prop

theorem sameColour (U : Family X) (R : X → O → Prop) (A : X → Prop)
    (π : X → I) (row : I → O → Prop) (H : O → Prop) (b : I → Prop)
    (rep : ∀ x, A x → ∀ z, R x z ↔ row (π x) z)
    (same : ∀ z, H z → ∀ i, b i ↔ row i z)
    (large : U (fun x => A x ∧ b (π x))) :
    ∃ D, U D ∧ ∀ x, D x → ∀ z, H z → R x z := by
  refine ⟨_, large, ?_⟩
  intro x hx z hz
  exact (rep x hx.1 z).mpr ((same z hz (π x)).mp hx.2)

theorem reflectionConflict (bad good : O → Prop) (high : O → Prop)
    (clubAt : O → Family O)
    (disjoint : ∀ x, bad x → good x → False)
    (reflectBad : ∃ b, high b ∧ ∀ K, clubAt b K → ∃ x, K x ∧ bad x)
    (highGood : ∀ b, high b → good b)
    (descend : ∀ b, high b → good b → ∃ K, clubAt b K ∧ ∀ x, K x → good x) :
    False := by
  obtain ⟨b, hb, meet⟩ := reflectBad
  obtain ⟨K, hK, sub⟩ := descend b hb (highGood b hb)
  obtain ⟨x, hx, hbad⟩ := meet K hK
  exact disjoint x hbad (sub x hx)

theorem positionStability (N : Family O) (B : O → Prop) (read : O → I → X)
    (v : I → X) (mem : ∀ i, N (fun a => read a i = v i))
    (hb : N B)
    (meet : ∀ P : I → O → Prop, N B → (∀ i, N (P i)) →
      N (fun a => B a ∧ ∀ i, P i a))
    (mono : ∀ P Q : O → Prop, N P → (∀ a, P a → Q a) → N Q)
    (below : X → Prop) (bound : ∀ i, below (v i)) :
    N (fun a => B a ∧ ∀ i, below (read a i)) := by
  apply mono _ _ (meet (fun i a => read a i = v i) hb mem)
  intro a h
  exact ⟨h.1, fun i => (h.2 i).symm ▸ bound i⟩

theorem candidateClosed (lt : O → O → Prop) (B H : O → Prop) (f : O → O)
    (z : O) (acc : ∀ x, lt x z → ∃ l, B l ∧ lt x l ∧ lt l z)
    (bound : ∀ l, B l → lt l z → lt (f l) z)
    (next : ∀ l, B l → lt l z → ∃ y, H y ∧ lt l y ∧ lt y (f l))
    (trans : ∀ a b c, lt a b → lt b c → lt a c)
    (closed : (∀ x, lt x z → ∃ y, H y ∧ lt x y ∧ lt y z) → H z) : H z := by
  apply closed
  intro x hx
  obtain ⟨l, hl, xl, lz⟩ := acc x hx
  obtain ⟨y, hy, ly, yf⟩ := next l hl lz
  exact ⟨y, hy, trans x l y xl ly, trans y (f l) z yf (bound l hl lz)⟩

theorem globalInclusion (lt : O → O → Prop) (j : O → O)
    (E D : O → Prop) (J : (O → Prop) → O → Prop)
    (cof : ∀ z, ∃ b, lt z (j b))
    (cut : ∀ z b, J E z → lt z (j b) → J (fun x => E x ∧ lt x b) z)
    (mono : ∀ A B, (∀ x, A x → B x) → ∀ y, J A y → J B y)
    (witness : ∀ b, ∃ L : Family O, (∃ H, L H) ∧ ∀ H, L H →
      (∀ x, E x → lt x b → H x) ∧ ∀ y, J H y → D y) :
    ∀ z, J E z → D z := by
  intro z hz
  obtain ⟨b, hb⟩ := cof z
  obtain ⟨L, ⟨H, hH⟩, prop⟩ := witness b
  obtain ⟨sub, incl⟩ := prop H hH
  exact incl z (mono _ H (fun x hx => sub x hx.1 hx.2) z (cut z b hz hb))

#print axioms sameColour
#print axioms reflectionConflict
#print axioms positionStability
#print axioms candidateClosed
#print axioms globalInclusion
end ClubLocalReflection
