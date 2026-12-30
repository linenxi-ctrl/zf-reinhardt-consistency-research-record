import Init
set_option autoImplicit false

/- Round 43. Common point tests, lifting the sum, and the threshold.
   "small" and "large" are parameters. No set-theoretic consistency claim. -/
namespace SeedDisintegration
universe u v w
variable {I : Type u} {X : Type v} {J : Type w}
abbrev Family (T : Type _) := (T → Prop) → Prop

structure Filter {A : Type _} (D : Family A) : Prop where
  mono : ∀ {P Q}, D P → (∀ i, P i → Q i) → D Q
  meet : ∀ {P Q}, D P → D Q → D (fun i => P i ∧ Q i)
  point : ∀ {P}, D P → ∃ i, P i

def Realizes (π : X → I) (D : I → Family X) (i : I) (Y : Family X) : Prop :=
  ∃ x, π x = i ∧ ∀ A, Y A → (A x ↔ D i A)

theorem tests (U : Family X) (d : Filter U) (π : X → I)
    (D : I → Family X) (Y : Family X)
    (agreement : U (fun x => ∀ A, Y A → (A x ↔ D (π x) A))) :
    U (fun x => Realizes π D (π x) Y) :=
  d.mono agreement (fun x h => ⟨x, rfl, h⟩)

theorem impossibleFailures (W : Family I) (w : Filter W) (π : X → I)
    (D : I → Family X) (small : Family X → Prop)
    (test : ∀ Y, small Y → W (fun i => Realizes π D i Y))
    (bad : I → Prop)
    (hit : ∃ Y, small Y ∧ ∀ i, bad i → ∃ B : Family X,
      (∀ A, B A → Y A) ∧ ¬ Realizes π D i B) :
    ¬ W bad := by
  intro hbad
  obtain ⟨Y, hy, covers⟩ := hit
  obtain ⟨i, hi, x, hx, tr⟩ := w.point (w.meet hbad (test Y hy))
  obtain ⟨B, sub, fails⟩ := covers i hi
  exact fails ⟨x, hx, fun A ha => tr A (sub A ha)⟩

theorem completeFromTests (D : Family X) (A : J → X → Prop)
    (member : ∀ j, D (A j))
    (test : ∃ x, (∀ j, A j x ↔ D (A j)) ∧
      ((∀ j, A j x) ↔ D (fun t => ∀ j, A j t))) :
    D (fun t => ∀ j, A j t) := by
  obtain ⟨x, h, last⟩ := test
  exact last.mp (fun j => (h j).mpr (member j))

def SumMeasure (U : Family X) (W : Family I) (D : I → Family X) : Prop :=
  ∀ A, U A ↔ W (fun i => D i A)

theorem boundObstruction (U : Family X) (W : Family I) (D : I → Family X)
    (w : Filter W) (sum : SumMeasure U W D) (lt : J → J → Prop)
    (asym : ∀ i j, lt i j → lt j i → False)
    (u : Filter U) (large : I → Prop) (hl : W large) (p : X → J)
    (unbounded : ∀ i, large i → ∀ z, D i (fun x => lt z (p x)))
    (bounded : ∃ b, U (fun x => lt (p x) b)) : False := by
  obtain ⟨b, hb⟩ := bounded
  have up := (sum (fun x => lt b (p x))).mpr
    (w.mono hl (fun i hi => unbounded i hi b))
  obtain ⟨x, h, k⟩ := u.point (u.meet hb up)
  exact asym _ _ h k

theorem factorTable (U : Family X) (W : Family I) (D : I → Family X)
    (w : Filter W) (d : ∀ i, Filter (D i)) (sum : SumMeasure U W D)
    (π : X → I) (fib : W (fun i => D i (fun x => π x = i)))
    (R : X → J → Prop) (T : I → J → Prop)
    (agree : ∀ i, D i (fun x => ∀ z, R x z ↔ T i z)) :
    U (fun x => ∀ z, R x z ↔ T (π x) z) := by
  apply (sum _).mpr
  apply w.mono fib
  intro i hi
  apply (d i).mono ((d i).meet hi (agree i))
  intro x hx
  rw [hx.1]
  exact hx.2

theorem capacityObstruction (U : Family X) (W : Family I) (D : I → Family X)
    (w : Filter W) (d : ∀ i, Filter (D i)) (sum : SumMeasure U W D)
    (π : X → I) (fib : W (fun i => D i (fun x => π x = i)))
    (bad : I → Prop) (hb : W bad) (p : X → J)
    (varies : ∀ i, bad i → ∀ z, ¬ D i (fun x => p x = z))
    (rep : ∃ h : I → J, U (fun x => p x = h (π x))) : False := by
  obtain ⟨h, hh⟩ := rep
  obtain ⟨i, hi, hf, he⟩ :=
    w.point (w.meet hb (w.meet fib ((sum _).mp hh)))
  apply varies i hi (h i)
  apply (d i).mono ((d i).meet hf he)
  intro x hx
  exact hx.2.trans (congrArg h hx.1)

theorem shortSupport (U : Family X) (π : X → I) (q : I → X)
    (rep : U (fun x => q (π x) = x)) :
    ∃ A, U A ∧ ∀ x y, A x → A y → π x = π y → x = y :=
  ⟨_, rep, fun _ _ hx hy h => hx.symm.trans ((congrArg q h).trans hy)⟩

/- The least missing target is used twice, first on an unbounded
   projection and then on a regressive projection. -/
theorem avoidsSmall (U : Family X) (W : Family I) (D : I → Family X)
    (w : Filter W) (sum : SumMeasure U W D) (F : I → Prop) (hf : W F)
    (p : X → J) (A : J → Prop)
    (avoids : ∀ i, F i → ¬ D i (fun x => A (p x))) :
    ¬ U (fun x => A (p x)) := by
  intro h
  obtain ⟨i, hi, hp⟩ := w.point (w.meet hf ((sum _).mp h))
  exact avoids i hi hp

theorem leastGap (lt : J → J → Prop) (H : J → Prop) (s C t : J)
    (linear : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (trans : ∀ x y z, lt x y → lt y z → lt x z)
    (minimal : ∀ x, lt x s → H x)
    (outside : ¬ H t) (below : lt t C)
    (bound : ∀ x, H x → lt x C → lt x s) :
    lt s C ∧ ∀ x, H x ∧ lt x C ↔ lt x s := by
  have sc : lt s C := by
    rcases linear t s with h | h | h
    · exact False.elim (outside (minimal t h))
    · exact h ▸ below
    · exact trans _ _ _ h below
  exact ⟨sc, fun x => ⟨fun h => bound x h.1 h.2,
    fun h => ⟨minimal x h, trans _ _ _ h sc⟩⟩⟩

theorem noShortCofinality (lt : J → J → Prop) (s : J) (f : I → J)
    (asym : ∀ x y, lt x y → lt y x → False)
    (cofinal : ∀ b, lt b s → ∃ i, lt b (f i))
    (hit : ∃ B : J → Prop, (∀ i, B (f i)) ∧ ∃ b, lt b s ∧ ∀ y, B y → lt y b) :
    False := by
  obtain ⟨B, cover, b, hb, bound⟩ := hit
  obtain ⟨i, hi⟩ := cofinal b hb
  exact asym _ _ hi (bound _ (cover i))

/- Realization for a family of tests, and closure under witness rank.
   The hypotheses restrict membership transfer to the stated predicates. -/
theorem decisionAtSeed (test : I → Prop) (s : X)
    (B : I → X → Prop) (D : Family X)
    (evalAt : ∀ i, test i → (B i s ↔ D (B i)))
    (accessible : (X → Prop) → Prop)
    (code : ∀ Y, accessible Y → ∃ i, test i ∧ B i = Y) :
    ∀ Y, accessible Y → (D Y ↔ Y s) := by
  intro Y h
  obtain ⟨i, ti, rfl⟩ := code Y h
  exact (evalAt i ti).symm

theorem rankWitness (rank : X → J) (small coded : J → Prop)
    (closed : ∀ j, coded j → small j)
    (truth : I → X → Prop)
    (first : ∀ i, (∃ x, truth i x) → ∃ x, truth i x ∧ coded (rank x)) :
    ∀ i, (∃ x, truth i x) → ∃ x, small (rank x) ∧ truth i x := by
  intro i h
  obtain ⟨x, hx, cx⟩ := first i h
  exact ⟨x, closed _ cx, hx⟩

#print axioms decisionAtSeed
#print axioms rankWitness
#print axioms avoidsSmall
#print axioms leastGap
#print axioms noShortCofinality
#print axioms tests
#print axioms impossibleFailures
#print axioms completeFromTests
#print axioms boundObstruction
#print axioms factorTable
#print axioms capacityObstruction
#print axioms shortSupport
end SeedDisintegration
