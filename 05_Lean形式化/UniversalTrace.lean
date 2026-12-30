import Init
set_option autoImplicit false

/- Abstract logic only. No formalization of ZF, reflection, HOD,
   the rank construction, existence of embeddings or of measures. -/
namespace UniversalTrace
universe u v w r
variable {X : Type u} {Y : Type v} {I : Type w} {Z : Type r}

theorem rowCode (a b : I → Y) (ref : X → Y)
    (covered : ∀ i, ∃ x, a i = ref x)
    (same : ∀ i x, a i = ref x ↔ b i = ref x) : a = b := by
  apply funext
  intro i
  obtain ⟨x, hx⟩ := covered i
  exact hx.trans ((same i x).mp hx).symm

theorem jointMatch (p : X → Z) (q : Y → Z)
    (a : X → I → Prop) (b : Y → I → Prop)
    (tables : ∀ d row, (∃ x, p x = d ∧ a x = row) →
        ∃ y, q y = d ∧ b y = row) (x : X) :
    ∃ y, q y = p x ∧ ∀ i, b y i ↔ a x i := by
  obtain ⟨y,h,k⟩ := tables (p x) (a x) ⟨x,rfl,rfl⟩
  exact ⟨y,h,fun i => Iff.of_eq (congrFun k i)⟩

theorem sectionTrace (P Q : (X → Prop) → Prop)
    (family : I → X → Prop) (same : ∀ i, P (family i) ↔ Q (family i))
    (A : X → Prop) (represented : ∃ i, family i = A) : P A ↔ Q A := by
  obtain ⟨i,rfl⟩ := represented
  exact same i

theorem singleDifferenceCode (R : X → Y → I → Prop) (atIndex : Z → I)
    (detect : ∀ x y, x ≠ y →
      ∃ z v, ¬(R x v (atIndex z) ↔ R y v (atIndex z)))
    (x y : X) (split : x = y ∨ x ≠ y) (same : ∀ v z, R x v (atIndex z) ↔ R y v (atIndex z)) :
    x = y := by
  refine split.elim (fun h => h) ?_
  intro h
  obtain ⟨z,v,hn⟩ := detect x y h
  exact False.elim (hn (same v z))

theorem unionOfAnswers (valid : X → Prop) (answer : X → I → Prop)
    (A : I → Prop) (nonempty : ∃ x, valid x)
    (correct : ∀ x, valid x → ∀ i, answer x i ↔ A i) (i : I) :
    (∃ x, valid x ∧ answer x i) ↔ A i := by
  constructor
  · rintro ⟨x,h,k⟩
    exact (correct x h i).mp k
  · intro h
    obtain ⟨x,hx⟩ := nonempty
    exact ⟨x,hx,(correct x hx i).mpr h⟩

def Large (X : Type u) := (X → Prop) → Prop

theorem limitOfCuts (D : Large X) (lt : X → X → Prop)
    (tail : ∀ i, D (fun x => lt i x))
    (up : ∀ a b, D a → (∀ x, a x → b x) → D b)
    (meet : ∀ a b, D a → D b → ∃ x, a x ∧ b x)
    (cut : X → X → Prop) (A : X → Prop)
    (correct : ∀ x i, lt i x → (cut x i ↔ A i)) (i : X) :
    D (fun x => cut x i) ↔ A i := by
  constructor
  · intro h
    obtain ⟨x,hx,k⟩ := meet _ _ (tail i) h
    exact (correct x i hx).mp k
  · intro h
    exact up _ _ (tail i) (fun x hx => (correct x i hx).mpr h)

def bounded (N : Large X) (lt : X → X → Prop) (g : X → X) :=
  ∃ b, N (fun x => lt (g x) b)

def push (D : Large X) (f : X → X) : Large X :=
  fun A => D (fun x => A (f x))

theorem normalize (D : Large X) (lt : X → X → Prop) (f : X → X)
    (minimal : ∀ g, D (fun x => lt (g x) (f x)) → bounded D lt g)
    (g : X → X) (regressive : push D f (fun i => lt (g i) i)) :
    bounded (push D f) lt g :=
  minimal (fun x => g (f x)) regressive

theorem globalBound (N : Large X) (lt : X → X → Prop)
    (hits : ∀ a, N a → ∀ i, ∃ x, a x ∧ lt i x)
    (g : X → X) (mono : ∀ i j b, lt i j → lt (g j) b → lt (g i) b)
    (h : bounded N lt g) : ∃ b, ∀ i, lt (g i) b := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun i => ?_⟩
  obtain ⟨x,hx,k⟩ := hits _ hb i
  exact mono i x b k hx

theorem maximalCost (N : Large X) (lt : X → X → Prop)
    (hits : ∀ a, N a → ∀ i, ∃ x, a x ∧ lt i x)
    (weak : ∀ g, N (fun x => lt (g x) x) → bounded N lt g)
    (g : X → X) (mono : ∀ i j b, lt i j → lt (g j) b → lt (g i) b)
    (split : N (fun x => g x = x) ∨ N (fun x => lt (g x) x))
    (unbounded : ¬∃ b, ∀ i, lt (g i) b) : N (fun x => g x = x) := by
  cases split with
  | inl h => exact h
  | inr h => exact False.elim (unbounded (globalBound N lt hits g mono (weak g h)))

theorem boundedNotMaximal (N : Large X) (lt : X → X → Prop)
    (hits : ∀ a, N a → ∀ i, ∃ x, a x ∧ lt i x)
    (asymm : ∀ x y, lt x y → ¬lt y x)
    (g : X → X) (bound : ∃ b, ∀ i, lt (g i) b) :
    ¬N (fun x => g x = x) := by
  intro h
  obtain ⟨b,hb⟩ := bound
  obtain ⟨x,hx,k⟩ := hits _ h b
  have t := hb x
  rw [hx] at t
  exact asymm b x k t

theorem diagonalSum (P Q : Large X) (A valid : X → Prop)
    (sum : P A ↔ Q valid)
    (opposite : ∀ i, valid i ↔ ¬A i)
    (compl : Q (fun i => ¬A i) ↔ ¬Q A) : P A ↔ ¬Q A := by
  have h : valid = (fun i => ¬A i) := funext (fun i => propext (opposite i))
  rw [h] at sum
  exact sum.trans compl

theorem noTestDiagonal (P Q : Large X) (test : (X → Prop) → Prop)
    (trace : ∀ A, test A → (P A ↔ Q A))
    (A : X → Prop) (diagonal : P A ↔ ¬Q A) : ¬test A := by
  intro h
  have same := trace A h
  have n : ¬Q A := fun q => diagonal.mp (same.mpr q) q
  exact n (same.mp (diagonal.mpr n))

#print axioms rowCode
#print axioms jointMatch
#print axioms sectionTrace
#print axioms singleDifferenceCode
#print axioms unionOfAnswers
#print axioms limitOfCuts
#print axioms normalize
#print axioms globalBound
#print axioms maximalCost
#print axioms boundedNotMaximal
#print axioms diagonalSum
#print axioms noTestDiagonal
end UniversalTrace
