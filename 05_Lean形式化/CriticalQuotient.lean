import Init
set_option autoImplicit false

/- Round 46. Choice-free interfaces for the critical-point test.
   The file formalizes only two abstract deductions.
   It does not formalize the class embedding or set-theoretic measures. -/
namespace CriticalQuotient
universe u v

abbrev Family (X : Type u) := (X → Prop) → Prop

structure NormalData {R : Type u} {Theta : Type v}
    (lt : R → R → Prop) (large : Family R) where
  mono : ∀ {A B : R → Prop}, large A → (∀ x, A x → B x) → large B
  nonempty : ∀ {A : R → Prop}, large A → ∃ x, A x
  singletonNot : ∀ x, ¬ large (fun y => y = x)
  completeTheta : ∀ (T : Theta → R → Prop),
    (∀ i, large (T i)) → large (fun x => ∀ i, T i x)
  constant : ∀ {S : R → Prop}, large S → (f : R → R) →
    (∀ x, S x → lt (f x) x) → R
  constantMem : ∀ {S : R → Prop} (hS : large S) (f : R → R)
    (hreg : ∀ x, S x → lt (f x) x),
    large (fun x => S x ∧ f x = constant hS f hreg)

/-- A selector of cofinal sequences has a unique endpoint.
    The uniqueness clause is the only order fact used below. -/
def EndpointUnique {R : Type u} {Theta : Type v}
    (sel : R → Theta → R) : Prop :=
  ∀ x y, (∀ i, sel x i = sel y i) → x = y

/-- If one selector exists on a large set of points, normality and
    Theta-completeness collapse that large set to one point. -/
theorem selectorContradiction {R : Type u} {Theta : Type v}
    {lt : R → R → Prop} {large : Family R}
    (d : NormalData (Theta := Theta) lt large)
    (S : R → Prop) (hS : large S)
    (sel : R → Theta → R)
    (below : ∀ x i, S x → lt (sel x i) x)
    (unique : EndpointUnique sel) : False := by
  let gamma : Theta → R := fun i =>
    d.constant hS (fun x => sel x i) (fun x hx => below x i hx)
  let tests : Theta → R → Prop := fun i x =>
    S x ∧ sel x i = gamma i
  have htests : ∀ i, large (tests i) := by
    intro i
    exact d.constantMem hS (fun x => sel x i) (fun x hx => below x i hx)
  have hmeet : large (fun x => ∀ i, tests i x) :=
    d.completeTheta tests htests
  obtain ⟨x, hx⟩ := d.nonempty hmeet
  have hsingle : ∀ y, (∀ i, tests i y) → y = x := by
    intro y hy
    apply unique y x
    intro i
    exact (hy i).2.trans (hx i).2.symm
  have hpoint : large (fun y => y = x) :=
    d.mono hmeet (fun y hy => hsingle y hy)
  exact d.singletonNot x hpoint

/-- Once a strictly increasing cofinal class sequence has actual
    representatives, a pointwise upper bound leaves the quotient. -/
theorem representativeDiagonal
    {I : Type u} {O : Type v}
    (lt : O → O → Prop) (rep : I → O) (g : O)
    (cofinal : ∀ x, ∃ i, lt x (rep i))
    (above : ∀ i, lt (rep i) g)
    (asym : ∀ x y, lt x y → lt y x → False) : False := by
  obtain ⟨i, hi⟩ := cofinal g
  exact asym g (rep i) hi (above i)

/-- The image of a large set is large under a pushforward.  No
    injectivity of the map is used. -/
theorem imageLarge
    {I : Type u} {K : Type v}
    (W : Family I) (U : Family K) (a : I → K)
    (push : ∀ X : K → Prop, U X ↔ W (fun i => X (a i)))
    (monoW : ∀ {P Q : I → Prop}, W P → (∀ i, P i → Q i) → W Q)
    (I0 : I → Prop) (hI : W I0) :
    U (fun k => ∃ i, I0 i ∧ a i = k) := by
  apply (push (fun k => ∃ i, I0 i ∧ a i = k)).mpr
  apply monoW hI
  intro i hi
  exact ⟨i, hi, rfl⟩

/-- The critical-point seed measure is normal when its normality law is
    supplied.  This is an interface theorem for the paper proof. -/
theorem seedNormalLaw
    {K : Type u} {lt : K → K → Prop} (large : Family K)
    (normalLaw : ∀ {S : K → Prop} (_hS : large S) (f : K → K),
      (∀ x, S x → lt (f x) x) → ∃ c, large (fun x => S x ∧ f x = c)) :
    ∀ {S : K → Prop} (_hS : large S) (f : K → K),
      (∀ x, S x → lt (f x) x) → ∃ c, large (fun x => S x ∧ f x = c) := by
  intro S _hS f hreg
  exact normalLaw _hS f hreg

#print axioms selectorContradiction
#print axioms representativeDiagonal
#print axioms imageLarge
#print axioms seedNormalLaw
end CriticalQuotient