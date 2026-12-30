import Init
set_option autoImplicit false

/- Round 38. All local witnesses, including the regressive maps
   realizing next points, are given. No selection principle is inferred
   from the separate existence of local rectangles. -/
namespace LocalRectangles
universe u v
variable {X : Type u} {O : Type v}

abbrev Family (T : Type _) := (T → Prop) → Prop
structure Proper {T : Type _} (D : Family T) : Prop where
  top : D (fun _ => True)
  mono : ∀ {A B : T → Prop}, D A → (∀ x, A x → B x) → D B
  meet : ∀ {A B : T → Prop}, D A → D B → D (fun x => A x ∧ B x)
  point : ∀ {A : T → Prop}, D A → ∃ x, A x

variable {D : Family X} {N : Family O} {lt : O → O → Prop}

def Swap (D : Family X) (N : Family O) : Prop :=
  ∀ R : X → O → Prop, D (fun x => N (R x)) ↔ N (fun a => D (fun x => R x a))

def Normal (lt : O → O → Prop) (N : Family O) : Prop :=
  ∀ (S : O → Prop) (p : O → O), N S → (∀ a, S a → lt (p a) a) →
    ∃ z, N (fun a => S a ∧ p a = z)

def Pool {T : Type _} (N : Family O) (S : O → Prop) (F : O → T → Prop) (x : T) : Prop :=
  N (fun a => S a ∧ F a x)

def Cofinal (lt : O → O → Prop) (H : O → Prop) : Prop :=
  ∀ l, ∃ z, lt l z ∧ H z

def Global (lt : O → O → Prop) (D : Family X) (R : X → O → Prop) : Prop :=
  ∃ A H, D A ∧ Cofinal lt H ∧ ∀ x z, A x → H z → R x z

theorem firstSide (d : Proper D) (n : Proper N) (sw : Swap D N) (S : O → Prop)
    (hs : N S) (A : O → X → Prop) (ha : ∀ a, S a → D (A a)) :
    D (Pool N S A) := by
  apply (sw (fun x a => S a ∧ A a x)).mpr
  exact n.mono hs (fun a sa => d.mono (ha a sa) (fun _ h => ⟨sa, h⟩))

theorem commonHit (n : Proper N) (R : X → O → Prop) (S : O → Prop)
    (A : O → X → Prop) (H : O → O → Prop)
    (localHit : ∀ a, S a → ∀ x z, A a x → H a z → R x z) :
    ∀ x z, Pool N S A x → Pool N S H z → R x z := by
  intro x z hx hz
  obtain ⟨a, ⟨sa, xa⟩, _, za⟩ := n.point (n.meet hx hz)
  exact localHit a sa x z xa za

def Next (lt : O → O → Prop) (S : O → Prop) (H : O → O → Prop) : Prop :=
  ∀ l, ∃ p : O → O, ∀ a, S a → lt l a → lt l (p a) ∧ lt (p a) a ∧ H a (p a)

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

theorem glue (d : Proper D) (n : Proper N) (sw : Swap D N)
    (norm : Normal lt N) (tail : ∀ l, N (lt l)) (R : X → O → Prop)
    (S : O → Prop) (hs : N S) (A : O → X → Prop) (H : O → O → Prop)
    (ha : ∀ a, S a → D (A a)) (next : Next lt S H)
    (hit : ∀ a, S a → ∀ x z, A a x → H a z → R x z) :
    Global lt D R :=
  ⟨_, _, firstSide d n sw S hs A ha, secondSide n norm tail S hs H next,
    commonHit n R S A H hit⟩

theorem noSelection (d : Proper D) (n : Proper N) (sw : Swap D N)
    (norm : Normal lt N) (tail : ∀ l, N (lt l)) (R : X → O → Prop)
    (bad : ¬ Global lt D R) (S : O → Prop) (hs : N S) :
    ¬ ∃ H : O → O → Prop, Next lt S H ∧
      ∀ a, S a → D (fun x => ∀ z, H a z → R x z) := by
  rintro ⟨H, next, many⟩
  exact bad (glue d n sw norm tail R S hs (fun a x => ∀ z, H a z → R x z)
    H many next (fun _ _ _ z hx hz => hx z hz))

theorem rowsAtEndpoints (d : Proper D) (sw : Swap D N) (R : X → O → Prop)
    (rows : ∀ x, N (R x)) : N (fun a => D (fun x => R x a)) :=
  (sw R).mp (d.mono d.top (fun x _ => rows x))

/- If [f_a] represents a for each a in S then the function a ↦ [f_a]
   is injective on S. Swapping and constancy in the other order refute it. -/
theorem noDistinctClasses (d : Proper D) (n : Proper N) (sw : Swap D N)
    (two : ∀ B, N B → ∃ a b, B a ∧ B b ∧ a ≠ b)
    (S : O → Prop) (hs : N S) (f : O → X → O) (g : X → O)
    (constant : ∀ x, N (fun a => f a x = g x))
    (separate : ∀ a b, S a → S b → D (fun x => f a x = f b x) → a = b) :
    False := by
  have same := rowsAtEndpoints d sw (fun x a => f a x = g x) constant
  obtain ⟨a, b, ⟨sa, ha⟩, ⟨sb, hb⟩, ne⟩ := two _ (n.meet hs same)
  exact ne (separate a b sa sb (d.mono (d.meet ha hb)
    (fun _ h => h.1.trans h.2.symm)))

theorem fillOutside (d : Proper D) (R P : X → O → Prop)
    (J : X → Prop) (hj : D J) (sub : ∀ x, J x → ∀ z, P x z → R x z)
    (H : O → Prop) (a : D (fun x => ∀ z, H z → P x z)) :
    D (fun x => ∀ z, H z → R x z) :=
  d.mono (d.meet hj a) (fun x h z hz => sub x h.1 z (h.2 z hz))

#print axioms firstSide
#print axioms commonHit
#print axioms secondSide
#print axioms glue
#print axioms noSelection
#print axioms rowsAtEndpoints
#print axioms noDistinctClasses
#print axioms fillOutside
end LocalRectangles
