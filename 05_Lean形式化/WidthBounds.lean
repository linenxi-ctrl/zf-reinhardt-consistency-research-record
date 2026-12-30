import Init
set_option autoImplicit false

/- Round 38. Local enumerations T are already given. The simultaneous
   intersection hypothesis is only for a short initial segment of bits.
   A cutoff function and a choice of first disagreements are explicit. -/
namespace WidthBounds
universe u v w
variable {X : Type u} {O : Type v} {I : Type w}

abbrev Family (T : Type _) := (T → Prop) → Prop
structure Rule {T : Type _} (D : Family T) : Prop where
  mono : ∀ {A B : T → Prop}, D A → (∀ x, A x → B x) → D B
  meet : ∀ {A B : T → Prop}, D A → D B → D (fun x => A x ∧ B x)
  point : ∀ {A : T → Prop}, D A → ∃ x, A x

variable {D : Family X} {N : Family O} {lt : O → O → Prop}

def SameBelow (lt : O → O → Prop) (b : O) (r s : O → Prop) : Prop :=
  ∀ z, lt z b → (r z ↔ s z)

def LimitRows (N : Family O) (T : O → I → O → Prop) (i : I) (z : O) : Prop :=
  N (fun a => T a i z)

def CoverAt (lt : O → O → Prop) (D : Family X) (R : X → O → Prop)
    (T : I → O → Prop) (b : O) : Prop :=
  D (fun x => ∃ i, SameBelow lt b (R x) (T i))

theorem stabilize (n : Rule N) (decides : ∀ A, N A ∨ N (fun a => ¬ A a))
    (disjoint : ∀ A, N (fun a => ¬ A a) → ¬ N A)
    (T : O → I → O → Prop) (i : I) (z : O) :
    N (fun a => T a i z ↔ LimitRows N T i z) := by
  cases decides (fun a => T a i z) with
  | inl h => exact n.mono h (fun _ ha => ⟨fun _ => h, fun _ => ha⟩)
  | inr h => exact n.mono h (fun _ ha =>
      ⟨fun hh => (ha hh).elim, fun hh => (disjoint _ h hh).elim⟩)

theorem limitCover (d : Rule D) (n : Rule N)
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (tails : ∀ b, N (lt b)) (decides : ∀ A, N A ∨ N (fun a => ¬ A a))
    (small : ∀ (b : O) (Q : I → O → O → Prop),
       (∀ i z, lt z b → N (Q i z)) → N (fun a => ∀ i z, lt z b → Q i z a))
    (R : X → O → Prop) (T : O → I → O → Prop)
    (covers : ∀ a, CoverAt lt D R (T a) a) :
    ∀ b, CoverAt lt D R (LimitRows N T) b := by
  intro b
  have disj : ∀ A, N (fun a => ¬ A a) → ¬ N A := by
    intro A h h'
    obtain ⟨_, no, yes⟩ := n.point (n.meet h h')
    exact no yes
  have stab := small b (fun i z a => T a i z ↔ LimitRows N T i z)
    (fun i z _ => stabilize n decides disj T i z)
  obtain ⟨a, past, same⟩ := n.point (n.meet (tails b) stab)
  apply d.mono (covers a)
  rintro x ⟨i, hi⟩
  exact ⟨i, fun z hz => (hi z (trans hz past)).trans (same i z hz)⟩

def Exact (R : X → O → Prop) (L : I → O → Prop) (x : X) : Prop :=
  ∃ i, ∀ z, R x z ↔ L i z

theorem finishCover (d : Rule D)
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (bounded : ∀ p : X → O, ∃ b, D (fun x => lt (p x) b))
    (R : X → O → Prop) (L : I → O → Prop)
    (covers : ∀ b, CoverAt lt D R L b)
    (p : X → O) (casesAt : ∀ x, Exact R L x ∨
      ∀ i, ∃ z, lt z (p x) ∧ ¬ (R x z ↔ L i z)) :
    D (Exact R L) := by
  obtain ⟨b, hb⟩ := bounded p
  apply d.mono (d.meet hb (covers b))
  rintro x ⟨hx, i, agree⟩
  cases casesAt x with
  | inl h => exact h
  | inr h =>
    obtain ⟨z, early, diff⟩ := h i
    exact (diff (agree z (trans early hx))).elim

theorem shortToFull (d : Rule D) (n : Rule N)
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (tails : ∀ b, N (lt b)) (decides : ∀ A, N A ∨ N (fun a => ¬ A a))
    (small : ∀ (b : O) (Q : I → O → O → Prop),
       (∀ i z, lt z b → N (Q i z)) → N (fun a => ∀ i z, lt z b → Q i z a))
    (bounded : ∀ p : X → O, ∃ b, D (fun x => lt (p x) b))
    (R : X → O → Prop) (T : O → I → O → Prop)
    (covers : ∀ a, CoverAt lt D R (T a) a)
    (cut : ∀ L : I → O → Prop, ∃ p : X → O, ∀ x, Exact R L x ∨
      ∀ i, ∃ z, lt z (p x) ∧ ¬ (R x z ↔ L i z)) :
    ∃ L : I → O → Prop, D (Exact R L) := by
  have c := limitCover (lt := lt) d n trans tails decides small R T covers
  obtain ⟨p, hp⟩ := cut (LimitRows N T)
  exact ⟨LimitRows N T, finishCover (lt := lt) d trans bounded R _ c p hp⟩

theorem restrictCover (d : Rule D) (R : X → O → Prop) (L : I → O → Prop)
    (full : D (Exact R L)) : ∀ b, CoverAt lt D R L b := by
  intro b
  apply d.mono full
  rintro _ ⟨i, hi⟩
  exact ⟨i, fun z _ => hi z⟩

theorem monotone (d : Rule D) (trans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (R : X → O → Prop) (T : I → O → Prop) {a b : O}
    (ab : lt a b) (above : CoverAt lt D R T b) : CoverAt lt D R T a := by
  apply d.mono above
  rintro _ ⟨i, hi⟩
  exact ⟨i, fun z hz => hi z (trans hz ab)⟩

/- 'wide H' means that the set of labels H has the minimum cardinality.
   The lower bound is used on D-members restricted to the minimizing A. -/
theorem uniformLabels (d : Rule D) (p : X → I) (wide : Family I)
    (A : X → Prop) (ha : D A)
    (minimum : ∀ B, D B → (∀ x, B x → A x) →
      ∀ H, (∀ x, B x → H (p x)) → wide H) :
    ∀ H, D (fun x => H (p x)) → wide H := by
  intro H hh
  exact minimum _ (d.meet ha hh) (fun _ h => h.1) H (fun _ h => h.2)

/- At a fixed cardinal a, every cardinal in [a, gap) is fixed.
   The projected width w is moved and therefore cannot lie in this interval. -/
theorem gapBound (le : O → O → Prop) (lt : O → O → Prop)
    (split : ∀ x y, le x y ∨ lt y x)
    (card : O → Prop) (i : O → O) (a gap w : O)
    (fixed : ∀ x, card x → le a x → lt x gap → i x = x)
    (cw : card w) (lower : le a w) (moved : i w ≠ w) : le gap w := by
  exact (split gap w).elim (fun h => h) (fun h => (moved (fixed w cw lower h)).elim)

#print axioms stabilize
#print axioms limitCover
#print axioms finishCover
#print axioms shortToFull
#print axioms restrictCover
#print axioms monotone
#print axioms uniformLabels
#print axioms gapBound
end WidthBounds
