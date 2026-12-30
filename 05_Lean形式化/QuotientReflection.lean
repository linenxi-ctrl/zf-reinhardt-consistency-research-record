import Init
set_option autoImplicit false

/- Round 42. Abstract comparison, restriction of representatives,
   pullback on the fixed rows, and the last disagreement bound.
   No representative function for the sequence of classes is assumed. -/
namespace QuotientReflection
universe u v w t
variable {I : Type u} {X : Type v} {Z : Type w} {Y : Type t}
abbrev Family (T : Type _) := (T → Prop) → Prop

structure Filter {A : Type _} (D : Family A) : Prop where
  mono : ∀ {P Q}, D P → (∀ i, P i → Q i) → D Q
  meet : ∀ {P Q}, D P → D Q → D (fun i => P i ∧ Q i)

theorem fixedRows {L : Type v} (lt : L → L → Prop) (ρ : Family I → L)
    (D D' : Family I) (fixed : I → Prop)
    (irr : ∀ a, lt a a → False) (rankEq : ρ D' = ρ D)
    (split : D' fixed ∨ lt (ρ D) (ρ D'))
    (transfer : D' fixed → ∀ A, D A ↔ D' A) :
    D fixed ∧ ∀ A, D A ↔ D' A := by
  cases split with
  | inl h => exact ⟨(transfer h fixed).mpr h, transfer h⟩
  | inr h => exact False.elim (irr _ (rankEq ▸ h : lt (ρ D) (ρ D)))

def Agree (W : Family I) (domain : Z → Prop) (S T : I → Z → Prop) : Prop :=
  W (fun i => ∀ z, domain z → (S i z ↔ T i z))

theorem pullback (W : Family I) (w : Filter W) (k : I → I) (e : Z → Y)
    (F : W (fun i => k i = i)) (domain : Z → Prop)
    (Q : I → Z → Prop) (lifted T : I → Y → Prop)
    (transport : ∀ i z, domain z → (lifted (k i) (e z) ↔ Q i z))
    (matchRows : W (fun i => ∀ z, domain z → (T i (e z) ↔ lifted i (e z)))) :
    Agree W domain (fun i z => T i (e z)) Q := by
  apply w.mono (w.meet F matchRows)
  intro i h z hz
  have v := transport i z hz
  rw [h.1] at v
  exact (h.2 z hz).trans v

theorem thread {A : Type v} (W : Family I) (w : Filter W) (k : I → I)
    (e : Z → Y) (F : W (fun i => k i = i)) (domain : A → Z → Prop)
    (member : A → (I → Z → Prop) → Prop)
    (closed : ∀ a S Q, member a Q → Agree W (domain a) S Q → member a S)
    (T : I → Y → Prop)
    (localData : ∀ a, ∃ Q, ∃ L : I → Y → Prop, member a Q ∧
      (∀ i z, domain a z → (L (k i) (e z) ↔ Q i z)) ∧
      W (fun i => ∀ z, domain a z → (T i (e z) ↔ L i (e z)))) :
    ∃ S, ∀ a, member a S := by
  refine ⟨fun i z => T i (e z), ?_⟩
  intro a
  obtain ⟨Q, L, hQ, tr, h⟩ := localData a
  exact closed a _ Q hQ (pullback W w k e F _ Q L T tr h)

def Represents (U : Family X) (π : X → I) (B : Z → Prop)
    (R : X → Z → Prop) (Q : I → Z → Prop) : Prop :=
  U (fun a => ∀ z, B z → (R a z ↔ Q (π a) z))

theorem oneClass (U : Family X) (d : Filter U) (π : X → I) (B : Z → Prop)
    (R : X → Z → Prop) (Q S : I → Z → Prop) (hQ : Represents U π B R Q) :
    Represents U π B R S ↔ Agree (fun p => U (fun a => p (π a))) B Q S := by
  constructor
  · intro hS
    exact d.mono (d.meet hQ hS)
      (fun _ h z hz => (h.1 z hz).symm.trans (h.2 z hz))
  · intro h
    exact d.mono (d.meet hQ h) (fun _ v z hz => (v.1 z hz).trans (v.2 z hz))

theorem firstDifference (U : Family X) (d : Filter U) (π : X → I)
    (lt : Z → Z → Prop) (R : X → Z → Prop) (T : I → Z → Prop) (p : X → Z)
    (detect : ∀ a, (R a (p a) ↔ T (π a) (p a)) → ∀ z, R a z ↔ T (π a) z)
    (bounded : ∃ b, U (fun a => lt (p a) b))
    (cuts : ∀ b, Represents U π (fun z => lt z b) R T) :
    U (fun a => ∀ z, R a z ↔ T (π a) z) := by
  obtain ⟨b, hb⟩ := bounded
  exact d.mono (d.meet hb (cuts b)) (fun a h => detect a (h.2 (p a) h.1))

theorem rectangle (U : Family X) (d : Filter U) (π : X → I)
    (R : X → Z → Prop) (T : I → Z → Prop) (common : (Z → Prop) → Prop)
    (rep : U (fun a => ∀ z, R a z ↔ T (π a) z))
    (meetRows : common (fun z => ∀ i, T i z)) :
    ∃ E, common E ∧ U (fun a => ∀ z, E z → R a z) := by
  exact ⟨_, meetRows, d.mono rep (fun a h z hz => (h z).mpr (hz (π a)))⟩

#print axioms fixedRows
#print axioms pullback
#print axioms thread
#print axioms oneClass
#print axioms firstDifference
#print axioms rectangle
end QuotientReflection
