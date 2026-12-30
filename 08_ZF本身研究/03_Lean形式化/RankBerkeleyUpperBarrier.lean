import Init
set_option autoImplicit false
namespace ZFBarrier

/-- Abstract quantifier shape of the current rank-Berkeley lower bound. -/
def LowerCofinal (R : α → α → Prop) (b : α) (P : α → Prop) :=
  ∀ a, R a b → ∃ k, R a k ∧ R k b ∧ P k

def UpperWitness (R : α → α → Prop) (b : α) (P : α → Prop) :=
  ∃ k, R b k ∧ P k

/-- The lower-cofinal statement alone has no upper consequence.  This is a
    genuine quantifier counterexample, so an upper-closure lemma needs a new
    hypothesis beyond the current `RankBerkeley` fields. -/
theorem lower_cofinal_does_not_imply_upper :
    ¬ (∀ {α : Type} (R : α → α → Prop) (b : α) (P : α → Prop),
      LowerCofinal R b P → UpperWitness R b P) := by
  intro h
  let R : Bool → Bool → Prop := fun a c => a = false ∧ c = false ∨ a = false ∧ c = true
  let P : Bool → Prop := fun a => a = false
  have low : LowerCofinal R true P := by
    intro a ha
    rcases ha with ⟨ha0, hc0⟩ | ⟨ha0, hc1⟩
    · exact ⟨false, Or.inl ⟨ha0, rfl⟩, Or.inr ⟨ha0, rfl⟩, rfl⟩
    · exact ⟨false, Or.inl ⟨ha0, rfl⟩, Or.inr ⟨ha0, rfl⟩, rfl⟩
  obtain ⟨k, hk, pk⟩ := h R true P low
  rcases hk with ⟨hb, _⟩ | ⟨hb, _⟩ <;> simp at hb

#print axioms lower_cofinal_does_not_imply_upper
#check lower_cofinal_does_not_imply_upper
end ZFBarrier
