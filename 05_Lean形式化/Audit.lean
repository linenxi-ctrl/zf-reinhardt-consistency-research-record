import Init
set_option autoImplicit false
namespace Audit

-- A level records membership only for objects visible at that level.
def EmptyInput {A : Type} : A → Prop := fun _ => False
def LocalAtEmpty {A : Type} (visible : Nat → A → Prop)
    (f : (A → Prop) → Bool) : Prop :=
  ∃ n, ∀ x, (∀ a, visible n a → (x a ↔ EmptyInput a)) → f x = f EmptyInput

theorem noContinuousTest {A : Type} (visible : Nat → A → Prop)
    (unseen : ∀ n, ∃ a, ¬ visible n a)
    (f : (A → Prop) → Bool) (spec : ∀ x, f x = true ↔ ∃ a, x a) :
    ¬ LocalAtEmpty visible f := by
  rintro ⟨n, hn⟩
  obtain ⟨a, ha⟩ := unseen n
  have h := hn (fun b => b = a) (by
    intro b hb
    exact ⟨fun e => ha (e ▸ hb), fun h => False.elim h⟩)
  have yes : f EmptyInput = true := h.symm.trans ((spec _).2 ⟨a, rfl⟩)
  obtain ⟨_, bad⟩ := (spec _).1 yes
  exact bad

-- Local tests need a common witness. Even nested nonempty tails can fail.
theorem finiteTests :
    (∀ n : Nat, ∃ t : Nat, ∀ i ≤ n, i ≤ t) ∧
    ¬ (∃ t : Nat, ∀ i : Nat, i ≤ t) := by
  exact ⟨fun n => ⟨n, fun _ h => h⟩, fun ⟨t,h⟩ => Nat.not_succ_le_self t (h (t+1))⟩

#print axioms noContinuousTest
#print axioms finiteTests
end Audit
