import Init
set_option autoImplicit false

namespace Bk.Seed49

def StrictEmbedding (n : Nat) (f : Fin (n+1) → Fin (n+1)) : Prop :=
  ∀ ⦃i j : Fin (n+1)⦄, i.val < j.val → (f i).val < (f j).val

/-- The endpoint argument reduces to an explicit lower-bound interface.
    The interface is intentionally an assumption. -/
theorem endpoint_map_of_lower_bound
    {n : Nat} {f : Fin (n+1) → Fin (n+1)}
    (hbelow : ∀ i : Fin (n+1), i.val ≤ (f i).val) :
    f (Fin.last n) = Fin.last n := by
  apply Fin.ext
  apply Nat.le_antisymm
  · exact Nat.le_of_lt_succ (f (Fin.last n)).isLt
  · exact hbelow (Fin.last n)

/-- Initial fixedness plus a separately supplied lower-bound interface
    forces the endpoint. This records the exact missing interface in the
    infinite argument. -/
theorem endpoint_fixed_of_initial
    {n : Nat} {f : Fin (n+1) → Fin (n+1)}
    (hbelow : ∀ i : Fin (n+1), i.val ≤ (f i).val)
    (hinit : ∀ i : Fin n,
      f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
        ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :
    f (Fin.last n) = Fin.last n :=
  endpoint_map_of_lower_bound hbelow

/-- A strict order embedding is recorded separately from the endpoint
    lemma. No claim is made here that strictness alone yields hbelow. -/
theorem endpoint_interface
    {n : Nat} {f : Fin (n+1) → Fin (n+1)}
    (hf : StrictEmbedding n f)
    (hbelow : ∀ i : Fin (n+1), i.val ≤ (f i).val) :
    f (Fin.last n) = Fin.last n :=
  endpoint_map_of_lower_bound hbelow

#print axioms endpoint_map_of_lower_bound
#print axioms endpoint_fixed_of_initial
#print axioms endpoint_interface

end Bk.Seed49

