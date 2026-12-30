import Init
set_option autoImplicit false

/- Round 40. Finite-family shadow of the choice-free family-width argument.
   A finite family of proper-filter members can be intersected without
   selecting a witness. If the resulting hit set is cofinal, it gives a
   global rectangle. -/
namespace FamilyWidth
universe u v w
variable {X : Type u} {O : Type v}

abbrev Family (T : Type _) := (T → Prop) → Prop
variable {D : Family X}

structure Proper {T : Type _} (D : Family T) : Prop where
  top : D (fun _ => True)
  mono : ∀ {A B : T → Prop}, D A → (∀ x, A x → B x) → D B
  meet : ∀ {A B : T → Prop}, D A → D B → D (fun x => A x ∧ B x)

def Cofinal (lt : O → O → Prop) (H : O → Prop) : Prop :=
  ∀ l, ∃ z, lt l z ∧ H z

def Global (lt : O → O → Prop) (D : Family X) (R : X → O → Prop) : Prop :=
  ∃ A H, D A ∧ Cofinal lt H ∧ ∀ x z, A x → H z → R x z

def meetFin (k : Nat) (F : Fin k → X → Prop) : X → Prop :=
  match k with
  | 0 => fun _ => True
  | k + 1 => fun x => meetFin k (fun i => F i.succ) x ∧ F 0 x

theorem meetFin_mem (d : Proper D) :
    ∀ (k : Nat) (F : Fin k → X → Prop),
      (∀ i, D (F i)) → D (meetFin k F) := by
  intro k
  induction k with
  | zero =>
      intro F h
      exact d.top
  | succ k ih =>
      intro F h
      exact d.meet (ih (fun i => F i.succ) (fun i => h i.succ)) (h 0)

theorem meetFin_le :
    ∀ (k : Nat) (F : Fin k → X → Prop), ∀ i x, meetFin k F x → F i x := by
  intro k
  induction k with
  | zero =>
      intro F i
      exact Fin.elim0 i
  | succ k ih =>
      intro F i
      cases i using Fin.cases with
      | zero =>
          intro x hx
          exact hx.2
      | succ j =>
          intro x hx
          exact ih (fun i => F i.succ) j x hx.1

def hitSet (k : Nat) (R : X → O → Prop) (F : Fin k → X → Prop) : O → Prop :=
  fun z => ∃ i, ∀ x, F i x → R x z

theorem finiteFamilyRectangle (d : Proper D) (lt : O → O → Prop)
    (k : Nat) (R : X → O → Prop) (F : Fin k → X → Prop)
    (member : ∀ i, D (F i))
    (cofinal : Cofinal lt (hitSet k R F)) :
    Global lt D R := by
  refine ⟨meetFin k F, hitSet k R F, meetFin_mem d k F member, cofinal, ?_⟩
  intro x z hx hz
  obtain ⟨i, hi⟩ := hz
  exact hi x (meetFin_le k F i x hx)

#print axioms meetFin_mem
#print axioms meetFin_le
#print axioms finiteFamilyRectangle
end FamilyWidth
