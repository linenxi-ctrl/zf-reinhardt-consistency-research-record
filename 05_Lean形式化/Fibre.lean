import Init
set_option autoImplicit false

/- Conditional checks of the function and order arguments.
   Does not define V, elementarity, ordinal ranks, HOD or ultrapowers. -/
namespace Fibre
universe u v w
variable {I : Type u} {O : Type v} {A : Type w}

def push (D : (I → Prop) → Prop) (g : I → I) : (I → Prop) → Prop :=
  fun Y => D (fun x => Y (g x))

def code (pair : I → I → I) (q : I → I) (i : I) := pair i (q i)

theorem sectionLeft (D : (I → Prop) → Prop) (pair : I → I → I)
    (l : I → I) (left : ∀ i j, l (pair i j) = i) (q : I → I) :
    push (push D (code pair q)) l = D := by
  funext Y
  change D (fun x => Y (l (pair x (q x)))) = D Y
  simp only [left]

theorem sectionUnique (D : (I → Prop) → Prop) (pair : I → I → I)
    (l r : I → I) (left : ∀ i j, l (pair i j) = i)
    (right : ∀ i j, r (pair i j) = j) (q q' : I → I)
    (full : D (fun _ => True))
    (same : push D (code pair q) = push D (code pair q')) :
    D (fun i => q i = q' i) := by
  have h := congrFun same (fun y => q (l y) = r y)
  change D (fun i => q (l (pair i (q i))) = r (pair i (q i))) =
    D (fun i => q (l (pair i (q' i))) = r (pair i (q' i))) at h
  simp only [left, right, eq_self] at h
  exact h ▸ full

theorem sectionRetraction (D : (I → Prop) → Prop) (pair : I → I → I)
    (l : I → I) (left : ∀ i j, l (pair i j) = i)
    (lt : I → I → Prop) (mono : ∀ i x y, lt x y → lt (pair i x) (pair i y))
    (up : ∀ P Q : I → Prop, D P → (∀ i, P i → Q i) → D Q)
    (q q' : I → I) (below : D (fun i => lt (q i) (q' i))) :
    ∃ f, push (push D (code pair q')) f = push D (code pair q) ∧
      push D (code pair q') (fun y => lt (f y) y) := by
  refine ⟨fun y => code pair q (l y), ?_, ?_⟩
  · funext Y
    change D (fun i => Y (code pair q (l (pair i (q' i))))) = D (fun i => Y (code pair q i))
    simp only [left]
  · change D (fun i => lt (code pair q (l (pair i (q' i)))) (pair i (q' i)))
    simp only [left]
    exact up _ _ below (fun i h => mono i _ _ h)

-- D-classes are represented by indices in O, W-classes by indices in A.
def Hits (e : O → I) (y : I) := ∃ i, e i = y

theorem factorRange (e : O → I) (f : A → I) (a : O → A)
    (comm : ∀ x, f (a x) = e x) (inj : ∀ i j, f i = f j → i = j) (j : A) :
    Hits e (f j) ↔ Hits a j := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i, inj _ _ ((comm i).trans h)⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i, (comm i).symm⟩

theorem sameRange (e : O → I) (f : A → I) (a : O → A)
    (comm : ∀ x, f (a x) = e x) (inj : ∀ i j, f i = f j → i = j) :
    (∀ y, Hits e y ↔ Hits f y) ↔ (∀ j, Hits a j) := by
  constructor
  · intro h j
    exact (factorRange e f a comm inj j).mp ((h _).mpr ⟨j,rfl⟩)
  · intro h y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨a i, comm i⟩
    · rintro ⟨j,rfl⟩
      exact (factorRange e f a comm inj j).mpr (h j)

theorem missingCoordinate (J : I → Prop) (pair : I → I → I)
    (decode : ∀ x y, J (pair x y) → J y) (u m : I) (missing : ¬ J m) :
    ¬ J (pair u m) := fun h => missing (decode u m h)

theorem gapIncreases (lt : O → O → Prop)
    (trich : ∀ i j, lt i j ∨ i = j ∨ lt j i)
    (J K : O → Prop) (incl : ∀ i, J i → K i) (m n : O)
    (initial : ∀ i, lt i m → J i) (added : K m) (next : ¬ K n) :
    lt m n := by
  rcases trich m n with h | eq | h
  · exact h
  · exact False.elim (next (eq ▸ added))
  · exact False.elim (next (incl n (initial n h)))

-- The pointwise enumeration maps turn eventual comparison after projection
-- into comparison in the original filter. All invalid coordinates are ignored.
theorem liftScale (D : (I → Prop) → Prop) (z : I → I)
    (combine : ∀ P Q R : I → Prop, D P → D Q →
      (∀ i, P i → Q i → R i) → D R)
    (lt : O → O → Prop) (valid : I → Prop) (good : D valid)
    (f g : I → O) (F G : I → O)
    (coords : ∀ i, valid i → lt (f (z i)) (g (z i)) → lt (F i) (G i))
    (event : push D z (fun s => lt (f s) (g s))) :
    D (fun i => lt (F i) (G i)) :=
  combine valid (fun i => lt (f (z i)) (g (z i))) _ good event coords

-- F is the set of fixed ordinals of the embedding. The membership
-- calculation takes place in the image filter W', not just in W.
theorem jointFixed (W W' : (I → Prop) → Prop) (l r : I → I)
    (F : I → Prop) (img : (I → Prop) → I → Prop)
    (combine : ∀ A B C : I → Prop, W' A → W' B →
      (∀ i, A i → B i → C i) → W' C)
    (left : push W' l F) (right : push W' r F)
    (paired : ∀ i, F (l i) → F (r i) → F i)
    (transport : ∀ A, W A ↔ W' (img A))
    (agree : ∀ A i, F i → (img A i ↔ A i)) :
    ∀ A, W A ↔ W' A := by
  have fixed : W' F := combine (fun i => F (l i)) (fun i => F (r i))
    F left right paired
  intro A
  constructor
  · intro ha
    exact combine F (img A) A fixed ((transport A).mp ha)
      (fun i h => (agree A i h).mp)
  · intro ha
    exact (transport A).mpr (combine F A (img A) fixed ha
      (fun i h => (agree A i h).mpr))

theorem moveRight (fixJoint fixLeft fixRight : Prop)
    (rule : fixLeft → fixRight → fixJoint)
    (left : fixLeft) (moved : ¬ fixJoint) : ¬ fixRight :=
  fun right => moved (rule left right)

-- Every later right seed lies in the same range under eventual recovery.
theorem tailRange (J : Nat → O → Prop) (y : Nat → O) (m : Nat)
    (same : ∀ i, m ≤ i → ∀ x, J i x ↔ J (i+1) x)
    (read : ∀ i, J (i+1) (y i)) :
    ∀ i, m ≤ i → J m (y i) := by
  have all : ∀ i, m ≤ i → ∀ x, J m x ↔ J i x := by
    intro i h
    induction h with
    | refl => exact fun _ => Iff.rfl
    | @step i h ih => exact fun x => (ih x).trans (same i h x)
  intro i hi
  exact (all (i+1) (Nat.le.step hi) _).mpr (read i)

#print axioms jointFixed
#print axioms moveRight
#print axioms tailRange
#print axioms sectionLeft
#print axioms sectionUnique
#print axioms sectionRetraction
#print axioms factorRange
#print axioms sameRange
#print axioms missingCoordinate
#print axioms gapIncreases
#print axioms liftScale
end Fibre

