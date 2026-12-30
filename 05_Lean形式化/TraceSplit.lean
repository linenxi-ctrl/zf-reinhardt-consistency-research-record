import Init
set_option autoImplicit false

/- Logic and order checks only. HOD, cardinal estimates, OD selection,
   correctness of the embeddings and normality are external hypotheses. -/
namespace TraceSplit
universe u v w z
variable {X : Type u} {O : Type v} {I : Type w} {P : Type z}

theorem badFiber (B : X → Prop) (g : X → O) (small : (X → Prop) → Prop)
    (empty : small (fun _ => False))
    (press : ∀ E : X → Prop, (∀ x, E x → B x) → ¬small E →
      ∃ i, ¬small (fun x => E x ∧ g x = i))
    (down : ∀ E D : X → Prop, (∀ x, E x → D x) → small D → small E) :
    small (fun x => B x ∧ small (fun y => B y ∧ g y = g x)) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,hi⟩ := press _ (fun _ hx => hx.1) bad
  apply hi
  by_cases h : small (fun y => B y ∧ g y = i)
  · exact down _ _ (fun _ hx => ⟨hx.1.1,hx.2⟩) h
  · refine down _ _ ?_ empty
    intro x hx
    have hxsmall := hx.1.2
    rw [hx.2] at hxsmall
    exact h hxsmall

theorem commonBound (lt : O → O → Prop) (g : I → X → O)
    (A : X → O) (B : X → Prop) (L : I → O → Prop)
    (cof : ∀ x, B x → ∀ t, lt t (A x) → ∃ i, lt t (g i x))
    (ample : ∀ t, ∃ x, B x ∧ lt t (A x) ∧ ∀ i, L i (g i x)) :
    ¬∃ t, ∀ i y, L i y → ¬ lt t y := by
  rintro ⟨t,ht⟩
  obtain ⟨x,hx,high,good⟩ := ample t
  obtain ⟨i,hi⟩ := cof x hx t high
  exact ht i _ (good i) hi

theorem movedCell (f : O → O) (q : I → I) (S : I → O → Prop)
    (disjoint : ∀ i j a, S i a → S j a → i = j)
    (image : ∀ i a, S i a → S (q i) (f a))
    (i : I) (move : q i ≠ i) (a : O) (ha : S i a) : f a ≠ a := by
  intro fixed
  have hb := image i a ha
  rw [fixed] at hb
  exact move (disjoint _ _ _ hb ha)

theorem noBound (lt : O → O → Prop) (f g : O → O) (S : O → Prop)
    (closedPt : ∃ a, S a ∧ ∀ b, lt b a → lt (g b) a)
    (continuous : ∀ a, S a → (∀ b, lt b a → lt (f b) a) → f a = a)
    (moves : ∀ a, S a → f a ≠ a) :
    ¬∀ b a, lt (g b) a → lt (f b) a := by
  intro bound
  obtain ⟨a,h,cl⟩ := closedPt
  exact moves a h (continuous a h fun b hb => bound b a (cl b hb))

theorem firstMoving (lt : O → O → Prop) (f : P → O → O)
    (compose : ∀ q p, ∃ r, ∀ a, f r a = f q (f p a))
    (mono : ∀ q a b t, ¬ lt b a → lt t (f q a) → lt t (f q b))
    (e : O) (large : ∀ t, ∃ q, lt t (f q e))
    (before : ∀ x, lt x e → ∃ t, ∀ p, ¬lt t (f p x)) :
    ∀ p x, lt x e → lt (f p x) e := by
  intro p x hx
  apply Classical.byContradiction
  intro no
  obtain ⟨t,ht⟩ := before x hx
  obtain ⟨q,hq⟩ := large t
  obtain ⟨r,hr⟩ := compose q p
  apply ht r
  rw [hr]
  exact mono q e (f p x) t no hq

theorem noCommonFixedAbove (lt : O → O → Prop) (f : P → O → O)
    (e z : O) (large : ∀ t, ∃ p, lt t (f p e))
    (bound : ∀ p, ¬ lt (f p z) (f p e)) :
    ¬∀ p, f p z = z := by
  intro fixed
  obtain ⟨p,hp⟩ := large z
  apply bound p
  rw [fixed]
  exact hp

theorem signature (Y : I → X → Prop) (B : X → Prop)
    (rep : X → X)
    (matchRep : ∀ x, B x → ∀ i, Y i x ↔ Y i (rep x))
    (i j : I) (same : ∀ x, B x → (Y i (rep x) ↔ Y j (rep x))) :
    ∀ x, B x → (Y i x ↔ Y j x) := by
  intro x h
  exact (matchRep x h i).trans ((same x h).trans (matchRep x h j).symm)

theorem atomDecision (T Y R : X → Prop) (small : (X → Prop) → Prop)
    (down : ∀ A B : X → Prop, (∀ x, A x → B x) → small B → small A)
    (same : small (fun x => ¬ (Y x ↔ R x)))
    (cell : (∀ x, T x → R x) ∨ (∀ x, T x → ¬ R x)) :
    small (fun x => T x ∧ ¬Y x) ∨ small (fun x => T x ∧ Y x) := by
  rcases cell with all | none
  · left
    exact down _ (fun x => ¬ (Y x ↔ R x)) (fun x hx eq => hx.2 (eq.mpr (all x hx.1))) same
  · right
    exact down _ (fun x => ¬ (Y x ↔ R x)) (fun x hx eq => none x hx.1 (eq.mp hx.2)) same

theorem manyWitnesses (lt : O → O → Prop) (A : X → O) (E : O → X → Prop)
    (S : O → O → Prop) (img : ∀ i a, S i a → ∃ x, E i x ∧ A x = a)
    (a : O) (diag : ∀ i, lt i a → S i a) :
    ∀ i, lt i a → ∃ x, E i x ∧ A x = a :=
  fun i hi => img i a (diag i hi)

theorem delay (lt : O → O → Prop) (p : O → O) (b : Nat → X → O)
    (g : X → Nat) (A r : X → O) (E : X → Prop) (i : O)
    (below : ∀ x, E x → ∀ m, m ≤ g x → ¬ lt (p (r x)) (p (b m x)))
    (same : ∀ x, E x → r x = i)
    (trans : ∀ a c d, lt a d → ¬ lt a c → lt c d) :
    ∀ x, E x → lt (p i) (A x) → ∀ m, m ≤ g x → lt (p (b m x)) (A x) := by
  intro x hx high m hm
  have h := below x hx m hm
  rw [same x hx] at h
  exact trans _ _ _ high h

theorem straddle (lt : O → O → Prop) (f : P → O → O)
    (b : Nat → O) (m : Nat) (e a z peak : O)
    (low : ∃ p, lt (f p peak) a)
    (high : ∃ q, lt z (f q e))
    (left : ∀ p i, i ≤ m → lt (f p peak) a → lt (f p (b i)) a)
    (right : ∀ q, lt z (f q e) → lt z (f q (b m)))
    (all : ∀ p, lt a (f p a)) :
    ∃ p q, (∀ i, i ≤ m → lt (f p (b i)) a) ∧ lt z (f q (b m)) ∧
      lt a (f p a) ∧ lt a (f q a) := by
  obtain ⟨p,hp⟩ := low
  obtain ⟨q,hq⟩ := high
  exact ⟨p,q,fun i hi => left p i hi hp,right q hq,all p,all q⟩

theorem noCommonMap (ok : P → Nat → Prop)
    (finite : ∀ m, ∃ p, ∀ i, i ≤ m → ok p i)
    (cross : ∀ p, ∃ i, ¬ ok p i) :
    (∀ m, ∃ p, ∀ i, i ≤ m → ok p i) ∧ ¬∃ p, ∀ m, ∀ i, i ≤ m → ok p i := by
  refine ⟨finite,?_⟩
  rintro ⟨p,hp⟩
  obtain ⟨i,hi⟩ := cross p
  exact hi (hp i i (Nat.le_refl _))

#print axioms straddle
#print axioms noCommonMap
#print axioms badFiber
#print axioms commonBound
#print axioms movedCell
#print axioms noBound
#print axioms firstMoving
#print axioms noCommonFixedAbove
#print axioms signature
#print axioms atomDecision
#print axioms manyWitnesses
#print axioms delay
end TraceSplit
