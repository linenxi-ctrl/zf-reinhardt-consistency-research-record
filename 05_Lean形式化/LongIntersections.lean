import Init
set_option autoImplicit false

/- Round 37. Logic of the long intersection argument. The set theory
   supplies the small hitting tables and the stationary partition bound.
   Good a D means that some local image of a club is contained in D. -/
namespace LongIntersections
universe u v w x y
variable {A : Type u} {I : Type v} {O : Type w} {Z : Type x} {R : Type y}

def Cut (C : I → O → Prop) (J : I → Prop) (y : O) :=
  ∀ i, J i → C i y

def Range (p : Z → I) (i : I) := ∃ z, p z = i

theorem allMissesHit (C : I → O → Prop) (J : I → Prop) (p : Z → I)
    (trace : O → Prop) (inside : ∀ z, J (p z))
    (hits : ∀ y, trace y → ¬ Cut C J y → ∃ z, ¬ C (p z) y)
    (stable : ∀ y, (¬ ¬ Cut C J y) → Cut C J y) :
    ∀ y, trace y → (Cut C (Range p) y ↔ Cut C J y) := by
  intro y hy
  constructor
  · intro reduced
    apply stable
    intro bad
    obtain ⟨z, hz⟩ := hits y hy bad
    exact hz (reduced _ ⟨z, rfl⟩)
  · intro full i hi
    obtain ⟨z, rfl⟩ := hi
    exact full _ (inside z)

structure Local (A : Type u) (O : Type w) where
  good : A → (O → Prop) → Prop
  mono : ∀ a D E, (∀ y, D y → E y) → good a D → good a E
  countable : ∀ a (D : Nat → O → Prop),
    (∀ n, good a (D n)) → good a (fun y => ∀ n, D n y)

variable (L : Local A O) (C : I → O → Prop)

theorem combineBlocks (block : Nat → I → Prop) (all : ∀ i, ∃ n, block n i)
    (a : A) (each : ∀ n, L.good a (Cut C (block n))) :
    L.good a (fun y => ∀ i, C i y) := by
  have small := L.countable a (fun n => Cut C (block n)) each
  refine L.mono a _ _ ?_ small
  intro y hy i
  obtain ⟨n, hn⟩ := all i
  exact hy n i hn

theorem failedBlock (block : Nat → I → Prop) (all : ∀ i, ∃ n, block n i)
    (a : A) (bad : ¬ L.good a (fun y => ∀ i, C i y))
    (split : (∀ n, L.good a (Cut C (block n))) ∨
      (∃ n, ¬ L.good a (Cut C (block n)))) :
    ∃ n, ¬ L.good a (Cut C (block n)) := by
  cases split with
  | inl ok => exact False.elim (bad (combineBlocks L C block all a ok))
  | inr h => exact h

/-- The local trace is intersected with the witness inside the source.
    Goodness need only be preserved for the specified trace. -/
theorem traceFailure (a : A) (J K : I → Prop) (trace : O → Prop)
    (refine : ∀ D, L.good a D → L.good a (fun y => D y ∧ trace y))
    (agree : ∀ y, trace y → (Cut C K y ↔ Cut C J y))
    (bad : ¬ L.good a (Cut C J)) :
    ¬ L.good a (Cut C K) := by
  intro ok
  apply bad
  exact L.mono a _ _ (fun y h => (agree y h.2).mp h.1) (refine _ ok)

def Family (a : A) (block J : I → Prop) :=
  (∀ i, J i → block i) ∧ ¬ L.good a (Cut C J)

theorem sameColor (a b : A) (U V : I → Prop) (f : Z → I)
    (same : ∀ J, Family L C a U J ↔ Family L C b V J)
    (fit : ∀ z, U (f z)) (fail : ¬ L.good a (Cut C (Range f))) :
    ¬ L.good b (Cut C (Range f)) := by
  have sub : ∀ i, Range f i → U i := by
    intro i hi
    obtain ⟨z, rfl⟩ := hi
    exact fit z
  exact ((same _).mp ⟨sub, fail⟩).2

theorem mergeTables (q : R → Z → I) (a : A)
    (someBad : ∃ r, ¬ L.good a (Cut C (Range (q r)))) :
    ¬ L.good a (Cut C (Range (fun u : R × Z => q u.1 u.2))) := by
  intro ok
  obtain ⟨r, bad⟩ := someBad
  apply bad
  refine L.mono a _ _ ?_ ok
  intro y hy i hi
  obtain ⟨z, rfl⟩ := hi
  exact hy _ ⟨(r,z), rfl⟩

theorem transfer (G H : O → Prop) (a : A)
    (keepsFailure : ¬ L.good a G → ¬ L.good a H)
    (stable : (¬ ¬ L.good a G) → L.good a G)
    (ok : L.good a H) : L.good a G :=
  stable (fun bad => keepsFailure bad ok)

theorem stationary (club : (A → Prop) → Prop) (stratum : A → Prop)
    (G H : O → Prop) (B : A → Prop) (hb : club B)
    (inter : ∀ X Y, club X → club Y → club (fun a => X a ∧ Y a))
    (short : ∀ X, club X → ∃ a, X a ∧ stratum a ∧ L.good a H)
    (pass : ∀ a, B a → stratum a → L.good a H → L.good a G) :
    ∀ X, club X → ∃ a, X a ∧ stratum a ∧ L.good a G := by
  intro X hx
  obtain ⟨a, ⟨ha, hB⟩, hS, hg⟩ := short _ (inter X B hx hb)
  exact ⟨a, ha, hS, pass a hB hS hg⟩

/-- For a point y the rows indexed at or after y impose no restriction. -/
theorem diagonal (lt le : O → O → Prop) (j : O → O)
    (split : ∀ i y, le y i ∨ lt i y)
    (apart : ∀ i y, lt i y → ¬ le y i) (y : O) :
    (∀ i, le y i ∨ lt (j i) y) ↔ (∀ i, lt i y → lt (j i) y) := by
  constructor
  · intro all i hi
    exact (all i).resolve_left (apart i y hi)
  · intro all i
    cases split i y with
    | inl h => exact Or.inl h
    | inr h => exact Or.inr (all i h)

theorem missing (j : O → O) (admitted omega : O → Prop)
    (rec : O → R) (zero : R) (x : O) (positive : rec x ≠ zero)
    (fixed : ∀ y, admitted y → omega y → j y = y)
    (empty : ∀ y, j y = y → rec y = zero) :
    ∀ y, admitted y → omega y → rec y ≠ rec x := by
  intro y hy count eq
  exact positive (eq.symm.trans (empty y (fixed y hy count)))

#print axioms allMissesHit
#print axioms combineBlocks
#print axioms failedBlock
#print axioms traceFailure
#print axioms sameColor
#print axioms mergeTables
#print axioms transfer
#print axioms stationary
#print axioms diagonal
#print axioms missing
end LongIntersections
