import Init
set_option autoImplicit false

/- Round 37. Partition obstruction, compression by order comparisons,
   and transfer of accumulation at an endpoint. Cardinality, existence
   of the witnesses, and the club facts are supplied separately. -/
namespace LimitReflection
universe u v w x y
variable {A : Type u} {I : Type v} {Z : Type w} {R : Type x} {O : Type y}

/-- At a fixed point in a shifted partition, the missing color and
    the transported old color cannot coincide. -/
theorem noSplit (old new : I → O → Prop) (atPoint : O) (missing : I)
    (shift : I → I) (outside : ∀ i, shift i ≠ missing)
    (total : ∃ i, old i atPoint)
    (transfer : ∀ i, old i atPoint → new (shift i) atPoint)
    (disjoint : ∀ i k, new i atPoint → new k atPoint → i = k)
    (fresh : new missing atPoint) : False := by
  obtain ⟨i, h⟩ := total
  exact outside i (disjoint _ _ (transfer i h) fresh)

def Covers (rel : I → I → Prop) (p : Z → I) : Prop :=
  ∀ i, ∃ z, rel i (p z)

theorem coversTransfer (P Q : I → I → Prop)
    (same : ∀ i k, P i k → Q i k) (p : Z → I) (base : Covers P p) :
    Covers Q p := by
  intro i
  obtain ⟨z, hz⟩ := base i
  exact ⟨z, same _ _ hz⟩

theorem maximumCase (P : I → I → Prop) (i : I) (z : Z)
    (greatest : ∀ k, P k i) : Covers P (fun _ : Z => i) :=
  fun k => ⟨z, greatest k⟩

/-- If one available table covers the pattern, combining all tables
    on the product of their domains still covers it. -/
theorem pool (P : A → I → I → Prop) (q : R → Z → I)
    (hit : ∀ a, ∃ r, Covers (P a) (q r)) :
    ∀ a, Covers (P a) (fun e : R × Z => q e.1 e.2) := by
  intro a i
  obtain ⟨r, hr⟩ := hit a
  obtain ⟨z, hz⟩ := hr i
  exact ⟨(r,z), hz⟩

structure OrderData (O : Type y) where
  le : O → O → Prop
  lt : O → O → Prop
  trans : ∀ {x y z}, le x y → le y z → le x z
  mixed : ∀ {x y z}, lt x y → le y z → lt x z
  strict : ∀ {x y}, lt x y → ¬ le y x

variable (D : OrderData O)

def Reaches (v : I → O) (t : O) : Prop :=
  ∀ y, D.lt y t → ∃ i, D.lt y (v i)

theorem preserveReach (v : I → O) (t : O) (full : Reaches D v t)
    (p : Z → I) (cover : Covers (fun i k => D.le (v i) (v k)) p) :
    Reaches D (fun z => v (p z)) t := by
  intro y hy
  obtain ⟨i, hi⟩ := full y hy
  obtain ⟨z, hz⟩ := cover i
  exact ⟨z, D.mixed hi hz⟩

def Accum (C : O → Prop) (t : O) : Prop :=
  ∀ b, D.lt b t → ∃ y, D.lt b y ∧ D.lt y t ∧ C y

def Meet (C : I → O → Prop) (p : Z → I) (y : O) : Prop :=
  ∀ z, C (p z) y

/-- A point of the reduced intersection in (b,t) would bound a
    selected cofinal family of capped next points. -/
theorem excludeInterval (C : I → O → Prop) (p : Z → I) (b t : O)
    (v : I → O)
    (next : ∀ i y, D.lt b y → C i y → D.le (v i) y)
    (reach : Reaches D (fun z => v (p z)) t) :
    ∀ y, D.lt b y → D.lt y t → ¬ Meet C p y := by
  intro y lower upper hy
  obtain ⟨z, hz⟩ := reach y upper
  exact D.strict hz (next _ _ lower (hy z))

theorem reflectAccum (C : I → O → Prop) (p : Z → I) (t : O)
    (short : Accum D (Meet C p) t)
    (failure : ¬ Accum D (fun y => ∀ i, C i y) t →
      ∃ b v, D.lt b t ∧ Reaches D v t ∧
        (∀ i y, D.lt b y → C i y → D.le (v i) y) ∧
        Covers (fun i k => D.le (v i) (v k)) p)
    (stable : (¬ ¬ Accum D (fun y => ∀ i, C i y) t) →
      Accum D (fun y => ∀ i, C i y) t) :
    Accum D (fun y => ∀ i, C i y) t := by
  apply stable
  intro miss
  obtain ⟨b, v, hb, full, next, cover⟩ := failure miss
  obtain ⟨y, lo, hi, hy⟩ := short b hb
  have reach := preserveReach D v t full p cover
  exact excludeInterval D C p b t v next reach y lo hi hy

/-- Reselect the intermediate point from the full intersection.
    A point from the shorter list does not suffice. -/
theorem newPoint (C : I → O → Prop) (b t : O) (wide : D.lt b t)
    (acc : Accum D (fun y => ∀ i, C i y) t) :
    ∃ y, D.lt b y ∧ D.lt y t ∧ ∀ i, C i y :=
  acc b wide

#print axioms noSplit
#print axioms coversTransfer
#print axioms maximumCase
#print axioms pool
#print axioms preserveReach
#print axioms excludeInterval
#print axioms reflectAccum
#print axioms newPoint
end LimitReflection
