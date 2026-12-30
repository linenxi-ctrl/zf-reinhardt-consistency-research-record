import TowerRecovery
/- 测度来源 F。附加条件只对序数要求原序型，另要求集合关系延到更大支撑后几乎处处可选。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {U : M → M} {A : SetStructure M}

structure System (r : Rel M) (U : M → M) : Prop where
  measure : ∀ X, Measure r X (U X)
  project : ∀ X Y, Sub r X Y → Projects r X (U X) (U Y)
  properLevel : ∃ X, Large r (U X) (fun H => H ≠ X)

def OrdLayers (r : Rel M) (U : M → M) :=
  ∀ i, Ord r i → ∃ k, Ord r k ∧ r i k ∧ Large r (U k) (IsCopy r k)

def Selected (r : Rel M) (X R g K : M) :=
  ∃ H y, Meet r H K X ∧ Entry r g K y ∧ Entry r R H y

def Selection (r : Rel M) (U : M → M) :=
  ∀ X R, Large r (U X) (fun H => ∃ y, Entry r R H y) →
    ∃ Y P g, Sub r X Y ∧ Power r P Y ∧ SingleOn r g P ∧ Large r (U Y) (Selected r X R g)

def OrdSource (r : Rel M) (U : M → M) := System r U ∧ OrdLayers r U ∧ Selection r U

theorem Coherent.system (c : Coherent r U) : System r U :=
  ⟨c.measure,c.project,c.properLevel⟩

namespace Q
open Formula
variable {F : Type} {n : Nat}

def systemSentence : Sentence Unit :=
  conj (all (measure v0 (.app () v0)))
    (conj (all (all (imp (sub v1 v0) (projects v1 (.app () v1) (.app () v0)))))
      (ex (large (.app () v0) (imp (eq v0 v1) bot))))
def ordLayers : Sentence Unit :=
  all (imp (ord v0) (ex (conj (ord v0)
    (conj (mem v1 v0) (large (.app () v0) (isCopy v1 v0))))))
def selected (X R g K : Term F n) :=
  ex (ex (conj (meet v1 K.up.up X.up.up)
    (conj (entry g.up.up K.up.up v0) (entry R.up.up v1 v0))))
def selection : Sentence Unit :=
  all (all (imp (large (.app () v1) (ex (entry v2 v1 v0)))
    (ex (ex (ex (conj (sub v4 v2) (conj (power v1 v2)
      (conj (singleOn v0 v1) (large (.app () v2) (selected v5 v4 v1 v0))))))))))

def ordSource := conj systemSentence (conj ordLayers selection)
variable (B : SetStructure M) (τ : Val M 0)

theorem holds_systemSentence :
    systemSentence.holds B τ ↔ System B.mem B.j := by
  simp only [systemSentence,holds,holds_measure,holds_sub,holds_projects,holds_large]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun h => ⟨h.measure,h.project,h.properLevel⟩⟩

theorem holds_ordLayers : ordLayers.holds B τ ↔ OrdLayers B.mem B.j := by
  simp only [ordLayers,holds,holds_ord,holds_large,holds_isCopy]
  rfl

@[simp] theorem holds_selected (C : Structure F M) (ρ : Val M n) (X R g K : Term F n) :
    (selected X R g K).holds C ρ ↔
      Selected C.mem (X.eval C ρ) (R.eval C ρ) (g.eval C ρ) (K.eval C ρ) := by
  simp only [selected,holds,holds_meet,holds_entry,Term.eval_up]
  rfl

theorem holds_selection : selection.holds B τ ↔ Selection B.mem B.j := by
  simp only [selection,holds,holds_large,holds_entry,holds_sub,holds_power,holds_singleOn,
    holds_selected]
  rfl

theorem holds_ordSource : ordSource.holds B τ ↔ OrdSource B.mem B.j := by
  simp only [ordSource,holds,holds_systemSentence,holds_ordLayers,holds_selection]
  rfl
end Q

inductive Extra (σ : Sentence Unit) : Theory Unit where
  | core : Extra σ RJ.Q.core
  | sep {n} (p : Formula Unit (n+1)) : Extra σ (RJ.Q.sep p)
  | rep {n} (p : Formula Unit (n+2)) : Extra σ (RJ.Q.rep p)
  | more : Extra σ σ

theorem models_extra (A : SetStructure M) (σ : Sentence Unit) :
    A.models (Extra σ) ↔ ZFExpansion A ∧ σ.holds A Fin.elim0 := by
  constructor
  · rintro ⟨_,h⟩
    exact ⟨⟨(RJ.Q.holds_core _ _).mp (h _ .core Fin.elim0),
      fun p => (RJ.Q.holds_sep A p Fin.elim0).mp (h _ (.sep p) Fin.elim0),
      fun p => (RJ.Q.holds_rep A p Fin.elim0).mp (h _ (.rep p) Fin.elim0)⟩,
      h _ .more Fin.elim0⟩
  · rintro ⟨z,t⟩
    refine ⟨⟨z.core.empty.choose⟩,?_⟩
    intro p h τ
    cases h with
    | core => exact (RJ.Q.holds_core _ _).mpr z.core
    | sep p => exact (RJ.Q.holds_sep _ _ _).mpr (z.sep p)
    | rep p => exact (RJ.Q.holds_rep _ _ _).mpr (z.rep p)
    | more =>
      have eq : (Fin.elim0 : Val M 0) = τ := funext (fun i => Fin.elim0 i)
      exact eq ▸ t

abbrev S_ord := Extra Q.ordSource
theorem models_ord (A : SetStructure M) :
    A.models S_ord ↔ ZFExpansion A ∧ OrdSource A.mem A.j := by
  rw [S_ord,models_extra,Q.holds_ordSource]

#print axioms Q.holds_systemSentence
#print axioms Q.holds_ordLayers
#print axioms Q.holds_selection
#print axioms models_extra
#print axioms models_ord
#check models_ord
end RJ.UF

