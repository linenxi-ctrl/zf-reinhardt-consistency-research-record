import FineMeasure
/- 塔是一条额外的一阶闭句。正规性对任意集合关系作对角交，未量化外部函数。 -/
set_option autoImplicit false
namespace RJ.UF.Q
open RJ.Q Formula
universe u
variable {M : Type u} {F : Type} {n : Nat}

def large (m : Term F n) (p : Formula F (n+1)) : Formula F n :=
  ex (conj (mem v0 m.up) (all (imp (mem v0 v1) (p.subst id (push v0 (pars n 2))))))
def supported (X B : Term F n) :=
  all (imp (mem v0 B.up) (sub v0 X.up))
def diagonal (m X : Term F n) :=
  all (imp (all (imp (mem v0 X.up.up) (large m.up.up (entry v2 v1 v0))))
    (large m.up (all (imp (mem v0 v1) (entry v2 v0 v1)))))
def measure (X m : Term F n) :=
  conj (all (imp (mem v0 m.up) (supported X.up v0)))
  (conj (all (imp (mem v0 m.up) (ex (mem v0 v1))))
  (conj (all (imp (supported X.up v0) (imp (large m.up (mem v0 v1)) (mem v0 m.up))))
  (conj (all (all (imp (mem v1 m.up.up) (imp (mem v0 m.up.up)
    (large m.up.up (conj (mem v0 v2) (mem v0 v1)))))))
  (conj (all (disj (large m.up (mem v0 v1)) (large m.up (imp (mem v0 v1) bot))))
  (conj (all (imp (mem v0 X.up) (large m.up (mem v1 v0))))
    (diagonal m X))))))
def projects (X m d : Term F n) :=
  all (imp (mem v0 m.up)
    (large d.up (ex (conj (meet v0 v1 X.up.up.up) (mem v0 v2)))))
def good (D m : Term F n) :=
  conj (ex (rankAt v0 D.up)) (large m (isCopy D.up v0))
def towerSentence : Sentence Unit :=
  conj (all (measure v0 (.app () v0)))
    (conj (all (all (imp (sub v1 v0) (projects v1 (.app () v1) (.app () v0)))))
      (conj (ex (large (.app () v0) (imp (eq v0 v1) bot)))
        (all (ex (conj (mem v1 v0) (good v0 (.app () v0)))))))

variable (A : Structure F M) (ρ : Val M n)
@[simp] theorem holds_large (m : Term F n) (p : Formula F (n+1)) :
    (large m p).holds A ρ ↔ Large A.mem (m.eval A ρ) (fun H => p.holds A (push H ρ)) := by
  simp only [large,holds,Term.eval_up,holds_plug,val_push]
  rfl

@[simp] theorem holds_supported (X B : Term F n) :
    (supported X B).holds A ρ ↔ Supported A.mem (X.eval A ρ) (B.eval A ρ) := by
  simp only [supported,holds,holds_sub,Term.eval_up]
  rfl

@[simp] theorem holds_diagonal (m X : Term F n) :
    (diagonal m X).holds A ρ ↔ Diagonal A.mem (m.eval A ρ) (X.eval A ρ) := by
  simp only [diagonal,holds,holds_large,holds_entry,Term.eval_up]
  rfl

@[simp] theorem holds_measure (X m : Term F n) :
    (measure X m).holds A ρ ↔ Measure A.mem (X.eval A ρ) (m.eval A ρ) := by
  simp only [measure,holds,holds_supported,holds_large,holds_diagonal,Term.eval_up]
  constructor
  · rintro ⟨a,b,c,d,e,f,g⟩
    exact ⟨a,b,c,d,e,f,g⟩
  · intro h
    exact ⟨h.typed,h.proper,h.upper,h.inter,h.ultra,h.fine,h.normal⟩

@[simp] theorem holds_projects (X m d : Term F n) :
    (projects X m d).holds A ρ ↔ Projects A.mem (X.eval A ρ) (m.eval A ρ) (d.eval A ρ) := by
  simp only [projects,holds,holds_large,holds_meet,Term.eval_up]
  rfl

@[simp] theorem holds_good (D m : Term F n) :
    (good D m).holds A ρ ↔ Good A.mem (D.eval A ρ) (m.eval A ρ) := by
  simp only [good,holds,holds_rankAt,holds_large,holds_isCopy,Term.eval_up]
  rfl

theorem holds_towerSentence (B : SetStructure M) (τ : Val M 0) :
    towerSentence.holds B τ ↔ Coherent B.mem B.j := by
  simp only [towerSentence,holds,holds_measure,holds_projects,holds_good,holds_large,holds_sub]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,b,c,d⟩
  · intro h
    exact ⟨h.measure,h.project,h.properLevel,h.cofinal⟩
end RJ.UF.Q

namespace RJ.UF
universe u
inductive S_tower : Theory Unit where
  | core : S_tower RJ.Q.core
  | sep {n} (p : Formula Unit (n+1)) : S_tower (RJ.Q.sep p)
  | rep {n} (p : Formula Unit (n+2)) : S_tower (RJ.Q.rep p)
  | tower : S_tower Q.towerSentence

theorem models_tower {M : Type u} (A : SetStructure M) :
    A.models S_tower ↔ ZFExpansion A ∧ Coherent A.mem A.j := by
  constructor
  · rintro ⟨_,h⟩
    exact ⟨⟨(RJ.Q.holds_core _ _).mp (h _ .core Fin.elim0),
      fun p => (RJ.Q.holds_sep A p Fin.elim0).mp (h _ (.sep p) Fin.elim0),
      fun p => (RJ.Q.holds_rep A p Fin.elim0).mp (h _ (.rep p) Fin.elim0)⟩,
      (Q.holds_towerSentence _ _).mp (h _ .tower Fin.elim0)⟩
  · rintro ⟨z,t⟩
    refine ⟨⟨z.core.empty.choose⟩,?_⟩
    intro p h τ
    cases h with
    | core => exact (RJ.Q.holds_core _ _).mpr z.core
    | sep p => exact (RJ.Q.holds_sep _ _ _).mpr (z.sep p)
    | rep p => exact (RJ.Q.holds_rep _ _ _).mpr (z.rep p)
    | tower => exact (Q.holds_towerSentence _ _).mpr t

#print axioms Q.holds_measure
#print axioms Q.holds_projects
#print axioms Q.holds_towerSentence
#print axioms models_tower
#check models_tower
end RJ.UF

