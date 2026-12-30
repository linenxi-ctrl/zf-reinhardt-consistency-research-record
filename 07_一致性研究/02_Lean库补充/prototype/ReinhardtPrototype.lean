import JSchemes
/- 一排序目标。初等性限于不含 j 的公式，两个集合形成模式都用全语言。 -/
set_option autoImplicit false
namespace RJ
universe u

inductive ZFJ : Theory Unit where
  | core : ZFJ Q.core
  | sep {n} (p : Formula Unit (n+1)) : ZFJ (Q.sep p)
  | rep {n} (p : Formula Unit (n+2)) : ZFJ (Q.rep p)
  | elem {n} (p : Formula Empty n) : ZFJ (Q.elem () p)
  | moved : ZFJ (Q.moved ())
  | crit : ZFJ (Q.crit ())

variable {M : Type u}
structure ModelOfZFJ (A : SetStructure M) : Prop where
  nonempty : Nonempty M
  core : Core A.mem
  separation : Separation A
  replacement : Replacement A
  elementary : Elementary A.mem A.j
  moved : ∃ x, A.j x ≠ x
  critical : ∃ κ, CriticalPoint A.mem A.j κ

theorem ModelOfZFJ.embedding {A : SetStructure M} (h : ModelOfZFJ A) :
    Embedding A.mem A.j := Elementary.embedding h.elementary

theorem models_iff (A : SetStructure M) : A.models ZFJ ↔ ModelOfZFJ A := by
  constructor
  · rintro ⟨ne, h⟩
    have core := (Q.holds_core A Fin.elim0).mp (h _ .core Fin.elim0)
    have elem : Elementary A.mem A.j := fun p =>
      (Q.holds_elem A () p Fin.elim0).mp (h _ (.elem p) Fin.elim0)
    exact ⟨ne, core,
      fun p => (Q.holds_sep A p Fin.elim0).mp (h _ (.sep p) Fin.elim0),
      fun p => (Q.holds_rep A p Fin.elim0).mp (h _ (.rep p) Fin.elim0),
      elem, (Q.holds_moved A () Fin.elim0).mp (h _ .moved Fin.elim0),
      (critical_iff core elem).mp ((Q.holds_crit A () Fin.elim0).mp (h _ .crit Fin.elim0))⟩
  · intro h
    refine ⟨h.nonempty, ?_⟩
    intro σ hσ τ
    cases hσ with
    | core => exact (Q.holds_core A τ).mpr h.core
    | sep p => exact (Q.holds_sep A p τ).mpr (h.separation p)
    | rep p => exact (Q.holds_rep A p τ).mpr (h.replacement p)
    | elem p => exact (Q.holds_elem A () p τ).mpr (h.elementary p)
    | moved => exact (Q.holds_moved A () τ).mpr h.moved
    | crit => exact (Q.holds_crit A () τ).mpr ((critical_iff h.core h.elementary).mpr h.critical)

theorem ModelOfZFJ.not_identity {A : SetStructure M} (h : ModelOfZFJ A) : A.j ≠ id := by
  obtain ⟨x, hx⟩ := h.moved
  exact fun eq => hx (congrFun eq x)

theorem no_expanded_elementarity {A : SetStructure M} {κ : M}
    (cp : CriticalPoint A.mem A.j κ)
    (expanded : ∀ {n} (p : Formula Unit n) (ρ : Val M n),
      p.holds A (A.j ∘ ρ) ↔ p.holds A ρ) : False := by
  let ρ : Val M 1 := push κ Fin.elim0
  have h := expanded (Q.critAt () Q.v0) ρ
  rw [Q.holds_critAt, Q.holds_critAt] at h
  have fix : FixesBelow A.mem A.j (A.j κ) :=
    (h.mpr ⟨cp.ordinal, cp.fixedBelow, cp.higher⟩).2.1
  exact cp.moved (fix κ cp.higher)

#print axioms models_iff
#print axioms ModelOfZFJ.embedding
#print axioms ModelOfZFJ.not_identity
#print axioms no_expanded_elementarity
#check ModelOfZFJ
#check CriticalPoint
#check ZFJ
end RJ
