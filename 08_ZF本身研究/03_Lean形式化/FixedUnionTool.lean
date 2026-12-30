import ReinhardtPrototype
import FixedPredicate
import MovedOrdinal

set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {A : SetStructure M}

/-- A fixed-index union lemma.  The only set-theoretic input is that `R` is
    fixed and `U` is its union.  It is stronger than the orbit-specific
    closure lemma because no choice of an enumeration of `R` is used. -/
theorem ZFExpansion.fixed_union_of_fixed_index
    (z : ZFExpansion A) (el : Elementary A.mem A.j)
    {R U : M} (hU : UnionSet A.mem U R) (hR : A.j R = R) :
    A.j U = U := by
  have hmap : UnionSet A.mem (A.j U) (A.j R) :=
    (el.map_union U R).mpr hU
  rw [hR] at hmap
  apply z.core.ext (A.j U) U
  intro x
  exact (hmap x).trans (hU x).symm

/-- Model interface: every `ZF(j)` model can consume the fixed-index union
    lemma.  No claim is made that a rank segment itself is fixed. -/
theorem ModelOfZFJ.fixed_union_of_fixed_index
    (m : ModelOfZFJ A) {R U : M} (hU : UnionSet A.mem U R)
    (hR : A.j R = R) : A.j U = U :=
  ZFExpansion.fixed_union_of_fixed_index
    {core := m.core, sep := m.separation, rep := m.replacement}
    m.elementary hU hR

#print axioms ZFExpansion.fixed_union_of_fixed_index
#print axioms ModelOfZFJ.fixed_union_of_fixed_index
#check ZFExpansion.fixed_union_of_fixed_index
#check ModelOfZFJ.fixed_union_of_fixed_index
end RJ
