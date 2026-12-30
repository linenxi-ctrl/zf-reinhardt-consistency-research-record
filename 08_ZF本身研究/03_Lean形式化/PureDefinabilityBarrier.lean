import ReinhardtPrototype
import FixedPredicate
import MovedOrdinal

set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {A : SetStructure M}

/-- Suzuki-style obstruction in the exact project interface.  If one pure
    formula defined all moved ordinals, the leastOrd/Separation mechanism
    would make that ordinal fixed, contradicting the definition. -/
theorem ModelOfZFJ.no_pure_formula_defines_moved_ordinals
    (m : ModelOfZFJ A) (q : Formula Empty 1)
    (spec : ∀ x, q.holds (pureStruct A.mem) (push x Fin.elim0) ↔ A.j x ≠ x) :
    False := by
  obtain ⟨x, hx⟩ := m.moved
  obtain ⟨i, oi, hi⟩ := ZFExpansion.moved_ordinal
    {core := m.core, sep := m.separation, rep := m.replacement}
    m.elementary ⟨x, hx⟩
  obtain ⟨k, hk⟩ := (ZFExpansion.leastOrd
    {core := m.core, sep := m.separation, rep := m.replacement}
    q Fin.elim0 ⟨i, oi, (spec i).mpr hi⟩)
  have fk := Elementary.fixed_least m.elementary
    {core := m.core, sep := m.separation, rep := m.replacement}
    q Fin.elim0 (fixed_nil A.j) hk
  exact (spec k).mp hk.2.1 fk

/-- The same obstruction stated as a reusable interface.  It requires only
    pure elementarity, Separation and a moved ordinal witness. -/
theorem no_pure_moved_ordinal_predicate
    (z : ZFExpansion A) (el : Elementary A.mem A.j)
    (moved : ∃ x, A.j x ≠ x) (q : Formula Empty 1)
    (spec : ∀ x, q.holds (pureStruct A.mem) (push x Fin.elim0) ↔ A.j x ≠ x) :
    False := by
  obtain ⟨x, hx⟩ := moved
  obtain ⟨i, oi, hi⟩ := ZFExpansion.moved_ordinal z el ⟨x, hx⟩
  obtain ⟨k, hk⟩ := z.leastOrd q Fin.elim0 ⟨i, oi, (spec i).mpr hi⟩
  have fk := Elementary.fixed_least el z.base q Fin.elim0 (fixed_nil A.j) hk
  exact (spec k).mp hk.2.1 fk

#print axioms ModelOfZFJ.no_pure_formula_defines_moved_ordinals
#print axioms no_pure_moved_ordinal_predicate
#check ModelOfZFJ.no_pure_formula_defines_moved_ordinals
#check no_pure_moved_ordinal_predicate
end RJ
