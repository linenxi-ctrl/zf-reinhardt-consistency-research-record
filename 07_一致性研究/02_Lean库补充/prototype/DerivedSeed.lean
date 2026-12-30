import MeasureFormulas
import DefinedClass
/- 由目标的同一个类函数定义每个集合的种子及其导出超滤子。
   定义式在原结构上使用替代和分离，随后逐公式展开新函数。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {j U : M → M} {X s t d e : M}
  {A : SetStructure M}

def Seed (r : Rel M) (j : M → M) (X s : M) :=
  ∀ y, r y s ↔ ∃ x, r x X ∧ j x = y
def AtSeed (r : Rel M) (j : M → M) (X s d : M) :=
  ∀ B, r B d ↔ Supported r X B ∧ r s (j B)
def Derived (r : Rel M) (j : M → M) (X d : M) :=
  ∃ s, Seed r j X s ∧ AtSeed r j X s d
def Derivation (r : Rel M) (j U : M → M) :=
  ∀ X, Derived r j X (U X)

namespace Q
open Formula
variable {n : Nat}
def seed (X s : Term Unit n) :=
  all (iff (mem v0 s.up) (ex (conj (mem v0 X.up.up) (eq (.app () v0) v1))))
def atSeed (X s d : Term Unit n) :=
  all (iff (mem v0 d.up) (conj (supported X.up v0) (mem s.up (.app () v0))))
def derived : Formula Unit 2 :=
  ex (conj (seed v2 v0) (atSeed v2 v0 v1))

@[simp] theorem holds_seed (B : SetStructure M) (ρ : Val M n) (X s : Term Unit n) :
    (seed X s).holds B ρ ↔ Seed B.mem B.j (X.eval B ρ) (s.eval B ρ) := by
  simp only [seed,holds,Term.eval_up]
  rfl

@[simp] theorem holds_atSeed (B : SetStructure M) (ρ : Val M n) (X s d : Term Unit n) :
    (atSeed X s d).holds B ρ ↔ AtSeed B.mem B.j (X.eval B ρ) (s.eval B ρ) (d.eval B ρ) := by
  simp only [atSeed,holds,holds_supported,Term.eval_up]
  rfl

theorem holds_derived (B : SetStructure M) (X d : M) :
    derived.holds B (push d (push X Fin.elim0)) ↔ Derived B.mem B.j X d := by
  simp only [derived,holds,holds_seed,holds_atSeed]
  rfl
end Q

theorem seed_exists (z : ZFExpansion A) (X : M) : ∃ s, Seed A.mem A.j X s := by
  obtain ⟨s,hs⟩ := z.rep (.eq (.app () v1) v0) Fin.elim0 X
    (fun x _ => ⟨A.j x,rfl,fun _ h => Eq.symm h⟩)
  exact ⟨s,hs⟩

theorem Seed.unique (a : Seed r j X s) (b : Seed r j X t) (c : Core r) : s = t :=
  c.ext _ _ (fun y => (a y).trans (b y).symm)

theorem Seed.sub (a : Seed r j X s) (el : Elementary r j) : Sub r s (j X) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (a y).mp hy
  exact (el.embedding.map_mem _ _).mpr hx

theorem derived_exists (z : ZFExpansion A) (X : M) : ∃ d, Derived A.mem A.j X d := by
  obtain ⟨s,hs⟩ := seed_exists z X
  obtain ⟨P,hP⟩ := z.core.power X
  obtain ⟨PP,hPP⟩ := z.core.power P
  obtain ⟨d,hd⟩ := z.sep (.mem v1 (.app () v0)) (push s Fin.elim0) PP
  refine ⟨d,s,hs,?_⟩
  intro B
  refine (hd B).trans (and_congr_left fun _ => (hPP B).trans ?_)
  exact forall_congr' fun H => imp_congr_right fun _ => hP H

theorem Derived.unique (a : Derived r j X d) (b : Derived r j X e) (c : Core r) : d = e := by
  obtain ⟨s,hs,hd⟩ := a
  obtain ⟨t,ht,he⟩ := b
  have eq := hs.unique ht c
  subst t
  exact c.ext _ _ (fun B => (hd B).trans (he B).symm)

theorem derivation_exists (z : ZFExpansion A) : ∃ U, Derivation A.mem A.j U :=
  ⟨fun X => Classical.choose (derived_exists z X),fun X => Classical.choose_spec (derived_exists z X)⟩

theorem Derivation.defines (d : Derivation A.mem A.j U) (z : ZFExpansion A) :
    DefinesOp A (expand A.mem U) Q.derived := by
  refine ⟨rfl,?_⟩
  intro x y
  refine (Q.holds_derived A x y).trans ?_
  change Derived A.mem A.j x y ↔ U x = y
  exact ⟨fun h => (d x).unique h z.core,fun h => h ▸ d x⟩

#print axioms Q.holds_derived
#print axioms seed_exists
#print axioms derived_exists
#print axioms Derived.unique
#print axioms derivation_exists
#print axioms Derivation.defines
end RJ.UF

