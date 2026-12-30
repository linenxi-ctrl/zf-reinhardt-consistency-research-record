import ReflectLimit
import RankBerkeley
/- 任一纯公式用逐点固定的参数在固定集合上分离出的子集仍被固定。
   在一个足够大的固定极限秩上，把这些固定子集组成谓词族。 -/
set_option autoImplicit false
namespace RJ
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {j : M → M} {A : SetStructure M}
  {n : Nat} {U D k F : M}

def FixedVal (j : M → M) (ρ : Val M n) := j ∘ ρ = ρ

theorem fixed_nil (j : M → M) : FixedVal j (Fin.elim0 : Val M 0) :=
  funext fun i => Fin.elim0 i

theorem FixedVal.cons {ρ : Val M n} {x : M} (f : FixedVal j ρ) (hx : j x = x) :
    FixedVal j (push x ρ) := by
  unfold FixedVal at *
  rw [push_map,hx,f]

theorem Elementary.fixed_least (el : Elementary r j) (z : ZFBase r)
    (p : Formula Empty (n+1)) (ρ : Val M n) (fr : FixedVal j ρ)
    (h : LeastOrd r (fun x => p.holds (pureStruct r) (push x ρ)) k) : j k = k := by
  have im := el (leastOrd p) (push k ρ)
  rw [push_map,show j ∘ ρ = ρ from fr,holds_leastOrd,holds_leastOrd] at im
  exact (im.mpr h).unique h z

theorem Elementary.fixed_rank (el : Elementary r j) (z : ZFBase r)
    (s : RankAt r k D) (fk : j k = k) : j D = D := by
  obtain ⟨t,q⟩ := s
  have im := (el.map_tower _ _ _).mpr q
  rw [fk] at im
  exact im.unique q z.core z.sep

theorem Elementary.fixed_wide (el : Elementary A.mem A.j) (z : ZFExpansion A)
    (fd : A.j D = D) : ∃ U, Wide A.mem U ∧ A.mem D U ∧ A.j U = U := by
  obtain ⟨i,V,s,li,dv,_⟩ := Reflection.closed_level z [] D
  let p : Formula Empty 2 := conj (lim v0) (atRank v1 v0)
  have spec (k : M) : p.holds (pureStruct A.mem) (push k (push D Fin.elim0)) ↔
      LimitHeight A.mem k ∧ ∃ H, RankAt A.mem k H ∧ A.mem D H := by
    simp only [p,holds,holds_lim,holds_atRank]
    rfl
  obtain ⟨k,h⟩ := z.base.expansion.leastOrd p (push D Fin.elim0)
    ⟨i,s.ord,(spec i).mpr ⟨li,V,s,dv⟩⟩
  have fk := el.fixed_least z.base p _ ((fixed_nil _).cons fd) h
  obtain ⟨lk,U,⟨t,tow⟩,du⟩ := (spec k).mp h.2.1
  exact ⟨U,tow.wide lk,du,el.fixed_rank z.base ⟨t,tow⟩ fk⟩

def FixedSubsets (r : Rel M) (j : M → M) (U F : M) :=
  ∀ a, r a F ↔ Sub r a U ∧ j a = a

theorem ZFExpansion.fixed_family (z : ZFExpansion A) (U : M) :
    ∃ F, FixedSubsets A.mem A.j U F := by
  obtain ⟨P,hp⟩ := z.core.power U
  obtain ⟨F,hf⟩ := z.sep (eq (.app () v0) v0) Fin.elim0 P
  exact ⟨F,fun a => (hf a).trans (and_congr (hp a) Iff.rfl)⟩

def Q.sepSet (p : Formula Empty (n+1)) : Formula Empty (n+2) :=
  all (iff (mem v0 v1) (conj (mem v0 v2) (p.subst id (push v0 (pars n 3)))))

theorem Q.holds_sepSet (p : Formula Empty (n+1)) (ρ : Val M n) (U b : M) :
    (sepSet p).holds (pureStruct r) (push b (push U ρ)) ↔
      ∀ y, r y b ↔ r y U ∧ p.holds (pureStruct r) (push y ρ) := by
  simp only [sepSet,holds,holds_plug,val_push]
  rfl

theorem FixedSubsets.separate (f : FixedSubsets r j U F)
    (el : Elementary r j) (z : ZFBase r) (fu : j U = U)
    (p : Formula Empty (n+1)) (ρ : Val M n) (fr : FixedVal j ρ) :
    ∃ a, r a F ∧ ∀ y, r y U → (r y a ↔ p.holds (pureStruct r) (push y ρ)) := by
  obtain ⟨b,hb⟩ := z.sep p ρ U
  have im := el (Q.sepSet p) (push b (push U ρ))
  rw [push_map,push_map,show j ∘ ρ = ρ from fr,fu,Q.holds_sepSet,Q.holds_sepSet] at im
  have eq := z.core.ext (j b) b (fun y => (im.mpr hb y).trans (hb y).symm)
  exact ⟨b,(f b).mpr ⟨fun y hy => ((hb y).mp hy).1,eq⟩,
    fun y hy => (hb y).trans (and_iff_right hy)⟩

#print axioms Elementary.fixed_least
#print axioms Elementary.fixed_rank
#print axioms Elementary.fixed_wide
#print axioms ZFExpansion.fixed_family
#print axioms FixedSubsets.separate
end RJ
