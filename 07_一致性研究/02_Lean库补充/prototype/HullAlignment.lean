import WeakSource
/- 任意传递目标类 N 上的初等映射都有 N = ⋃_{x∈V} j(x)。
   相对化到 Hull 没有先把目标类设成整个 V，也没有额外加入共尾性公理。 -/
set_option autoImplicit false
namespace RJ.Inner
open RJ.Q
universe u
variable {M : Type u} {A : SetStructure M} {H : M → Prop} {r : Rel M}

structure ClassMap (A : SetStructure M) (H : M → Prop) : Prop where
  down : Down A.mem H
  lands : ∀ x, H (A.j x)
  elem : ∀ {n} (p : Formula Empty n) (ρ : Val M n),
    p.holds (pureH A.mem H) (fun i => ⟨A.j (ρ i),lands (ρ i)⟩) ↔
      p.holds (pureStruct A.mem) ρ

namespace ClassMap
variable (h : ClassMap A H)
include h
def image (x : M) : Dom H := ⟨A.j x,h.lands x⟩

theorem base (z : ZFBase A.mem) : ZFBase (relation A.mem H) := by
  obtain ⟨x,_⟩ := z.core.empty
  refine ZFBase.iff_models.mpr ⟨⟨h.image x⟩,?_⟩
  intro p hp τ
  have eq : τ = h.image ∘ (Fin.elim0 : Val M 0) := funext (fun i => Fin.elim0 i)
  rw [eq]
  exact (h.elem p Fin.elim0).mpr ((ZFBase.iff_models.mp z).2 _ hp Fin.elim0)

theorem mem (x y : M) : A.mem (A.j x) (A.j y) ↔ A.mem x y :=
  h.elem (.mem v0 v1) (push x (push y Fin.elim0))

theorem ord (x : M) : Ord A.mem (A.j x) ↔ Ord A.mem x := by
  have e := h.elem (RJ.Q.ord v0) (push x Fin.elim0)
  rw [holds_ord,holds_ord] at e
  exact (h.down.ord (x := h.image x)).symm.trans e

theorem rank (k D : M) :
    RankAt (relation A.mem H) (h.image k) (h.image D) ↔ RankAt A.mem k D := by
  have e := h.elem (rankAt v0 v1) (push k (push D Fin.elim0))
  rw [holds_rankAt,holds_rankAt] at e
  exact e

theorem ord_le (z : ZFExpansion A) {i : M} (o : Ord A.mem i) : Sub A.mem i (A.j i) := by
  obtain ⟨s,su⟩ := z.core.successor i
  have os : Ord A.mem s := o.succ_properties su
  have le : ∀ a, A.mem a s → Sub A.mem a (A.j a) := by
    refine internal_induction z.core z.sep os.1
      (RJ.Q.sub v0 (.app () v0)) Fin.elim0 (fun _ => holds_sub _ _ _ _) ?_
    intro a ha ih b hb
    have ob := (os.member ha).member hb
    have e := ob.le_of_sub ((h.ord b).mpr ob) z.base (ih b hb)
    have im := (h.mem _ _).mpr hb
    rcases e with eq | lt
    · exact eq.symm ▸ im
    · exact ((h.ord a).mpr (os.member ha)).1 _ im _ lt
  exact le _ ((su i).mpr (.inr rfl))

theorem hull_eq (z : ZFExpansion A) : H = Hull A := by
  have m := h.base z.base
  funext x
  apply propext
  constructor
  · intro hx
    obtain ⟨i,Y,t,xy⟩ := m.ranked (⟨x,hx⟩ : Dom H)
    have oi := h.down.ord.mp t.ord
    obtain ⟨V,v⟩ := z.base.hierarchy oi
    have hi := (h.rank _ _).mpr v
    have sub : Sub (relation A.mem H) i (h.image i.val) := h.down.sub.mpr (h.ord_le z oi)
    exact ⟨V,t.mono hi m (t.ord.le_of_sub hi.ord m sub) _ xy⟩
  · rintro ⟨y,hy⟩
    exact h.down _ (h.lands y) _ hy

theorem weak (z : ZFExpansion A) (c : CriticalWitness A.mem A.j) (u : Double A.mem H) :
    Weak A := by
  have eq := h.hull_eq z
  subst H
  exact ⟨z,h.down,u,h.lands,h.elem,c⟩
end ClassMap

theorem weak_iff_class (A : SetStructure M) :
    Weak A ↔ ZFExpansion A ∧ CriticalWitness A.mem A.j ∧
      ∃ H : M → Prop, ClassMap A H ∧ Double A.mem H :=
  ⟨fun h => ⟨h.zf,h.crit,Hull A,⟨h.down,h.lands,h.elem⟩,h.double⟩,
    fun ⟨z,c,_,h,u⟩ => h.weak z c u⟩

#print axioms ClassMap.base
#print axioms ClassMap.ord_le
#print axioms ClassMap.hull_eq
#print axioms ClassMap.weak
#print axioms weak_iff_class
#check weak_iff_class
end RJ.Inner
