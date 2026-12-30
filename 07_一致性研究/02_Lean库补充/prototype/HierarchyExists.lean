import HierarchyUnique
/- 从纯 ZF 建造任意内部序数以下的累积层级。替代仅收集唯一的层，不选取表。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {α β t D : M}

def RankAt (r : Rel M) (α V : M) := ∃ t, Tower r t α V
theorem RankAt.unique {W : M} (a : RankAt r α D) (b : RankAt r α W)
    (z : ZFBase r) : D = W := by
  obtain ⟨_,s⟩ := a
  obtain ⟨_,u⟩ := b
  exact s.unique u z.core z.sep

namespace Q
open Formula
variable {n : Nat} {F : Type}
def rankAt (α V : Term F n) : Formula F n :=
  ex (tower v0 α.up V.up)
def levelMember (t α x : Term F n) : Formula F n :=
  ex (conj (mem v0 α.up) (ex (conj (entry t.up.up v1 v0) (sub x.up.up v0))))

@[simp] theorem holds_rankAt (A : Structure F M) (ρ : Val M n) (α V : Term F n) :
    (rankAt α V).holds A ρ ↔ RankAt A.mem (α.eval A ρ) (V.eval A ρ) := by
  simp only [rankAt,holds,holds_tower,Term.eval_up]
  rfl

@[simp] theorem holds_levelMember (A : Structure F M) (ρ : Val M n) (t α x : Term F n) :
    (levelMember t α x).holds A ρ ↔
      ∃ i, A.mem i (α.eval A ρ) ∧ ∃ W, Entry A.mem (t.eval A ρ) i W ∧ Sub A.mem (x.eval A ρ) W := by
  simp only [levelMember,holds,holds_sub,holds_entry,Term.eval_up]
  rfl
end Q

theorem ZFBase.collect_levels (z : ZFBase r)
    (ih : ∀ β, r β α → ∃ V, RankAt r β V) :
    ∃ b t, ImageSet r α b (RankAt r) ∧
      ∀ β V, Entry r t β V ↔ r β α ∧ RankAt r β V := by
  let p : Formula Empty 2 := Q.rankAt Q.v1 Q.v0
  have spec (i V : M) :
      p.holds (pureStruct r) (push V (push i Fin.elim0)) ↔ RankAt r i V :=
    Q.holds_rankAt _ _ _ _
  have repl := z.rep p Fin.elim0 α
  obtain ⟨b,hb⟩ := repl (by
    intro i hi
    obtain ⟨V,hV⟩ := ih i hi
    exact ⟨V,(spec i V).mpr hV,fun W h => ((spec i W).mp h).unique hV z⟩)
  have ran : ImageSet r α b (RankAt r) := by
    intro V
    exact (hb V).trans (exists_congr fun i => and_congr_right fun _ => spec i V)
  obtain ⟨t,ht⟩ := record_by_separation z.core z.sep p Fin.elim0 α b
  refine ⟨b,t,ran,?_⟩
  intro i V
  refine (ht i V).trans ?_
  exact ⟨fun ⟨hi,_,q⟩ => ⟨hi,(spec i V).mp q⟩,
    fun ⟨hi,h⟩ => ⟨hi,(ran V).mpr ⟨i,hi,h⟩,(spec i V).mpr h⟩⟩

theorem ZFBase.table_of_levels (z : ZFBase r) (o : Ord r α)
    (ih : ∀ β, r β α → ∃ V, RankAt r β V)
    (ht : ∀ β V, Entry r t β V ↔ r β α ∧ RankAt r β V) : Table r t α := by
  constructor
  · intro i _ V W hv hw
    exact ((ht i V).mp hv).2.unique ((ht i W).mp hw).2 z
  intro i hi
  obtain ⟨V,s,S⟩ := ih i hi
  refine ⟨V,(ht i V).mpr ⟨hi,s,S⟩,?_⟩
  have agree (j : M) (hj : r j i) (W : M) : Entry r t j W ↔ Entry r s j W := by
    rw [ht]
    constructor
    · rintro ⟨_,hw⟩
      obtain ⟨U,hu,_⟩ := S.2.1.2 j hj
      have eq := hw.unique ⟨s,S.lower hj hu⟩ z
      exact eq.symm ▸ hu
    · intro hw
      exact ⟨o.1 i hi j hj,s,S.lower hj hw⟩
  intro x
  refine (S.2.2 x).trans ?_
  exact exists_congr fun j => and_congr_right fun hj =>
    exists_congr fun W => and_congr_left fun _ => (agree j hj W).symm

theorem ZFBase.tower_step (z : ZFBase r) (o : Ord r α)
    (ih : ∀ β, r β α → ∃ V, RankAt r β V) : ∃ V, RankAt r α V := by
  obtain ⟨b,t,ran,ht⟩ := z.collect_levels ih
  obtain ⟨u,hu⟩ := z.core.union b
  obtain ⟨P,hP⟩ := z.core.power u
  obtain ⟨V,hV⟩ := z.sep (Q.levelMember Q.v1 Q.v2 Q.v0) (push t (push α Fin.elim0)) P
  refine ⟨V,t,o,z.table_of_levels o ih ht,?_⟩
  intro x
  refine (hV x).trans ((and_congr_right fun _ =>
    Q.holds_levelMember _ _ _ _ _).trans ?_)
  constructor
  · exact And.right
  rintro h
  refine ⟨(hP x).mpr ?_,h⟩
  obtain ⟨i,hi,W,hw,sx⟩ := h
  have wb := (ran W).mpr ⟨i,hi,((ht i W).mp hw).2⟩
  exact fun y hy => (hu y).mpr ⟨W,wb,sx y hy⟩

theorem ZFBase.hierarchy (z : ZFBase r) (o : Ord r α) : ∃ V, RankAt r α V := by
  obtain ⟨s,hs⟩ := z.core.successor α
  have os : Ord r s := o.succ_properties hs
  have aux : ∀ i, r i s → ∃ V, RankAt r i V := by
    refine internal_induction z.core z.sep os.1
      (.ex (Q.rankAt Q.v1 Q.v0)) Fin.elim0 ?_ (fun _ hi => z.tower_step (os.member hi))
    intro i
    simp only [Formula.holds,Q.holds_rankAt]
    rfl
  exact aux α ((hs α).mpr (.inr rfl))

#print axioms RankAt.unique
#print axioms ZFBase.collect_levels
#print axioms ZFBase.table_of_levels
#print axioms ZFBase.tower_step
#print axioms ZFBase.hierarchy
#check ZFBase.hierarchy
end RJ
