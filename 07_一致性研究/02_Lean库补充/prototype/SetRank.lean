import RankCoverage
/- 集合的秩取为使 x ⊆ V_i 的最小内部序数 i。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {F : Type} {n : Nat} {i j a b V W : M}

def AtMost (r : Rel M) (a i : M) := ∃ V, RankAt r i V ∧ Sub r a V
def RankOf (r : Rel M) (a i : M) := LeastOrd r (AtMost r a) i

namespace Q
open Formula
def atMost (a i : Term F n) :=
  ex (conj (rankAt i.up v0) (sub a.up v0))
def rankOf (a i : Term F n) :=
  conj (ord i) (conj (atMost a i) (all (imp (mem v0 i.up) (imp (atMost a.up v0) bot))))
variable (A : Structure F M) (ρ : Val M n)

@[simp] theorem holds_atMost (a i : Term F n) :
    (atMost a i).holds A ρ ↔ AtMost A.mem (a.eval A ρ) (i.eval A ρ) := by
  simp only [atMost,holds,holds_rankAt,holds_sub,Term.eval_up]
  rfl
@[simp] theorem holds_rankOf (a i : Term F n) :
    (rankOf a i).holds A ρ ↔ RankOf A.mem (a.eval A ρ) (i.eval A ρ) := by
  simp only [rankOf,holds,holds_ord,holds_atMost,Term.eval_up]
  rfl
end Q

theorem RankAt.mem_iff (h : RankAt r i V) (z : ZFBase r) (a : M) :
    r a V ↔ ∃ j, r j i ∧ AtMost r a j := by
  constructor
  · intro ha
    obtain ⟨t,s⟩ := h
    obtain ⟨j,hj,W,hw,sub⟩ := (s.2.2 a).mp ha
    exact ⟨j,hj,W,⟨t,s.lower hj hw⟩,sub⟩
  · rintro ⟨j,hj,W,hw,sub⟩
    exact hw.above_sub h z hj sub

theorem ZFBase.rankOf (z : ZFBase r) (a : M) : ∃ i, RankOf r a i := by
  obtain ⟨k,V,hv,av⟩ := z.ranked a
  obtain ⟨j,hj,sub⟩ := (hv.mem_iff z a).mp av
  let p : Formula Empty 2 := Q.atMost Q.v1 Q.v0
  have e (i : M) : p.holds (pureStruct r) (push i (push a Fin.elim0)) ↔ AtMost r a i :=
    Q.holds_atMost _ _ _ _
  obtain ⟨i,oi,s,least⟩ := z.expansion.leastOrd p (push a Fin.elim0)
    ⟨j,hv.ord.member hj,(e j).mpr sub⟩
  exact ⟨i,oi,(e i).mp s,fun u hu h => least u hu ((e u).mpr h)⟩

theorem RankOf.ord (h : RankOf r a i) : Ord r i := h.1
theorem RankOf.bound (h : RankOf r a i) : AtMost r a i := h.2.1

theorem RankOf.unique (h : RankOf r a i) (k : RankOf r a j) (z : ZFBase r) : i = j :=
  LeastOrd.unique h k z

theorem RankOf.mem_iff (h : RankOf r a i) (z : ZFBase r) (k : RankAt r j W) :
    r a W ↔ r i j := by
  rw [k.mem_iff z]
  constructor
  · rintro ⟨v,vj,av⟩
    rcases ordinal_compare z.core z.sep h.1 (k.ord.member vj) with eq | lt | gt
    · exact eq.symm ▸ vj
    · exact k.ord.1 v vj _ lt
    · exact (h.2.2 v gt av).elim
  · exact fun ij => ⟨i,ij,h.bound⟩

theorem RankOf.lower (h : RankOf r a i) (k : RankOf r b j) (z : ZFBase r)
    (ab : r a b) : r i j := by
  obtain ⟨V,hv,sub⟩ := k.bound
  exact (h.mem_iff z hv).mp (sub a ab)

theorem RankOf.sub (h : RankOf r a i) (z : ZFBase r) (k : RankAt r i V) : Sub r a V := by
  obtain ⟨W,hw,sub⟩ := h.bound
  exact (hw.unique k z) ▸ sub

#print axioms Q.holds_rankOf
#print axioms RankAt.mem_iff
#print axioms ZFBase.rankOf
#print axioms RankOf.mem_iff
#print axioms RankOf.lower
end RJ

