import OmegaOrbit
/- Scott 方法的序数部分。在内部对每个输入取最小的可行序数，再取统一严格上界。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {F : Type} {A : Structure F M} {n : Nat}
  {a b i j V W : M}

theorem Ord.union {s : M} (h : ∀ x, r x s → Ord r x) (u : UnionSet r a s) : Ord r a := by
  constructor
  · intro x hx y hy
    obtain ⟨v,hv,xv⟩ := (u x).mp hx
    exact (u y).mpr ⟨v,hv,(h v hv).1 x xv y hy⟩
  · intro x hx
    obtain ⟨v,hv,xv⟩ := (u x).mp hx
    exact (h v hv).2 x xv

theorem Ord.le_of_sub (oa : Ord r a) (ob : Ord r b) (z : ZFBase r) (sub : Sub r a b) :
    a = b ∨ r a b := by
  rcases ordinal_compare z.core z.sep oa ob with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  · exact (z.core.irrefl b (sub b gt)).elim

theorem RankAt.ord (s : RankAt r i V) : Ord r i := by
  obtain ⟨_,t⟩ := s
  exact t.1

theorem RankAt.trans (s : RankAt r i V) : Trans r V := by
  obtain ⟨_,t⟩ := s
  exact t.trans

theorem RankAt.mem (s : RankAt r i V) (t : RankAt r j W) (z : ZFBase r)
    (ij : r i j) : r V W := by
  obtain ⟨q,T⟩ := t
  obtain ⟨U,hU,_⟩ := T.2.1.2 i ij
  have e := s.unique ⟨q,T.lower ij hU⟩ z
  exact e.symm ▸ T.level_mem ij hU

theorem RankAt.mono (s : RankAt r i V) (t : RankAt r j W) (z : ZFBase r)
    (le : i = j ∨ r i j) : Sub r V W := by
  rcases le with rfl | lt
  · exact (s.unique t z) ▸ (show Sub r V V from fun _ h => h)
  · exact t.trans V (s.mem t z lt)

def LeastOrd (r : Rel M) (P : M → Prop) (i : M) :=
  Ord r i ∧ P i ∧ ∀ j, r j i → ¬ P j

namespace Q
open Formula
def leastOrd (p : Formula F (n+1)) : Formula F (n+1) :=
  conj (ord v0) (conj p (all (imp (mem v0 v1)
    (imp (p.subst id (push v0 (pars n 2))) bot))))

theorem holds_leastOrd (A : Structure F M) (p : Formula F (n+1)) (ρ : Val M n) (i : M) :
    (leastOrd p).holds A (push i ρ) ↔ LeastOrd A.mem (fun j => p.holds A (push j ρ)) i := by
  simp only [leastOrd,holds,holds_ord,holds_plug,val_push]
  rfl
end Q

theorem LeastOrd.unique {P : M → Prop} (s : LeastOrd r P i) (t : LeastOrd r P j)
    (z : ZFBase r) : i = j := by
  rcases ordinal_compare z.core z.sep s.1 t.1 with eq | lt | gt
  · exact eq
  · exact (t.2.2 _ lt s.2.1).elim
  · exact (s.2.2 _ gt t.2.1).elim

theorem ZFExpansion.leastOrd (z : ZFExpansion A) (p : Formula F (n+1)) (ρ : Val M n)
    (h : ∃ i, Ord A.mem i ∧ p.holds A (push i ρ)) :
    ∃ j, LeastOrd A.mem (fun i => p.holds A (push i ρ)) j := by
  obtain ⟨i,oi,pi⟩ := h
  obtain ⟨s,su⟩ := z.core.successor i
  have os : Ord A.mem s := oi.succ_properties su
  obtain ⟨b,hb⟩ := z.sep p ρ s
  obtain ⟨j,hj,minim⟩ := z.core.foundation b ⟨i,(hb i).mpr ⟨(su i).mpr (.inr rfl),pi⟩⟩
  obtain ⟨js,pj⟩ := (hb j).mp hj
  exact ⟨j,os.member js,pj,fun k kj pk => minim k ((hb k).mpr ⟨os.1 j js k kj,pk⟩) kj⟩

theorem ZFExpansion.collectOrd (z : ZFExpansion A) (p : Formula F (n+2)) (ρ : Val M n)
    (a : M) (h : ∀ x, A.mem x a → ∃ i, Ord A.mem i ∧ p.holds A (push i (push x ρ))) :
    ∃ b, Ord A.mem b ∧ ∀ x, A.mem x a → ∃ i, A.mem i b ∧ p.holds A (push i (push x ρ)) := by
  obtain ⟨L,hL⟩ := z.rep (Q.leastOrd p) ρ a (by
    intro x hx
    obtain ⟨i,hi⟩ := z.leastOrd p (push x ρ) (h x hx)
    exact ⟨i,(Q.holds_leastOrd _ _ _ _).mpr hi,fun j hj =>
      ((Q.holds_leastOrd _ _ _ _).mp hj).unique hi z.base⟩)
  have ord (i : M) (hi : A.mem i L) : Ord A.mem i := by
    obtain ⟨_,_,s⟩ := (hL i).mp hi
    exact ((Q.holds_leastOrd _ _ _ _).mp s).1
  obtain ⟨u,hu⟩ := z.core.union L
  have ou := Ord.union ord hu
  obtain ⟨b,hb⟩ := z.core.successor u
  refine ⟨b,ou.succ_properties hb,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := z.leastOrd p (push x ρ) (h x hx)
  have il := (hL i).mpr ⟨x,hx,(Q.holds_leastOrd _ _ _ _).mpr hi⟩
  have le := hi.1.le_of_sub ou z.base (fun j hj => (hu j).mpr ⟨i,il,hj⟩)
  exact ⟨i,(hb i).mpr le.symm,hi.2.1⟩

#print axioms Ord.union
#print axioms RankAt.mono
#print axioms LeastOrd.unique
#print axioms ZFExpansion.leastOrd
#print axioms ZFExpansion.collectOrd
end RJ

