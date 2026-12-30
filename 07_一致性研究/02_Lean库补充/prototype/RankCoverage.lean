import OrdinalCollection
/- 证明每个集合落入某个内部 V_α，并由替代导出带类参数的收集。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {F : Type} {A : Structure F M} {n : Nat}
  {a b i j V W : M}

theorem ZFBase.transitive_cover (z : ZFBase r) (a : M) :
    ∃ b, r a b ∧ Trans r b := by
  obtain ⟨w,o⟩ := z.naturals
  obtain ⟨s,hs⟩ := z.core.pair a a
  have fn (x : M) : ∃ y, UnionSet r y x ∧ ∀ u, UnionSet r u x → u = y := by
    obtain ⟨y,hy⟩ := z.core.union x
    exact ⟨y,hy,fun u hu => z.core.ext _ _ (fun t => (hu t).trans (hy t).symm)⟩
  obtain ⟨t,ht⟩ := z.expansion.orbit o s (Q.union Q.v0 Q.v1)
    (fun _ _ => Q.holds_union _ _ _ _) fn
  obtain ⟨c,hc⟩ := ht.range z
  obtain ⟨b,hb⟩ := z.core.union c
  obtain ⟨e,he,em⟩ := o.1.1
  refine ⟨b,(hb a).mpr ⟨s,(hc s).mpr ⟨e,he,ht.zero e em⟩,(hs a).mpr (.inl rfl)⟩,?_⟩
  intro x hx y hy
  obtain ⟨v,hv,xv⟩ := (hb x).mp hx
  obtain ⟨m,hm,mv⟩ := (hc v).mp hv
  obtain ⟨k,hk,su⟩ := o.1.2 m hm
  obtain ⟨u,ku⟩ := ht.total k hk
  have un := ht.next m hm k su v u mv ku
  exact (hb y).mpr ⟨u,(hc u).mpr ⟨k,hk,ku⟩,(un y).mpr ⟨x,xv,hy⟩⟩

def Ranked (r : Rel M) (x : M) := ∃ i V, RankAt r i V ∧ r x V

namespace Q
open Formula
def atRank (x i : Term F n) : Formula F n :=
  ex (conj (rankAt i.up v0) (mem x.up v0))
def ranked (x : Term F n) : Formula F n := ex (atRank x.up v0)

@[simp] theorem holds_atRank (A : Structure F M) (ρ : Val M n) (x i : Term F n) :
    (atRank x i).holds A ρ ↔
      ∃ V, RankAt A.mem (i.eval A ρ) V ∧ A.mem (x.eval A ρ) V := by
  simp only [atRank,holds,holds_rankAt,Term.eval_up]
  rfl

@[simp] theorem holds_ranked (A : Structure F M) (ρ : Val M n) (x : Term F n) :
    (ranked x).holds A ρ ↔ Ranked A.mem (x.eval A ρ) := by
  simp only [ranked,holds,holds_atRank,Term.eval_up]
  rfl
end Q

theorem RankAt.above_sub (s : RankAt r i V) (t : RankAt r j W) (z : ZFBase r)
    (ij : r i j) (sub : Sub r a V) : r a W := by
  obtain ⟨_,T⟩ := t
  exact T.2.2.subsets V (s.mem ⟨_,T⟩ z ij) a sub

theorem ZFBase.ranked_step (z : ZFBase r) (a : M)
    (ih : ∀ x, r x a → Ranked r x) : Ranked r a := by
  let p : Formula Empty 2 := Q.atRank Q.v1 Q.v0
  have spec (x i : M) : p.holds (pureStruct r) (push i (push x Fin.elim0)) ↔
      ∃ V, RankAt r i V ∧ r x V := Q.holds_atRank _ _ _ _
  obtain ⟨b,ob,hb⟩ := z.expansion.collectOrd p Fin.elim0 a (by
    intro x hx
    obtain ⟨i,V,hv,xv⟩ := ih x hx
    exact ⟨i,hv.ord,(spec x i).mpr ⟨V,hv,xv⟩⟩)
  obtain ⟨W,hw⟩ := z.hierarchy ob
  have sub : Sub r a W := by
    intro x hx
    obtain ⟨i,hi,pix⟩ := hb x hx
    obtain ⟨V,hv,xv⟩ := (spec x i).mp pix
    exact hv.mono hw z (.inr hi) x xv
  obtain ⟨j,su⟩ := z.core.successor b
  obtain ⟨U,hU⟩ := z.hierarchy (ob.succ_properties su)
  exact ⟨j,U,hU,hw.above_sub hU z ((su b).mpr (.inr rfl)) sub⟩

theorem ZFBase.ranked (z : ZFBase r) (a : M) : Ranked r a := by
  obtain ⟨b,ab,tr⟩ := z.transitive_cover a
  exact internal_induction z.core z.sep tr (Q.ranked Q.v0) Fin.elim0
    (fun _ => Q.holds_ranked _ _ _) (fun x _ => z.ranked_step x) _ ab

namespace Q
open Formula
def witnessRank (p : Formula F (n+2)) : Formula F (n+2) :=
  ex (conj (atRank v0 v1) (p.subst id (push v0 (push v2 (pars n 3)))))

theorem holds_witnessRank (A : Structure F M) (p : Formula F (n+2))
    (ρ : Val M n) (x i : M) :
    (witnessRank p).holds A (push i (push x ρ)) ↔
      ∃ y, (∃ V, RankAt A.mem i V ∧ A.mem y V) ∧ p.holds A (push y (push x ρ)) := by
  simp only [witnessRank,holds,holds_atRank,holds_plug,val_push]
  rfl
end Q

theorem ZFExpansion.collection (z : ZFExpansion A) (p : Formula F (n+2))
    (ρ : Val M n) (a : M) :
    ∃ b, ∀ x, A.mem x a → (∃ y, p.holds A (push y (push x ρ))) →
      ∃ y, A.mem y b ∧ p.holds A (push y (push x ρ)) := by
  obtain ⟨s,hs⟩ := z.sep (.ex p) ρ a
  obtain ⟨k,ok,bound⟩ := z.collectOrd (Q.witnessRank p) ρ s (by
    intro x hx
    obtain ⟨y,hy⟩ := (show ∃ y, p.holds A (push y (push x ρ)) from ((hs x).mp hx).2)
    obtain ⟨i,V,hv,yv⟩ := z.base.ranked y
    exact ⟨i,hv.ord,(Q.holds_witnessRank A p ρ x i).mpr ⟨y,⟨V,hv,yv⟩,hy⟩⟩)
  obtain ⟨B,hB⟩ := z.base.hierarchy ok
  refine ⟨B,?_⟩
  intro x hx ex
  obtain ⟨i,ik,e⟩ := bound x ((hs x).mpr ⟨hx,ex⟩)
  obtain ⟨y,⟨V,hv,yv⟩,hy⟩ := (Q.holds_witnessRank A p ρ x i).mp e
  exact ⟨y,hv.mono hB z.base (.inr ik) y yv,hy⟩

#print axioms ZFBase.transitive_cover
#print axioms ZFBase.ranked_step
#print axioms ZFBase.ranked
#print axioms ZFExpansion.collection
end RJ

