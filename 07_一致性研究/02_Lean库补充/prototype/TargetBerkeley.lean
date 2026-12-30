import FirstFixed
import InaccessibleSource
/- 反向校准。最小失败下界和最小失败高度都可用固定参数纯定义。
   因而两者都被 j 固定，直接在后者限制 j 即排除失败。 -/
set_option autoImplicit false
namespace RJ
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {A : SetStructure M} {j : M → M}
  {b k a d D : M}

def MissHeight (r : Rel M) (b a d : M) :=
  (b = d ∨ r b d) ∧ ∃ D, RankAt r d D ∧
    ¬ ∃ p G, r a p ∧ r p b ∧ SelfGraph r D G p
def MissBound (r : Rel M) (b a : M) :=
  r a b ∧ ∃ d, Ord r d ∧ MissHeight r b a d

def Q.missHeight : Formula Empty 3 :=
  conj (disj (eq v2 v0) (mem v2 v0))
    (ex (conj (rankAt v1 v0) (imp (ex (ex (conj (mem v4 v1)
      (conj (mem v1 v5) (selfGraph v2 v0 v1))))) bot)))
def Q.missBound : Formula Empty 2 :=
  conj (mem v0 v1) (ex (conj (ord v0) missHeight))

theorem Q.holds_missHeight (r : Rel M) (b a d : M) :
    Q.missHeight.holds (pureStruct r) (push d (push a (push b Fin.elim0))) ↔
      MissHeight r b a d := by
  simp only [Q.missHeight,holds,holds_rankAt,holds_selfGraph]
  rfl
theorem Q.holds_missBound (r : Rel M) (b a : M) :
    Q.missBound.holds (pureStruct r) (push a (push b Fin.elim0)) ↔ MissBound r b a := by
  simp only [Q.missBound,holds,holds_ord,Q.holds_missHeight]
  rfl

theorem CriticalPoint.self_at (cp : CriticalPoint A.mem A.j k)
    (el : Elementary A.mem A.j) (z : ZFExpansion A) (s : RankAt A.mem d D)
    (kd : A.mem k d) (fd : A.j d = d) : ∃ G, SelfGraph A.mem D G k := by
  have f := el.fixed_rank z.base s fd
  obtain ⟨G,h⟩ := z.restrict_graph D
  obtain ⟨t,tow⟩ := s
  have sm := tow.ordinal_subset z.core z.base.sep k kd
  have im := (el.embedding.map_mem _ _).mpr sm
  rw [f] at im
  refine ⟨G,h.graph el f,⟨sm,cp.ordinal,?_,A.j k,im,(h _ _).mpr ⟨sm,im,rfl⟩,cp.higher⟩,
    h.internal el z f⟩
  intro x hx
  have xd := tow.ordinal_subset z.core z.base.sep x (tow.1.1 k kd x hx)
  exact (h _ _).mpr ⟨xd,xd,cp.fixedBelow _ hx⟩

theorem FirstFixed.no_miss (f : FirstFixed A.mem A.j k b)
    (cp : CriticalPoint A.mem A.j k) (el : Elementary A.mem A.j) (z : ZFExpansion A) :
    ∀ a, ¬ MissBound A.mem b a := by
  intro u hu
  obtain ⟨a,ma⟩ := z.base.expansion.leastOrd Q.missBound (push b Fin.elim0)
    ⟨u,f.ord.member hu.1,(Q.holds_missBound _ _ _).mpr hu⟩
  have fb := (fixed_nil A.j).cons f.fixed
  have fa := el.fixed_least z.base _ _ fb ma
  obtain ⟨ab,v,ov,hv⟩ := (Q.holds_missBound _ _ _).mp ma.2.1
  have ak := f.gap a ab fa
  obtain ⟨d,md⟩ := z.base.expansion.leastOrd Q.missHeight (push a (push b Fin.elim0))
    ⟨v,ov,(Q.holds_missHeight _ _ _ _).mpr hv⟩
  have fd := el.fixed_least z.base _ _ (fb.cons fa) md
  obtain ⟨le,D,s,fail⟩ := (Q.holds_missHeight _ _ _ _).mp md.2.1
  have kd : A.mem k d := by
    rcases le with e | bd
    · exact e ▸ f.above
    · exact md.1.1 _ bd _ f.above
  obtain ⟨G,g⟩ := cp.self_at el z s kd fd
  exact fail ⟨k,G,ak,f.above,g⟩

theorem FirstFixed.berkeley (f : FirstFixed A.mem A.j k b)
    (cp : CriticalPoint A.mem A.j k) (el : Elementary A.mem A.j) (z : ZFExpansion A) :
    RankBerkeley A.mem b := by
  refine ⟨f.uncountable cp el z,?_⟩
  intro a d ab od le D s
  exact Classical.byContradiction fun no =>
    f.no_miss cp el z a ⟨ab,d,od,le,D,s,no⟩

theorem ModelOfZFJ.rank_berkeley (t : ModelOfZFJ A) :
    ∃ k b, CriticalPoint A.mem A.j k ∧ FirstFixed A.mem A.j k b ∧ RankBerkeley A.mem b := by
  obtain ⟨k,cp⟩ := t.critical
  obtain ⟨b,f⟩ := cp.first_fixed t.elementary t.expansion
  exact ⟨k,b,cp,f,f.berkeley cp t.elementary t.expansion⟩

abbrev S_RB : Theory Empty := extendZF (ex (rankBerkeley v0))

theorem ModelOfZFJ.berkeley_reduct (t : ModelOfZFJ A) : (pureStruct A.mem).models S_RB := by
  obtain ⟨_,b,_,_,rb⟩ := t.rank_berkeley
  exact extendZF_iff.mpr ⟨t.expansion.base,b,(holds_rankBerkeley _ _ _).mpr rb⟩

theorem Berkeley.target_to_single (c : Y.Con ZFJ) : Y.Con S_RB := by
  obtain ⟨_,_,m⟩ := Y.completeness Y.unitCode c
  exact Y.soundness ((models_iff _).mp m).berkeley_reduct

#print axioms Q.holds_missBound
#print axioms CriticalPoint.self_at
#print axioms FirstFixed.no_miss
#print axioms FirstFixed.berkeley
#print axioms ModelOfZFJ.rank_berkeley
#print axioms ModelOfZFJ.berkeley_reduct
#print axioms Berkeley.target_to_single
#check ModelOfZFJ.rank_berkeley
#check Berkeley.target_to_single
end RJ
