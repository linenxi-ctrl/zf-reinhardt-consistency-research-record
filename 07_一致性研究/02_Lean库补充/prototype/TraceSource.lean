import OrdinalEquivalence
/- 直接在支撑上要求子集截面齐全。序数部分目前保留原序型，随后推导无界版本。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {U : M → M} {X D s d k : M}
  {A : SetStructure M}

def HasSubsets (r : Rel M) (X D : M) := ∀ B, Sub r B X → r B D

def Traces (r : Rel M) (U : M → M) :=
  ∀ D X, Sub r X D → HasSubsets r X D → Large r (U D) (Trace r X)

namespace Q
open Formula
variable {F : Type} {n : Nat}
def hasSubsets (X D : Term F n) :=
  all (imp (sub v0 X.up) (mem v0 D.up))
def traces : Sentence Unit :=
  all (all (imp (sub v0 v1) (imp (hasSubsets v0 v1) (large (.app () v1) (trace v1 v0)))))

@[simp] theorem holds_hasSubsets (A : Structure F M) (ρ : Val M n) (X D : Term F n) :
    (hasSubsets X D).holds A ρ ↔ HasSubsets A.mem (X.eval A ρ) (D.eval A ρ) := by
  simp only [hasSubsets,holds,holds_sub,Term.eval_up]
  rfl

theorem holds_traces (B : SetStructure M) (τ : Val M 0) :
    traces.holds B τ ↔ Traces B.mem B.j := by
  simp only [traces,holds,holds_sub,holds_hasSubsets,holds_large,holds_trace]
  rfl
end Q

theorem Seed.trace (h : Seed A.mem A.j D s) (z : ZFExpansion A)
    (el : Elementary A.mem A.j) (power : HasSubsets A.mem X D) :
    Trace A.mem (A.j X) s := by
  intro a as' ax
  obtain ⟨B,hB⟩ := z.sep (.mem (.app () v0) v1) (push a Fin.elim0) X
  have eq (u : M) : A.mem u B ↔ A.mem u X ∧ A.mem (A.j u) a := hB u
  have bx : Sub A.mem B X := fun t ht => ((eq t).mp ht).1
  refine ⟨A.j B,(h _).mpr ⟨B,power B bx,rfl⟩,(el.map_sub B X).mpr bx,?_⟩
  intro y
  constructor
  · intro ya
    have ys := as' _ ya
    obtain ⟨u,_,rfl⟩ := (h y).mp ys
    exact ⟨(el.embedding.map_mem u B).mpr ((eq u).mpr
      ⟨(el.embedding.map_mem _ _).mp (ax _ ya),ya⟩),ys⟩
  · rintro ⟨yb,ys⟩
    obtain ⟨u,_,rfl⟩ := (h y).mp ys
    exact ((eq u).mp ((el.embedding.map_mem _ _).mp yb)).2

theorem Derivation.traces (u : Derivation A.mem A.j U) (t : ModelOfZFJ A) :
    Traces A.mem U := by
  intro D X _ power
  obtain ⟨s,hs,m⟩ := u D
  have hit := hs.trace t.expansion t.elementary power
  have e := m.event hs t.expansion.base t.elementary (Q.trace v1 v0) (push X Fin.elim0)
  exact (e.mpr ((Q.holds_trace _ _ _ _).mpr hit)).mono
    (fun _ h => (Q.holds_trace _ _ _ _).mp h)

theorem System.trace_samples (c : System r U) (tr : Traces r U) (z : ZFBase r)
    (s : RankAt r k D) : Large r (U D) (Sample r k D) := by
  have q := c.measure D
  have all := (((q.univ.and q (q.extensional z s.trans)).and q (q.ranks z s)).and q
    (q.levels z s))
  have full : Large r (U D) (fun H => ∀ X, r X H → Trace r X H) := by
    obtain ⟨_,t⟩ := s
    exact q.diag z.expansion (Q.trace v1 v0) Fin.elim0
      (fun _ _ => Q.holds_trace _ _ _ _) (fun X hx => tr D X (t.trans X hx) (t.2.2.subsets X hx))
  refine (all.and q full).mono ?_
  rintro _ ⟨⟨⟨⟨a,b⟩,d⟩,e⟩,f⟩
  exact ⟨a,b,d,e,f⟩

theorem System.trace_coherent (c : System r U) (tr : Traces r U) (ord : OrdLayers r U)
    (z : ZFBase r) : Coherent r U := by
  refine ⟨c.measure,c.project,c.properLevel,?_⟩
  intro a
  obtain ⟨i,V,hv,av⟩ := z.ranked a
  obtain ⟨k,ok,ik,big⟩ := ord i hv.ord
  obtain ⟨D,t,rank⟩ := z.hierarchy ok
  have sub := rank.ordinal_subset z.core z.sep
  have samp := c.trace_samples tr z (show RankAt r k D from ⟨t,rank⟩)
  refine ⟨D,hv.mono ⟨t,rank⟩ z (.inr ik) a av,⟨k,t,rank⟩,
    (samp.and (c.measure D) (big.pull (c.project k D sub))).mono ?_⟩
  rintro H ⟨s,K,m,q⟩
  exact s.copy z ⟨t,rank⟩ m q

#print axioms Q.holds_traces
#print axioms Seed.trace
#print axioms Derivation.traces
#print axioms System.trace_samples
#print axioms System.trace_coherent
end RJ.UF

