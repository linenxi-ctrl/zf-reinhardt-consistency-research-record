import RecursionGraph
/- 两个类函数解释共用的 ZF 模式。内部自然数可非标准，归纳只对带参数的可定义谓词成立。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {F : Type} {A : Structure F M} {n : Nat}
  {w s x y : M}

structure ZFExpansion (A : Structure F M) : Prop where
  core : Core A.mem
  sep : Separation A
  rep : Replacement A

theorem ModelOfZFJ.expansion {B : SetStructure M} (t : ModelOfZFJ B) : ZFExpansion B :=
  ⟨t.core,t.separation,t.replacement⟩

theorem ZFBase.expansion (z : ZFBase r) : ZFExpansion (pureStruct r) :=
  ⟨z.core,z.sep,z.rep⟩

theorem ZFExpansion.base (z : ZFExpansion A) : ZFBase A.mem := by
  have conv {d : Nat} (p : Formula Empty d) (ρ : Val M d) :
      (p.subst (G := F) Empty.elim Term.var).holds A ρ = p.holds (pureStruct A.mem) ρ := by
    apply propext
    rw [Formula.holds_subst,Q.reduct_empty]
    rfl
  refine ⟨z.core,?_,?_⟩
  · intro n p ρ a
    have h := z.sep (p.subst Empty.elim Term.var) ρ a
    simp only [conv] at h
    exact h
  · intro n p ρ a
    have h := z.rep (p.subst Empty.elim Term.var) ρ a
    simp only [conv] at h
    exact h

def Omega (r : Rel M) (w : M) :=
  InductiveSet r w ∧ ∀ v, InductiveSet r v → Sub r w v

namespace Q
open Formula
def inOmega (x : Term F n) := all (imp (inductiveSet v0) (mem x.up v0))
def omegaSet (w : Term F n) := conj (inductiveSet w) (all (imp (inductiveSet v0) (sub w.up v0)))

@[simp] theorem holds_inOmega (A : Structure F M) (ρ : Val M n) (x : Term F n) :
    (inOmega x).holds A ρ ↔ ∀ v, InductiveSet A.mem v → A.mem (x.eval A ρ) v := by
  simp only [inOmega,holds,holds_inductiveSet,Term.eval_up]
  rfl

@[simp] theorem holds_omegaSet (A : Structure F M) (ρ : Val M n) (w : Term F n) :
    (omegaSet w).holds A ρ ↔ Omega A.mem (w.eval A ρ) := by
  simp only [omegaSet,holds,holds_inductiveSet,holds_sub,Term.eval_up]
  rfl
end Q

theorem EmptySet.unique (a : EmptySet r x) (b : EmptySet r y) (c : Core r) : x = y :=
  c.ext _ _ (fun z => ⟨fun h => (a z h).elim,fun h => (b z h).elim⟩)

theorem Succ.unique (a : Succ r x s) (b : Succ r y s) (c : Core r) : x = y :=
  c.ext _ _ (fun z => (a z).trans (b z).symm)

theorem InductiveSet.zero (h : InductiveSet r w) (c : Core r) (e : EmptySet r x) : r x w := by
  obtain ⟨z,hz,h0⟩ := h.1
  exact (h0.unique e c) ▸ hz

theorem InductiveSet.next (h : InductiveSet r w) (c : Core r)
    (hx : r x w) (suc : Succ r y x) : r y w := by
  obtain ⟨v,hv,vs⟩ := h.2 _ hx
  exact (vs.unique suc c) ▸ hv

theorem ZFBase.naturals (z : ZFBase r) : ∃ w, Omega r w := by
  obtain ⟨a,ha⟩ := z.core.infinity
  obtain ⟨w,hw⟩ := z.sep (Q.inOmega Q.v0) Fin.elim0 a
  have spec (x : M) : r x w ↔ ∀ v, InductiveSet r v → r x v := by
    refine (hw x).trans ((and_congr_right fun _ => Q.holds_inOmega _ _ _).trans ?_)
    exact ⟨And.right,fun h => ⟨h a ha,h⟩⟩
  refine ⟨w,⟨?_,?_⟩,fun v hv t ht => (spec t).mp ht v hv⟩
  · obtain ⟨e,he⟩ := z.core.empty
    exact ⟨e,(spec e).mpr (fun _ h => h.zero z.core he),he⟩
  · intro x hx
    obtain ⟨y,hy⟩ := z.core.successor x
    exact ⟨y,(spec y).mpr (fun v h => h.next z.core ((spec x).mp hx v h) hy),hy⟩

theorem Omega.unique (a : Omega r x) (b : Omega r y) (c : Core r) : x = y :=
  c.ext _ _ (fun v => ⟨a.2 y b.1 v,b.2 x a.1 v⟩)

theorem Omega.induct (o : Omega A.mem w) (z : ZFExpansion A)
    {P : M → Prop} (p : Formula F (n+1)) (ρ : Val M n)
    (spec : ∀ i, p.holds A (push i ρ) ↔ P i)
    (zero : ∀ i, EmptySet A.mem i → P i)
    (next : ∀ i, A.mem i w → P i → ∀ v, Succ A.mem v i → P v) :
    ∀ i, A.mem i w → P i := by
  obtain ⟨b,hb⟩ := z.sep p ρ w
  have eq (i : M) : A.mem i b ↔ A.mem i w ∧ P i :=
    (hb i).trans (and_congr_right fun _ => spec i)
  have h : InductiveSet A.mem b := by
    constructor
    · obtain ⟨e,he,em⟩ := o.1.1
      exact ⟨e,(eq e).mpr ⟨he,zero e em⟩,em⟩
    · intro i hi
      obtain ⟨iw,hp⟩ := (eq i).mp hi
      obtain ⟨v,hv,su⟩ := o.1.2 i iw
      exact ⟨v,(eq v).mpr ⟨hv,next i iw hp v su⟩,su⟩
  exact fun i hi => ((eq i).mp (o.2 b h i hi)).2

theorem Omega.ordinal (o : Omega r w) (z : ZFBase r) : Ord r w := by
  have sub : ∀ i, r i w → Sub r i w := by
    refine o.induct z.expansion (Q.sub Q.v0 Q.v1) (push w Fin.elim0)
      (fun _ => Q.holds_sub _ _ _ _) (fun _ e x hx => (e x hx).elim) ?_
    intro i hi ih v su x hx
    rcases (su x).mp hx with h | h
    · exact ih x h
    · exact h.symm ▸ hi
  have ord : ∀ i, r i w → Ord r i := by
    refine o.induct z.expansion (Q.ord Q.v0) Fin.elim0
      (fun _ => Q.holds_ord _ _ _) ?_ (fun _ _ ih _ su => ih.succ_properties su)
    intro i e
    exact ⟨fun x hx => (e x hx).elim,fun x hx => (e x hx).elim⟩
  exact ⟨sub,fun i hi => (ord i hi).1⟩

theorem Elementary.fix_omega {j : M → M} (h : Elementary r j) (c : Core r)
    (o : Omega r w) : j w = w := by
  have e := h (Q.omegaSet Q.v0) (push w Fin.elim0)
  rw [Q.holds_omegaSet,Q.holds_omegaSet] at e
  exact (e.mpr o).unique o c

theorem Omega.fixed (o : Omega A.mem w) (z : ZFExpansion A) (f : F)
    (h : Elementary A.mem (A.op f)) : FixesBelow A.mem (A.op f) w := by
  refine o.induct z (.eq (.app f Q.v0) Q.v0) Fin.elim0 (fun _ => Iff.rfl) ?_ ?_
  · intro i ei
    exact ((h.map_empty i).mpr ei).unique ei z.core
  · intro i _ ih v su
    have e := h (Q.succ Q.v0 Q.v1) (push v (push i Fin.elim0))
    rw [Q.holds_succ,Q.holds_succ] at e
    have im : Succ A.mem (A.op f v) (A.op f i) := e.mpr su
    rw [ih] at im
    exact im.unique su z.core

#print axioms ZFExpansion.base
#print axioms ZFBase.naturals
#print axioms Omega.induct
#print axioms Omega.ordinal
#print axioms Elementary.fix_omega
#print axioms Omega.fixed
end RJ

