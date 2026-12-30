import CountableDiagonal
/- 高度只需在测度一意义下无界。用最小能超过当前序型的支撑作内部递推。
   递推序列由 U 定义，无需可数选择。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {A : SetStructure M} {U : M → M}
  {i k a b : M}

def Longer (r : Rel M) (i H : M) := ∃ j, Ord r j ∧ r i j ∧ IsCopy r j H
def Reaches (r : Rel M) (U : M → M) (i k : M) := Large r (U k) (Longer r i)
def UnboundedOrder (r : Rel M) (U : M → M) :=
  ∀ i, Ord r i → ∃ k, Ord r k ∧ Reaches r U i k
def NextIndex (r : Rel M) (U : M → M) (i k : M) :=
  (Ord r i ∧ LeastOrd r (Reaches r U i) k) ∨ (¬ Ord r i ∧ k = i)

namespace Q
open Formula
variable {F : Type} {n : Nat}
def longer (i H : Term F n) :=
  ex (conj (ord v0) (conj (mem i.up v0) (isCopy v0 H.up)))
def reaches (i k : Term Unit n) :=
  large (.app () k) (longer i.up v0)
def unboundedOrder : Sentence Unit :=
  all (imp (ord v0) (ex (conj (ord v0) (reaches v1 v0))))
def nextIndex : Formula Unit 2 :=
  disj (conj (ord v1) (leastOrd (reaches v1 v0))) (conj (imp (ord v1) bot) (eq v0 v1))

@[simp] theorem holds_longer (B : Structure F M) (ρ : Val M n) (i H : Term F n) :
    (longer i H).holds B ρ ↔ Longer B.mem (i.eval B ρ) (H.eval B ρ) := by
  simp only [longer,holds,holds_ord,holds_isCopy,Term.eval_up]
  rfl

@[simp] theorem holds_reaches (B : SetStructure M) (ρ : Val M n) (i k : Term Unit n) :
    (reaches i k).holds B ρ ↔ Reaches B.mem B.j (i.eval B ρ) (k.eval B ρ) := by
  simp only [reaches,holds_large,holds_longer,Term.eval_up]
  rfl

theorem holds_unboundedOrder (B : SetStructure M) (τ : Val M 0) :
    unboundedOrder.holds B τ ↔ UnboundedOrder B.mem B.j := by
  simp only [unboundedOrder,holds,holds_ord,holds_reaches]
  rfl
theorem holds_nextIndex (B : SetStructure M) (x y : M) :
    nextIndex.holds B (push y (push x Fin.elim0)) ↔ NextIndex B.mem B.j x y := by
  simp only [nextIndex,holds,holds_ord,holds_leastOrd,holds_reaches]
  rfl
end Q

theorem OrdLayers.unbounded (h : OrdLayers r U) : UnboundedOrder r U := by
  intro i oi
  obtain ⟨k,ok,ik,big⟩ := h i oi
  exact ⟨k,ok,big.mono (fun _ q => ⟨k,ok,ik,q⟩)⟩

theorem Reaches.higher (h : Reaches r U i k) (c : System r U) (z : ZFBase r)
    (ok : Ord r k) : r i k := by
  obtain ⟨H,⟨j,_,ij,f,hf⟩,sub⟩ := h.compatible (c.measure k) (c.measure k).univ
  obtain ⟨W,g,_,wk,q⟩ := order_collapse z ok sub
  have jw := q.section_range z ⟨fun _ h => h,fun _ _ _ a _ => a⟩ hf
  exact wk i (jw i ij)

theorem UnboundedOrder.function (h : UnboundedOrder A.mem A.j) (z : ZFExpansion A) :
    ∀ i, ∃ k, NextIndex A.mem A.j i k ∧ ∀ v, NextIndex A.mem A.j i v → v = k := by
  intro i
  rcases Classical.em (Ord A.mem i) with oi | no
  · let p : Formula Unit 2 := Q.reaches v1 v0
    have eq (k : M) : p.holds A (push k (push i Fin.elim0)) ↔ Reaches A.mem A.j i k :=
      Q.holds_reaches _ _ _ _
    obtain ⟨k,ok,big⟩ := h i oi
    obtain ⟨b,ob,hb,minim⟩ := z.leastOrd p (push i Fin.elim0) ⟨k,ok,(eq k).mpr big⟩
    have least : LeastOrd A.mem (Reaches A.mem A.j i) b :=
      ⟨ob,(eq b).mp hb,fun v hv t => minim v hv ((eq v).mpr t)⟩
    refine ⟨b,.inl ⟨oi,least⟩,?_⟩
    rintro v (⟨_,l⟩ | ⟨no,_⟩)
    · exact l.unique least z.base
    · exact (no oi).elim
  · refine ⟨i,.inr ⟨no,rfl⟩,?_⟩
    rintro v (⟨oi,_⟩ | ⟨_,e⟩)
    · exact (no oi).elim
    · exact e

theorem NextIndex.step (p : NextIndex r U a b) (c : System r U) (z : ZFBase r)
    (o : Ord r a) : Ord r b ∧ r a b ∧ Reaches r U a b := by
  rcases p with ⟨_,ob,big,_⟩ | ⟨no,_⟩
  · exact ⟨ob,big.higher c z ob,big⟩
  · exact (no o).elim

theorem UnboundedOrder.orbit (h : UnboundedOrder A.mem A.j) (z : ZFExpansion A)
    {w : M} (o : Omega A.mem w) (a : M) :
    ∃ t, Orbit A.mem w a (NextIndex A.mem A.j) t :=
  z.orbit o a Q.nextIndex (Q.holds_nextIndex A) (h.function z)

#print axioms Q.holds_unboundedOrder
#print axioms Q.holds_nextIndex
#print axioms Reaches.higher
#print axioms UnboundedOrder.function
#print axioms NextIndex.step
#print axioms UnboundedOrder.orbit
end RJ.UF

