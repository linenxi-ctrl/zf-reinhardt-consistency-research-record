import OrderGrowth
/- 收集递推序列的内部上确界。每点的长截面事件沿投影拉回，再合并内部可数多个事件。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {U : M → M} {w a t b k : M}

namespace Q
open Formula
variable {F : Type} {n : Nat}
def isSection (K H : Term F n) :=
  conj (sub K H) (all (imp (mem v0 K.up)
    (all (imp (mem v0 H.up.up) (imp (mem v0 v1) (mem v0 K.up.up))))))
def longSection (a H : Term F n) :=
  ex (ex (conj (isSection v1 H.up.up)
    (conj (ord v0) (conj (mem a.up.up v0) (isCopy v0 v1)))))
def longAt : Formula Empty 3 :=
  ex (conj (entry v3 v2 v0) (longSection v0 v1))

@[simp] theorem holds_section (A : Structure F M) (ρ : Val M n) (K H : Term F n) :
    (isSection K H).holds A ρ ↔ Section A.mem (K.eval A ρ) (H.eval A ρ) := by
  simp only [isSection,holds,holds_sub,Term.eval_up]
  rfl

@[simp] theorem holds_longSection (A : Structure F M) (ρ : Val M n) (a H : Term F n) :
    (longSection a H).holds A ρ ↔ LongSection A.mem (a.eval A ρ) (H.eval A ρ) := by
  simp only [longSection,holds,holds_section,holds_ord,holds_isCopy,Term.eval_up]
  rfl

theorem holds_longAt (r : Rel M) (H i t : M) :
    longAt.holds (pureStruct r) (push H (push i (push t Fin.elim0))) ↔
      ∃ x, Entry r t i x ∧ LongSection r x H := by
  simp only [longAt,holds,holds_entry,holds_longSection]
  rfl
end Q

theorem order_orbit_ord (it : Orbit r w a (NextIndex r U) t)
    (c : System r U) (z : ZFBase r) (o : Omega r w) (oa : Ord r a) :
    ∀ i, r i w → ∀ x, Entry r t i x → Ord r x := by
  let p : Formula Empty 2 := .all (.imp (entry v2 v1 v0) (ord v0))
  refine o.induct z.expansion p (push t Fin.elim0) ?_ ?_ ?_
  · intro i
    simp only [p,Formula.holds,holds_entry,holds_ord]
    rfl
  · intro i em x hx
    exact (it.single _ (o.1.zero z.core em) a x (it.zero i em) hx) ▸ oa
  · intro i hi ih j su y hy
    obtain ⟨x,hx⟩ := it.total i hi
    exact ((it.next i hi j su x y hx hy).step c z (ih _ hx)).1

theorem order_orbit_limit (it : Orbit r w a (NextIndex r U) t)
    (c : System r U) (z : ZFBase r) (o : Omega r w) (oa : Ord r a) (wa : Sub r w a)
    (ran : RangeOn r t w b) (un : UnionSet r k b) :
    Ord r k ∧ Sub r a k ∧ Large r (U k) (IsCopy r k) := by
  have all := order_orbit_ord it c z o oa
  have in_b (x : M) (xb : r x b) : Ord r x := by
    obtain ⟨i,hi,hx⟩ := (ran x).mp xb
    exact all i hi x hx
  have ok := Ord.union in_b un
  obtain ⟨e,ew,em⟩ := o.1.1
  have ab := (ran a).mpr ⟨e,ew,it.zero e em⟩
  have ak : Sub r a k := fun x hx => (un x).mpr ⟨a,ab,hx⟩
  have wk : Sub r w k := fun x hx => ak x (wa x hx)
  have q := c.measure k
  have seq (i : M) (iw : r i w) :
      Large r (U k) (fun H => ∃ x, Entry r t i x ∧ LongSection r x H) := by
    obtain ⟨x,hx⟩ := it.total i iw
    obtain ⟨j,jw,su⟩ := o.1.2 i iw
    obtain ⟨y,hy⟩ := it.total j jw
    obtain ⟨oy,_,reach⟩ := (it.next i iw j su x y hx hy).step c z (all i iw x hx)
    have yb := (ran y).mpr ⟨j,jw,hy⟩
    have yk : Sub r y k := fun v hv => (un v).mpr ⟨y,yb,hv⟩
    refine (reach.pull (c.project y k yk)).mono ?_
    rintro H ⟨K,meet,d,od,xd,iso⟩
    exact ⟨x,hx,K,d,meet.section oy.1,od,xd,iso⟩
  have big : Large r (U k) (fun H => ∀ i, r i w → ∃ x, Entry r t i x ∧ LongSection r x H) :=
    q.countable z.expansion o wk Q.longAt (push t Fin.elim0)
      (fun _ _ => Q.holds_longAt _ _ _ _) seq
  refine ⟨ok,ak,(big.and q q.univ).mono ?_⟩
  rintro H ⟨h,sub⟩
  apply order_full z ok sub
  intro x hx
  obtain ⟨v,vb,xv⟩ := (un x).mp hx
  obtain ⟨i,iw,iv⟩ := (ran v).mp vb
  obtain ⟨u,iu,long⟩ := h i iw
  exact ⟨v,xv,(it.single i iw u v iu iv) ▸ long⟩

theorem UnboundedOrder.layers {A : SetStructure M} (h : UnboundedOrder A.mem A.j)
    (c : System A.mem A.j) (z : ZFExpansion A) : OrdLayers A.mem A.j := by
  intro i oi
  obtain ⟨w,o⟩ := z.base.naturals
  have ow := o.ordinal z.base
  have start : ∃ a, Ord A.mem a ∧ A.mem i a ∧ Sub A.mem w a := by
    obtain ⟨s,su⟩ := z.core.successor i
    have os : Ord A.mem s := oi.succ_properties su
    have is' := (su i).mpr (.inr rfl)
    rcases ordinal_compare z.core z.base.sep ow os with e | lt | gt
    · exact ⟨s,os,is',fun x hx => e ▸ hx⟩
    · exact ⟨s,os,is',os.1 w lt⟩
    · exact ⟨w,ow,ow.1 s gt i is',fun _ hx => hx⟩
  obtain ⟨a,oa,ia,wa⟩ := start
  obtain ⟨t,it⟩ := h.orbit z o a
  obtain ⟨b,ran⟩ := it.range z.base
  obtain ⟨k,un⟩ := z.core.union b
  obtain ⟨ok,ak,big⟩ := order_orbit_limit it c z.base o oa wa ran un
  exact ⟨k,ok,ak i ia,big⟩

#print axioms Q.holds_longAt
#print axioms order_orbit_ord
#print axioms order_orbit_limit
#print axioms UnboundedOrder.layers
#check UnboundedOrder.layers
end RJ.UF

