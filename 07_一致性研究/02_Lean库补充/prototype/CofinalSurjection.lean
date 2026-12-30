import RegularExtraction
/- 给严格递增像的纤维赋唯一下标，未入列者统一送往固定值，完全不从纤维取代表。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {k a g C t x y : M}

def IndexOf (r : Rel M) (g t x i : M) := ∃ y, Entry r g x y ∧ Entry r t i y
def Label (r : Rel M) (g t k e x i : M) :=
  IndexOf r g t x i ∨ (i = e ∧ ¬∃ j, r j k ∧ IndexOf r g t x j)

namespace Q
open Formula
variable {n : Nat}
def indexOf (g t x i : Term Empty n) : Formula Empty n :=
  ex (conj (entry g.up x.up v0) (entry t.up i.up v0))
def label : Formula Empty 6 :=
  disj (indexOf v2 v3 v1 v0)
    (conj (eq v0 v5) (imp (ex (conj (mem v0 v5) (indexOf v3 v4 v2 v0))) bot))

theorem holds_indexOf (r : Rel M) (ρ : Val M n) (g t x i : Term Empty n) :
    (indexOf g t x i).holds (pureStruct r) ρ ↔ IndexOf r
      (g.eval (pureStruct r) ρ) (t.eval (pureStruct r) ρ)
      (x.eval (pureStruct r) ρ) (i.eval (pureStruct r) ρ) := by
  simp only [indexOf,holds,holds_entry,Term.eval_up]
  rfl

theorem holds_label (r : Rel M) (g t k e x i : M) :
    label.holds (pureStruct r) (push i (push x (push g (push t (push k (push e Fin.elim0)))))) ↔
    Label r g t k e x i := by
  simp only [label,holds,holds_indexOf]
  rfl
end Q

theorem Walk.strict {i j : M} (w : Walk r (NextValue r C) k t)
    (_hi : r i k) (hj : r j k) (ij : r i j) (hx : Entry r t i x) (hy : Entry r t j y) :
    r x y := by
  obtain ⟨v,hv,step⟩ := w.2 j hj
  exact (w.1 j hj v y hv hy) ▸ step.1.2 i ij x hx

theorem IndexOf.unique {i j : M} (z : ZFBase r) (o : Ord r k)
    (w : Walk r (NextValue r C) k t) (fn : SingleOn r g a) (hx : r x a)
    (hi : r i k) (hj : r j k) (p : IndexOf r g t x i) (q : IndexOf r g t x j) : i = j := by
  obtain ⟨v,hv,iv⟩ := p
  obtain ⟨u,hu,ju⟩ := q
  have e := fn x hx v u hv hu
  subst u
  rcases ordinal_compare z.core z.sep (o.member hi) (o.member hj) with eq | lt | gt
  · exact eq
  · exact (z.core.irrefl v (w.strict hi hj lt iv ju)).elim
  · exact (z.core.irrefl v (w.strict hj hi gt ju iv)).elim

theorem Label.unique {i j e : M} (z : ZFBase r) (o : Ord r k)
    (w : Walk r (NextValue r C) k t) (fn : SingleOn r g a) (hx : r x a)
    (hi : r i k) (hj : r j k) (p : Label r g t k e x i) (q : Label r g t k e x j) :
    i = j := by
  rcases p with p | ⟨ip,no⟩ <;> rcases q with q | ⟨jq,nq⟩
  · exact IndexOf.unique z o w fn hx hi hj p q
  · exact (nq ⟨i,hi,p⟩).elim
  · exact (no ⟨j,hj,q⟩).elim
  · exact ip.trans jq.symm

theorem OrdRegular.to_surjection (reg : OrdRegular r k) (z : ZFBase r) (o : Ord r k)
    {e : M} (he : r e k) (fn : ToHeight r a g k) (bad : ¬ BoundedOn r a g k) :
    ∃ q, Onto r q a k := by
  obtain ⟨C,sub,ran,cof⟩ := fn.cofinal_image z o bad
  obtain ⟨t,w⟩ := reg.enumerate z o sub cof
  let ρ := push g (push t (push k (push e Fin.elim0)))
  obtain ⟨U,b⟩ := z.core.graph_bound a k
  obtain ⟨q,hq⟩ := z.sep (Q.recordGraph Q.label) (push a (push k ρ)) U
  have spec (p : M) : r p q ↔ ∃ x i, r x a ∧ r i k ∧ KPair r p x i ∧ Label r g t k e x i := by
    refine (hq p).trans ((and_congr_right fun _ => Q.holds_recordGraph (pureStruct r) Q.label ρ a k p).trans ?_)
    constructor
    · rintro ⟨_,x,i,hx,hi,hp,l⟩
      exact ⟨x,i,hx,hi,hp,(Q.holds_label r g t k e x i).mp l⟩
    · rintro ⟨x,i,hx,hi,hp,l⟩
      exact ⟨b _ _ _ hx hi hp,x,i,hx,hi,hp,(Q.holds_label r g t k e x i).mpr l⟩
  have eq (x i : M) : Entry r q x i ↔ r x a ∧ r i k ∧ Label r g t k e x i := by
    constructor
    · rintro ⟨p,hp,pi⟩
      obtain ⟨u,v,hu,hv,uv,l⟩ := (spec p).mp hp
      obtain ⟨rfl,rfl⟩ := pi.decode uv
      exact ⟨hu,hv,l⟩
    · rintro ⟨hx,hi,l⟩
      obtain ⟨p,hp⟩ := z.core.kpair x i
      exact ⟨p,(spec p).mpr ⟨x,i,hx,hi,hp,l⟩,hp⟩
  refine ⟨q,?_,?_,?_,?_⟩
  · intro x hx i j qi qj
    obtain ⟨_,hi,li⟩ := (eq _ _).mp qi
    obtain ⟨_,hj,lj⟩ := (eq _ _).mp qj
    exact Label.unique z o w fn.1 hx hi hj li lj
  · intro i
    constructor
    · intro hi
      obtain ⟨v,iv,s⟩ := w.2 _ hi
      obtain ⟨x,hx,xv⟩ := (ran v).mp s.1.1
      exact ⟨x,hx,(eq x i).mpr ⟨hx,hi,.inl ⟨v,xv,iv⟩⟩⟩
    · rintro ⟨x,_,qi⟩
      exact ((eq x i).mp qi).2.1
  · intro x hx
    rcases Classical.em (∃ i, r i k ∧ IndexOf r g t x i) with ⟨i,hi,l⟩ | no
    · exact ⟨i,(eq x i).mpr ⟨hx,hi,.inl l⟩⟩
    · exact ⟨e,(eq x e).mpr ⟨hx,he,.inr ⟨rfl,no⟩⟩⟩
  · intro p hp
    obtain ⟨x,i,hx,_,pi,_⟩ := (spec p).mp hp
    exact ⟨x,i,hx,pi⟩

#print axioms Q.holds_label
#print axioms IndexOf.unique
#print axioms Label.unique
#print axioms OrdRegular.to_surjection
#check OrdRegular.to_surjection
end RJ
