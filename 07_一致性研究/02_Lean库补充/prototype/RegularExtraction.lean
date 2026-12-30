import RecursionGraph
/- 无选择正则性。若 a 到 k 有共尾图，就按最小上界递归在它的像集内枚举 k 个不同值。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {k a g C t i : M}

def OrdRegular (r : Rel M) (k : M) :=
  ∀ i, r i k → ∀ q, ToHeight r i q k → BoundedOn r i q k

def ExtendValue (r : Rel M) (C t i y : M) :=
  r y C ∧ ∀ j, r j i → ∀ x, Entry r t j x → r x y

def NextValue (r : Rel M) (C t i y : M) :=
  ExtendValue r C t i y ∧ ∀ z, r z y → ¬ ExtendValue r C t i z

namespace Q
open Formula
variable {n : Nat}
def extendValue (C t i y : Term Empty n) : Formula Empty n :=
  conj (mem y C)
    (all (imp (mem v0 i.up) (all (imp (entry t.up.up v1 v0) (mem v0 y.up.up)))))

def nextValue (C t i y : Term Empty n) : Formula Empty n :=
  conj (extendValue C t i y)
    (all (imp (mem v0 y.up) (imp (extendValue C.up t.up i.up v0) bot)))

theorem holds_extendValue (r : Rel M) (ρ : Val M n) (C t i y : Term Empty n) :
    (extendValue C t i y).holds (pureStruct r) ρ ↔
      ExtendValue r (C.eval (pureStruct r) ρ) (t.eval (pureStruct r) ρ)
        (i.eval (pureStruct r) ρ) (y.eval (pureStruct r) ρ) := by
  simp only [extendValue, holds, holds_entry, Term.eval_up]
  rfl

theorem holds_nextValue (r : Rel M) (ρ : Val M n) (C t i y : Term Empty n) :
    (nextValue C t i y).holds (pureStruct r) ρ ↔
      NextValue r (C.eval (pureStruct r) ρ) (t.eval (pureStruct r) ρ)
        (i.eval (pureStruct r) ρ) (y.eval (pureStruct r) ρ) := by
  simp only [nextValue, holds, holds_extendValue, Term.eval_up]
  rfl
end Q

theorem ToHeight.values (h : ToHeight r a g k)
    {x y : M} (hx : r x a) (hy : Entry r g x y) : r y k := by
  obtain ⟨w,hw,wk⟩ := h.2 x hx
  exact (h.1 x hx w y hw hy) ▸ wk

theorem ToHeight.cofinal_image (h : ToHeight r a g k) (z : ZFBase r) (o : Ord r k)
    (bad : ¬BoundedOn r a g k) :
    ∃ C, Sub r C k ∧ RangeOn r g a C ∧ ∀ b, r b k → ∃ y, r y C ∧ (b = y ∨ r b y) := by
  obtain ⟨C,sub,ran⟩ := range_by_separation z.sep g a k (fun _ _ hx hy => h.values hx hy)
  refine ⟨C,sub,ran,?_⟩
  intro b hb
  apply Classical.byContradiction
  intro no
  refine bad ⟨b,hb,?_⟩
  intro x hx y hy
  rcases ordinal_compare z.core z.sep (o.member hb) (o.member (h.values hx hy)) with e | lt | gt
  · exact (no ⟨y,(ran y).mpr ⟨x,hx,hy⟩,.inl e⟩).elim
  · exact (no ⟨y,(ran y).mpr ⟨x,hx,hy⟩,.inr lt⟩).elim
  · exact gt

theorem ExtendValue.agree {u : M} (e : AgreeOn r i t u) (y C : M) :
    ExtendValue r C t i y ↔ ExtendValue r C u i y :=
  and_congr_right fun _ => ⟨fun h j hj x hx => h j hj x ((e j hj x).mpr hx),
    fun h j hj x hx => h j hj x ((e j hj x).mp hx)⟩

theorem OrdRegular.least_rule (reg : OrdRegular r k) (z : ZFBase r) (o : Ord r k)
    (sub : Sub r C k) (cof : ∀ b, r b k → ∃ y, r y C ∧ (b = y ∨ r b y)) :
    RecursiveRule r k (NextValue r C) := by
  constructor
  · intro j _ v w ag y
    exact and_congr (ExtendValue.agree ag y C) (forall_congr' fun x =>
      imp_congr_right fun _ => not_congr (ExtendValue.agree ag x C))
  · intro j _ v x y hx hy
    rcases ordinal_compare z.core z.sep (o.member (sub x hx.1.1))
      (o.member (sub y hy.1.1)) with e | lt | gt
    · exact e
    · exact (hy.2 _ lt hx.1).elim
    · exact (hx.2 _ gt hy.1).elim
  · intro j hj v prev
    have fn : ToHeight r j v k := by
      refine ⟨prev.1,?_⟩
      intro l hl
      obtain ⟨x,hx,p⟩ := prev.2 l hl
      exact ⟨x,hx,sub x p.1.1⟩
    obtain ⟨b,hb,bd⟩ := reg j hj v fn
    obtain ⟨y,yC,by'⟩ := cof b hb
    have extend : ExtendValue r C v j y := by
      refine ⟨yC,?_⟩
      intro l hl x hx
      rcases by' with e | lt
      · exact e ▸ bd l hl x hx
      · exact o.2 y (sub y yC) b lt x (bd l hl x hx)
    obtain ⟨X,hX⟩ := z.sep (Q.extendValue Q.v1 Q.v2 Q.v3 Q.v0)
      (push C (push v (push j Fin.elim0))) C
    have eq (w : M) : r w X ↔ ExtendValue r C v j w := by
      refine (hX w).trans ?_
      have sp : (Q.extendValue Q.v1 Q.v2 Q.v3 Q.v0).holds (pureStruct r)
          (push w (push C (push v (push j Fin.elim0)))) ↔ ExtendValue r C v j w :=
        Q.holds_extendValue _ _ _ _ _ _
      exact ⟨fun a => sp.mp a.2,fun a => ⟨a.1,sp.mpr a⟩⟩
    obtain ⟨w,hw,minim⟩ := z.core.foundation X ⟨y,(eq y).mpr extend⟩
    exact ⟨w,(eq w).mp hw,fun x hx h => minim x ((eq x).mpr h) hx⟩

theorem OrdRegular.enumerate (reg : OrdRegular r k) (z : ZFBase r) (o : Ord r k)
    (sub : Sub r C k) (cof : ∀ b, r b k → ∃ y, r y C ∧ (b = y ∨ r b y)) :
    ∃ t, Walk r (NextValue r C) k t := by
  obtain ⟨t,ht,_⟩ := (reg.least_rule z o sub cof).build z.core z.sep z.rep o
    (Q.nextValue Q.v3 Q.v2 Q.v1 Q.v0) (push C Fin.elim0)
    (fun _ _ _ => Q.holds_nextValue _ _ _ _ _ _)
  exact ⟨t,ht⟩

#print axioms ToHeight.cofinal_image
#print axioms OrdRegular.least_rule
#print axioms OrdRegular.enumerate
end RJ
