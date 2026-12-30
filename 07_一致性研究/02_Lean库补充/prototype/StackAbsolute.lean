import LimitInaccessibles
import ClassRank
/- 把较低极限秩层中集合初等性的内部见证原样提升到外层。
   各次任意有序对量化都借助封闭性给出低层成员证明。 -/
set_option autoImplicit false
namespace RJ.Wide
open RJ.Sat
universe u
variable {M : Type u} {r : Rel M} {D : M} {a b c x y p : M}
  {B G U P F L : Inside r D} (w : Wide r D)

def elt (a : Inside r D) (x : M) (h : r x a.val) : Inside r D :=
  ⟨x,w.trans _ a.property _ h⟩

include w
theorem kp_mem (hx : r x D) (hy : r y D) (k : KPair r p x y) : r p D := by
  obtain ⟨s,d,hs,hd,q⟩ := k
  exact w.pair _ _ _ (w.pair _ _ _ hx hx hs) (w.pair _ _ _ hx hy hd) q

def packed (x y : Inside r D) (p : M) (k : KPair r p x.val y.val) : Inside r D :=
  ⟨p,w.kp_mem x.property y.property k⟩

theorem stacks_up (s : Stacks (insideRel r D) B U) : Stacks r B.val U.val := by
  intro a ha x hx t k
  exact s (w.elt U a ha) ha (w.elt B x hx) hx
    (w.packed (w.elt B x hx) (w.elt U a ha) t k) ((KPair.absolute w.trans).mpr k)

theorem heads_up (s : Heads (insideRel r D) B U P) : Heads r B.val U.val P.val := by
  obtain ⟨p,hp,u⟩ := s
  refine ⟨p.val,hp,?_⟩
  intro a ha x hx t k y hy
  let m := w.elt U a ha
  let v := w.elt B x hx
  let l := w.elt B y hy
  let t' := w.packed v m t k
  have h := u m ha v hx t' ((KPair.absolute w.trans).mpr k) l hy
  exact ((Entry.absolute w.trans).symm.trans h).trans
    ⟨fun eq => congrArg Subtype.val eq,fun eq => Subtype.ext eq⟩

theorem shifts_up (s : Shifts (insideRel r D) B U P) : Shifts r B.val U.val P.val := by
  intro p hp
  obtain ⟨q,hq,u⟩ := s (w.elt P p hp) hp
  refine ⟨q.val,hq,?_⟩
  intro a ha x hx t k y hy
  let m := w.elt U a ha
  let v := w.elt B x hx
  let l := w.elt B y hy
  have h := u m ha v hx (w.packed v m t k) ((KPair.absolute w.trans).mpr k) l hy
  exact ((Entry.absolute w.trans).symm.trans h).trans (Entry.absolute w.trans)

theorem lift_up (s : Lift (insideRel r D) B G U L) : Lift r B.val G.val U.val L.val := by
  intro a b ha hb e x y hx hy h v u kv ku
  let m := w.elt U a ha
  let n := w.elt U b hb
  let i := w.elt B x hx
  let j := w.elt B y hy
  exact (Entry.absolute w.trans).mp (s m n ha hb ((Entry.absolute w.trans).mpr e)
    i j hx hy ((Entry.absolute w.trans).mpr h) (w.packed i m v kv) (w.packed j n u ku)
    ((KPair.absolute w.trans).mpr kv) ((KPair.absolute w.trans).mpr ku))

theorem atoms_up {R : Rel M} {S : Rel (Inside r D)}
    (a : Atoms (insideRel r D) B U P F S)
    (rel : ∀ x y, S x y ↔ R x.val y.val) : Atoms r B.val U.val P.val F.val R := by
  intro p q hp hq
  let p' := w.elt P p hp
  let q' := w.elt P q hq
  obtain ⟨c,hc,u⟩ := a p' q' hp hq
  refine ⟨c.val,hc,?_⟩
  intro t ht
  refine (u (w.elt U t ht) ht).trans ?_
  constructor
  · rintro ⟨x,y,hx,hy,px,qy,b⟩
    exact ⟨x.val,y.val,hx,hy,(Entry.absolute w.trans).mp px,
      (Entry.absolute w.trans).mp qy,(rel x y).mp b⟩
  · rintro ⟨x,y,hx,hy,px,qy,b⟩
    exact ⟨w.elt B x hx,w.elt B y hy,hx,hy,(Entry.absolute w.trans).mpr px,
      (Entry.absolute w.trans).mpr qy,(rel _ _).mpr b⟩

theorem forall_up (h : ForallD (insideRel r D) B U F) : ForallD r B.val U.val F.val := by
  intro a ha
  obtain ⟨b,hb,u⟩ := h (w.elt F a ha) ha
  refine ⟨b.val,hb,?_⟩
  intro s hs
  let m := w.elt U s hs
  refine (u m hs).trans ?_
  constructor
  · intro v x hx t k
    let i := w.elt B x hx
    exact v i hx (w.packed i m t k) ((KPair.absolute w.trans).mpr k)
  · exact fun v x hx t k => v x.val hx t.val ((KPair.absolute w.trans).mp k)

#print axioms kp_mem
#print axioms stacks_up
#print axioms heads_up
#print axioms shifts_up
#print axioms lift_up
#print axioms atoms_up
#print axioms forall_up
end RJ.Wide

