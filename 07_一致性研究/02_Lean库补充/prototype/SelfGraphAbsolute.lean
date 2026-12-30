import StackAbsolute
/- 只需向上方向。低层给出的栈集合、投影、谓词和同步关系已经是高层见证。
   没有把低层的“对所有更高秩段”量词提升成全域断言。 -/
set_option autoImplicit false
namespace RJ.Wide
open RJ.Sat
universe u
variable {M : Type u} {r : Rel M} {D : M}
  {B G U P F L k : Inside r D} (w : Wide r D)
include w

theorem family_up (h : Family (insideRel r D) B U P F) :
    Family r B.val U.val P.val F.val := by
  refine ⟨w.stacks_up h.stacks,w.heads_up h.heads,w.shifts_up h.shifts,
    w.atoms_up h.eq (fun _ _ => ⟨congrArg Subtype.val,Subtype.ext⟩),
    w.atoms_up h.mem (fun _ _ => Iff.rfl),?_,?_,w.forall_up h.all⟩
  · obtain ⟨a,ha,b⟩ := h.bot
    exact ⟨a.val,ha,fun s hs => b (w.elt U s hs) hs⟩
  · intro a b ha hb
    obtain ⟨c,hc,p⟩ := h.imp (w.elt F a ha) (w.elt F b hb) ha hb
    exact ⟨c.val,hc,fun s hs => p (w.elt U s hs) hs⟩

theorem internal_up (h : InternalElem (insideRel r D) B G) :
    InternalElem r B.val G.val := by
  obtain ⟨u,p,f,l,a,⟨x,y,hx,hy,hxy⟩,b,c⟩ := h
  refine ⟨u.val,p.val,f.val,l.val,w.family_up a,
    ⟨x.val,y.val,hx,hy,(Entry.absolute w.trans).mp hxy⟩,w.lift_up b,?_⟩
  intro s t hs ht e v hv
  exact c (w.elt u s hs) (w.elt u t ht) hs ht
    ((Entry.absolute w.trans).mpr e) (w.elt f v hv) hv

theorem graph_up (f : GraphFn (insideRel r D) B G) : GraphFn r B.val G.val := by
  intro x hx
  obtain ⟨y,hy,ey,s⟩ := f (w.elt B x hx) hx
  refine ⟨y.val,hy,(Entry.absolute w.trans).mp ey,?_⟩
  exact fun z hz ez => congrArg Subtype.val
    (s (w.elt B z hz) hz ((Entry.absolute w.trans).mpr ez))

theorem self_up (h : SelfGraph (insideRel r D) B G k) :
    SelfGraph r B.val G.val k.val := by
  have d : Inner.Down r (fun x => r x D) := w.trans
  obtain ⟨f,⟨kb,ok,fix,y,hy,ey,up⟩,e⟩ := h
  refine ⟨w.graph_up f,⟨kb, (d.ord (x := k)).mp ok,?_,y.val,hy,
    (Entry.absolute w.trans).mp ey,up⟩,w.internal_up e⟩
  exact fun x hx => (Entry.absolute w.trans).mp (fix (w.elt k x hx) hx)

theorem inductive_up {a : Inside r D} (h : InductiveSet (insideRel r D) a) :
    InductiveSet r a.val := by
  obtain ⟨⟨e,he,em⟩,s⟩ := h
  refine ⟨⟨e.val,he,fun x hx => em (w.elt e x hx) hx⟩,?_⟩
  intro x hx
  let b := w.elt a x hx
  obtain ⟨y,hy,su⟩ := s b hx
  refine ⟨y.val,hy,?_⟩
  intro z
  constructor
  · intro h
    exact ((su (w.elt y z h)).mp h).imp id (congrArg Subtype.val)
  · rintro (h | rfl)
    · exact (su (w.elt b z h)).mpr (.inl h)
    · exact (su b).mpr (.inr rfl)

#print axioms family_up
#print axioms internal_up
#print axioms graph_up
#print axioms self_up
#print axioms inductive_up
#check self_up
end RJ.Wide

