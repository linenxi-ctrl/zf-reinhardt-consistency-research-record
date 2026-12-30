import RankConsistency
/- 从较高的局部嵌入导出临界秩的 NoCofinal。先清理图中与函数无关的条目。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {δ D κ B t H : M} {h : M → M}

theorem Elementary.map_bounded (eh : Elementary r h) (a g κ : M) :
    BoundedOn r (h a) (h g) (h κ) ↔ BoundedOn r a g κ := by
  have eq := eh (Q.boundedOn Q.v0 Q.v1 Q.v2) (push a (push g (push κ Fin.elim0)))
  rw [Q.holds_boundedOn,Q.holds_boundedOn] at eq
  exact eq

theorem Elementary.limit (eh : Elementary r h) (fix : FixesBelow r h κ) (up : r κ (h κ)) :
    LimitHeight r κ := by
  intro α β ha hb
  let p : Formula Empty 3 :=
    .ex (.conj (.mem Q.v0 Q.v1) (.conj (.mem Q.v2 Q.v0) (.mem Q.v3 Q.v0)))
  have tr : (∃ γ, r γ (h κ) ∧ r (h α) γ ∧ r (h β) γ) ↔
      (∃ γ, r γ κ ∧ r α γ ∧ r β γ) :=
    eh p (push κ (push α (push β Fin.elim0)))
  rw [fix α ha,fix β hb] at tr
  exact tr.mp ⟨κ,up,ha,hb⟩

theorem Elementary.bound_graph (eh : Elementary r h) (fix : FixesBelow r h κ)
    (up : r κ (h κ)) {a g : M} (fa : h a = a) (fx : FixesBelow r h a)
    (fn : ToHeight r a g κ) : BoundedOn r a g κ := by
  apply (eh.map_bounded a g κ).mp
  have single := (eh.map_singleOn g a).mpr fn.1
  rw [fa] at single ⊢
  refine ⟨κ,up,?_⟩
  intro x hx y hy
  obtain ⟨z,hz,lt⟩ := fn.2 x hx
  have im := (eh.map_entry g x z).mpr hz
  rw [fx x hx,fix z lt] at im
  exact (single x hx z y im hy) ▸ lt

theorem Wide.trim (w : Wide r D) (co : Core r) (sep : Separation (pureStruct r))
    {a b : M} (ha : r a D) (hb : r b D) (g : M) :
    ∃ q, r q D ∧ (∀ x y, Entry r q x y → Entry r g x y) ∧
      ∀ x y, r x a → r y b → Entry r g x y → Entry r q x y := by
  obtain ⟨U,hu,bound⟩ := w.graph_bound co ha hb
  obtain ⟨q,hq⟩ := sep (.mem Q.v0 Q.v1) (push g Fin.elim0) U
  have eq (p : M) : r p q ↔ r p U ∧ r p g := hq p
  refine ⟨q,w.subsets U hu q (fun p hp => ((eq p).mp hp).1),?_,?_⟩
  · rintro _ _ ⟨p,hp,k⟩
    exact ⟨p,((eq p).mp hp).2,k⟩
  · rintro x y hx hy ⟨p,hp,k⟩
    exact ⟨p,(eq p).mpr ⟨bound p x y hx hy k,hp⟩,k⟩

theorem Wide.bound_up (w : Wide r D) (co : Core r) (sep : Separation (pureStruct r))
    {a g : M} (ha : r a D) (hk : r κ D) (fn : ToHeight r a g κ)
    (bound : ∀ q, ToHeight (insideRel r D) ⟨a,ha⟩ q ⟨κ,hk⟩ →
      BoundedOn (insideRel r D) ⟨a,ha⟩ q ⟨κ,hk⟩) : BoundedOn r a g κ := by
  obtain ⟨q,mq,sub,all⟩ := w.trim co sep ha hk g
  let q' : Inside r D := ⟨q,mq⟩
  have f : ToHeight (insideRel r D) ⟨a,ha⟩ q' ⟨κ,hk⟩ := by
    constructor
    · intro x hx y z hy hz
      exact Subtype.ext (fn.1 _ hx _ _ (sub _ _ ((Entry.absolute w.trans).mp hy))
        (sub _ _ ((Entry.absolute w.trans).mp hz)))
    · intro x hx
      obtain ⟨y,hy,yk⟩ := fn.2 x.val hx
      exact ⟨⟨y,w.trans _ hk y yk⟩,(Entry.absolute w.trans).mpr (all _ _ hx yk hy),yk⟩
  obtain ⟨β,hβ,ht⟩ := bound q' f
  refine ⟨β.val,hβ,?_⟩
  intro x hx y hy
  obtain ⟨z,hz,zk⟩ := fn.2 x hx
  have eq := fn.1 x hx y z hy hz
  subst y
  exact ht ⟨x,w.trans a ha x hx⟩ hx ⟨z,w.trans κ hk z zk⟩
    ((Entry.absolute w.trans).mpr (all _ _ hx zk hz))

theorem Stage.critical_bound (s : Stage r δ D t κ B) (c : Core r)
    (sep : Separation (pureStruct r)) {f : Inside r D → Inside r D}
    (hc : Represents r D H f) (eh : Elementary (insideRel r D) f)
    (fix : FixesBelow (insideRel r D) f ⟨κ,s.inDomain⟩)
    (up : insideRel r D ⟨κ,s.inDomain⟩ (f ⟨κ,s.inDomain⟩)) :
    LimitHeight r κ ∧ NoCofinal r B κ := by
  have w := s.tower.wide s.limit
  have k := (s.cut c sep hc eh fix up).1
  have l := eh.limit fix up
  constructor
  · intro a b ha hb
    obtain ⟨y,hy,ay,by'⟩ := l ⟨a,w.trans _ s.inDomain _ ha⟩
      ⟨b,w.trans _ s.inDomain _ hb⟩ ha hb
    exact ⟨y.val,hy,ay,by'⟩
  · intro a ha g fn
    have ad := w.trans B s.mem a ha
    apply w.bound_up c sep ad s.inDomain fn
    intro q hq
    let a' : Inside r D := ⟨a,ad⟩
    exact eh.bound_graph fix up (k.fix a' ha) (fun x hx => k.fix x (k.trans a' ha x hx)) hq

#print axioms Elementary.limit
#print axioms Elementary.bound_graph
#print axioms Wide.trim
#print axioms Wide.bound_up
#print axioms Stage.critical_bound
#check Stage.critical_bound
end RJ
