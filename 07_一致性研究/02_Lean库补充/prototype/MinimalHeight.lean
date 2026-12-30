import SelfGraphAbsolute
/- 在模型内部取最小的、允许非平凡集合初等图的不可达高度。
   若该高度存在，所得秩域的内部不能再有这种高度。 -/
set_option autoImplicit false
namespace RJ
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {D k : M}

theorem Wide.rank_up (w : Wide r D) {i B : Inside r D}
    (s : RankAt (insideRel r D) i B) : RankAt r i.val B.val := by
  have d : Inner.Down r (fun x => r x D) := w.trans
  exact d.rank w.subsets s

theorem Wide.closed_up (w : Wide r D) (z : ZFBase r) (m : ZFBase (insideRel r D))
    {a : Inside r D} (c : ClosedHeight (insideRel r D) a) : ClosedHeight r a.val := by
  have d : Inner.Down r (fun x => r x D) := w.trans
  refine ⟨(d.ord (x := a)).mp c.1,?_,?_⟩
  · intro x y hx hy
    obtain ⟨u,hu,xu,yu⟩ := c.2.1 (w.elt a x hx) (w.elt a y hy) hx hy
    exact ⟨u.val,hu,xu,yu⟩
  · intro V hv
    obtain ⟨B,hb⟩ := m.hierarchy c.1
    have eq := hv.unique (w.rank_up hb) z
    subst V
    intro x hx g f
    exact w.bound_up z.core z.sep (w.trans _ B.property x hx) a.property f
      (c.2.2 B hb (w.elt B x hx) hx)

theorem Wide.inaccessible_up (w : Wide r D) (z : ZFBase r) (m : ZFBase (insideRel r D))
    {a : Inside r D} (h : RankInaccessible (insideRel r D) a) :
    RankInaccessible r a.val := by
  obtain ⟨u,hu,ind⟩ := h.1.2
  exact (w.closed_up z m (h.closed m)).inaccessible z (w := u.val) hu (w.inductive_up ind)

def AdmitsGraph (r : Rel M) (k : M) :=
  RankInaccessible r k ∧ ∃ B G p, RankAt r k B ∧ SelfGraph r B G p

def Q.admitsGraph {n : Nat} (k : Term Empty n) : Formula Empty n :=
  conj (inaccessible k) (ex (ex (ex
    (conj (rankAt k.up.up.up v2) (selfGraph v2 v1 v0)))))

@[simp] theorem Q.holds_admitsGraph {n : Nat} (r : Rel M) (ρ : Val M n) (k : Term Empty n) :
    (Q.admitsGraph k).holds (pureStruct r) ρ ↔ AdmitsGraph r (k.eval (pureStruct r) ρ) := by
  simp only [Q.admitsGraph,holds,holds_inaccessible,holds_rankAt,holds_selfGraph,Term.eval_up]
  rfl

theorem Wide.admits_up (w : Wide r D) (z : ZFBase r) (m : ZFBase (insideRel r D))
    {a : Inside r D} (h : AdmitsGraph (insideRel r D) a) : AdmitsGraph r a.val := by
  obtain ⟨i,B,G,p,b,s⟩ := h
  exact ⟨w.inaccessible_up z m i,B.val,G.val,p.val,w.rank_up b,w.self_up s⟩

theorem RankBerkeley.admits {b : M} (rb : RankBerkeley r b) (z : ZFBase r)
    (bk : r b k) (ik : RankInaccessible r k) : AdmitsGraph r k := by
  obtain ⟨B,s⟩ := z.hierarchy ik.1.1.1
  obtain ⟨p,G,_,h⟩ := rb.lowGraph bk ik.1.1.1 s
  exact ⟨ik,B,G,p,s,h⟩

theorem AdmitsGraph.model (a : AdmitsGraph r k) (z : ZFBase r) :
    ∃ B t G, ∃ g : Inside r B → Inside r B, RankSegmentZFJ r k B t G g := by
  obtain ⟨ik,B,G,p,⟨t,s⟩,h⟩ := a
  obtain ⟨w,wk,ind⟩ := ik.1.2
  have cl := ik.closed z
  obtain ⟨g,q,e,o,fix,up⟩ := h.decode z.core
  exact ⟨B,t,G,g,s.rank_model cl.2.1 z.core z.sep
    ⟨w,s.ordinal_subset z.core z.sep _ wk,ind⟩
    (cl.2.2 B ⟨t,s⟩) q e ⟨⟨p,h.2.1.1⟩,o,fix,up⟩⟩

theorem least_graph_model (z : ZFBase r) (h : ∃ k, AdmitsGraph r k) :
    ∃ k B t G, ∃ g : Inside r B → Inside r B,
      AdmitsGraph r k ∧ RankSegmentZFJ r k B t G g ∧
      ∀ a, ¬AdmitsGraph (insideRel r B) a := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨k,_,good,least⟩ := z.expansion.leastOrd (admitsGraph v0) Fin.elim0
    ⟨u,hu.1.1.1.1,(holds_admitsGraph _ _ _).mpr hu⟩
  have a : AdmitsGraph r k := (holds_admitsGraph _ _ _).mp good
  obtain ⟨B,t,G,g,m⟩ := a.model z
  refine ⟨k,B,t,G,g,a,m,?_⟩
  intro d hd
  have q := (m.1.wide m.2.1).admits_up z m.2.2.2.expansion.base hd
  exact least d.val (m.1.ordinal_bound z d.val d.property q.1.1.1.1)
    ((holds_admitsGraph _ _ _).mpr q)

#print axioms Wide.rank_up
#print axioms Wide.closed_up
#print axioms Wide.inaccessible_up
#print axioms Q.holds_admitsGraph
#print axioms Wide.admits_up
#print axioms RankBerkeley.admits
#print axioms AdmitsGraph.model
#print axioms least_graph_model
#check least_graph_model
end RJ

