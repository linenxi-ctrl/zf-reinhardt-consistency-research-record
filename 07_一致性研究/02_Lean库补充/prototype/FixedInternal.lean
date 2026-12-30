import FixedProjection
/- 从全域纯初等性和扩展语言分离取出固定集合上的内部初等图。
   不假设全域函数对含函数公式也初等。 -/
set_option autoImplicit false
namespace RJ
open RJ.Q Formula Sat
universe u
variable {M : Type u} {r : Rel M} {j : M → M} {A : SetStructure M} {U D F G : M}

theorem FixedSubsets.family (f : FixedSubsets r j U F) (el : Elementary r j)
    (z : ZFBase r) (fu : j U = U) (fd : j D = D)
    (w : Wide r U) (du : r D U) : Family r D U F F := by
  refine ⟨w.stacks du,f.heads el z fu w du,f.shifts el z fu w du,?_,?_,?_,?_,?_⟩
  · intro a b ha hb
    let p : Formula Empty 4 := ex (ex (conj (mem v1 v3) (conj (mem v0 v3)
      (conj (entry v4 v2 v1) (conj (entry v5 v2 v0) (eq v1 v0))))))
    obtain ⟨c,hc,q⟩ := f.separate el z fu p (push D (push a (push b Fin.elim0)))
      ((((fixed_nil j).cons ((f _).mp hb).2).cons ((f _).mp ha).2).cons fd)
    simp only [p,holds,holds_entry] at q
    exact ⟨c,hc,q⟩
  · intro a b ha hb
    let p : Formula Empty 4 := ex (ex (conj (mem v1 v3) (conj (mem v0 v3)
      (conj (entry v4 v2 v1) (conj (entry v5 v2 v0) (mem v1 v0))))))
    obtain ⟨c,hc,q⟩ := f.separate el z fu p (push D (push a (push b Fin.elim0)))
      ((((fixed_nil j).cons ((f _).mp hb).2).cons ((f _).mp ha).2).cons fd)
    simp only [p,holds,holds_entry] at q
    exact ⟨c,hc,q⟩
  · obtain ⟨c,hc,q⟩ := f.separate el z fu bot Fin.elim0 (fixed_nil j)
    exact ⟨c,hc,fun s hs => (q s hs).mp⟩
  · intro a b ha hb
    obtain ⟨c,hc,q⟩ := f.separate el z fu (imp (mem v0 v1) (mem v0 v2))
      (push a (push b Fin.elim0)) (((fixed_nil j).cons ((f _).mp hb).2).cons ((f _).mp ha).2)
    exact ⟨c,hc,q⟩
  · intro a ha
    let p : Formula Empty 3 := all (imp (mem v0 v3)
      (all (imp (kpair v0 v1 v2) (mem v0 v3))))
    obtain ⟨c,hc,q⟩ := f.separate el z fu p (push a (push D Fin.elim0))
      (((fixed_nil j).cons fd).cons ((f _).mp ha).2)
    simp only [p,holds,holds_kpair] at q
    exact ⟨c,hc,q⟩

def RestrictionGraph (r : Rel M) (j : M → M) (D G : M) :=
  ∀ x y, Entry r G x y ↔ r x D ∧ r y D ∧ j x = y

theorem ZFExpansion.restrict_graph (z : ZFExpansion A) (D : M) :
    ∃ G, RestrictionGraph A.mem A.j D G :=
  record_by_separation z.core z.sep (eq (.app () v1) v0) Fin.elim0 D D

theorem RestrictionGraph.graph (h : RestrictionGraph r j D G) (el : Elementary r j)
    (fd : j D = D) : GraphFn r D G := by
  intro x hx
  have y := (el.embedding.map_mem x D).mpr hx
  rw [fd] at y
  exact ⟨j x,y,(h _ _).mpr ⟨hx,y,rfl⟩,fun u _ hu => ((h _ _).mp hu).2.2.symm⟩

theorem RestrictionGraph.internal (h : RestrictionGraph A.mem A.j D G) (el : Elementary A.mem A.j)
    (z : ZFExpansion A) (fd : A.j D = D) : InternalElem A.mem D G := by
  obtain ⟨U,w,du,fu⟩ := el.fixed_wide z fd
  obtain ⟨F,f⟩ := z.fixed_family U
  obtain ⟨L,l⟩ := z.restrict_graph U
  refine ⟨U,F,F,L,f.family el z.base fu fd w du,⟨D,D,du,du,(l _ _).mpr ⟨du,du,fd⟩⟩,?_,?_⟩
  · intro s t hs ht st x y hx hy xy v u hv hu
    refine (l _ _).mpr ⟨w.stacks du s hs x hx v hv,w.stacks du t ht y hy u hu,?_⟩
    have im := (el.map_kpair _ _ _).mpr hv
    rw [((h _ _).mp xy).2.2,((l _ _).mp st).2.2] at im
    exact KPair.unique z.core im hu
  · intro s t _ _ st a ha
    have im := el.embedding.map_mem s a
    rw [((l _ _).mp st).2.2,((f _).mp ha).2] at im
    exact im

#print axioms FixedSubsets.family
#print axioms ZFExpansion.restrict_graph
#print axioms RestrictionGraph.graph
#print axioms RestrictionGraph.internal
#check RestrictionGraph.internal
end RJ
