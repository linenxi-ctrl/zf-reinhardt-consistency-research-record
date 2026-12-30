import LayerTransfer
/- 对序数截面的同构作模型内部归纳，推出整层同构。额外的秩段副本假设由此消去。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {D H k K W g e : M} {U : M → M}

theorem Sample.lower_layers (s : Sample r k D H) (c : Collapse r W H g) (z : ZFBase r)
    (o : Ord r k) (meet : Meet r K H k) (f : Collapse r k K e) :
    ∀ b, r b k → r b H → ∀ i, Entry r e b i → ExactLayer r H g b i := by
  let p : Formula Empty 4 := .imp (.mem v0 v1)
    (.all (.imp (entry v3 v1 v0) (Q.exactLayer v2 v4 v1 v0)))
  refine internal_induction z.core z.sep o.1 p (push H (push e (push g Fin.elim0))) ?_ ?_
  · intro b
    simp only [p,Formula.holds,holds_entry,Q.holds_exactLayer]
    rfl
  · intro b bk ih bh i bi
    have bK := (meet b).mpr ⟨bh,bk⟩
    refine s.layer c z (o.1 b bk) ?_ ?_
    · intro a ah ab
      have aK := (meet a).mpr ⟨ah,o.1 b bk a ab⟩
      obtain ⟨j,aj,_⟩ := f.total a aK
      exact ⟨j,(f.mem_iff aK bK aj bi).mp ab,ih a ab ah j aj⟩
    · intro j ji
      obtain ⟨a,aK,ab,aj⟩ := (f.pred bK bi j).mp ji
      have ah := ((meet a).mp aK).1
      exact ⟨a,ah,ab,ih a ab ah j aj⟩

theorem Sample.top (s : Sample r k D H) (c : Collapse r W H g) (z : ZFBase r)
    (o : Ord r k) (meet : Meet r K H k) (f : Collapse r k K e) :
    ExactLayer r H g k k := by
  have all := s.lower_layers c z o meet f
  refine s.layer c z (fun _ h => h) ?_ ?_
  · intro a ah ak
    have aK := (meet a).mpr ⟨ah,ak⟩
    obtain ⟨j,aj,_⟩ := f.total a aK
    exact ⟨j,(f.onto j).mpr ⟨a,aK,aj⟩,all a ak ah j aj⟩
  · intro j jk
    obtain ⟨a,aK,aj⟩ := (f.onto j).mp jk
    obtain ⟨ah,ak⟩ := (meet a).mp aK
    exact ⟨a,ah,ak,all a ak ah j aj⟩

theorem Sample.copy (s : Sample r k D H) (z : ZFBase r) (rank : RankAt r k D)
    (meet : Meet r K H k) (iso : IsCopy r k K) : IsCopy r D H := by
  obtain ⟨e,f⟩ := iso
  obtain ⟨W,g,_,c⟩ := internal_collapse z rank s.sub s.ext
  have t := s.top c z rank.ord meet f D D rank rank
  refine ⟨g,c.single,c.total,c.inj,?_⟩
  intro y
  exact (t y).trans ⟨fun ⟨x,hx,_,xy⟩ => ⟨x,hx,xy⟩,
    fun ⟨x,hx,xy⟩ => ⟨x,hx,s.sub x hx,xy⟩⟩

theorem System.lift (c : System r U) (sel : Selection r U) (z : ZFBase r)
    (rank : RankAt r k D) (iso : Large r (U k) (IsCopy r k)) : Good r D (U D) := by
  obtain ⟨t,h⟩ := rank
  have sub := h.ordinal_subset z.core z.sep
  have ord := iso.pull (c.project k D sub)
  refine ⟨⟨k,t,h⟩,((c.samples sel z ⟨t,h⟩).and (c.measure D) ord).mono ?_⟩
  rintro H ⟨s,K,m,q⟩
  exact s.copy z ⟨t,h⟩ m q

theorem OrdSource.coherent (h : OrdSource r U) (z : ZFBase r) : Coherent r U := by
  obtain ⟨c,levels,sel⟩ := h
  refine ⟨c.measure,c.project,c.properLevel,?_⟩
  intro a
  obtain ⟨i,V,hv,av⟩ := z.ranked a
  obtain ⟨k,ok,ik,big⟩ := levels i hv.ord
  obtain ⟨D,rank⟩ := z.hierarchy ok
  exact ⟨D,hv.mono rank z (.inr ik) a av,c.lift sel z rank big⟩

#print axioms Sample.lower_layers
#print axioms Sample.top
#print axioms Sample.copy
#print axioms System.lift
#print axioms OrdSource.coherent
#check OrdSource.coherent
end RJ.UF

