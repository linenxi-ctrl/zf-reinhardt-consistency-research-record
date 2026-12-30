import TraceSource
/- 序数子集的坍缩是序数且至多等于原序数。
   当支撑阶型向下共尾地逼近该序数时，子集本身具有原序型。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {k D H W g : M}

theorem rank_avoids_index (z : ZFBase r) (s : RankAt r k D) : ¬ r k D := by
  have aux : ∀ i, r i k → ¬ ∃ j, r j i ∧ AtMost r i j := by
    let p : Formula Empty 1 := .imp (.ex (.conj (.mem v0 v1) (atMost v1 v0))) .bot
    refine internal_induction z.core z.sep s.ord.1 p Fin.elim0 ?_ ?_
    · intro x
      simp only [p,Formula.holds,holds_atMost]
      rfl
    · rintro i _ ih ⟨j,ji,V,hv,sub⟩
      exact ih j ji ((hv.mem_iff z j).mp (sub j ji))
  intro bad
  obtain ⟨i,ik,V,hv,sub⟩ := (s.mem_iff z _).mp bad
  exact aux i ik ((hv.mem_iff z _).mp (sub i ik))

theorem ordinal_extensional (z : ZFBase r) (o : Ord r k) (sub : Sub r H k) :
    Extensional r H := by
  intro x hx y hy same
  rcases ordinal_compare z.core z.sep (o.member (sub _ hx)) (o.member (sub _ hy)) with e | lt | gt
  · exact e
  · exact (z.core.irrefl x ((same x hx).mpr lt)).elim
  · exact (z.core.irrefl y ((same y hy).mp gt)).elim

theorem Collapse.transitive (f : Collapse r W H g) : Trans r W := by
  intro x hx y hy
  obtain ⟨u,hu,ux⟩ := (f.onto x).mp hx
  obtain ⟨v,hv,_,vy⟩ := (f.pred hu ux y).mp hy
  exact (f.onto y).mpr ⟨v,hv,vy⟩

theorem Collapse.ordinal (f : Collapse r W H g) (o : Ord r k) (sub : Sub r H k) :
    Ord r W := by
  refine ⟨f.transitive,?_⟩
  intro x hx y hy v hv
  obtain ⟨a,ah,ax⟩ := (f.onto x).mp hx
  obtain ⟨b,bh,ba,by'⟩ := (f.pred ah ax y).mp hy
  obtain ⟨c,ch,cb,cv⟩ := (f.pred bh by' v).mp hv
  exact (f.pred ah ax v).mpr ⟨c,ch,o.2 a (sub _ ah) b ba c cb,cv⟩

theorem order_collapse (z : ZFBase r) (o : Ord r k) (sub : Sub r H k) :
    ∃ W g, Ord r W ∧ Sub r W k ∧ Collapse r W H g := by
  obtain ⟨D,t,h⟩ := z.hierarchy o
  have sd : Sub r H D := fun x hx => h.ordinal_subset z.core z.sep x (sub x hx)
  obtain ⟨W,g,wd,collapse⟩ := internal_collapse z ⟨t,h⟩ sd (ordinal_extensional z o sub)
  have ow := collapse.ordinal o sub
  refine ⟨W,g,ow,?_,collapse⟩
  rcases ordinal_compare z.core z.sep ow o with e | lt | gt
  · exact fun x hx => e ▸ hx
  · exact o.1 W lt
  · exact (rank_avoids_index z ⟨t,h⟩ (wd k gt)).elim

theorem Collapse.section_range {K a f : M} (c : Collapse r W H g)
    (z : ZFBase r) (sec : Section r K H) (small : Collapse r a K f) : Sub r a W := by
  intro x hx
  obtain ⟨v,hv,vx⟩ := (small.onto x).mp hx
  have l : Lift r a K x v := ⟨hv,f,small,vx⟩
  exact (c.onto _).mpr ⟨v,sec.1 _ hv,l.common c z sec⟩

def LongSection (r : Rel M) (a H : M) :=
  ∃ K i, Section r K H ∧ Ord r i ∧ r a i ∧ IsCopy r i K

theorem order_full (z : ZFBase r) (o : Ord r k) (sub : Sub r H k)
    (long : ∀ x, r x k → ∃ a, r x a ∧ LongSection r a H) : IsCopy r k H := by
  obtain ⟨W,g,_,wk,c⟩ := order_collapse z o sub
  have kw : Sub r k W := by
    intro x hx
    obtain ⟨a,xa,K,i,sec,oi,ai,f,iso⟩ := long x hx
    exact c.section_range z sec iso x (oi.1 a ai x xa)
  have eq := z.core.ext k W (fun v => ⟨kw v,wk v⟩)
  exact eq.symm ▸ (show IsCopy r W H from ⟨g,c⟩)

#print axioms rank_avoids_index
#print axioms ordinal_extensional
#print axioms Collapse.ordinal
#print axioms order_collapse
#print axioms Collapse.section_range
#print axioms order_full
end RJ.UF

