import FixedInternal
import FixedRanks
/- 取临界点之上的最小不动序数。比它小的不动序数严格小于临界点。
   不动序数的这个间隙同时给出基数性和最小反例法需要的量词。 -/
set_option autoImplicit false
namespace RJ
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {A : SetStructure M} {j : M → M}
  {b k w d : M}

structure FirstFixed (r : Rel M) (j : M → M) (k b : M) : Prop where
  ord : Ord r b
  above : r k b
  fixed : j b = b
  gap : ∀ a, r a b → j a = a → r a k

theorem CriticalPoint.not_image (cp : CriticalPoint r j k)
    (el : Elementary r j) (c : Core r) (y : M) : j y ≠ k := by
  intro e
  have h := (el.embedding.map_mem y k).mp (e.symm ▸ cp.higher : r (j y) (j k))
  exact c.irrefl k (((cp.fixedBelow _ h).symm.trans e) ▸ h)

theorem CriticalPoint.above_omega (cp : CriticalPoint A.mem A.j k)
    (el : Elementary A.mem A.j) (z : ZFExpansion A) (o : Omega A.mem w) :
    A.mem w k := by
  rcases ordinal_compare z.core z.base.sep cp.ordinal (o.ordinal z.base) with e | kw | wk
  · subst w
    exact (cp.moved (el.fix_omega z.core o)).elim
  · exact (cp.moved (o.fixed z () el _ kw)).elim
  · exact wk

theorem CriticalPoint.first_fixed (cp : CriticalPoint A.mem A.j k)
    (el : Elementary A.mem A.j) (z : ZFExpansion A) :
    ∃ b, FirstFixed A.mem A.j k b := by
  obtain ⟨d,od,kd,fd⟩ := z.fixed_ordinal_above el cp.ordinal
  let p : Formula Unit 2 := conj (mem v1 v0) (eq (.app () v0) v0)
  obtain ⟨b,ob,hb,minim⟩ := z.leastOrd p (push k Fin.elim0) ⟨d,od,kd,fd⟩
  have h : A.mem k b ∧ A.j b = b := hb
  refine ⟨b,ob,h.1,h.2,?_⟩
  intro a ab fa
  rcases ordinal_compare z.core z.base.sep cp.ordinal (ob.member ab) with e | ka | ak
  · subst a
    exact (cp.moved fa).elim
  · exact (minim a ab ⟨ka,fa⟩).elim
  · exact ak

def Q.mapsOnto : Formula Empty 2 := ex (onto v0 v1 v2)

theorem FirstFixed.cardinal (h : FirstFixed r j k b)
    (cp : CriticalPoint r j k) (el : Elementary r j) (z : ZFBase r) :
    IsCardinal r b := by
  refine ⟨h.ord,?_⟩
  intro d od db g onto'
  have spec (a : M) : Q.mapsOnto.holds (pureStruct r) (push a (push b Fin.elim0)) ↔
      ∃ v, Onto r v a b := by
    simp only [Q.mapsOnto,holds,holds_onto]
    rfl
  obtain ⟨a,least⟩ := z.expansion.leastOrd Q.mapsOnto (push b Fin.elim0)
    ⟨d,od,(spec d).mpr ⟨g,onto'⟩⟩
  have fa := el.fixed_least z _ _ ((fixed_nil _).cons h.fixed) least
  have ab : r a b := by
    rcases ordinal_compare z.core z.sep least.1 od with e | ad | da
    · exact e.symm ▸ db
    · exact h.ord.1 d db a ad
    · exact (least.2.2 d da ((spec d).mpr ⟨g,onto'⟩)).elim
  have ak := h.gap a ab fa
  obtain ⟨v,hv⟩ := (spec a).mp least.2.1
  have im := (el.map_onto _ _ _).mpr hv
  rw [fa,h.fixed] at im
  obtain ⟨x,hx,hk⟩ := (im.2.1 k).mp h.above
  obtain ⟨y,hy⟩ := hv.2.2.1 x hx
  have t := (el.map_entry _ _ _).mpr hy
  rw [cp.fixedBelow x (cp.ordinal.1 a ak x hx)] at t
  exact cp.not_image el z.core y (im.1 x hx _ _ t hk)

theorem FirstFixed.uncountable (h : FirstFixed A.mem A.j k b)
    (cp : CriticalPoint A.mem A.j k) (el : Elementary A.mem A.j) (z : ZFExpansion A) :
    UncountableCard A.mem b := by
  obtain ⟨w,o⟩ := z.base.naturals
  exact ⟨h.cardinal cp el z.base,w,h.ord.1 k h.above w (cp.above_omega el z o),o.1⟩

#print axioms CriticalPoint.not_image
#print axioms CriticalPoint.above_omega
#print axioms CriticalPoint.first_fixed
#print axioms FirstFixed.cardinal
#print axioms FirstFixed.uncountable
end RJ
