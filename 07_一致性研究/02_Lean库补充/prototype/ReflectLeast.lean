import FixedSeparation
/- 先反射有限纯表以及“是最小的 rank Berkeley”，才在得到的秩层取局部图。
   由纯初等性固定该可定义基数，故得到临界点以上的不动序数。 -/
set_option autoImplicit false
namespace RJ.SepFix
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {D b : M}

def leastTest : Formula Empty 1 := leastOrd (rankBerkeley v0)
def FirstRB (r : Rel M) (b : M) := LeastOrd r (RankBerkeley r) b

theorem holds_first (r : Rel M) (b : M) :
    leastTest.holds (pureStruct r) (push b Fin.elim0) ↔ FirstRB r b := by
  rw [leastTest,holds_leastOrd]
  simp only [LeastOrd,holds_rankBerkeley]
  rfl

theorem first_rb (z : ZFBase r) (h : ∃ b, RankBerkeley r b) : ∃ b, FirstRB r b := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨b,p⟩ := z.expansion.leastOrd (rankBerkeley v0) Fin.elim0
    ⟨u,hu.ord,(holds_rankBerkeley _ _ _).mpr hu⟩
  exact ⟨b,(holds_first r b).mp ((holds_leastOrd _ _ _ _).mpr p)⟩

theorem fixes_first (z : ZFBase r) (hb : FirstRB r b) (bd : r b D)
    (reflected : ∀ ρ : Val (Inside r D) 1, leastTest.holds (pureStruct (insideRel r D)) ρ ↔
      leastTest.holds (pureStruct r) (Subtype.val ∘ ρ))
    {g : Inside r D → Inside r D} (e : Elementary (insideRel r D) g) :
    g ⟨b,bd⟩ = ⟨b,bd⟩ := by
  have test (x : Inside r D) :
      leastTest.holds (pureStruct (insideRel r D)) (push x Fin.elim0) ↔ FirstRB r x.val := by
    rw [reflected,push_map]
    have eq : (Subtype.val : Inside r D → M) ∘ (Fin.elim0 : Val (Inside r D) 0) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    rw [eq,holds_first]
  let u : Inside r D := ⟨b,bd⟩
  have im := e leastTest (push u Fin.elim0)
  rw [push_map,show g ∘ (Fin.elim0 : Val (Inside r D) 0) = Fin.elim0 from
    funext fun i => Fin.elim0 i,test,test] at im
  exact Subtype.ext (LeastOrd.unique (im.mpr hb) hb z)

theorem realize_pure (z : ZFBase r) (rb : ∃ b, RankBerkeley r b)
    (L : List Pure.Test) (a : M) :
    ∃ d D G, ∃ g : Inside r D → Inside r D,
      RankAt r d D ∧ LimitHeight r d ∧ r a D ∧ Represents r D G g ∧ Data (func r D g) ∧
      ∀ u ∈ L, ∀ ρ : Val (Inside r D) u.1,
        u.2.holds (pureStruct (insideRel r D)) ρ ↔ u.2.holds (pureStruct r) (Subtype.val ∘ ρ) := by
  obtain ⟨b,first⟩ := first_rb z rb
  obtain ⟨p,hp⟩ := z.core.pair b a
  obtain ⟨d,D,v,lim',pd,ref⟩ := Pure.levy z (⟨1,leastTest⟩ :: L) p
  have bd := v.trans _ pd b ((hp b).mpr (.inl rfl))
  have ad := v.trans _ pd a ((hp a).mpr (.inr rfl))
  have lt := (v.ord_exact z first.1).mp bd
  obtain ⟨k,G,kb,h⟩ := first.2.1.lowGraph lt v.ord v
  obtain ⟨g,code,e,o,l,u⟩ := h.decode z.core
  have fix := fixes_first z first bd (ref ⟨1,leastTest⟩ (by simp)) e
  obtain ⟨t,T⟩ := v
  have w := T.wide lim'
  have data : Data (func r D g) :=
    ⟨code.code.separation (fun _ h => h) z.sep w.trans w.subsets,e,⟨k,h.2.1.1⟩,⟨o,l,u⟩,
      ⟨b,bd⟩,Ord.down first.1,kb,fix⟩
  exact ⟨d,D,G,g,⟨t,T⟩,lim',ad,code,data,fun v hv => ref v (List.mem_cons_of_mem _ hv)⟩

#print axioms holds_first
#print axioms first_rb
#print axioms fixes_first
#print axioms realize_pure
#check realize_pure
end RJ.SepFix

