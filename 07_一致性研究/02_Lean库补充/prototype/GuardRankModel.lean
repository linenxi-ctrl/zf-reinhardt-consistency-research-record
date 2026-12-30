import LowDomain
/- 同一秩段同一集合图，反射纯表、固定最小 rank Berkeley、满足扩展分离，
   并在一批低域上满足全部扩展替代，公式参数不要求在低域内。 -/
set_option autoImplicit false
namespace RJ.Long
open RJ.Q Formula SepFix
universe u
variable {M : Type u} {r : Rel M} {D : M}

def testGuard (p : Test) : Pure.Test := ⟨1,guard p⟩

theorem allowed_up (p : Test) (a : Inside r D)
    (ref : ∀ ρ : Val (Inside r D) 1, (guard p).holds (pureStruct (insideRel r D)) ρ ↔
      (guard p).holds (pureStruct r) (Subtype.val ∘ ρ)) :
    Allowed (insideRel r D) p a → Allowed r p a.val := by
  intro h
  have e := ref (push a Fin.elim0)
  rw [push_map,show (Subtype.val : Inside r D → M) ∘
    (Fin.elim0 : Val (Inside r D) 0) = Fin.elim0 from funext fun i => Fin.elim0 i] at e
  exact (holds_guard _ _ _).mp (e.mp ((holds_guard _ _ _).mpr h))

theorem realize_guard (z : ZFBase r) (rb : ∃ b, RankBerkeley r b)
    (L : List Pure.Test) (P : List Test) (a : M) :
    ∃ d D G, ∃ g : Inside r D → Inside r D,
      RankAt r d D ∧ LimitHeight r d ∧ r a D ∧ Represents r D G g ∧ Data (func r D g) ∧
      (∀ p ∈ P, ∀ x, Allowed (insideRel r D) p x → RepAt (func r D g) x) ∧
      ∀ u ∈ L, ∀ ρ : Val (Inside r D) u.1,
        u.2.holds (pureStruct (insideRel r D)) ρ ↔ u.2.holds (pureStruct r) (Subtype.val ∘ ρ) := by
  obtain ⟨b,first⟩ := first_rb z rb
  obtain ⟨k,V,kb,ik,v,small⟩ := choose_index z first P
  have cl := ik.closed z
  obtain ⟨w,wk,_⟩ := ik.1.2
  obtain ⟨p,hp⟩ := z.core.pair b a
  let R := (⟨1,leastTest⟩ : Pure.Test) :: (P.map testGuard ++ L)
  obtain ⟨d,D,u,hD,lim',pd,scale,ref⟩ := levy_scale z cl.1 cl.2.1 ⟨w,wk⟩ R p
  have bd := hD.trans _ pd b ((hp b).mpr (.inl rfl))
  have ad := hD.trans _ pd a ((hp a).mpr (.inr rfl))
  have lt := (hD.ord_exact z first.1).mp bd
  obtain ⟨c,G,_,cb,h⟩ := first.2.1.2 k d kb hD.ord (.inr lt) D hD
  obtain ⟨g,code,e,o,l,up⟩ := h.decode z.core
  have fix := fixes_first z first bd (ref ⟨1,leastTest⟩ (by simp [R])) e
  obtain ⟨t,T⟩ := hD
  have wide := T.wide lim'
  have data : Data (func r D g) :=
    ⟨code.code.separation (fun _ h => h) z.sep wide.trans wide.subsets,
      e,⟨c,h.2.1.1⟩,⟨o,l,up⟩,⟨b,bd⟩,Ord.down first.1,cb,fix⟩
  refine ⟨d,D,G,g,⟨t,T⟩,lim',ad,code,data,?_,fun f hf => ref f
    (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr hf)))⟩
  intro q hq x hx
  have inR : testGuard q ∈ R := List.mem_cons_of_mem _
    (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨q,hq,rfl⟩)))
  have low := small q hq x.val (allowed_up q x (ref (testGuard q) inR) hx)
  intro n f ρ
  exact scale_replacement T lim' code z scale cl v x low f ρ

#print axioms allowed_up
#print axioms realize_guard
#check realize_guard
end RJ.Long

