import FixedPredicate
/- 同一固定子集族既可放栈投影的有序对图，也可放栈谓词。
   只需在有效压栈上投影正确，无须对任意内部公式码在外部归纳。 -/
set_option autoImplicit false
namespace RJ
open RJ.Q Formula Sat
universe u
variable {M : Type u} {r : Rel M} {j : M → M} {U D F : M} {n : Nat}

theorem Wide.contains_pair (w : Wide r U) {x y p : M}
    (hx : r x U) (hy : r y U) (hp : KPair r p x y) : r p U := by
  obtain ⟨s,d,a,b,t⟩ := hp
  exact w.pair s d p (w.pair x x s hx hx a) (w.pair x y d hx hy b) t

theorem Wide.stacks (w : Wide r U) (du : r D U) : Stacks r D U :=
  fun _ hs _ hx _ ht => w.contains_pair (w.trans D du _ hx) hs ht

theorem FixedSubsets.pairs (f : FixedSubsets r j U F)
    (el : Elementary r j) (z : ZFBase r) (fu : j U = U) (w : Wide r U)
    (p : Formula Empty (n+2)) (ρ : Val M n) (fr : FixedVal j ρ) :
    ∃ a, r a F ∧ ∀ x y, r x U → r y U →
      (Entry r a x y ↔ p.holds (pureStruct r) (push y (push x ρ))) := by
  let q := ex (ex (conj (kpair v2 v1 v0)
    (p.subst id (push v0 (push v1 (pars n 3))))))
  have spec (t : M) : q.holds (pureStruct r) (push t ρ) ↔
      ∃ x y, KPair r t x y ∧ p.holds (pureStruct r) (push y (push x ρ)) := by
    simp only [q,holds,holds_kpair,holds_plug,val_push]
    rfl
  obtain ⟨a,ha,s⟩ := f.separate el z fu q ρ fr
  refine ⟨a,ha,?_⟩
  intro x y hx hy
  constructor
  · rintro ⟨t,ht,pair⟩
    obtain ⟨u,v,uv,h⟩ := (spec t).mp ((s t (w.contains_pair hx hy pair)).mp ht)
    obtain ⟨rfl,rfl⟩ := pair.decode uv
    exact h
  · intro h
    obtain ⟨t,pair⟩ := z.core.kpair x y
    exact ⟨t,(s t (w.contains_pair hx hy pair)).mpr ((spec t).mpr ⟨x,y,pair,h⟩),pair⟩

theorem FixedSubsets.heads (f : FixedSubsets r j U F)
    (el : Elementary r j) (z : ZFBase r) (fu : j U = U)
    (w : Wide r U) (du : r D U) : Heads r D U F := by
  let p : Formula Empty 2 := ex (kpair v2 v1 v0)
  obtain ⟨a,ha,q⟩ := f.pairs el z fu w p Fin.elim0 (fixed_nil _)
  refine ⟨a,ha,?_⟩
  intro s hs x hx t ht y hy
  have e := q t y (w.stacks du _ hs _ hx _ ht) (w.trans _ du _ hy)
  simp only [p,holds,holds_kpair] at e
  refine e.trans ⟨?_,?_⟩
  · rintro ⟨v,hv⟩
    exact (ht.decode hv).1
  · rintro rfl
    exact ⟨s,ht⟩

theorem FixedSubsets.shifts (f : FixedSubsets r j U F)
    (el : Elementary r j) (z : ZFBase r) (fu : j U = U)
    (w : Wide r U) (du : r D U) : Shifts r D U F := by
  intro a ha
  let p : Formula Empty 3 := ex (ex (conj (kpair v3 v1 v0) (entry v4 v0 v2)))
  obtain ⟨b,hb,q⟩ := f.pairs el z fu w p (push a Fin.elim0)
    ((fixed_nil _).cons ((f _).mp ha).2)
  refine ⟨b,hb,?_⟩
  intro s hs x hx t ht y hy
  have e := q t y (w.stacks du _ hs _ hx _ ht) (w.trans _ du _ hy)
  simp only [p,holds,holds_kpair,holds_entry] at e
  refine e.trans ⟨?_,?_⟩
  · rintro ⟨u,v,hv,h⟩
    have eq := (ht.decode hv).2
    exact eq.symm ▸ h
  · exact fun h => ⟨x,s,ht,h⟩

#print axioms Wide.contains_pair
#print axioms FixedSubsets.pairs
#print axioms FixedSubsets.heads
#print axioms FixedSubsets.shifts
end RJ
