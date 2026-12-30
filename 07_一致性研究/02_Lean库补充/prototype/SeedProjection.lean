import SeedMeasure
/- s_Y ∩ j(X) = s_X。临界点那一层的种子恰为临界点本身，给出非主性。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {j : M → M} {X Y s t d e k : M}

theorem Seed.meet (a : Seed r j X s) (b : Seed r j Y t)
    (el : Elementary r j) (sub : Sub r X Y) : Meet r s t (j X) := by
  intro u
  constructor
  · intro hs
    obtain ⟨x,hx,rfl⟩ := (a u).mp hs
    exact ⟨(b _).mpr ⟨x,sub x hx,rfl⟩,(el.embedding.map_mem x X).mpr hx⟩
  · rintro ⟨ht,hx⟩
    obtain ⟨x,_,rfl⟩ := (b u).mp ht
    exact (a _).mpr ⟨x,(el.embedding.map_mem x X).mp hx,rfl⟩

theorem Derived.project (a : Derived r j X d) (b : Derived r j Y e)
    (z : ZFBase r) (el : Elementary r j) (sub : Sub r X Y) : Projects r X d e := by
  obtain ⟨s,hs,m⟩ := a
  obtain ⟨t,ht,n⟩ := b
  intro B hB
  let p : Formula Empty 3 :=
    .ex (.conj (Q.meet v0 v1 v2) (.mem v0 v3))
  have spec (K A C : M) :
      p.holds (pureStruct r) (push K (push A (push C Fin.elim0))) ↔
      ∃ H, Meet r H K A ∧ r H C := by
    simp only [p,Formula.holds,Q.holds_meet]
    rfl
  have eq : j ∘ push X (push B Fin.elim0) = push (j X) (push (j B) Fin.elim0) := by
    rw [push_map,push_map]
    have em : j ∘ (Fin.elim0 : Val M 0) = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [em]
  have ev := n.event ht z el p (push X (push B Fin.elim0))
  rw [eq] at ev
  have hit := (spec t (j X) (j B)).mpr ⟨s,hs.meet ht el sub,((m B).mp hB).2⟩
  exact (ev.mpr hit).mono fun K h => (spec K X B).mp h

theorem Seed.at_critical (s0 : Seed r j k s) (c : Core r)
    (cp : CriticalPoint r j k) : s = k := by
  apply c.ext
  intro y
  rw [s0 y]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [cp.fixedBelow x hx]
    exact hx
  · exact fun hy => ⟨y,hy,cp.fixedBelow y hy⟩

theorem Derived.properLevel (a : Derived r j k d) (z : ZFBase r)
    (el : Elementary r j) (cp : CriticalPoint r j k) : Large r d (fun H => H ≠ k) := by
  obtain ⟨s,hs,m⟩ := a
  have no : s ≠ j k := fun e => cp.moved (e.symm.trans (hs.at_critical z.core cp))
  exact (m.event hs z el (.imp (.eq v0 v1) .bot) (push k Fin.elim0)).mpr no

#print axioms Seed.meet
#print axioms Derived.project
#print axioms Seed.at_critical
#print axioms Derived.properLevel
end RJ.UF

