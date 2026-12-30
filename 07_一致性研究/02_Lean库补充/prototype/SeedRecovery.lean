import TowerEquivalence
/- 从 j 导出整座塔，再从塔取常值，逐点恢复原 j。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {A : SetStructure M} {U j : M → M} {D d x : M}

theorem Derived.recovers (a : Derived A.mem A.j D d) (z : ZFExpansion A)
    (el : Elementary A.mem A.j) (tr : Trans A.mem D) (fixed : A.j D = D)
    (hx : A.mem x D) : LocalValue A.mem D d x (A.j x) := by
  obtain ⟨s,hs,m⟩ := a
  obtain ⟨g,hg,eq⟩ := hs.collapse z el tr
  have xD : A.mem (A.j x) D := by
    have h := (el.embedding.map_mem x D).mpr hx
    rw [fixed] at h
    exact h
  have yy := (hs _).mpr ⟨A.j x,xD,rfl⟩
  have cp : Collapse A.mem (A.j D) s g := by
    rw [fixed]
    exact hg
  have l : Lift A.mem (A.j D) s (A.j x) (A.j (A.j x)) :=
    ⟨yy,g,cp,(eq _ _).mpr ⟨yy,xD,rfl⟩⟩
  have e := m.event hs z.base el (Q.liftValue v1 v0 v2 v3)
    (push D (push x (push (A.j x) Fin.elim0)))
  exact (e.mpr ((Q.holds_liftValue _ _ _ _ _ _).mpr l)).mono
    (fun _ h => (Q.holds_liftValue _ _ _ _ _ _).mp h)

theorem Derivation.recovers (u : Derivation A.mem A.j U) (t : ModelOfZFJ A)
    (h : Reconstruct A.mem U j) : j = A.j := by
  funext x
  have z := t.expansion
  obtain ⟨_,D,rank,hx,fix⟩ := z.fixed_rank_cover t.elementary x
  have g := (u D).good z t.elementary rank fix
  have val := (u D).recovers z t.elementary rank.trans fix hx
  exact (h D g x hx).unique val z.base ((u D).measure z.base t.elementary)

theorem Derivation.reconstruct (u : Derivation A.mem A.j U) (t : ModelOfZFJ A) :
    Reconstruct A.mem U A.j := by
  obtain ⟨j,h⟩ := (u.coherent t).function t.expansion.base
  exact (u.recovers t h) ▸ h

#print axioms Derived.recovers
#print axioms Derivation.recovers
#print axioms Derivation.reconstruct
#check Derivation.recovers
end RJ.UF

