import SeedSection
/- 从 U 恢复 j 再导出 U，逐集合和逐事件得到原超滤子。 -/
set_option autoImplicit false
namespace RJ.UF
universe u
variable {M : Type u} {r : Rel M} {U j V : M → M} {X s B : M}

theorem Reconstruct.seed_event (h : Reconstruct r U j) (c : Coherent r U)
    (z : ZFBase r) (hs : Seed r j X s) (B : M) :
    Large r (U X) (fun H => r H B) ↔ r s (j B) := by
  obtain ⟨p,hp⟩ := z.core.pair s B
  obtain ⟨T,g,xt,pt⟩ := c.above z X p
  have st := g.trans p pt s ((hp s).mpr (.inl rfl))
  have bt := g.trans p pt B ((hp B).mpr (.inr rfl))
  have sub := g.trans X xt
  have big := (h.seed_section c z g hs sub st).and (c.measure T) (h T g B bt)
  have pull := c.project X T sub
  constructor
  · intro yes
    obtain ⟨_,⟨⟨q,k,l⟩,b⟩,u,d,ub⟩ := big.compatible (c.measure T) (yes.pull pull)
    have eq := d.unique k z.core
    exact (l.mem_iff b z).mpr (eq ▸ ub)
  · intro hit
    rcases (c.measure X).ultra B with yes | no
    · exact yes
    · obtain ⟨_,⟨⟨q,k,l⟩,b⟩,u,d,ub⟩ := big.compatible (c.measure T) (no.pull pull)
      have eq := k.unique d z.core
      exact (ub (eq ▸ (l.mem_iff b z).mp hit)).elim

theorem Reconstruct.at_seed (h : Reconstruct r U j) (c : Coherent r U)
    (z : ZFBase r) (hs : Seed r j X s) : AtSeed r j X s (U X) := by
  intro B
  rw [← h.seed_event c z hs B]
  exact ⟨fun b => ⟨(c.measure X).typed B b,⟨B,b,fun _ hx => hx⟩⟩,
    fun ⟨sup,b⟩ => (c.measure X).upper B sup b⟩

theorem Reconstruct.derivation (h : Reconstruct r U j) (c : Coherent r U)
    (z : ZFExpansion (expand r U)) : Derivation r j U := by
  have t : ModelOfZFJ (expand r j) := h.model c z
  intro X
  obtain ⟨s,hs⟩ := seed_exists t.expansion X
  exact ⟨s,hs,h.at_seed c z.base hs⟩

theorem Reconstruct.recovers (h : Reconstruct r U j) (c : Coherent r U)
    (z : ZFExpansion (expand r U)) (v : Derivation r j V) : V = U := by
  funext X
  exact (v X).unique (h.derivation c z X) z.core

theorem round_trip_target (t : ModelOfZFJ (expand r j)) :
    ∃ U, (expand r U).models S_tower ∧ Derivation r j U ∧ Reconstruct r U j ∧
      ∀ k, Reconstruct r U k → k = j := by
  obtain ⟨V,v,_,m⟩ := to_tower t
  exact ⟨V,m,v,v.reconstruct t,fun _ k => v.recovers t k⟩

theorem round_trip_tower (m : (expand r U).models S_tower) :
    ∃ j, ModelOfZFJ (expand r j) ∧ Reconstruct r U j ∧ Derivation r j U ∧
      ∀ V, Derivation r j V → V = U := by
  obtain ⟨z,c⟩ := (models_tower _).mp m
  obtain ⟨j,h,_,t⟩ := to_target m
  exact ⟨j,t,h,h.derivation c z,fun _ v => h.recovers c z v⟩

#print axioms Reconstruct.seed_event
#print axioms Reconstruct.at_seed
#print axioms Reconstruct.derivation
#print axioms Reconstruct.recovers
#print axioms round_trip_target
#print axioms round_trip_tower
#check round_trip_target
#check round_trip_tower
end RJ.UF

