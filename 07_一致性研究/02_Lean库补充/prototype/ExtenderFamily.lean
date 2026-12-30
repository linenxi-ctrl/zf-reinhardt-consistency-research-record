import ExactSequences
/- E(γ) = {B ⊆ i | γ ∈ j(B)}，γ ∈ j(i)。不使用外部选择。
   若 E 是陪域内的元素，则外域 i 的全部子集也在陪域。 -/
set_option autoImplicit false
namespace RJ.Inner
open RJ.Q Formula
universe u
variable {M : Type u} {A : SetStructure M} {H : M → Prop} {i E : M}

def Extender (A : SetStructure M) (i E : M) :=
  Exact A.mem E (A.j i) (Slice A i)
def HasExtenders (A : SetStructure M) (H : M → Prop) :=
  ∀ i, Ord A.mem i → ∃ E, H E ∧ Extender A i E

theorem extender_exists (z : ZFExpansion A) (i : M) : ∃ E, Extender A i E := by
  let p : Formula Unit 3 := slice v2 v1 v0
  have spec (γ U : M) : p.holds A (push U (push γ (push i Fin.elim0))) ↔
      Slice A i γ U := holds_slice _ _ _ _
  exact collect_exact z.core z.sep z.rep p _ spec _ (fun γ _ => slice_exists z i γ)

theorem ClassMap.all_ord (h : ClassMap A H) (z : ZFExpansion A) : AllOrd A.mem H := by
  intro i o
  obtain ⟨s,u⟩ := z.core.successor i
  have os : Ord A.mem s := o.succ_properties u
  exact h.down _ (h.lands s) i (h.ord_le z os _ ((u i).mpr (.inr rfl)))

theorem ClassMap.extenders (h : ClassMap A H) (z : ZFExpansion A)
    (s : Bundles A.mem H) : HasExtenders A H := by
  intro i oi
  obtain ⟨E,e⟩ := extender_exists z i
  refine ⟨E,s i oi _ ((h.ord _).mpr oi) E
    (Exact.fn e (fun γ _ => slice_exists z i γ)) ?_,e⟩
  intro γ U entry
  obtain ⟨hg,slice'⟩ := (e.2 γ U).mp entry
  exact slice'.ultra h z.base hg

theorem Extender.covers (e : Extender A i E) (h : ClassMap A H)
    (z : ZFExpansion A) (he : H E) : Covered A.mem H i := by
  intro B s
  rcases Classical.em (∃ a, A.mem a B) with ⟨a,ha⟩ | no
  · have hit := (h.mem a i).mpr (s a ha)
    obtain ⟨U,su,_⟩ := slice_exists z i (A.j a)
    have u := (e.2 _ _).mpr ⟨hit,su⟩
    have hu := (h.down.entry_args he u).2
    exact h.down _ hu _ ((((e.2 _ _).mp u).2 B).mpr ⟨s,(h.mem a B).mpr ha⟩)
  · obtain ⟨b,hb⟩ := (h.base z.base).core.empty
    have eq := h.down.ext z.core b B
      (fun x => ⟨fun hx => (hb x hx).elim,fun hx => (no ⟨x.val,hx⟩).elim⟩)
      (fun x hx => (no ⟨x,hx⟩).elim)
    exact eq ▸ b.property

theorem ClassMap.inner_power (h : ClassMap A H) (z : ZFBase A.mem)
    (hi : H i) (s : Covered A.mem H i) :
    ∃ P : Dom H, Power A.mem P.val i := by
  let a : Dom H := ⟨i,hi⟩
  obtain ⟨P,p⟩ := (h.base z).core.power a
  refine ⟨P,fun B => ⟨h.down.power_sub p B,fun hb => ?_⟩⟩
  exact (p ⟨B,s B hb⟩).mpr (h.down.sub.mpr hb)

#print axioms extender_exists
#print axioms ClassMap.all_ord
#print axioms ClassMap.extenders
#print axioms Extender.covers
#print axioms ClassMap.inner_power
#check ClassMap.extenders
end RJ.Inner

