import ExtenderRead
/- 从 j 在 P(i) 上的集合限制图取 j(B) 的原像，恢复任意外部 B ⊆ P(i)。
   不在 H 里量化 j，也不把 j(B) 与 j 的逐点像混同。 -/
set_option autoImplicit false
namespace RJ.Inner
open RJ.Q Formula
universe u
variable {M : Type u} {A : SetStructure M} {H : M → Prop}

theorem HasRestrictions.double (s : HasRestrictions A H)
    (h : ClassMap A H) (z : ZFExpansion A) : Double A.mem H := by
  intro i oi B sub
  obtain ⟨P,g,p,hg,e⟩ := s i oi
  have cover : Covered A.mem H i := by
    intro x hx
    exact (h.down.entry_args hg ((e.2 x (A.j x)).mpr ⟨(p _).mpr hx,rfl⟩)).1
  obtain ⟨I,q⟩ := h.inner_power z.base (h.all_ord z _ oi) cover
  let t : Dom H := ⟨g,hg⟩
  let f : Formula Empty 3 := ex (conj (entry v2 v1 v0) (mem v0 v3))
  obtain ⟨C,c⟩ := (h.base z.base).sep f (push t (push (h.image B) Fin.elim0)) I
  have eq : C.val = B := by
    refine h.down.ext z.core C B ?_ (fun x hx => cover x (sub x hx))
    intro x
    have test : A.mem x.val C.val ↔ A.mem x.val I.val ∧
        ∃ y : Dom H, Entry (relation A.mem H) t x y ∧ A.mem y.val (A.j B) := by
      refine (c x).trans ?_
      simp only [f,holds,holds_entry]
      rfl
    rw [test]
    constructor
    · rintro ⟨_,y,ent,hy⟩
      have eq := ((e.2 _ _).mp (h.down.entry.mp ent)).2
      exact (h.mem x.val B).mp (eq ▸ hy)
    · intro hx
      exact ⟨(q _).mpr (sub _ hx),h.image x.val,
        h.down.entry.mpr ((e.2 _ _).mpr ⟨(p _).mpr (sub _ hx),rfl⟩),(h.mem _ _).mpr hx⟩
  exact eq ▸ C.property

theorem ClassMap.double_of_bundles (h : ClassMap A H)
    (z : ZFExpansion A) (b : Bundles A.mem H) : Double A.mem H :=
  ((h.extenders z b).restrictions h z).double h z

theorem ClassMap.ultra_weak (h : ClassMap A H) (z : ZFExpansion A)
    (c : CriticalWitness A.mem A.j) (s : SeqClosed A.mem H) (u : AllFilters A.mem H) :
    Weak A :=
  h.weak z c (h.double_of_bundles z (bundles_of_closed s u))

#print axioms HasRestrictions.double
#print axioms ClassMap.double_of_bundles
#print axioms ClassMap.ultra_weak
#check ClassMap.ultra_weak
end RJ.Inner

