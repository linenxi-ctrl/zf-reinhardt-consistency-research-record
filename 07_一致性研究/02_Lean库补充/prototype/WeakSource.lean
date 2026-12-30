import WeakInner
import YBridge
/- 弱 Reinhardt 加对偶 KW 的一阶相对一致性，另给去掉 KW 时的反向校准。
   前者的初等性右侧量词只在由像生成的传递类上取值。 -/
set_option autoImplicit false
namespace RJ.Inner
open RJ.Q Formula
universe u
variable {M : Type u} {A : SetStructure M}

def hullLaws : Sentence Unit :=
  conj (all (imp (inHull v0) (all (imp (mem v0 v1) (inHull v0)))))
    (conj (all (imp (ord v0) (all
      (imp (all (imp (mem v0 v1) (sub v0 v2))) (inHull v0)))))
      (all (inHull (.app () v0))))

theorem holds_hullLaws (A : SetStructure M) (τ : Val M 0) :
    hullLaws.holds A τ ↔ Down A.mem (Hull A) ∧ Double A.mem (Hull A) ∧ Lands A := by
  simp only [hullLaws,holds,holds_inHull,holds_ord,holds_sub]
  rfl

inductive S_weak : Theory Unit where
  | core : S_weak core
  | sep {n} (p : Formula Unit (n+1)) : S_weak (sep p)
  | rep {n} (p : Formula Unit (n+2)) : S_weak (rep p)
  | hull : S_weak hullLaws
  | elem {n} (p : Formula Empty n) : S_weak (intoElem p)
  | crit : S_weak (crit ())

def withKW (T : Theory Unit) : Theory Unit := fun s => T s ∨ s = dualKW
abbrev S_WK := withKW S_weak
abbrev T_KW := withKW ZFJ

theorem models_weak (A : SetStructure M) : A.models S_weak ↔ Weak A := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨d,u,l⟩ := (holds_hullLaws A _).mp (h _ .hull Fin.elim0)
    exact ⟨⟨(holds_core _ _).mp (h _ .core Fin.elim0),
      fun p => (holds_sep _ _ _).mp (h _ (.sep p) Fin.elim0),
      fun p => (holds_rep _ _ _).mp (h _ (.rep p) Fin.elim0)⟩,d,u,l,
      fun p => (holds_intoElem l _ _).mp (h _ (.elem p) Fin.elim0),
      (holds_crit _ _ _).mp (h _ .crit Fin.elim0)⟩
  · intro h
    refine ⟨⟨h.zf.core.empty.choose⟩,?_⟩
    intro p hp τ
    cases hp with
    | core => exact (holds_core _ _).mpr h.zf.core
    | sep q => exact (holds_sep _ _ _).mpr (h.zf.sep q)
    | rep q => exact (holds_rep _ _ _).mpr (h.zf.rep q)
    | hull => exact (holds_hullLaws _ _).mpr ⟨h.down,h.double,h.lands⟩
    | elem q => exact (holds_intoElem h.lands _ _).mpr (h.elem q)
    | crit => exact (holds_crit _ _ _).mpr h.crit

theorem models_withKW (A : SetStructure M) (T : Theory Unit) :
    A.models (withKW T) ↔ A.models T ∧ DualKW A.mem := by
  constructor
  · rintro ⟨ne,h⟩
    exact ⟨⟨ne,fun p hp => h p (.inl hp)⟩,
      (holds_dualKW A _).mp (h _ (.inr rfl) Fin.elim0)⟩
  · rintro ⟨⟨ne,h⟩,k⟩
    refine ⟨ne,?_⟩
    rintro _ (hp | rfl) τ
    · exact h _ hp τ
    · exact (holds_dualKW _ _).mpr k

theorem wk_to_target (m : A.models S_WK) : ModelOfZFJ A := by
  obtain ⟨w,k⟩ := (models_withKW A S_weak).mp m
  exact ((models_weak _).mp w).model k

theorem wk_iff_kw_target (A : SetStructure M) : A.models S_WK ↔ A.models T_KW := by
  rw [S_WK,T_KW,models_withKW,models_withKW,models_weak,models_iff]
  exact ⟨fun ⟨h,k⟩ => ⟨h.model k,k⟩,fun ⟨m,k⟩ => ⟨target_weak m,k⟩⟩

theorem wk_relative (c : Y.Con S_WK) : Y.Con ZFJ := by
  obtain ⟨_,_,m⟩ := Y.completeness Y.unitCode c
  exact Y.model_implies_consistent (wk_to_target m)

theorem target_to_weak (c : Y.Con ZFJ) : Y.Con S_weak := by
  obtain ⟨_,_,m⟩ := Y.completeness Y.unitCode c
  exact Y.soundness ((models_weak _).mpr (target_weak ((models_iff _).mp m)))

theorem wk_iff_with_kw : Y.Con S_WK ↔ Y.Con T_KW := by
  constructor
  · intro c
    obtain ⟨_,_,m⟩ := Y.completeness Y.unitCode c
    exact Y.soundness ((wk_iff_kw_target _).mp m)
  · intro c
    obtain ⟨_,_,m⟩ := Y.completeness Y.unitCode c
    exact Y.soundness ((wk_iff_kw_target _).mpr m)

#print axioms holds_hullLaws
#print axioms models_weak
#print axioms models_withKW
#print axioms wk_to_target
#print axioms wk_iff_kw_target
#print axioms wk_relative
#print axioms target_to_weak
#print axioms wk_iff_with_kw
#check wk_relative
#check target_to_weak
#check wk_iff_with_kw
end RJ.Inner
