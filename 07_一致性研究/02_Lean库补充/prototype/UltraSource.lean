import RestrictionPreimage
/- 超滤子 Reinhardt 的具名一阶来源。兼容可能非标准的序数和函数图。
   含对偶 KW 时推出全目标。裸来源只给出弱 Reinhardt。 -/
set_option autoImplicit false
namespace RJ.Inner
open RJ.Q Formula
universe u
variable {M : Type u} {A : SetStructure M}

def allFilters : Sentence Unit :=
  all (imp (ord v0) (all (imp (basicUltra v1 v0) (inHull v0))))

def seqClosed : Sentence Unit :=
  all (imp (ord v0) (all (imp (fnOn v0 v1)
    (imp (all (all (imp (entry v2 v1 v0) (inHull v0)))) (inHull v0)))))

def bundles : Sentence Unit :=
  all (imp (ord v0) (all (imp (ord v0) (all (imp (fnOn v0 v1)
    (imp (all (all (imp (entry v2 v1 v0) (basicUltra (.var 4) v0)))) (inHull v0)))))))

def hullMap : Sentence Unit :=
  conj (all (imp (inHull v0) (all (imp (mem v0 v1) (inHull v0)))))
    (all (inHull (.app () v0)))

@[simp] theorem holds_allFilters (τ : Val M 0) :
    allFilters.holds A τ ↔ AllFilters A.mem (Hull A) := by
  simp only [allFilters,holds,holds_ord,holds_inHull,holds_basicUltra]
  rfl
@[simp] theorem holds_seqClosed (τ : Val M 0) :
    seqClosed.holds A τ ↔ SeqClosed A.mem (Hull A) := by
  simp only [seqClosed,holds,holds_ord,holds_inHull,holds_fnOn,holds_entry]
  rfl
@[simp] theorem holds_bundles (τ : Val M 0) :
    bundles.holds A τ ↔ Bundles A.mem (Hull A) := by
  simp only [bundles,holds,holds_ord,holds_inHull,holds_fnOn,holds_entry,holds_basicUltra]
  rfl
@[simp] theorem holds_hullMap (τ : Val M 0) :
    hullMap.holds A τ ↔ Down A.mem (Hull A) ∧ Lands A := by
  simp only [hullMap,holds,holds_inHull]
  rfl

inductive S_map : Theory Unit where
  | core : S_map core
  | sep {n} (p : Formula Unit (n+1)) : S_map (sep p)
  | rep {n} (p : Formula Unit (n+2)) : S_map (rep p)
  | hull : S_map hullMap
  | elem {n} (p : Formula Empty n) : S_map (intoElem p)
  | crit : S_map (crit ())

def S_ultra : Theory Unit := fun p => S_map p ∨ p = seqClosed ∨ p = allFilters
def S_bundle : Theory Unit := fun p => S_map p ∨ p = bundles
abbrev S_UK := withKW S_ultra

theorem models_map (A : SetStructure M) :
    A.models S_map ↔ ZFExpansion A ∧ CriticalWitness A.mem A.j ∧ ClassMap A (Hull A) := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨d,l⟩ := (holds_hullMap _).mp (h _ .hull Fin.elim0)
    exact ⟨⟨(holds_core _ _).mp (h _ .core Fin.elim0),
      fun p => (holds_sep _ _ _).mp (h _ (.sep p) Fin.elim0),
      fun p => (holds_rep _ _ _).mp (h _ (.rep p) Fin.elim0)⟩,
      (holds_crit _ _ _).mp (h _ .crit Fin.elim0),d,l,
      fun p => (holds_intoElem l _ _).mp (h _ (.elem p) Fin.elim0)⟩
  · rintro ⟨z,c,h⟩
    refine ⟨⟨z.core.empty.choose⟩,?_⟩
    intro p hp τ
    cases hp with
    | core => exact (holds_core _ _).mpr z.core
    | sep q => exact (holds_sep _ _ _).mpr (z.sep q)
    | rep q => exact (holds_rep _ _ _).mpr (z.rep q)
    | hull => exact (holds_hullMap _).mpr ⟨h.down,h.lands⟩
    | elem q => exact (holds_intoElem h.lands _ _).mpr (h.elem q)
    | crit => exact (holds_crit _ _ _).mpr c

theorem models_ultra (A : SetStructure M) :
    A.models S_ultra ↔ A.models S_map ∧ SeqClosed A.mem (Hull A) ∧ AllFilters A.mem (Hull A) := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨⟨a,fun p hp => h p (.inl hp)⟩,(holds_seqClosed _).mp (h _ (.inr (.inl rfl)) Fin.elim0),
      (holds_allFilters _).mp (h _ (.inr (.inr rfl)) Fin.elim0)⟩
  · rintro ⟨⟨a,h⟩,s,u⟩
    refine ⟨a,?_⟩
    rintro _ (hp | rfl | rfl) τ
    · exact h _ hp τ
    · exact (holds_seqClosed _).mpr s
    · exact (holds_allFilters _).mpr u

theorem models_bundle (A : SetStructure M) :
    A.models S_bundle ↔ A.models S_map ∧ Bundles A.mem (Hull A) := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨⟨a,fun p hp => h p (.inl hp)⟩,(holds_bundles _).mp (h _ (.inr rfl) Fin.elim0)⟩
  · rintro ⟨⟨a,h⟩,b⟩
    refine ⟨a,?_⟩
    rintro _ (hp | rfl) τ
    · exact h _ hp τ
    · exact (holds_bundles _).mpr b

theorem ultra_bundle (m : A.models S_ultra) : A.models S_bundle := by
  obtain ⟨a,s,u⟩ := (models_ultra _).mp m
  exact (models_bundle _).mpr ⟨a,bundles_of_closed s u⟩

theorem bundle_weak (m : A.models S_bundle) : A.models S_weak := by
  obtain ⟨a,b⟩ := (models_bundle _).mp m
  obtain ⟨z,c,h⟩ := (models_map _).mp a
  exact (models_weak _).mpr (h.weak z c (h.double_of_bundles z b))

theorem target_ultra (m : ModelOfZFJ A) : A.models S_ultra := by
  have h := target_weak m
  have t := target_full m
  exact (models_ultra _).mpr ⟨(models_map _).mpr ⟨h.zf,h.crit,h.down,h.lands,h.elem⟩,
    fun _ _ _ _ _ => t _,fun _ _ _ _ => t _⟩

theorem ultra_to_weak (c : Y.Con S_ultra) : Y.Con S_weak := by
  obtain ⟨_,_,m⟩ := Y.completeness Y.unitCode c
  exact Y.soundness (bundle_weak (ultra_bundle m))

theorem target_to_ultra (c : Y.Con ZFJ) : Y.Con S_ultra := by
  obtain ⟨_,_,m⟩ := Y.completeness Y.unitCode c
  exact Y.soundness (target_ultra ((models_iff _).mp m))

theorem uk_to_target (m : A.models S_UK) : ModelOfZFJ A := by
  obtain ⟨a,k⟩ := (models_withKW _ _).mp m
  exact wk_to_target ((models_withKW _ _).mpr ⟨bundle_weak (ultra_bundle a),k⟩)

theorem uk_relative (c : Y.Con S_UK) : Y.Con ZFJ := by
  obtain ⟨_,_,m⟩ := Y.completeness Y.unitCode c
  exact Y.model_implies_consistent (uk_to_target m)

theorem uk_iff_with_kw : Y.Con S_UK ↔ Y.Con T_KW := by
  constructor
  · intro c
    obtain ⟨_,_,m⟩ := Y.completeness Y.unitCode c
    exact Y.soundness ((models_withKW _ _).mpr
      ⟨(models_iff _).mpr (uk_to_target m),((models_withKW _ _).mp m).2⟩)
  · intro c
    obtain ⟨_,_,m⟩ := Y.completeness Y.unitCode c
    obtain ⟨t,k⟩ := (models_withKW _ _).mp m
    exact Y.soundness ((models_withKW _ _).mpr ⟨target_ultra ((models_iff _).mp t),k⟩)

#print axioms holds_allFilters
#print axioms holds_seqClosed
#print axioms holds_bundles
#print axioms holds_hullMap
#print axioms models_map
#print axioms models_ultra
#print axioms models_bundle
#print axioms ultra_bundle
#print axioms bundle_weak
#print axioms target_ultra
#print axioms ultra_to_weak
#print axioms target_to_ultra
#print axioms uk_to_target
#print axioms uk_relative
#print axioms uk_iff_with_kw
#check ultra_to_weak
#check uk_relative
#check uk_iff_with_kw
end RJ.Inner

