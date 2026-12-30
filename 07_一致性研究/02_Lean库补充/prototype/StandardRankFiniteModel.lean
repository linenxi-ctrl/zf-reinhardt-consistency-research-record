import StandardRankSourceFinite
/- PairData 的低段公理接口。
   需要显式的 NoCofinal 闭包，故此结果只是条件性 1 档归约。 -/
set_option autoImplicit false
namespace RJ.Reflection
open RJ.Q Formula
variable {M : Type} {r : Rel M} {ρ : Val M 5} {σ : Sentence Unit}

structure LowZFJBase (r : Rel M) (D : M) (f : Inside r D → Inside r D) : Prop where
  core : Core (insideRel r D)
  separation : Separation (func r D f)
  replacement : Replacement (func r D f)

structure FiniteTargetData (L : List (Sentence Unit))
    (r : Rel M) (D : M) (f : Inside r D → Inside r D) : Prop where
  nonempty : Nonempty (Inside r D)
  base : LowZFJBase r D f
  elementary : ∀ {n} (p : Formula Empty n), Q.elem () p ∈ L →
    ∀ ρ : Val (Inside r D) n,
      p.holds (pureStruct (insideRel r D)) (f ∘ ρ) ↔
        p.holds (pureStruct (insideRel r D)) ρ
  moved : Q.moved () ∈ L → ∃ x, f x ≠ x
  critical : Q.crit () ∈ L → CriticalWitness (insideRel r D) f

theorem finite_target_model
    {D : M} {f : Inside r D → Inside r D}
    (L : List (Sentence Unit)) (hL : ∀ s ∈ L, ZFJ s)
    (data : FiniteTargetData L r D f) :
    (func r D f).models (fun s => s ∈ L) := by
  refine ⟨data.nonempty, ?_⟩
  intro s hs τ
  have hs' := hL s hs
  cases hs' with
  | core => exact (Q.holds_core (func r D f) τ).mpr data.base.core
  | sep p => exact (Q.holds_sep (func r D f) p τ).mpr (data.base.separation p)
  | rep p => exact (Q.holds_rep (func r D f) p τ).mpr (data.base.replacement p)
  | elem p => exact (Q.holds_elem (func r D f) () p τ).mpr (data.elementary p hs)
  | moved => exact (Q.holds_moved (func r D f) () τ).mpr (data.moved hs)
  | crit => exact (Q.holds_crit (func r D f) () τ).mpr (data.critical hs)

theorem finite_target_consistent
    (L : List (Sentence Unit)) (hL : ∀ s ∈ L, ZFJ s)
    {D : M} {f : Inside r D → Inside r D}
    (data : FiniteTargetData L r D f) :
    Y.Con (fun s => s ∈ L) :=
  Y.soundness (finite_target_model L hL data)

theorem target_consistent_of_finite_data
    (provider : ∀ L : List (Sentence Unit), (∀ s ∈ L, ZFJ s) →
      ∃ (M : Type) (r : Rel M) (D : M) (f : Inside r D → Inside r D),
        FiniteTargetData L r D f) :
    Y.Con ZFJ := by
  apply Y.con_of_finite
  intro L hL
  obtain ⟨M,r,D,f,data⟩ := provider L hL
  exact finite_target_consistent L hL data

theorem low_zfj_base_of_pair
    (z : ZFExpansion (pureStruct r))
    (pd : PairData r σ ρ)
    (f : Inside r (ρ 1) → Inside r (ρ 1))
    (cf : Represents r (ρ 1) (ρ 4) f)
    (bound : NoCofinal r (ρ 1) (ρ 0)) :
    LowZFJBase r (ρ 1) f := by
  obtain ⟨t,st⟩ := pd.lower.1
  let wide := st.wide pd.lower.2
  have image : ImageClosed r (ρ 1) :=
    st.image_closed pd.lower.2 z.core z.sep bound
  have tr : Trans r (ρ 1) := st.trans
  exact ⟨wide.core z.core pd.inf,
    CodeOn.separation cf.code (fun _ h => h) z.sep tr wide.subsets,
    cf.replacement z.core z.sep tr image⟩

#print axioms low_zfj_base_of_pair
#print axioms finite_target_model
#print axioms finite_target_consistent
#print axioms target_consistent_of_finite_data
#check low_zfj_base_of_pair
#check finite_target_model
#check finite_target_consistent
#check target_consistent_of_finite_data
end RJ.Reflection
