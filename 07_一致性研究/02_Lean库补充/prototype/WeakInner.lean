import InnerTruth
import FixedRanks
/- 弱 Reinhardt 的一阶版本。只要求 j 初等地映入包含序数双幂集全部元素
   的传递类。附加独立的对偶 KW 后由幂集封闭推出该类遍历整个来源域。 -/
set_option autoImplicit false
namespace RJ.Inner
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {A : SetStructure M} {H : M → Prop} {n : Nat}

theorem term_full (t : Term Empty n) (ρ : Val (Dom H) n) :
    (t.eval (pureH r H) ρ).val = t.eval (pureStruct r) (Subtype.val ∘ ρ) := by
  cases t with
  | var => rfl
  | app i _ => exact nomatch i

theorem full_agree (full : ∀ x, H x) (p : Formula Empty n) (ρ : Val (Dom H) n) :
    p.holds (pureH r H) ρ ↔ p.holds (pureStruct r) (Subtype.val ∘ ρ) := by
  induction p with
  | bot => rfl
  | eq t u =>
    rw [holds,holds,← term_full,← term_full]
    exact ⟨congrArg Subtype.val,Subtype.ext⟩
  | mem t u =>
    rw [holds,holds,← term_full,← term_full]
    rfl
  | conj p q ih jh | disj p q ih jh | imp p q ih jh | iff p q ih jh =>
    simp only [holds,ih,jh]
  | all p ih =>
    simp only [holds,ih,push_map]
    exact ⟨fun h x => h ⟨x,full x⟩,fun h x => h x.val⟩
  | ex p ih =>
    simp only [holds,ih,push_map]
    exact ⟨fun ⟨x,h⟩ => ⟨x.val,h⟩,fun ⟨x,h⟩ => ⟨⟨x,full x⟩,h⟩⟩

theorem elementary_iff (h : Lands A) (full : ∀ x, Hull A x) :
    IntoElem A h ↔ Elementary A.mem A.j := by
  constructor
  · intro e n p ρ
    exact (full_agree full p (into A h ∘ ρ)).symm.trans (e p ρ)
  · intro e n p ρ
    exact (full_agree full p (into A h ∘ ρ)).trans (e p ρ)

structure Weak (A : SetStructure M) : Prop where
  zf : ZFExpansion A
  down : Down A.mem (Hull A)
  double : Double A.mem (Hull A)
  lands : Lands A
  elem : IntoElem A lands
  crit : CriticalWitness A.mem A.j

theorem Weak.exhaust (h : Weak A) (kw : DualKW A.mem) : ∀ x, Hull A x :=
  h.double.exhaust h.down h.zf.base (IntoElem.base h.elem h.zf.base) (IntoElem.dual h.elem kw)

theorem Weak.model (h : Weak A) (kw : DualKW A.mem) : ModelOfZFJ A := by
  have e : Elementary A.mem A.j := (elementary_iff h.lands (h.exhaust kw)).mp h.elem
  obtain ⟨k,c⟩ := (critical_iff h.zf.core e).mp h.crit
  exact ⟨⟨k⟩,h.zf.core,h.zf.sep,h.zf.rep,e,⟨k,c.moved⟩,⟨k,c⟩⟩

theorem target_full (m : ModelOfZFJ A) : ∀ x, Hull A x := by
  intro x
  obtain ⟨_,D,_,hx,fd⟩ := m.expansion.fixed_rank_cover m.elementary x
  exact ⟨D,by rw [fd]; exact hx⟩

theorem target_weak (m : ModelOfZFJ A) : Weak A := by
  have h := target_full m
  have l : Lands A := fun _ => h _
  exact ⟨m.expansion,fun _ _ _ _ => h _,fun _ _ _ _ => h _,l,
    (elementary_iff l h).mpr m.elementary,(critical_iff m.core m.elementary).mpr m.critical⟩

#print axioms full_agree
#print axioms elementary_iff
#print axioms Weak.exhaust
#print axioms Weak.model
#print axioms target_full
#print axioms target_weak
#check Weak.model
end RJ.Inner
