import RankImage
import NestedStructure
/- 一张低图足够，前提是内部秩段对所有外层集合图的小定义域值域封闭。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {δ D G t : M} {g : Inside r D → Inside r D}
  {n : Nat}

namespace Q
open Formula
/- y、x、D、G、参数。 -/
def onGraph (p : Formula Unit (n+2)) : Formula Empty (n+4) :=
  eraseOp v2 v2 v3 (push v0 (push v1 (pars n 4))) p
end Q

theorem record_request (G : M) (c : Core r)
    (sep : Separation (pureStruct r)) (p : Formula Unit (n+2))
    (ρ : Val (Inside r D) n) (a : Inside r D) :
    ∃ q, ∀ x y, Entry r q x y ↔
      r x a.val ∧ r y D ∧ (Q.onGraph p).holds (pureStruct r)
        (push y (push x (push D (push G (Subtype.val ∘ ρ))))) :=
  record_by_separation c sep (Q.onGraph p) (push D (push G (Subtype.val ∘ ρ))) a.val D

theorem Represents.record_spec (cod : Represents r D G g) (p : Formula Unit (n+2))
    (ρ : Val (Inside r D) n) (x y : Inside r D) :
    (Q.onGraph p).holds (pureStruct r)
      (push y.val (push x.val (push D (push G (Subtype.val ∘ ρ))))) ↔
      p.holds (func r D g) (push y (push x ρ)) := by
  apply Formula.erase_spec cod.code (fun _ u => u) p Q.v2 Q.v2 Q.v3 _ _ _
    rfl rfl rfl
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem Represents.replacement (cod : Represents r D G g) (c : Core r)
    (sep : Separation (pureStruct r)) (tr : Trans r D) (cl : ImageClosed r D) :
    Replacement (func r D g) := by
  intro n p ρ a funp
  obtain ⟨q,hq⟩ := record_request G c sep p ρ a
  have eq (x y : Inside r D) : Entry r q x.val y.val ↔
      r x.val a.val ∧ p.holds (func r D g) (push y (push x ρ)) :=
    (hq x.val y.val).trans (and_congr_right fun _ =>
      (and_iff_right y.property).trans (cod.record_spec p ρ x y))
  have small : ∀ x y, r x a.val → Entry r q x y → r y D :=
    fun x y _ hy => ((hq x y).mp hy).2.1
  have tot : ∀ x, r x a.val → ∃ y, Entry r q x y := by
    intro x hx
    let u : Inside r D := ⟨x,tr a.val a.property x hx⟩
    obtain ⟨v,hv,_⟩ := funp u hx
    exact ⟨v.val,(eq u v).mpr ⟨hx,hv⟩⟩
  have single : SingleOn r q a.val := by
    intro x hx y z hy hz
    let u : Inside r D := ⟨x,tr a.val a.property x hx⟩
    let v : Inside r D := ⟨y,small _ _ hx hy⟩
    let w : Inside r D := ⟨z,small _ _ hx hz⟩
    obtain ⟨_,_,uniq⟩ := funp u hx
    exact congrArg Subtype.val ((uniq v ((eq u v).mp hy).2).trans
      (uniq w ((eq u w).mp hz).2).symm)
  obtain ⟨b,sb,range⟩ := range_by_separation sep q a.val D small
  have hb := cl a.val b q a.property sb tot single range
  refine ⟨⟨b,hb⟩,?_⟩
  intro y
  refine (range y.val).trans ?_
  constructor
  · rintro ⟨x,hx,hy⟩
    let u : Inside r D := ⟨x,tr a.val a.property x hx⟩
    exact ⟨u,hx,((eq u y).mp hy).2⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨x.val,hx,(eq x y).mpr ⟨hx,hy⟩⟩

theorem Wide.model (w : Wide r D) (c : Core r) (sep : Separation (pureStruct r))
    (inf : ∃ z, r z D ∧ InductiveSet r z) (cl : ImageClosed r D)
    (cod : Represents r D G g) (eg : Elementary (insideRel r D) g)
    (cp : CriticalWitness (insideRel r D) g) :
    ModelOfZFJ (func r D g) := by
  have co := w.core c inf
  obtain ⟨k,hk⟩ := (critical_iff co eg).mp cp
  exact ⟨⟨k⟩,co,CodeOn.separation cod.code (fun _ u => u) sep w.trans w.subsets,
    cod.replacement c sep w.trans cl,eg,⟨k,hk.moved⟩,⟨k,hk⟩⟩

def RankSegmentZFJ (r : Rel M) (δ D t G : M) (g : Inside r D → Inside r D) : Prop :=
  Tower r t δ D ∧ LimitHeight r δ ∧ Represents r D G g ∧ ModelOfZFJ (func r D g)

theorem Tower.rank_model (s : Tower r t δ D) (lim : LimitHeight r δ)
    (c : Core r) (sep : Separation (pureStruct r))
    (inf : ∃ z, r z D ∧ InductiveSet r z) (bound : NoCofinal r D δ)
    (cod : Represents r D G g) (eg : Elementary (insideRel r D) g)
    (cp : CriticalWitness (insideRel r D) g) :
    RankSegmentZFJ r δ D t G g :=
  ⟨s,lim,cod,(s.wide lim).model c sep inf (s.image_closed lim c sep bound) cod eg cp⟩

#print axioms Represents.record_spec
#print axioms Represents.replacement
#print axioms Tower.rank_model
#check Tower.rank_model
end RJ
