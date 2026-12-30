import ScaleBound
/- 在指定定义域上处理任意扩展公式及任意秩参数。全域无共尾条件在这里
   改为仅对给定的 a 检验。 -/
set_option autoImplicit false
namespace RJ.Long
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {A : SetStructure M} {t δ D a b g G : M}

def RepAt (A : SetStructure M) (a : M) :=
  ∀ {n} (p : Formula Unit (n+2)) (ρ : Val M n),
    Replaces A.mem a (fun x y => p.holds A (push y (push x ρ)))

theorem image_at (s : Tower r t δ D) (lim : LimitHeight r δ)
    (c : Core r) (sep : Separation (pureStruct r)) (bound : Small r a δ)
    (sm : Sub r b D) (tot : ∀ x, r x a → ∃ y, Entry r g x y)
    (single : SingleOn r g a) (ran : RangeOn r g a b) : r b D := by
  obtain ⟨q,hq,hit⟩ := s.rank_graph lim c sep sm tot single ran
  obtain ⟨β,hβ,upper⟩ := bound q hq
  obtain ⟨V,hv,l⟩ := s.2.1.2 β hβ
  apply (s.2.2 b).mpr
  refine ⟨β,hβ,V,hv,?_⟩
  intro y hy
  obtain ⟨x,hx,hxy⟩ := (ran y).mp hy
  obtain ⟨α,hα,_,⟨W,hw,yw⟩,_⟩ := hit x hx y hxy
  have lt := upper x hx α hα
  have wv := (s.lower hβ hv).level_mem lt hw
  exact (s.lower hβ hv).trans W wv y yw


theorem local_replacement {g : Inside r D → Inside r D}
    (s : Tower r t δ D) (l : LimitHeight r δ)
    (cod : Represents r D G g) (c : Core r) (sep : Separation (pureStruct r))
    (a : Inside r D) (bound : Small r a.val δ) : RepAt (func r D g) a := by
  have tr := s.trans
  intro n p ρ funp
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
  have hb := image_at s l c sep bound sb tot single range
  refine ⟨⟨b,hb⟩,?_⟩
  intro y
  refine (range y.val).trans ?_
  constructor
  · rintro ⟨x,hx,hy⟩
    let u : Inside r D := ⟨x,tr a.val a.property x hx⟩
    exact ⟨u,hx,((eq u y).mp hy).2⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨x.val,hx,(eq x y).mpr ⟨hx,hy⟩⟩


theorem scale_replacement {k u V : M} {f : Inside r D → Inside r D}
    (s : Tower r t δ D) (l : LimitHeight r δ)
    (cod : Represents r D G f) (z : ZFBase r) (q : Scale r k u δ)
    (c : ClosedHeight r k) (v : RankAt r k V) :
    ∀ a : Inside r D, r a.val V → RepAt (func r D f) a :=
  fun a ha => local_replacement s l cod z.core z.sep a
    (q.small z c.1 s.1 (c.2.2 V v _ ha))

#print axioms image_at
#print axioms local_replacement
#print axioms scale_replacement
#check scale_replacement
end RJ.Long

