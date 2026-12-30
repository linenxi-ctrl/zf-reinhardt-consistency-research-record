import BundleCode
/- 内模型中用唯一的解码公式重建整张序列。桥的右端只涉及固定底集上的超滤子序列。
   没有推出对任意值域的序列闭包。 -/
set_option autoImplicit false
namespace RJ.Inner
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {H : M → Prop} {A : SetStructure M}

def DoubleSequences (r : Rel M) (H : M → Prop) :=
  ∀ i, Ord r i → ∀ k, Ord r k → ∀ s, FnOn r s k →
    (∀ γ U, Entry r s γ U → LevelTwo r i U) → H s

theorem Double.sequences (b : Double r H) (z : ZFBase r) (m : ZFBase (relation r H))
    (d : Down r H) : DoubleSequences r H := by
  intro i oi k ok s f u
  let I : Dom H := ⟨i,b.all_ord i oi⟩
  let K : Dom H := ⟨k,b.all_ord k ok⟩
  obtain ⟨L,t,g⟩ := make_tags m (i := I) (k := K) (d.ord.mpr oi) (d.ord.mpr ok)
  have tags := d.tags g
  obtain ⟨C,c⟩ := pack_exists z i k L.val t.val s
  let D : Dom H := ⟨C,b _ tags.ord _ (fun w hw => ((c w).mp hw).1)⟩
  let R := Decode (relation r H) I t D
  have land (γ U : M) (_ : r γ k) (e : Entry r s γ U) : H U := b i oi U (u _ _ e)
  have sound (x y : Dom H) (hx : r x.val k) (e : Entry r s x.val y.val) : R x y :=
    d.decode_in (c.value tags z.core f hx e (u _ _ e))
  have agree (x y : Dom H) (hx : r x.val k) : R x y ↔ Entry r s x.val y.val := by
    refine ⟨?_,sound x y hx⟩
    intro dec
    obtain ⟨U,e⟩ := f.2.1 x.val hx
    let a : Dom H := ⟨U,land _ _ hx e⟩
    have eq := Decode.unique m.core (sound x a hx e) dec
    exact (congrArg Subtype.val eq) ▸ (show Entry r s x.val a.val from e)
  have fn : Functional (relation r H) K R := by
    intro x hx
    obtain ⟨U,e⟩ := f.2.1 x.val hx
    exact ⟨⟨U,land _ _ hx e⟩,sound _ _ hx e,fun y hy =>
      Subtype.ext (f.1 _ hx _ _ ((agree _ _ hx).mp hy) e)⟩
  let p : Formula Empty 5 := decode v2 v3 (.var 4) v1 v0
  let ρ := push I (push t (push D Fin.elim0))
  have spec (x y : Dom H) : p.holds (pureH r H) (push y (push x ρ)) ↔ R x y :=
    holds_decode _ _ _ _ _ _ _
  obtain ⟨a,ha⟩ := collect_exact m.core m.sep m.rep p ρ spec K fn
  have e : Exact r a.val k (Entry r s) := d.exact_up ha agree land
  exact (e.unique z.core f.exact_entry) ▸ a.property

theorem Double.bundles (b : Double r H) (z : ZFBase r) (m : ZFBase (relation r H))
    (d : Down r H) : Bundles r H :=
  fun i oi k ok s f u => b.sequences z m d i oi k ok s f
    (fun γ U e => (u γ U e).typed)

theorem ClassMap.double_iff_bundles (h : ClassMap A H) (z : ZFExpansion A) :
    Double A.mem H ↔ Bundles A.mem H :=
  ⟨fun b => b.bundles z.base (h.base z.base) h.down,h.double_of_bundles z⟩

theorem ClassMap.double_iff_extenders (h : ClassMap A H) (z : ZFExpansion A) :
    Double A.mem H ↔ HasExtenders A H :=
  ⟨fun b => h.extenders z ((h.double_iff_bundles z).mp b),
    fun s => (s.restrictions h z).double h z⟩

theorem ClassMap.double_iff_restrictions (h : ClassMap A H) (z : ZFExpansion A) :
    Double A.mem H ↔ HasRestrictions A H :=
  ⟨fun b => ((h.double_iff_extenders z).mp b).restrictions h z,fun s => s.double h z⟩

theorem weak_iff_bundle (A : SetStructure M) : A.models S_weak ↔ A.models S_bundle := by
  refine ⟨?_,bundle_weak⟩
  intro w
  have a := (models_weak A).mp w
  have h : ClassMap A (Hull A) := ⟨a.down,a.lands,a.elem⟩
  exact (models_bundle A).mpr ⟨(models_map A).mpr ⟨a.zf,a.crit,h⟩,
    (h.double_iff_bundles a.zf).mp a.double⟩

theorem weak_bundle_consistency : Y.Con S_weak ↔ Y.Con S_bundle := by
  constructor
  · intro c
    obtain ⟨_,_,m⟩ := Y.completeness Y.unitCode c
    exact Y.soundness ((weak_iff_bundle _).mp m)
  · intro c
    obtain ⟨_,_,m⟩ := Y.completeness Y.unitCode c
    exact Y.soundness (bundle_weak m)

#print axioms Double.sequences
#print axioms Double.bundles
#print axioms ClassMap.double_iff_bundles
#print axioms ClassMap.double_iff_extenders
#print axioms ClassMap.double_iff_restrictions
#print axioms weak_iff_bundle
#print axioms weak_bundle_consistency
#check ClassMap.double_iff_restrictions
#check weak_bundle_consistency
end RJ.Inner

