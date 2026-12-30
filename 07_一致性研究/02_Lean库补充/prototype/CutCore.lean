import CutReplacement
/- 逐项下降七条核心公理，并核实临界点与初等性。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {B : M} {g h : M → M}

theorem Sub.down {x y : Inside r B} (sub : Sub r x.val y.val) :
    Sub (insideRel r B) x y := fun z hz => sub z.val hz

theorem Trans.down {x : Inside r B} (tr : Trans r x.val) :
    Trans (insideRel r B) x := fun y hy => Sub.down (tr y.val hy)

theorem Ord.down {x : Inside r B} (o : Ord r x.val) :
    Ord (insideRel r B) x :=
  ⟨Trans.down o.1, fun y hy => Trans.down (o.2 y.val hy)⟩

theorem Cut.pair_mem (K : Cut r h B) (c : Core r) (eh : Elementary r h)
    {x y p : M} (hx : r x B) (hy : r y B) (hp : Pair r p x y) : r p B := by
  have t := (eh.map_pair p x y).mpr hp
  rw [K.fix x hx, K.fix y hy] at t
  refine K.absorb p ?_ (t.unique hp c)
  intro z hz
  rcases (hp z).mp hz with rfl | rfl
  · exact hx
  · exact hy

theorem Cut.union_mem (K : Cut r h B) (c : Core r) (eh : Elementary r h)
    {a b : M} (ha : r a B) (hb : UnionSet r b a) : r b B := by
  have t := (eh.map_union b a).mpr hb
  rw [K.fix a ha] at t
  refine K.absorb b ?_ (c.ext _ _ (fun z => (t z).trans (hb z).symm))
  intro x hx
  obtain ⟨z,hz,hxz⟩ := (hb x).mp hx
  exact K.trans z (K.trans a ha z hz) x hxz

theorem Cut.power_mem (K : Cut r h B) (c : Core r) (eh : Elementary r h)
    {a b : M} (ha : r a B) (hb : Power r b a) : r b B := by
  have t := (eh.map_power b a).mpr hb
  rw [K.fix a ha] at t
  refine K.absorb b ?_ (c.ext _ _ (fun z => (t z).trans (hb z).symm))
  exact fun z hz => K.closed_subsets c eh ha ((hb z).mp hz)

theorem Cut.core (K : Cut r h B) (c : Core r) (eh : Elementary r h)
    (inf : ∃ w, r w B ∧ InductiveSet r w) : Core (insideRel r B) := by
  constructor
  · intro x y he
    apply Subtype.ext
    refine c.ext _ _ ?_
    intro z
    exact ⟨fun hz => (he ⟨z,K.trans x.val x.property z hz⟩).mp hz,
      fun hz => (he ⟨z,K.trans y.val y.property z hz⟩).mpr hz⟩
  · obtain ⟨w,hw,⟨z,hz,em⟩,_⟩ := inf
    exact ⟨⟨z,K.trans w hw z hz⟩, fun y hy => em y.val hy⟩
  · intro x y
    obtain ⟨p,hp⟩ := c.pair x.val y.val
    refine ⟨⟨p,K.pair_mem c eh x.property y.property hp⟩,?_⟩
    intro z
    refine (hp z.val).trans ?_
    exact or_congr ⟨Subtype.ext,congrArg Subtype.val⟩ ⟨Subtype.ext,congrArg Subtype.val⟩
  · intro a
    obtain ⟨b,hb⟩ := c.union a.val
    refine ⟨⟨b,K.union_mem c eh a.property hb⟩,?_⟩
    intro x
    refine (hb x.val).trans ?_
    exact ⟨fun ⟨z,hz,hxz⟩ => ⟨⟨z,K.trans a.val a.property z hz⟩,hz,hxz⟩,
      fun ⟨z,hz,hxz⟩ => ⟨z.val,hz,hxz⟩⟩
  · intro a
    obtain ⟨b,hb⟩ := c.power a.val
    refine ⟨⟨b,K.power_mem c eh a.property hb⟩,?_⟩
    intro x
    refine (hb x.val).trans ?_
    exact ⟨fun sub => Sub.down sub, fun sub z hz =>
      sub ⟨z,K.trans x.val x.property z hz⟩ hz⟩
  · obtain ⟨w,hw,⟨e,he,em⟩,hs⟩ := inf
    refine ⟨⟨w,hw⟩, ⟨⟨e,K.trans w hw e he⟩,he,fun z hz => em z.val hz⟩, ?_⟩
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hs x.val hx
    refine ⟨⟨y,K.trans w hw y hy⟩,hy,?_⟩
    intro z
    exact (hxy z.val).trans (or_congr Iff.rfl ⟨Subtype.ext,congrArg Subtype.val⟩)
  · rintro a ⟨x,hx⟩
    obtain ⟨z,hz,hmin⟩ := c.foundation a.val ⟨x.val,hx⟩
    exact ⟨⟨z,K.trans a.val a.property z hz⟩,hz,fun y hy => hmin y.val hy⟩

structure Lower (r : Rel M) (g : M → M) (B : M) : Prop where
  fixed : g B = B
  small : ∃ κ, r κ B ∧ Ord r κ ∧ FixesBelow r g κ ∧ r κ (g κ)

theorem Cut.model {A : SetStructure M} (K : Cut A.mem h B)
    (c : Core A.mem) (eh : Elementary A.mem h) (eg : Elementary A.mem A.j)
    (sep : Separation A) (inf : ∃ w, A.mem w B ∧ InductiveSet A.mem w)
    (low : Lower A.mem A.j B) :
    ModelOfZFJ (A.slice B (stable_of_elem A eg low.fixed)) := by
  let s := stable_of_elem A eg low.fixed
  let T := A.slice B s
  have e : Elementary T.mem T.j := Elementary.restrict_at eg low.fixed (s ())
  obtain ⟨κ,hκ,ord,fix,up⟩ := low.small
  let k : Inside A.mem B := ⟨κ,hκ⟩
  have co : Core T.mem := K.core c eh inf
  have cp : CriticalPoint T.mem T.j k := critical_of_witness co e
    (Ord.down ord) (fun y hy => Subtype.ext (fix y.val hy)) up
  exact ⟨⟨k⟩, co, K.separation c eh sep s, K.replacement c eh sep s,
    e, ⟨k, cp.moved⟩, ⟨k, cp⟩⟩

#print axioms Cut.core
#print axioms Cut.model
#print axioms Cut.power_mem
#check Cut.model
end RJ
