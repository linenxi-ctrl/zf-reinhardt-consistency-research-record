import Init
set_option autoImplicit false

/- Common traces of local tables. Existence of large constant fibres and
   a bound on the first disagreements are separate set theoretic inputs. -/
namespace CofinalTables
universe u v w r t
variable {I : Type u} {A : Type v} {Z : Type w} {Y : Type r} {X : Type t}

structure Large (A : Type v) where
  big : (A → Prop) → Prop
  meet : ∀ {p q : A → Prop}, big p → big q → ∃ a, p a ∧ q a

theorem uniqueTrace {L : Large A} {B : Type w} {f : A → B} {x y : B}
    (hx : L.big (fun a => f a = x)) (hy : L.big (fun a => f a = y)) : x = y := by
  obtain ⟨_, p, q⟩ := L.meet hx hy
  exact p.symm.trans q

/-- beta and gamma can be tested on a single common source row.
    Only pairwise intersection is used. -/
structure Data (I : Type u) (A : Type v) (Z : Type w) where
  l : Large A
  below : I → I → Prop
  whole : A → Z → I → Prop
  good : I → A → Prop
  often : ∀ i, l.big (good i)
  part : I → Z → I → Prop
  agree : ∀ i a, good i a → ∀ z p, below p i → (part i z p ↔ whole a z p)

variable (d : Data I A Z)

theorem coherent {i j p : I} (z : Z) (hi : d.below p i) (hj : d.below p j) :
    d.part i z p ↔ d.part j z p := by
  obtain ⟨a, ai, aj⟩ := d.l.meet (d.often i) (d.often j)
  exact (d.agree i a ai z p hi).trans (d.agree j a aj z p hj).symm

def assembled (z : Z) (p : I) : Prop := ∃ i, d.below p i ∧ d.part i z p

theorem restrict {i p : I} (z : Z) (hp : d.below p i) :
    assembled d z p ↔ d.part i z p := by
  constructor
  · rintro ⟨j, hj, h⟩
    exact (coherent d z hj hp).mp h
  · exact fun h => ⟨i, hp, h⟩

theorem localMatch {i : I} {a : A} (h : d.good i a) :
    ∀ z p, d.below p i → (assembled d z p ↔ d.whole a z p) :=
  fun z p hp => (restrict d z hp).trans (d.agree i a h z p hp)

/-- If unequal rows have a first difference and the indices below x
    include all of them, an input matching this one prefix suffices.
    Use pointwise excluded middle as a hypothesis, without choice. -/
theorem globalParam (fits : X → Y → I → Prop) (real : X → Y → Prop)
    (smaller : I → I → Prop) (first : X → Y → I)
    (dec : ∀ x y, real x y ∨ ¬ real x y)
    (fails : ∀ x y, ¬ real x y → ∀ i, smaller (first x y) i → ¬ fits x y i)
    (bounded : ∀ x, ∃ i, ∀ y, smaller (first x y) i)
    (prefixes : ∀ x i, ∃ y, fits x y i) :
    ∀ x, ∃ y, real x y := by
  intro x
  obtain ⟨i, bound⟩ := bounded x
  obtain ⟨y, ok⟩ := prefixes x i
  cases dec x y with
  | inl h => exact ⟨y, h⟩
  | inr h => exact False.elim (fails x y h i (bound y) ok)

theorem noUniformFailure (fits : X → Y → I → Prop) (real : X → Y → Prop)
    (prefixes : ∀ x i, ∃ y, fits x y i)
    (bounded : ∀ x, (∀ y, ¬ real x y) → ∃ i, ∀ y, ¬ fits x y i) :
    ∀ x, ¬ (∀ y, ¬ real x y) := by
  intro x h
  obtain ⟨i, miss⟩ := bounded x h
  obtain ⟨y, ok⟩ := prefixes x i
  exact miss y ok

theorem familyHit (represented : X → Y → Prop) (contains : X → I → Prop)
    (has : ∀ x, ∃ y, represented x y) (common : I → Prop)
    (incl : ∀ x y, represented x y → ∀ p, common p → contains x p)
    {p : I} (mem : common p) : ∀ x, contains x p := by
  intro x
  obtain ⟨y, hy⟩ := has x
  exact incl x y hy p mem

#print axioms uniqueTrace
#print axioms coherent
#print axioms restrict
#print axioms localMatch
#print axioms globalParam
#print axioms noUniformFailure
#print axioms familyHit
end CofinalTables
