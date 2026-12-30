import Init
set_option autoImplicit false

/- Abstract part of SeedClosure and RankCones.  Fixed predicates, rank
   protection, ordinal coding, and the embedding argument are inputs. -/
namespace RankCones
universe u v w s r
variable {X : Type u} {P : Type v} {B : Type w} {Z : Type s} {D : Type r}

def below (F : P → X → Prop) (x t : X) : Prop :=
  ∀ p, F p t → F p x

def marked (F : P → X → Prop) (good : B → P → Prop) (x t : X) : Prop :=
  ∃ b, ∀ p, good b p → F p t → F p x

theorem belowTrans (F : P → X → Prop) {x y z : X}
    (h : below F x y) (k : below F y z) : below F x z :=
  fun p hp => h p (k p hp)

theorem join (F : P → X → Prop) (x y t : X)
    (prod : ∀ p, F p t ↔ F p x ∧ F p y) :
    below F x t ∧ below F y t ∧
      ∀ z, below F x z → below F y z → below F t z := by
  refine ⟨fun p h => ((prod p).mp h).1, fun p h => ((prod p).mp h).2, ?_⟩
  intro z hx hy p hp
  exact (prod p).mpr ⟨hx p hp, hy p hp⟩

theorem enlarge (F : P → X → Prop) (good : B → P → Prop) {x a t : X}
    (mx : marked F good x a) (at' : below F a t) : marked F good x t := by
  obtain ⟨b, hb⟩ := mx
  exact ⟨b, fun p hg ht => hb p hg (at' p ht)⟩

theorem merge (F : P → X → Prop) (good : B → P → Prop)
    (combine : ∀ b c, ∃ d, ∀ p, good d p → good b p ∧ good c p)
    {x y t : X} (hx : marked F good x y) (hy : marked F good y t) :
    marked F good x t := by
  obtain ⟨b, hb⟩ := hx
  obtain ⟨c, hc⟩ := hy
  obtain ⟨d, hd⟩ := combine b c
  exact ⟨d, fun p h ht => hb p (hd p h).1 (hc p (hd p h).2 ht)⟩

-- In a fixed parent quotient the projected rank and the section
-- position have exactly the same marked fixed-point test.
theorem position (F : P → X → Prop) (good : B → P → Prop)
    (base rank pos joint : X)
    (margins : ∀ p, F p joint ↔ F p base ∧ F p rank)
    (sectionEq : ∀ p, F p joint ↔ F p base ∧ F p pos) :
    marked F good rank base ↔ marked F good pos base := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b, fun p g k => ((sectionEq p).mp ((margins p).mpr ⟨k,h p g k⟩)).2⟩
  · rintro ⟨b,h⟩
    exact ⟨b, fun p g k => ((margins p).mp ((sectionEq p).mpr ⟨k,h p g k⟩)).2⟩

-- A forbidden current rank excludes each later rank which forces it.
theorem omitLater (F : P → X → Prop) (good : B → P → Prop)
    {a x y : X} (ban : ¬ marked F good x a) (xy : below F x y) :
    ¬ marked F good y a := by
  rintro ⟨b,h⟩
  exact ban ⟨b, fun p g k => xy p (h p g k)⟩

-- A hit would ensure the two heights are in the required order.
theorem simultaneous (F : P → X → Prop) (good : B → P → Prop)
    (v : Z → X) (seed : Z) (a : X) (ha : marked F good (v seed) a)
    (hit : Z → Prop) (act : D → X → Z) (fits : D → Prop)
    (readTable : ∀ t, marked F good (v seed) t →
      ∀ z, hit z → marked F good (v z) t)
    (height : ∀ d t, hit (act d t) → fits d)
    (escape : ∀ d, fits d → ∀ t, ¬ marked F good (v (act d t)) t) :
    ∀ t, below F a t → ∀ d, ¬ hit (act d t) := by
  intro t ht d h
  exact escape d (height d t h) t
    (readTable t (enlarge F good ha ht) _ h)

theorem tailGame (F : P → X → Prop) (t : Nat → X) (act : D → X → Z)
    (hit : Nat → Z → Prop)
    (step : ∀ n, below F (t n) (t (n+1)))
    (avoid : ∀ n x, below F (t n) x → ∀ d, ¬ hit n (act d x)) :
    ∀ n i, n ≤ i → ∀ d, ¬ hit n (act d (t i)) := by
  intro n i h d
  refine avoid n (t i) ?_ d
  induction h with
  | refl => exact fun _ h => h
  | step h ih => exact belowTrans F ih (step _)

theorem emptyCountableInter (F : P → X → Prop) (a : Nat → X)
    (realize : ∀ x, ∃ p, F p x)
    (noCommon : ∀ p, ¬ ∀ n, F p (a n)) :
    ¬ ∃ t, ∀ n, below F (a n) t := by
  rintro ⟨t,ht⟩
  obtain ⟨p,hp⟩ := realize t
  exact noCommon p (fun n => ht n p hp)


-- If the restricted high test fixes the anchor, the lifted estimate
-- rules out fixing the output at a minimum-critical-point witness.
theorem highEscape {Q : Type r} {A : Type w}
    (F : P → X → Prop) (high : Q → X → Prop) (res : Q → P)
    (restrictFixed : ∀ p x, high p x → F (res p) x)
    (a t y : X) (inCone : below F a t)
    (eligible : Q → Prop) (height : Q → A) (less : A → A → Prop)
    (theta : A) (keep : ∀ p, eligible p → high p t)
    (minWitness : ∃ p, eligible p ∧ ¬ less theta (height p))
    (lift : ∀ p, eligible p → F (res p) a → high p y → less theta (height p)) :
    ∃ p, eligible p ∧ ¬ high p y := by
  obtain ⟨p, hp, small⟩ := minWitness
  have fa := inCone (res p) (restrictFixed p t (keep p hp))
  exact ⟨p, hp, fun hy => small (lift p hp fa hy)⟩

-- The low position and the markers for an extra parameter can be combined.
theorem noMarkedHit (valid : B → P → Prop)
    (mergeMarks : ∀ i j, ∃ k, ∀ p, valid k p → valid i p ∧ valid j p)
    (fixA fixPos fixY : P → Prop)
    (param : ∃ i, ∀ p, valid i p → fixA p)
    (positionMark : ∃ j, ∀ p, valid j p → fixPos p)
    (hitFixes : ∀ p, fixA p → fixPos p → fixY p)
    (escape : ∀ k, ∃ p, valid k p ∧ ¬ fixY p) : False := by
  obtain ⟨i, hi⟩ := param
  obtain ⟨j, hj⟩ := positionMark
  obtain ⟨k, hk⟩ := mergeMarks i j
  obtain ⟨p, hp, hn⟩ := escape k
  exact hn (hitFixes p (hi p (hk p hp).1) (hj p (hk p hp).2))

-- First-removal codes cover all records outside the stable family.
-- Construction and definability of those codes are external.
theorem survivor (record stable : D → Prop) (allowed : X → B → Prop)
    (output : D → X → Z) (table : X → B → Z → Prop)
    (deletion : ∀ d, record d → stable d ∨
      ∃ x b, allowed x b ∧ table x b (output d x))
    (avoid : ∃ d, record d ∧
      ∀ x b, allowed x b → ¬ table x b (output d x)) :
    ∃ d, record d ∧ stable d := by
  obtain ⟨d, hd, ha⟩ := avoid
  refine ⟨d, hd, ?_⟩
  cases deletion d hd with
  | inl hs => exact hs
  | inr removed =>
    obtain ⟨x,b,hb,h⟩ := removed
    exact (ha x b hb h).elim

end RankCones

#print axioms RankCones.belowTrans
#print axioms RankCones.join
#print axioms RankCones.enlarge
#print axioms RankCones.merge
#print axioms RankCones.position
#print axioms RankCones.omitLater
#print axioms RankCones.simultaneous
#print axioms RankCones.tailGame
#print axioms RankCones.emptyCountableInter
#print axioms RankCones.highEscape
#print axioms RankCones.noMarkedHit
#print axioms RankCones.survivor
