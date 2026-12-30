import Init
set_option autoImplicit false

/- Predicate calculations for the cofinal prediction argument.
   No encoding of ZF, embeddings, HOD, or ordinal arithmetic. -/
namespace CofinalPrediction
universe u v w r
variable {X : Type u} {B : Type v} {L : Type w} {Y : Type r}

def Often (le : X → X → Prop) (p : X → Prop) : Prop :=
  ∀ x, ∃ t, le x t ∧ p t

def Directed (le : X → X → Prop) : Prop :=
  ∀ x y, ∃ u, le x u ∧ le y u

def Bounded (le : X → X → Prop) (f : L → X) : Prop :=
  ∃ t, ∀ i, le (f i) t

-- An explicit encoder supplies the coordinates without a choice of lifts.
theorem codeBound (le : X → X → Prop) (decode : X → Y → X)
    (valid : X → Y → Prop)
    (spec : ∀ x t, le x t ↔ ∃ i, valid t i ∧ decode t i = x)
    (encode : X → X → Y)
    (right : ∀ x t, le x t → valid t (encode x t) ∧ decode t (encode x t) = x)
    (f : L → X) :
    Bounded le f ↔ ∃ t, ∃ c : L → Y, ∀ n, valid t (c n) ∧ decode t (c n) = f n := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,fun n => encode (f n) t,fun n => right _ _ (h n)⟩
  · rintro ⟨t,c,h⟩
    exact ⟨t,fun n => (spec _ _).mpr ⟨c n,h n⟩⟩

-- A rule indexed by a label can be simulated once the label stays readable.
theorem merge (le : X → X → Prop) (dir : Directed le)
    (trans : ∀ {x y z}, le x y → le y z → le x z)
    (belongs : L → B → Prop) (hit : L → B → X → Prop)
    (joint : B → X → Prop)
    (eventual : ∀ l, ∃ s, ∀ t, le s t → ∀ b, hit l b t → joint b t)
    (wins : ∀ l b, belongs l b → Often le (hit l b)) :
    ∀ b, (∃ l, belongs l b) → Often le (joint b) := by
  rintro b ⟨l,hb⟩ x
  obtain ⟨s,hs⟩ := eventual l
  obtain ⟨u,hx,hu⟩ := dir x s
  obtain ⟨t,ht,hit'⟩ := wins l b hb u
  exact ⟨t,trans hx ht,hs t (trans hu ht) b hit'⟩

-- If thin positions were cofinal, every survivor would be hit cofinally.
theorem thin (le : X → X → Prop) (survives : B → Prop)
    (small : X → Prop) (hit : B → X → Prop)
    (covers : ∀ t, small t → ∀ b, survives b → hit b t)
    (positive : ¬ ∀ b, survives b → Often le (hit b)) :
    ¬ Often le small := by
  intro h
  apply positive
  intro b hb x
  obtain ⟨t,hx,hs⟩ := h x
  exact ⟨t,hx,covers t hs b hb⟩

-- The positive fibre in the conclusion is measured in the original family.
theorem samples (family : B → Prop) (meets : L → B → Prop)
    (bounded small : L → Prop) (removed : B → Prop)
    (deleted : ∀ l b, family b → bounded l → meets l b → small l → removed b)
    (b : B) (hb : family b) (hr : ¬ removed b) :
    ∀ l, bounded l → meets l b → ¬ small l :=
  fun l hl hm h => hr (deleted l b hb hl hm h)

-- A common upper bound below a short cofinal subsequence bounds the full chain.
theorem cofinalSubsequence (le : X → X → Prop)
    (trans : ∀ {x y z}, le x y → le y z → le x z)
    (f : L → X) (g : Y → L)
    (cofinal : ∀ i, ∃ j, le (f i) (f (g j))) :
    Bounded le (fun j => f (g j)) → Bounded le f := by
  rintro ⟨t,ht⟩
  refine ⟨t,fun i => ?_⟩
  obtain ⟨j,h⟩ := cofinal i
  exact trans h (ht j)

-- One map fixing unboundedly many stages fixes every predecessor.
theorem finiteMarkers (fix : X → Prop) (u : Nat → X)
    (earlier : ∀ i j, i ≤ j → fix (u j) → fix (u i))
    (noAll : ¬ ∀ n, fix (u n))
    (read : Nat → Prop) (sound : ∀ n, read n → fix (u n)) :
    ¬ Often (fun i j : Nat => i ≤ j) read := by
  intro h
  apply noAll
  intro n
  obtain ⟨m,hn,hm⟩ := h n
  exact earlier n m hn (sound m hm)

end CofinalPrediction

#print axioms CofinalPrediction.codeBound
#print axioms CofinalPrediction.merge
#print axioms CofinalPrediction.thin
#print axioms CofinalPrediction.samples
#print axioms CofinalPrediction.cofinalSubsequence
#print axioms CofinalPrediction.finiteMarkers
