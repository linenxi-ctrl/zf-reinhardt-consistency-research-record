import Init
set_option autoImplicit false

/- Round 45. The large-cardinal hypotheses are interfaces. This file
   checks only deductions from the stated order and filter assumptions. -/
namespace SingularSeed
universe u v w p
variable {A : Type u} {B : Type v} {E : Type w} {I : Type p}

theorem upperRead (H : A → Prop) (hit : B → A → Prop)
    (lt : A → A → Prop) (read : B → A)
    (support : ∀ y, H y → ∃ b, hit b y)
    (bound : ∀ b y, hit b y → lt y (read b)) :
    ∀ y, H y → ∃ b, lt y (read b) := by
  intro y hy
  obtain ⟨b, h⟩ := support y hy
  exact ⟨b, bound b y h⟩

theorem firstDrop (lt : A → A → Prop) (r rank : A → B)
    (below : B → B → Prop) (β : A)
    (strict : below (rank β) (r β))
    (irref : ∀ t, ¬ below t t)
    (regular : ∀ b, lt b β → rank b = r b) :
    below (rank β) (r β) ∧
    ∀ b, lt b β → ¬ below (rank b) (r b) := by
  refine ⟨strict, ?_⟩
  intro b h
  rw [regular b h]
  exact irref _

theorem stageInjection (first : A → Nat) (rank : Nat → A → B)
    (exactAt : ∀ i x y, first x = i → first y = i →
      rank i x = rank i y → x = y) (x y : A)
    (same : (first x, rank (first x) x) = (first y, rank (first y) y)) :
    x = y := by
  have i := congrArg Prod.fst same
  have h := congrArg Prod.snd same
  change first x = first y at i
  change rank (first x) x = rank (first y) y at h
  rw [i] at h
  exact exactAt _ _ _ i rfl h

theorem successor (lt : A → A → Prop) (s c p : A)
    (above : lt s p) (limit : lt p c ∨ p = c)
    (closed : lt p c → lt p s)
    (asym : ∀ x y, lt x y → lt y x → False) : p = c := by
  rcases limit with h | h
  · exact False.elim (asym _ _ above (closed h))
  · exact h

theorem fixedRestriction (D D' : (A → Prop) → Prop)
    (J : (A → Prop) → A → Prop)
    (transfer : ∀ X, D X ↔ D' (J X))
    (agree : ∀ X, D' (J X) ↔ D' X) :
    ∀ X, D X ↔ D' X := fun X => (transfer X).trans (agree X)

theorem noLiftOfScale (lt : A → A → Prop) (rep : I → A)
    (cof : ∀ a, ∃ i, lt a (rep i))
    (diagonal : ∃ g, ∀ i, lt (rep i) g)
    (asym : ∀ x y, lt x y → lt y x → False) : False := by
  obtain ⟨g, dominates⟩ := diagonal
  obtain ⟨i, larger⟩ := cof g
  exact asym g _ larger (dominates i)

theorem noLocalTable (lt : A → A → Prop) (cls : B → A)
    (T : I → A) (cert : I → B → Prop)
    (cof : ∀ a, ∃ i, lt a (T i))
    (each : ∀ i, ∃ g, cls g = T i ∧ cert i g)
    (aggregate : ∃ G, ∀ i g, cert i g → lt (cls g) G)
    (asym : ∀ x y, lt x y → lt y x → False) : False := by
  obtain ⟨G, hG⟩ := aggregate
  obtain ⟨i, hi⟩ := cof G
  obtain ⟨g, he, hg⟩ := each i
  exact asym _ _ hi (he ▸ hG i g hg)

/- 'transfer' is used separately at each rank. 'intersect' is a
   completeness statement for an already given family of tests. -/
def Test (cand : A → E → Prop) (ev : E → I → A)
    (le : A → A → Prop) (b : I → A) (i : I) (z : A) : Prop :=
  (∃ e, cand z e) ∧ ∀ e, cand z e → le (ev e i) (b i)

theorem rankObstruction (large : (A → Prop) → Prop)
    (cand : A → E → Prop) (ev : E → I → A)
    (lt le : A → A → Prop) (s : A) (b : I → A) (i₀ : I)
    (actual : ∃ e, cand s e)
    (small : ∀ i, lt (b i) s)
    (pointwise : ∀ i e, cand s e → le (ev e i) (b i))
    (transfer : ∀ i, lt (b i) s → Test cand ev le b i s →
      large (Test cand ev le b i))
    (intersect : ∀ X : I → A → Prop, (∀ i, large (X i)) →
      ∃ z, lt s z ∧ ∀ i, X i z)
    (cof : ∀ z e, cand z e → lt s z → ∃ i, lt s (ev e i))
    (incompatible : ∀ x y, lt s x → le x y → lt y s → False) : False := by
  have ok : ∀ i, large (Test cand ev le b i) :=
    fun i => transfer i (small i) ⟨actual, pointwise i⟩
  obtain ⟨z, hz, all⟩ := intersect _ ok
  obtain ⟨e, he⟩ := (all i₀).1
  obtain ⟨i, hi⟩ := cof z e he hz
  exact incompatible _ _ hi ((all i).2 e he) (small i)

/- The given index sequence consists of *least* successful ranks.
   Only one function representative is taken after finding its bound. -/
theorem commonFunction (le : I → I → Prop) (pos : B → I)
    (good : Nat → I → Prop) (first : Nat → I)
    (works : ∀ n, good n (first n))
    (up : ∀ n i k, good n i → le i k → good n k)
    (bound : ∃ i, ∀ n, le (first n) i)
    (realize : ∀ i, ∃ f, pos f = i) :
    ∃ f, ∀ n, good n (pos f) := by
  obtain ⟨i, hi⟩ := bound
  obtain ⟨f, hf⟩ := realize i
  refine ⟨f, ?_⟩
  intro n
  rw [hf]
  exact up _ _ _ (works n) (hi n)

theorem nextRank (lt : I → I → Prop) (old new : I)
    (varies : I → Prop)
    (bounded : ∀ i, ¬ lt old i → ¬ varies i)
    (hit : varies new)
    (dec : lt old new ∨ ¬ lt old new) :
    lt old new := dec.resolve_right (fun h => bounded new h hit)

theorem coherenceFails (cand : Nat → A → E → Prop) (s z : A)
    (apart : z ≠ s) (each : ∀ n, ∃ e, cand n z e)
    (unique : ∀ y e, (∀ n, cand n y e) → y = s) :
    (∀ n, ∃ e, cand n z e) ∧ ¬ ∃ e, ∀ n, cand n z e := by
  refine ⟨each, ?_⟩
  rintro ⟨e, ok⟩
  exact apart (unique z e ok)

#print axioms upperRead
#print axioms firstDrop
#print axioms stageInjection
#print axioms successor
#print axioms fixedRestriction
#print axioms noLiftOfScale
#print axioms noLocalTable
#print axioms rankObstruction
#print axioms commonFunction
#print axioms nextRank
#print axioms coherenceFails
end SingularSeed
