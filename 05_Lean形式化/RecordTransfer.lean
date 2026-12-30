import Init
set_option autoImplicit false

/- Round 35, AllRecords. The set theory must supply the finite cover
   of the readings, the bounded continuous copy and the cofinality facts.
   The embedding in Part I below need not be continuous. -/
namespace RecordTransfer
universe u v w
variable {O : Type u} {I : Type v}

structure Rows (O : Type u) (I : Type v) where
  le : O → O → Prop
  anti : ∀ {x y}, le x y → le y x → x = y
  trans : ∀ {x y z}, le x y → le y z → le x z
  mem : I → O → Prop
  s : I → O → O
  present : ∀ i x, mem i (s i x)
  above : ∀ i x, le x (s i x)
  least : ∀ i x z, mem i z → le x z → le (s i x) z

variable (R : Rows O I)

/-- The domain may be a proper initial segment. Values elsewhere are unused. -/
structure Segment where
  dom : O → Prop
  down : ∀ {x y}, R.le x y → dom y → dom x
  f : O → O
  order : ∀ {x y}, dom x → dom y → (R.le (f x) (f y) ↔ R.le x y)
  closed : ∀ i x, dom x → R.mem i x → R.mem i (f x)

variable {R} (D : Segment R)

/-- Part I. A preimage of each actual reading is sufficient. No continuity
    and no global preimage of every row element are needed. -/
theorem compress (i : I) {q p : O} (hq : D.dom q) (hp : D.dom p)
    (inp : R.mem i p) (hit : D.f p = R.s i (D.f q)) :
    D.dom (R.s i q) ∧ R.s i (D.f q) = D.f (R.s i q) := by
  have up : R.le (D.f q) (D.f p) := by rw [hit]; exact R.above _ _
  have small := R.least i q p inp ((D.order hq hp).mp up)
  have hs := D.down small hp
  refine ⟨hs, R.anti ?_ ?_⟩
  · exact R.least i (D.f q) _ (D.closed _ _ hs (R.present _ _))
      ((D.order hq hs).mpr (R.above _ _))
  · rw [← hit]
    exact (D.order hs hp).mpr small

/-- The inverse of the enumeration is closed on its actual range. -/
theorem compressAll {q : O} (hq : D.dom q) (inv : O → O)
    (image : ∀ i, D.dom (inv (R.s i (D.f q))) ∧
      D.f (inv (R.s i (D.f q))) = R.s i (D.f q))
    (back : ∀ i y, R.mem i y → R.mem i (inv y)) (i : I) :
    D.dom (R.s i q) ∧ R.s i (D.f q) = D.f (R.s i q) :=
  compress D i hq (image i).1 (back i _ (R.present i _)) (image i).2

/-- Part II. A bounded continuous copy has a downward inverse.
    It suffices for the inverse to work above f(q). -/
theorem lift (i : I) {q : O} (hq : D.dom q) (hs : D.dom (R.s i q))
    (p : O → O) (back : ∀ y, R.mem i y → R.mem i (p y))
    (adj : ∀ y, R.le (D.f q) y → D.dom (p y) ∧ R.le q (p y) ∧ R.le (D.f (p y)) y) :
    R.s i (D.f q) = D.f (R.s i q) := by
  apply R.anti
  · exact R.least _ _ _ (D.closed i _ hs (R.present _ _))
      ((D.order hq hs).mpr (R.above _ _))
  · obtain ⟨hd, hl, hu⟩ := adj _ (R.above i _)
    have small := R.least i q _ (back _ (R.present _ _)) hl
    exact R.trans ((D.order hs hd).mpr small) hu

def Same (R : Rows O I) (x y : O) : Prop :=
  ∀ i k, R.le (R.s i x) (R.s k x) ↔ R.le (R.s i y) (R.s k y)

theorem sameOfMap {x y : O} (h : O → O)
    (embed : ∀ i k, R.le (h (R.s i x)) (h (R.s k x)) ↔ R.le (R.s i x) (R.s k x))
    (eq : ∀ i, R.s i y = h (R.s i x)) : Same R x y := by
  intro i k
  rw [eq i, eq k]
  exact (embed i k).symm

theorem sameOnSegment {q : O}
    (witness : ∀ i, D.dom (R.s i q) ∧ R.s i (D.f q) = D.f (R.s i q)) :
    Same R q (D.f q) :=
  sameOfMap D.f (fun i k => D.order (witness i).1 (witness k).1)
    (fun i => (witness i).2)

theorem threeSteps {q x r y : O} (compresses : Same R q x)
    (changesEnd : Same R q r) (lifts : Same R r y) : Same R x y :=
  fun i k => (compresses i k).symm.trans ((changesEnd i k).trans (lifts i k))

def Drop (R : Rows O I) (x : O) (i k : I) : Prop :=
  R.le (R.s k x) (R.s i x) ∧ ¬ R.le (R.s i x) (R.s k x)

theorem everySample {x y : O} (same : Same R x y) (sample : Nat → I) (n : Nat) :
    Drop R x (sample n) (sample (n+1)) ↔ Drop R y (sample n) (sample (n+1)) :=
  and_congr (same _ _) (not_congr (same _ _))

/-- The realization depends on the test and x. The window depends only
    on the test. The quantifiers over sampling come after this realization. -/
theorem allTests {Test : Type w} (low : O → Prop)
    (realizes : ∀ x, ∃ q r, low r ∧ Same R q x ∧ Same R q r)
    (inside : Test → O → O → Prop)
    (copies : ∀ t, ∃ bound, ∀ r, low r → ∃ y, inside t bound y ∧ Same R r y) :
    ∀ t, ∃ bound, ∀ x, ∃ y, inside t bound y ∧
      ∀ sample : Nat → I, ∀ n, Drop R x (sample n) (sample (n+1)) ↔
        Drop R y (sample n) (sample (n+1)) := by
  intro t
  obtain ⟨bound, copy⟩ := copies t
  refine ⟨bound, ?_⟩
  intro x
  obtain ⟨q, r, hr, hqx, hqr⟩ := realizes x
  obtain ⟨y, hy, hry⟩ := copy r hr
  exact ⟨y, hy, everySample (threeSteps hqx hqr hry)⟩

#print axioms compress
#print axioms compressAll
#print axioms lift
#print axioms sameOfMap
#print axioms sameOnSegment
#print axioms threeSteps
#print axioms everySample
#print axioms allTests
end RecordTransfer
