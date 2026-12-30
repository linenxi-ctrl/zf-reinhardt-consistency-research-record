import Init
set_option autoImplicit false

/- Round 37. Local-to-stationary and quantifier steps for the function
   bound. "club" and "sup" represent the specified inputs, with only the
   properties used in these implications assumed. -/
namespace StationaryEscape
universe u v w
variable {O : Type u} {I : Type v} {F : Type w}

structure Chain (O : Type u) where
  le : O → O → Prop
  lt : O → O → Prop
  refl : ∀ a, le a a
  ltLe : ∀ {a b}, lt a b → le a b
  leTrans : ∀ {a b c}, le a b → le b c → le a c
  leLt : ∀ {a b c}, le a b → lt b c → lt a c
  ltLeTrans : ∀ {a b c}, lt a b → le b c → lt a c
  strict : ∀ {a b}, lt a b → ¬ le b a

variable (D : Chain O)

def Stationary (club : (O → Prop) → Prop) (S : O → Prop) : Prop :=
  ∀ B, club B → ∃ a, B a ∧ S a

def ClosedAt (f : I → O → O) (u : O) : Prop :=
  ∀ i x, D.lt x u → D.lt (f i x) u

def Interval (j s : O → O) (a u : O) : Prop :=
  ∀ x, D.le a x → D.lt x u → D.lt (s x) (j x)

def Eventually (j s : O → O) : Prop :=
  ∃ l, ∀ x, D.le l x → D.le (j x) (s x)

theorem commonInterval (j s : O → O) (f : I → O → O)
    (mono : ∀ a x, D.le a x → D.le (j a) (j x))
    (sup : ∀ x y, (∀ i, D.le (f i x) y) → D.le (s x) y)
    (a u : O) (gap : D.lt u (j a)) (common : ClosedAt D f u) :
    Interval D j s a u := by
  intro x left right
  have below := sup x u (fun i => D.ltLe (common i x right))
  exact D.ltLeTrans (D.leLt below gap) (mono a x left)

theorem stationaryIntervals (club : (O → Prop) → Prop) (j s : O → O)
    (f : I → O → O) (start : O → Prop) (bound : O → O)
    (mono : ∀ a x, D.le a x → D.le (j a) (j x))
    (sup : ∀ x y, (∀ i, D.le (f i x) y) → D.le (s x) y)
    (reflects : Stationary club (fun a => start a ∧ ∃ u,
      D.lt (bound a) u ∧ D.lt u (j a) ∧ ClosedAt D f u)) :
    Stationary club (fun a => start a ∧ ∃ u, D.lt (bound a) u ∧ Interval D j s a u) := by
  intro B hb
  obtain ⟨a, ha, ok, u, wide, gap, closed⟩ := reflects B hb
  exact ⟨a, ha, ok, u, wide, commonInterval D j s f mono sup a u gap closed⟩

theorem notEventually (club : (O → Prop) → Prop) (j s : O → O)
    (start : O → Prop) (bound : O → O)
    (tails : ∀ l, club (fun x => D.le l x)) (wide : ∀ x, D.le x (bound x))
    (many : Stationary club (fun a => start a ∧ ∃ u,
      D.lt (bound a) u ∧ Interval D j s a u)) :
    ¬ Eventually D j s := by
  rintro ⟨l, dominate⟩
  obtain ⟨a, ha, _, u, room, wins⟩ := many _ (tails l)
  exact D.strict (wins a (D.refl a) (D.leLt (wide a) room)) (dominate a ha)

theorem rowBound (f : I → F → O → O) (s b j : O → O) (a u : O)
    (pointwise : ∀ i v x, D.le (f i v x) (b x))
    (bound : ∀ x, D.le (b x) (s x)) (wins : Interval D j s a u) :
    ∀ i v, Interval D j (f i v) a u := by
  intro i v x left right
  exact D.leLt (D.leTrans (pointwise i v x) (bound x)) (wins x left right)

theorem excludeTarget (K : F → O → O) (target : F)
    (members : F → Prop) (tables : F → I → Prop) (bound : I → O → O)
    (covered : ∀ k, members k → ∃ i, tables k i ∧ Eventually D (K k) (bound i))
    (escapes : ∀ i, tables target i → ¬ Eventually D (K target) (bound i)) :
    ¬ members target := by
  intro inside
  obtain ⟨i, hi, bad⟩ := covered target inside
  exact escapes i hi bad

theorem exactOnDiagonal (j : O → O) (f : O → O → O) (s : O → O)
    (diagonal : ∀ x, f x x = j x)
    (small : ∀ a x, D.le (f a x) (j x))
    (upper : ∀ a x, D.le (f a x) (s x))
    (least : ∀ x y, (∀ a, D.le (f a x) y) → D.le (s x) y)
    (anti : ∀ a b, D.le a b → D.le b a → a = b) :
    ∀ x, s x = j x := by
  intro x
  apply anti
  · exact least x _ (fun a => small a x)
  · rw [← diagonal x]
    exact upper x x

#print axioms commonInterval
#print axioms stationaryIntervals
#print axioms notEventually
#print axioms rowBound
#print axioms excludeTarget
#print axioms exactOnDiagonal
end StationaryEscape
