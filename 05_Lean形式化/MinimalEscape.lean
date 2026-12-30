import Init
set_option autoImplicit false

/- The cardinal bounds and HOD definitions are external. These lemmas
   test the quantifiers in the prefix and product arguments. -/
namespace MinimalEscape
universe u v w r
variable {X : Type u} {Y : Type v} {A : Type w} {I : Type r}

def EventuallyOut (x : Nat → X) (s : X → Prop) : Prop :=
  ∃ N, ∀ n, N ≤ n → ¬ s (x n)

-- Every code decodes all earlier coordinates, including the current one.
theorem prefixes (f code : Nat → X) (small : (X → Prop) → Prop)
    (decode : X → Nat → X) (reads : ∀ i n, i ≤ n → decode (code n) i = f i)
    (closed : ∀ s, small s → small (fun a => ∃ b i, s b ∧ decode b i = a))
    (fails : ∀ s, small s → ∃ i, ¬ s (f i)) :
    ∀ s, small s → EventuallyOut code s := by
  intro s hs
  obtain ⟨i, hi⟩ := fails _ (closed s hs)
  exact ⟨i, fun n hn h => hi ⟨code n, i, h, reads i n hn⟩⟩

-- Minimality gives a small cover for the trace on each smaller set.
theorem trace (x : Nat → X) (small : (X → Prop) → Prop)
    (escape : ∀ s, small s → EventuallyOut x s)
    (y : X → Prop)
    (cover : ∃ s, small s ∧ ∀ n, y (x n) → s (x n)) :
    EventuallyOut x y := by
  obtain ⟨s,hs,h⟩ := cover
  obtain ⟨N,hN⟩ := escape s hs
  exact ⟨N, fun n hn hy => hN n hn (h n hy)⟩

-- The index function is allowed to repeat values finitely many times.
theorem reindex (x y : Nat → X) (k : Nat → Nat)
    (tail : ∀ m, ∃ N, ∀ n, N ≤ n → m ≤ k n ∧ y n = x (k n))
    (s : X → Prop) (esc : EventuallyOut x s) :
    EventuallyOut y s := by
  obtain ⟨m, hm⟩ := esc
  obtain ⟨N, hN⟩ := tail m
  refine ⟨N, fun n hn h => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  exact hm (k n) h1 (h2 ▸ h)

theorem rows (y : Nat → X) (s : Nat → X → Prop)
    (esc : EventuallyOut y (fun a => ∃ n, s n a)) :
    ∃ N, ∀ n, N ≤ n → ¬ s n (y n) := by
  obtain ⟨N, hN⟩ := esc
  exact ⟨N, fun n hn h => hN n hn ⟨n,h⟩⟩

theorem restrictRows (y : Nat → X) (ok : Nat → X → Prop)
    (member : ∀ n, ok n (y n)) (s : X → Prop)
    (esc : ∃ N, ∀ n, N ≤ n → ¬ (s (y n) ∧ ok n (y n))) :
    EventuallyOut y s := by
  obtain ⟨N,hN⟩ := esc
  exact ⟨N, fun n hn h => hN n hn ⟨h,member n⟩⟩

-- An extra coordinate can raise the value while retaining the first one.
theorem paired (pair : X → Y → X) (left : X → X)
    (proj : ∀ x y, left (pair x y) = x)
    (x : Nat → X) (g : Nat → Y) (s : Nat → X → Prop)
    (esc : EventuallyOut x (fun a => ∃ n z, s n z ∧ left z = a)) :
    ∃ N, ∀ n, N ≤ n → ¬ s n (pair (x n) (g n)) := by
  obtain ⟨N, hN⟩ := esc
  exact ⟨N, fun n hn h => hN n hn ⟨n,_,h,proj _ _⟩⟩

theorem adaptive (lt : X → X → Prop) (below : X → X → Prop)
    (trans : ∀ a b c, lt a b → below b c → lt a c)
    (enabled : Nat → I → Prop)
    (answers : Nat → I → A → X → Prop) (g y : Nat → X)
    (bound : ∀ n i, enabled n i → ∀ r z, answers n i r z → lt z (g n))
    (raise : ∀ n, below (g n) (y n))
    (cofinal : ∀ i, ∃ N, ∀ n, N ≤ n → enabled n i) :
    ∀ i, ∃ N, ∀ n, N ≤ n → ∀ r z, answers n i r z → lt z (y n) := by
  intro i
  obtain ⟨N,hN⟩ := cofinal i
  exact ⟨N,fun n hn r z hz =>
    trans _ _ _ (bound n i (hN n hn) r z hz) (raise n)⟩


-- An unbounded collection of nested prefix codes recovers every position.
theorem recover (f : Nat → X) (y : Nat → Y) (len : Nat → Nat)
    (read : Y → Nat → X) (ok : ∀ n i, i < len n → read (y n) i = f i)
    (cofinal : ∀ i, ∃ n, i < len n) :
    ∀ i, ∃ n, read (y n) i = f i := by
  intro i
  obtain ⟨n,hn⟩ := cofinal i
  exact ⟨n,ok n i hn⟩

-- Reachability starts at an arbitrary actual state. A prediction of any
-- later right rank includes the current one through the descent relation.
theorem futureMiss (state : Nat → X) (right : Nat → Y)
    (canGuess : X → Y → Prop) (down : Y → Y → Prop)
    (earlier : ∀ n m, n ≤ m → down (right m) (right n))
    (start : Nat) (reach : X → Prop) (base : reach (state start))
    (extend : ∀ n, reach (state n) → ∀ y, canGuess (state n) y →
      down y (right n) → reach (state (n+1)))
    (outside : ∃ k, start ≤ k ∧ ¬ reach (state k)) :
    ¬ ∀ n, start ≤ n → ∃ m, n ≤ m ∧ canGuess (state n) (right m) := by
  intro hits
  obtain ⟨k,hk,out⟩ := outside
  apply out
  clear out
  induction hk with
  | refl => exact base
  | @step n hn ih =>
    obtain ⟨m,hm,hit⟩ := hits n hn
    exact extend n ih (right m) hit (earlier n m hm)

end MinimalEscape
#print axioms MinimalEscape.prefixes
#print axioms MinimalEscape.trace
#print axioms MinimalEscape.reindex
#print axioms MinimalEscape.rows
#print axioms MinimalEscape.restrictRows
#print axioms MinimalEscape.paired
#print axioms MinimalEscape.adaptive
#print axioms MinimalEscape.recover
#print axioms MinimalEscape.futureMiss
