import Init
set_option autoImplicit false

/- The arithmetic is pointwise on a finite set of comparisons.
   In the filter quotient the finite intersection is taken separately
   for each finite tree. No infinite intersection is required. -/
namespace PredictionClosure
set_option autoImplicit false

theorem sameLevel (y b d e s : Int) (low : b < d) (low' : b < e)
    (high : b ≤ s) (pack : min d (min s b) ≤ y)
    (readBack : min e y ≤ b) : y = b := by omega

theorem fill (r p b : Int) (low : b < p) (high : b < r) :
    b ≤ min p (r-1) := by omega

theorem margin (r p b : Int) (m k : Nat)
    (flat : b ≤ min p r) (allowance : m ≤ k) :
    b-1-(k:Int) ≤ min p (r-1)-(m:Int) := by omega

-- A hit is either supported by the fixed bound or by one of the
-- (finitely many) auxiliary inputs. The current row cannot be minimal.
theorem removeCurrent (y d c t : Int)
    (current : y < c) (tag : y < t)
    (hit : min d (min c t) ≤ y) : d ≤ y := by omega

theorem fixedBound (r p d : Int) (k : Nat)
    (hit : d ≤ min p (r-1)-(k:Int)) : min d p ≤ r := by omega

theorem auxBound (s r p c : Int) (m k : Nat) (cap : c ≤ p)
    (hit : min p (s-1)-(m:Int) ≤ min p (r-1)-(k:Int)) :
    min c s - ((m-k : Nat) : Int) ≤ r := by omega

-- The relation describes an arbitrary finite call with a finite
-- indexed family of auxiliary inputs. A cost is an upper bound on
-- every root-to-leaf sum, not a bound on the number of nodes.
universe u
variable {X : Type u}
abbrev Call (X : Type u) := (d : Nat) → (Fin d → X) → (Fin d → Nat) → X → Prop

inductive Reach (Z : X → Prop) (G : Call X) : X → Nat → Prop where
  | leaf (x : X) (hz : Z x) : Reach Z G x 0
  | step (x : X) (d b : Nat) (s : Fin d → X) (e costs : Fin d → Nat)
      (ok : G d s e x)
      (sub : ∀ j, Reach Z G (s j) (costs j))
      (limit : ∀ j, costs j + e j ≤ b) : Reach Z G x b

def Safe (G : Call X) (r : X → Int) (c : Int) : Prop :=
  ∀ d s e x, G d s e x →
    c ≤ r x ∨ ∃ j, min c (r (s j)) - (e j : Int) ≤ r x

theorem treeBound {Z : X → Prop} {G : Call X} {x : X} {b : Nat}
    (r : X → Int) (c D : Int) (cap : D ≤ c)
    (seeds : ∀ z, Z z → D ≤ r z) (safe : Safe G r c)
    (tree : Reach Z G x b) : D - (b : Int) ≤ r x := by
  induction tree with
  | leaf y hy => simpa using seeds y hy
  | step y d budget s e costs ok sub limit ih =>
    cases safe d s e y ok with
    | inl h => omega
    | inr h =>
      obtain ⟨j, hj⟩ := h
      have child := ih j
      have edge := limit j
      omega

theorem zeroCost {Z : X → Prop} {G : Call X} {x : X}
    (r : X → Int) (c D : Int) (cap : D ≤ c)
    (seeds : ∀ z, Z z → D ≤ r z) (safe : Safe G r c)
    (tree : Reach Z G x 0) : D ≤ r x := by
  simpa using treeBound r c D cap seeds safe tree

def OneStep (G : Call X) (f : X → X) : Prop :=
  ∀ x, G 1 (fun _ => x) (fun _ => 1) (f x)

def orbit (f : X → X) (x : X) : Nat → X
  | 0 => x
  | n+1 => f (orbit f x n)

theorem realize {Z : X → Prop} {G : Call X} {f : X → X} {x : X}
    (start : Z x) (move : OneStep G f) (n : Nat) :
    Reach Z G (orbit f x n) n := by
  induction n with
  | zero => exact Reach.leaf x start
  | succ n ih =>
    exact Reach.step _ 1 (n+1) (fun _ => orbit f x n) (fun _ => 1)
      (fun _ => n) (move _) (fun _ => ih) (fun _ => Nat.le_refl _)

-- Only finitely many shifts need to be verified for a given n.
theorem shift (r : X → Int) (f : X → X) (x : X) (n : Nat)
    (step : ∀ k, k < n → r (orbit f x (k+1)) = r (orbit f x k)-1) :
    r (orbit f x n) = r x - (n : Int) := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    have prev := ih (fun k h => step k (by omega))
    have last := step n (by omega)
    omega

theorem optimal {G : Call X} (f : X → X) (x : X) (n : Nat)
    (r : X → Int) (c : Int) (low : r x ≤ c)
    (safe : Safe G r c) (move : OneStep G f)
    (steps : ∀ k, k < n → r (orbit f x (k+1)) = r (orbit f x k)-1) :
    Reach (fun y => y = x) G (orbit f x n) n ∧
    ∀ b, Reach (fun y => y = x) G (orbit f x n) b → n ≤ b := by
  refine ⟨realize (Z := fun y => y = x) rfl move n, ?_⟩
  intro b tree
  have bound := treeBound r c (r x) low (fun z hz => by rw [hz]; omega) safe tree
  have eq := shift r f x n steps
  omega

theorem enumerate {A : Type} (le : A → A → Prop) (seq : Nat → A)
    (cover : ∀ t, ∃ n, le t (seq n)) (hit : A → Prop)
    (allSeq : ∀ n, hit (seq n)) (down : ∀ s t, hit s → le t s → hit t) :
    ∀ t, hit t := by
  intro t
  obtain ⟨n, h⟩ := cover t
  exact down _ _ (allSeq n) h

end PredictionClosure

#print axioms PredictionClosure.sameLevel
#print axioms PredictionClosure.fill
#print axioms PredictionClosure.margin
#print axioms PredictionClosure.removeCurrent
#print axioms PredictionClosure.fixedBound
#print axioms PredictionClosure.auxBound
#print axioms PredictionClosure.treeBound
#print axioms PredictionClosure.zeroCost
#print axioms PredictionClosure.realize
#print axioms PredictionClosure.shift
#print axioms PredictionClosure.optimal
#print axioms PredictionClosure.enumerate
