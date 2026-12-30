import Init
set_option autoImplicit false

/- Abstract dependencies only. Neither the ultrafilter projection
   nor an elementary embedding is implemented here. -/
namespace SeedDecoder
universe u v
variable {X : Type u} {Y : Type v}

theorem restart (eqv : X → X → Prop) (step : Nat → X → X)
    (preserve : ∀ n x y, eqv x y → eqv (step n x) (step n y))
    (add : ∀ n m x, step n (step m x) = step (n+m) x)
    (a b : X) (k : Nat) (same : eqv b (step k a)) :
    ∀ n, eqv (step n b) (step (n+k) a) := by
  intro n
  rw [← add]
  exact preserve _ _ _ same

-- The child budget plus its accumulated depth fits the root budget.
theorem rightIndex (depth rest budget : Nat) (positive : 0 < depth)
    (fits : depth+rest ≤ budget) :
    depth-1+rest ≤ budget-1 ∧ depth-1+rest+1 = depth+rest := by
  constructor <;> omega

-- The fixed marker only needs its tail starting at 1.
theorem marker (k b : Nat) (lo : 0 < k) (hi : k ≤ b-1) :
    2 ≤ b ∧ k-1 ≤ b-2 ∧ k = (k-1)+1 := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

-- Bottom-up replay using first ranks, with right ranks already
-- supplied separately for the positive indices.
inductive Plan (X : Type u) (leaf : X → Prop)
    (call : (n : Nat) → (Fin n → X) → (Fin n → Nat) → X → Prop) : X → Prop
  | base (x : X) (ok : leaf x) : Plan X leaf call x
  | node (x : X) (n : Nat) (s : Fin n → X) (m : Fin n → Nat)
      (ok : call n s m x) (children : ∀ j, Plan X leaf call (s j)) :
      Plan X leaf call x

theorem replay (leaf : X → Prop)
    (call : (n : Nat) → (Fin n → X) → (Fin n → Nat) → X → Prop)
    (first : X → Prop) (parent right : X → Nat → Prop)
    (base : ∀ x, leaf x → first x)
    (zero : ∀ x, first x → parent x 0)
    (combine : ∀ x k, first x → right x k → parent x (k+1))
    (listed : ∀ n s m x, call n s m x → ∀ j k, m j = k+1 → right (s j) k)
    (table : ∀ n s m x, call n s m x → (∀ j, parent (s j) (m j)) → first x)
    (x : X) (tree : Plan X leaf call x) : first x := by
  induction tree with
  | base z ok => exact base z ok
  | node z n s m ok _ ih =>
    apply table n s m z ok
    intro j
    cases h : m j with
    | zero => exact zero _ (ih j)
    | succ k => exact combine _ _ (ih j) (listed n s m z ok j k h)

theorem strict (le : X → X → Prop) (β : Nat → X) (fixed : Nat → X → Prop)
    (decode : ∀ n t, le t (β n) → fixed (n+1) t)
    (miss : ∀ n, ¬ fixed n (β n)) :
    ∀ n, ¬ le (β (n+1)) (β n) :=
  fun n h => miss (n+1) (decode n _ h)

-- The finite test can use one common stage without selecting a
-- countably infinite sequence of bounds.
theorem commonStage (good : Nat → X → Prop)
    (monotone : ∀ i j x, i ≤ j → good i x → good j x)
    (eventually : ∀ x, ∃ n, good n x) :
    ∀ xs : List X, ∃ n, ∀ x, x ∈ xs → good n x := by
  intro xs
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons y ys ih =>
    obtain ⟨i, hi⟩ := eventually y
    obtain ⟨j, hj⟩ := ih
    refine ⟨i+j, fun x hx => ?_⟩
    cases List.mem_cons.mp hx with
    | inl he => subst x; exact monotone i _ _ (by omega) hi
    | inr he => exact monotone j _ _ (by omega) (hj _ he)

theorem oneLate (fixed decode : Nat → Prop) (c d : Nat)
    (cMin : ∀ n, fixed n → c ≤ n) (dMin : ∀ n, decode n → d ≤ n)
    (hc : fixed c) (hd : decode d)
    (sound : ∀ n, decode n → fixed n)
    (next : ∀ n, fixed n → decode (n+1)) :
    c ≤ d ∧ d ≤ c+1 := ⟨cMin _ (sound _ hd), dMin _ (next _ hc)⟩

theorem lowerBound (j n N : Nat) (d : Int)
    (index : (n : Int) = j+d)
    (block : ¬ N+n+1 ≤ j) : -(N : Int) ≤ d := by omega

theorem exactDelay (c : Nat → Nat) (d : Int) (j stage : Nat)
    (lb : ∀ m : Nat, (m : Int)+d ≤ c m)
    (enough : ∀ m, j ≤ m → (stage : Int) ≤ (m : Int)+d →
      (c m : Int) ≤ (m : Int)+d) :
    ∃ K, ∀ m, K ≤ m → (c m : Int) = (m : Int)+d := by
  refine ⟨j+stage+(-d).toNat, fun m hm => ?_⟩
  have h := enough m (by omega) (by omega)
  have := lb m
  omega

theorem hit (a b : Int) (n : Nat)
    (success : a+n+1 ≤ max (b-1) (a+n)) :
    (n : Int)+2 ≤ b-a := by omega

theorem uniformBound (N n : Nat) (a b : Int) (lower : -(N : Int) ≤ a)
    (success : (n : Int)+2 ≤ b-a) : (n : Int)+2 ≤ b+N := by omega

-- Retain a fixed finite set while repeatedly substituting its first
-- image. No cancellation of an infinite value is needed.
theorem finiteExtras (covers : X → Nat → Prop) (B : X)
    (start : covers B 0)
    (extend : ∀ n, covers B n → covers B (n+1)) :
    ∀ n, covers B n := by
  intro n
  induction n with
  | zero => exact start
  | succ n ih => exact extend n ih

end SeedDecoder

#print axioms SeedDecoder.restart
#print axioms SeedDecoder.rightIndex
#print axioms SeedDecoder.marker
#print axioms SeedDecoder.replay
#print axioms SeedDecoder.strict
#print axioms SeedDecoder.commonStage
#print axioms SeedDecoder.oneLate
#print axioms SeedDecoder.lowerBound
#print axioms SeedDecoder.exactDelay
#print axioms SeedDecoder.hit
#print axioms SeedDecoder.uniformBound
#print axioms SeedDecoder.finiteExtras
