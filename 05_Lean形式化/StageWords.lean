import Init
set_option autoImplicit false

/- Round 35. Abstract version of the ordinal word in ExactPatterns.
   A hidden block contributes its upper endpoint. Once visible it
   prefixes the reading of the remaining blocks. Input assumptions
   express the strict order of stages and the block inequalities. -/
namespace StageWords
universe u v
variable {O : Type u} {P : Type v}

structure Block (O : Type u) where
  stage : Nat
  upper : O
  prepend : O → O

def read (last : O) (i : Nat) : List (Block O) → O
  | [] => last
  | b :: tail =>
      if i < b.stage then b.upper else b.prepend (read last i tail)

variable (lt : O → O → Prop) (last : O)

inductive Valid : List (Block O) → Prop
  | nil : Valid []
  | cons {b : Block O} {tail : List (Block O)}
      (positive : 0 < b.stage)
      (ordered : ∀ c ∈ tail, b.stage < c.stage)
      (embed : ∀ x y, lt (b.prepend x) (b.prepend y) ↔ lt x y)
      (below : ∀ i, lt (b.prepend (read last i tail)) b.upper)
      (rest : Valid tail) : Valid (b :: tail)

def Occurs (k : Nat) (w : List (Block O)) : Prop :=
  ∃ c ∈ w, c.stage = k

variable {lt last} {w : List (Block O)}

theorem afterFirst {b : Block O} (ok : Valid lt last (b :: w))
    {k : Nat} (hit : Occurs k w) : b.stage < k := by
  cases ok with
  | cons _ ordered _ _ _ =>
    obtain ⟨c, mem, eq⟩ := hit
    exact eq ▸ ordered c mem

theorem waitAtHead (b : Block O) (last : O) (i : Nat)
    (before : i < b.stage) : read last i (b :: w) = b.upper := by
  rw [read, if_pos before]

theorem exposeHead (b : Block O) (last : O) (i : Nat)
    (late : b.stage ≤ i) :
    read last i (b :: w) = b.prepend (read last i w) := by
  rw [read, if_neg (Nat.not_lt.mpr late)]

/-- At every transition the new reading is smaller precisely when
    a listed block opens, and otherwise equals the previous reading. -/
theorem transition (ok : Valid lt last w) (i : Nat) :
    (Occurs (i+1) w ∧ lt (read last (i+1) w) (read last i w)) ∨
    (¬ Occurs (i+1) w ∧ read last (i+1) w = read last i w) := by
  induction ok with
  | nil =>
    exact .inr ⟨fun ⟨_, mem, _⟩ => List.not_mem_nil mem, rfl⟩
  | @cons b tail pos order emb bound rest ih =>
    rcases Nat.lt_trichotomy (i+1) b.stage with early | eq | late
    · refine .inr ⟨?_, ?_⟩
      · rintro ⟨c, mem, ck⟩
        have cb : c.stage < b.stage := ck.symm ▸ early
        cases mem with
        | head => exact Nat.lt_irrefl _ cb
        | tail _ inTail => exact Nat.lt_asymm cb (order c inTail)
      · rw [waitAtHead b last _ early, waitAtHead b last _
          (Nat.lt_trans (Nat.lt_succ_self i) early)]
    · refine .inl ⟨⟨b, .head _, eq.symm⟩, ?_⟩
      have prev : i < b.stage := eq ▸ Nat.lt_succ_self i
      rw [waitAtHead b last i prev, exposeHead b last _ (Nat.le_of_eq eq.symm)]
      exact bound _
    · rw [exposeHead b last _ (Nat.le_of_lt late),
          exposeHead b last _ (Nat.le_of_lt_succ late)]
      cases ih with
      | inl h =>
        obtain ⟨⟨c, mem, atC⟩, drop⟩ := h
        exact .inl ⟨⟨c, .tail _ mem, atC⟩, (emb _ _).mpr drop⟩
      | inr h =>
        refine .inr ⟨?_, congrArg b.prepend h.2⟩
        rintro ⟨c, mem, atC⟩
        cases mem with
        | head => exact Nat.ne_of_lt late atC
        | tail _ inTail => exact h.1 ⟨c, inTail, atC⟩

theorem exactStages (irr : ∀ x, ¬ lt x x)
    (ok : Valid lt last w) (i : Nat) :
    lt (read last (i+1) w) (read last i w) ↔ Occurs (i+1) w := by
  cases transition ok i with
  | inl h => exact ⟨fun _ => h.1, fun _ => h.2⟩
  | inr h =>
    constructor
    · intro drop
      rw [h.2] at drop
      exact False.elim (irr _ drop)
    · exact fun hit => False.elim (h.1 hit)

theorem stableOffList (ok : Valid lt last w) (i : Nat)
    (off : ¬ Occurs (i+1) w) :
    read last (i+1) w = read last i w := by
  cases transition ok i with
  | inl h => exact False.elim (off h.1)
  | inr h => exact h.2

theorem sameStageSameBlock (ok : Valid lt last w) {a b : Block O}
    (ma : a ∈ w) (mb : b ∈ w) (eq : a.stage = b.stage) : a = b := by
  induction ok with
  | nil => exact False.elim (List.not_mem_nil ma)
  | @cons c tail _ order _ _ _ ih =>
    cases ma with
    | head =>
      cases mb with
      | head => rfl
      | tail _ m => exact False.elim (Nat.ne_of_lt (order _ m) eq)
    | tail _ m =>
      cases mb with
      | head => exact False.elim (Nat.ne_of_lt (order _ m) eq.symm)
      | tail _ n => exact ih m n

/-- Carry the exact stage statement through a second ordered map. -/
theorem exactAfterMap (irr : ∀ x, ¬ lt x x) (ok : Valid lt last w)
    (targetLt : P → P → Prop) (h : O → P)
    (emb : ∀ x y, targetLt (h x) (h y) ↔ lt x y)
    (actual : Nat → P) (comm : ∀ i, actual i = h (read last i w))
    (i : Nat) : targetLt (actual (i+1)) (actual i) ↔ Occurs (i+1) w := by
  rw [comm, comm]
  exact Iff.trans (emb _ _) (exactStages irr ok i)

#print axioms afterFirst
#print axioms waitAtHead
#print axioms exposeHead
#print axioms transition
#print axioms exactStages
#print axioms stableOffList
#print axioms sameStageSameBlock
#print axioms exactAfterMap
end StageWords
