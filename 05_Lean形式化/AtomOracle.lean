import Init
set_option autoImplicit false

/- Conditional logic only. No construction of HOD, a normal measure,
   the cumulative hierarchy, ordinal estimates or elementary embeddings. -/
namespace AtomOracle
universe u v w z
variable {X : Type u} {O : Type v} {I : Type w} {D : Type z}

def Often (P : Nat → Prop) := ∀ k, ∃ n, k ≤ n ∧ P n

-- A single exception label eventually visible to the predictor suffices.
theorem readException (hit visible : Nat → I → Prop)
    (t : I) (m : Nat) (stored : ∀ n, m ≤ n → visible n t)
    (wins : Often (fun n => hit n t)) :
    Often (fun n => ∃ a, visible n a ∧ hit n a) := by
  intro k
  obtain ⟨n,h,h'⟩ := wins (max k m)
  obtain ⟨hk,hm⟩ := Nat.max_le.mp h
  exact ⟨n,hk,t,stored n hm,h'⟩

-- U is used only on the given definable events.
theorem oracleSingle (U : (O → Prop) → Prop) (G : O → X → Prop)
    (meet : ∀ a b, U (fun i => G i a) → U (fun i => G i b) →
      ∃ i, G i a ∧ G i b)
    (single : ∀ i a b, G i a → G i b → a = b) (x y : X)
    (hx : U (fun i => G i x)) (hy : U (fun i => G i y)) : x = y := by
  obtain ⟨i,xa,ya⟩ := meet x y hx hy
  exact single i x y xa ya

theorem oracleHit (U : (O → Prop) → Prop) (P : O → Prop) (a : O)
    (agreement : (U P ∧ P a) ∨ (¬ U P ∧ ¬ P a)) :
    P a ↔ U P := by
  rcases agreement with h | h
  · exact ⟨fun _ => h.1,fun _ => h.2⟩
  · exact ⟨fun v => False.elim (h.2 v),fun u => False.elim (h.1 u)⟩

theorem transferOften (P Q : Nat → I → Prop)
    (eq : ∀ n i, P n i ↔ Q n i) (h : Often (fun n => ∃ i, P n i)) :
    Often (fun n => ∃ i, Q n i) := by
  intro k
  obtain ⟨n,hn,i,hi⟩ := h k
  exact ⟨n,hn,i,(eq n i).mp hi⟩

-- Equal labels give equality of a full table, including non-OD arguments.
theorem tableConstant (P : O → D → Prop) (label : O → I)
    (code : ∀ a b, label a = label b → ∀ d, P a d ↔ P b d)
    (a b : O) (same : label a = label b) :
    ∀ d, P a d ↔ P b d :=
  code a b same

-- Rows from the reduced family are contained in their ambient common table.
theorem reducedRow (live common : D → O → Prop)
    (agrees : ∀ d y, live d y → common d y)
    (thin : (O → Prop) → Prop)
    (down : ∀ A B, (∀ y, A y → B y) → thin B → thin A)
    (d : D) (wide : ¬thin (live d)) : ¬thin (common d) :=
  fun h => wide (down _ _ (agrees d) h)

-- Index a simultaneous intersection by all possible entries in a column.
theorem diagonalColumn (lt : O → O → Prop)
    (entry : D → O → X) (column : O → X → Prop)
    (ok : X → O → Prop) (a : O)
    (contains : ∀ d i, column i (entry d i))
    (diag : ∀ i, lt i a → ∀ x, column i x → ok x a) :
    ∀ d i, lt i a → ok (entry d i) a :=
  fun d i hi => diag i hi _ (contains d i)

-- One code for all bounded levels determines the whole relation.
theorem profileCode (P : O → D → X → Prop)
    (level : X → I) (code : O → I → O)
    (sep : ∀ a b i, code a i = code b i →
      ∀ d t, level t = i → (P a d t ↔ P b d t))
    (a b : O) (same : ∀ i, code a i = code b i) :
    ∀ d t, P a d t ↔ P b d t :=
  fun d t => sep a b (level t) (same _) d t rfl

theorem profileEqual (actual common : O → D → X → Prop)
    (a b : O)
    (first : ∀ d t, actual a d t ↔ common a d t)
    (second : ∀ d t, actual b d t ↔ common b d t)
    (same : ∀ d t, common a d t ↔ common b d t) :
    ∀ d t, actual a d t ↔ actual b d t :=
  fun d t => (first d t).trans ((same d t).trans (second d t).symm)

-- The replacement witness may depend on both the new rank and the test.
theorem matchingWitness (W : O → D → I → X → Prop)
    (a : O) (targets : O → Prop)
    (eq : ∀ b, targets b → ∀ d i,
       (∃ x, W a d i x) ↔ (∃ x, W b d i x))
    (d : D) (x : X) (original : ∀ i, W a d i x) :
    ∀ b, targets b → ∀ i, ∃ z, W b d i z :=
  fun b hb i => (eq b hb d i).mp ⟨x,original i⟩

-- If a narrow tail is bounded, cofinality excludes every such tail.
theorem wideOften (lt : O → O → Prop) (p : Nat → O) (hit thin : Nat → Prop)
    (cof : ∀ b m, ∃ n, m ≤ n ∧ hit n ∧ lt b (p n))
    (treeBound : ∀ m, (∀ n, m ≤ n → thin n) →
      ∃ b, ∀ n, m ≤ n → hit n → ¬lt b (p n)) :
    Often (fun n => ¬thin n) := by
  intro m
  apply Classical.byContradiction
  intro no
  have tail : ∀ n, m ≤ n → thin n :=
    fun n hn => Classical.byContradiction fun bad => no ⟨n,hn,bad⟩
  obtain ⟨b,hb⟩ := treeBound m tail
  obtain ⟨n,hn,ok,high⟩ := cof b m
  exact hb n hn ok high

-- A countable collection of separate extensions need not have a common witness.
theorem quantifierCheck :
    (∀ i : Nat, ∃ x : Nat, i ≤ x) ∧ ¬(∃ x : Nat, ∀ i : Nat, i ≤ x) := by
  constructor
  · exact fun i => ⟨i,Nat.le_refl _⟩
  · rintro ⟨x,h⟩
    exact Nat.not_succ_le_self x (h (x+1))

#print axioms readException
#print axioms oracleSingle
#print axioms oracleHit
#print axioms transferOften
#print axioms tableConstant
#print axioms reducedRow
#print axioms diagonalColumn
#print axioms profileCode
#print axioms profileEqual
#print axioms matchingWitness
#print axioms wideOften
#print axioms quantifierCheck
end AtomOracle
