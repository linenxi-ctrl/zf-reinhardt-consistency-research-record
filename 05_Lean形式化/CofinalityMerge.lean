import Init
set_option autoImplicit false

/- Abstract checks, not a model of ZF. Bounds on the number of codes,
   cofinality, elementary maps, rank protection and HOD are external. -/
namespace CofinalityMerge
universe u v w z
variable {X : Type u} {I : Type v} {D : Type w} {Y : Type z}

theorem fixedGap (lt : X → X → Prop) (j : X → X) (k d a : X)
    (moved : ¬lt a k → lt a d → j a ≠ a) (fixed : j a = a)
    (low : lt a d) (casesLt : lt a k ∨ ¬lt a k) : lt a k :=
  casesLt.elim (fun h => h) (fun h => False.elim (moved h low fixed))

theorem noEarlyDiscontinuity (lt : X → X → Prop) (j : X → X) (h : X)
    (f : I → X) (below : ∀ i, lt (j (f i)) h)
    (cof : ∀ x, lt x (j h) → ∃ i, ¬lt (j (f i)) x) :
    ¬lt h (j h) := by
  intro hmove
  obtain ⟨i,hi⟩ := cof h hmove
  exact hi (below i)

theorem longIntersection (level : I → X → Prop)
    (le : I → I → Prop) (down : ∀ i j, le i j → ∀ x, level j x → level i x)
    (nonempty : ∀ i, ∃ x, level i x)
    (failure : X → I) (lost : ∀ x, ¬level (failure x) x)
    (bounded : ∃ j, ∀ x, le (failure x) j) : False := by
  obtain ⟨j,hj⟩ := bounded
  obtain ⟨x,hx⟩ := nonempty j
  exact lost x (down _ _ (hj x) x hx)

-- Encode every trace by ALL matches in a fixed reference family, without
-- choosing a sequence of representatives. Each column is nonempty.
def code (cut : I → Y → D) (ref : X → Y) (a : Y) (x : X) (i : I) :=
  cut i (ref x) = cut i a

theorem shortCode (cut : I → Y → D) (ref : X → Y)
    (separate : ∀ a b, (∀ i, cut i a = cut i b) → a = b)
    (a b : Y) (matchA : ∀ i, ∃ x, code cut ref a x i)
    (same : ∀ x i, code cut ref a x i ↔ code cut ref b x i) : a = b := by
  apply separate
  intro i
  obtain ⟨x,hx⟩ := matchA i
  have hb := (same x i).mp hx
  exact Eq.trans (Eq.symm hx) hb

theorem cutSeparates (level : I → X → Prop)
    (covers : ∀ x, ∃ i, level i x)
    (a b : X → Prop)
    (same : ∀ i x, (a x ∧ level i x) ↔ (b x ∧ level i x)) :
    ∀ x, a x ↔ b x := by
  intro x
  obtain ⟨i,hi⟩ := covers x
  exact ⟨fun h => ((same i x).mp ⟨h,hi⟩).1,fun h => ((same i x).mpr ⟨h,hi⟩).1⟩

theorem decodeRow (encode : Y → I) (inj : ∀ a b, encode a = encode b → a = b)
    (rows : D → Y → Prop) (d : D) (a : Y)
    (h : ∃ b, rows d b ∧ encode b = encode a) : rows d a := by
  obtain ⟨b,hb,e⟩ := h
  exact inj b a e ▸ hb

-- Select the successor before the quantifiers for limit and low test.
theorem oneSuccessor (eligible : X → Prop) (old : D → Prop)
    (common : X → D → Prop) (actual : I → X → D → Prop)
    (good : I → Prop)
    (row : ∃ x, eligible x ∧ ∀ d, common x d ↔ old d)
    (stable : ∀ i, good i → ∀ x d, actual i x d ↔ common x d) :
    ∃ x, eligible x ∧ ∀ i, good i → ∀ d, actual i x d ↔ old d := by
  obtain ⟨x,hx,eq⟩ := row
  exact ⟨x,hx,fun i hi d => (stable i hi x d).trans (eq d)⟩

theorem matchRestrictions (realize : X → I → D → Y → Prop)
    (valid : X → Prop) (K : I → Prop) (old : D → Prop)
    (allOld : ∀ d, old d)
    (rows : ∃ x, valid x ∧ ∀ i, K i → ∀ d, (∃ y, realize x i d y) ↔ old d) :
    ∃ x, valid x ∧ ∀ i, K i → ∀ d, ∃ y, realize x i d y := by
  obtain ⟨x,hx,h⟩ := rows
  exact ⟨x,hx,fun i hi d => (h i hi d).mpr (allOld d)⟩

theorem noConflict (possible : X → Y → Prop) (right : Y → X → Prop)
    (projects : ∀ a y, possible a y → right y a)
    (a b : X) (avoid : ¬∃ y, possible a y ∧ right y b)
    (i j : Y) (ha : possible a i) (hb : possible b j) : i ≠ j := by
  intro e
  subst j
  exact avoid ⟨i,ha,projects _ _ hb⟩

-- P and Q agree on the test algebra. A test separating a color from its
-- inverse image makes a nontrivial definable pushforward impossible.
theorem noColorPush (P Q : (X → Prop) → Prop) (test : (X → Prop) → Prop)
    (f : X → X) (agree : ∀ A, test A → (P A ↔ Q A))
    (push : ∀ A, Q A → P (fun x => A (f x)))
    (proper : ∀ A B, P A → P B → ∃ x, A x ∧ B x)
    (A : X → Prop) (low : test A) (large : P A)
    (apart : ∀ x, A x → ¬ A (f x)) : False := by
  have inv := push A ((agree A low).mp large)
  obtain ⟨x,hx,hy⟩ := proper _ _ large inv
  exact apart x hx hy

theorem graphUnique (P Q : (X → Prop) → Prop) (D0 : (I → Prop) → Prop)
    (f : I → X)
    (restrictP : ∀ A, P A ↔ D0 (fun i => A (f i)))
    (restrictQ : ∀ A, Q A ↔ D0 (fun i => A (f i))) :
    ∀ A, P A ↔ Q A :=
  fun A => (restrictP A).trans (restrictQ A).symm

#print axioms fixedGap
#print axioms noEarlyDiscontinuity
#print axioms longIntersection
#print axioms shortCode
#print axioms cutSeparates
#print axioms decodeRow
#print axioms oneSuccessor
#print axioms matchRestrictions
#print axioms noConflict
#print axioms noColorPush
#print axioms graphUnique
end CofinalityMerge
