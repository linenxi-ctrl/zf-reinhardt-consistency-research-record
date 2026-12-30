import Init
set_option autoImplicit false

/- Round 37. Abstract part of SimultaneousTraces. The index bounds,
   existence of hitting families, and continuity come from the paper proof.
   A normalized row imposes membership exactly when its restriction is good. -/
namespace CommonTraces
universe u v w x y
variable {A : Type u} {I : Type v} {Z : Type w} {R : Type x} {O : Type y}

theorem codeRows (p : A → R) (decode : R → O → Prop)
    (row : A → O → Prop) (code : ∀ a z, decode (p a) z ↔ row a z)
    (i : A) (z : O) (useRow : decode (p i) z) : row i z :=
  (code i z).mp useRow

theorem commonSource (p : A → R) (active : R → Prop)
    (seed : I → A) (bound : ∀ i, active (p (seed i)))
    (f : A → Z → O) (same : ∀ a b, p a = p b → ∀ z, f a z = f b z) :
    ∃ B : A → Prop, (∀ i, B (seed i)) ∧
      ∀ a b, B a → B b → p a = p b → ∀ z, f a z = f b z :=
  ⟨fun a => active (p a), bound, fun a b _ _ => same a b⟩

structure Table (I : Type v) (Z : Type w) (R : Type x) (O : Type y) where
  required : I → O → Prop
  pull : O → O
  row : Z → R → O → Prop
  good : Z → R → Prop
  early : R → Prop
  used : R → Prop
  enlarge : ∀ r, early r → used r

variable (T : Table I Z R O)

def InCopy (x : O) : Prop :=
  ∀ v r, T.used r → T.good v r → T.row v r x

def Represents (v : Z) (r : R) (i : I) : Prop :=
  T.good v r ∧ ∀ x, T.row v r x ↔ T.required i (T.pull x)

theorem recover {x : O} (hx : InCopy T x) {v : Z} {r : R} {i : I}
    (small : T.early r) (rep : Represents T v r i) :
    T.required i (T.pull x) :=
  (rep.2 x).mp (hx v r (T.enlarge r small) rep.1)

theorem oneTable (v : Z) (label : I → R) (bound : ∀ i, T.early (label i))
    (rows : ∀ i, Represents T v (label i) i) :
    ∀ x, InCopy T x → ∀ i, T.required i (T.pull x) :=
  fun _ hx i => recover T hx (bound i) (rows i)

/-- Only the label must be bounded for each exclusion pattern.
    Neither the matching row nor its index is chosen globally. -/
theorem byPatterns (P : A → I → Prop)
    (cover : ∀ x i, ¬ T.required i (T.pull x) →
      ∃ a, ∀ k, P a k → ¬ T.required k (T.pull x))
    (rows : ∀ a, ∃ r, T.early r ∧ ∃ v i, P a i ∧ Represents T v r i)
    (stable : ∀ i y, (¬ ¬ T.required i y) → T.required i y) :
    ∀ x, InCopy T x → ∀ i, T.required i (T.pull x) := by
  intro x hx i
  apply stable
  intro miss
  obtain ⟨a, bad⟩ := cover x i miss
  obtain ⟨r, small, v, k, hk, rep⟩ := rows a
  exact bad k hk (recover T hx small rep)

theorem labelOnly (P : A → I → Prop)
    (label : A → R) (bound : ∀ a, T.early (label a))
    (hit : ∀ a, ∃ v i, P a i ∧ Represents T v (label a) i) :
    ∀ a, ∃ r, T.early r ∧ ∃ v i, P a i ∧ Represents T v r i :=
  fun a => ⟨label a, bound a, hit a⟩

/-- The intersection of the available witnesses is contained in a
    successful witness for each stage. The image preserves inclusion. -/
theorem stageIntersections (hit : A → Z → Prop)
    (witness : ∀ a, ∃ v, hit a v)
    (piece : Z → O → Prop) (im : (O → Prop) → O → Prop)
    (mono : ∀ P Q : O → Prop, (∀ x, P x → Q x) → ∀ x, im P x → im Q x)
    (goal : O → Prop)
    (ok : ∀ a v, hit a v → ∀ x, im (piece v) x → goal x) :
    ∀ a x, im (fun y => ∀ v, hit a v → piece v y) x → goal x := by
  intro a x hx
  obtain ⟨v, hv⟩ := witness a
  exact ok a v hv x (mono _ _ (fun y h => h v hv) x hx)

theorem glue (piece : A → O → Prop) (edge : A → O) (top : O)
    (goal : O → Prop) (inside : ∀ a x, piece a x → goal x)
    (atEdge : ∀ a, (∀ x, piece a x → goal x) → goal (edge a))
    (atTop : (∀ a, goal (edge a)) → goal top) :
    ∀ x, ((∃ a, piece a x ∨ x = edge a) ∨ x = top) → goal x := by
  have edges : ∀ a, goal (edge a) := fun a => atEdge a (inside a)
  intro x hx
  rcases hx with ⟨a, ha | rfl⟩ | rfl
  · exact inside a x ha
  · exact edges a
  · exact atTop edges

theorem allRecords (req : I → O → Prop) (image : R → O)
    (source : R → Prop) (target : O → Prop)
    (record : O → A) (lowRecord : R → A)
    (lower : ∀ x, ∃ q, source q ∧ lowRecord q = record x)
    (keep : ∀ q, source q → target (image q) ∧ record (image q) = lowRecord q)
    (all : ∀ q i, req i (image q)) :
    ∀ x, ∃ y, target y ∧ (∀ i, req i y) ∧ record y = record x := by
  intro x
  obtain ⟨q, hq, e⟩ := lower x
  exact ⟨image q, (keep q hq).1, all q, (keep q hq).2.trans e⟩

#print axioms codeRows
#print axioms commonSource
#print axioms recover
#print axioms oneTable
#print axioms byPatterns
#print axioms labelOnly
#print axioms stageIntersections
#print axioms glue
#print axioms allRecords
end CommonTraces
