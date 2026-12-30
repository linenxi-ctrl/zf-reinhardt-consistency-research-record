import Init
set_option autoImplicit false

/-!
LocalProfileEscape: abstract skeletons of three round-fifteen lemmas.

Only propositional / order-theoretic skeletons are checked here.  There is no
`V`, no `ZF(j)`, no `j : V → V`, no `Q_i`, no `h`, `Γ`, `HOD`, `R_*`, `T_c`,
ultrafilter or cardinal: every such object enters only as an explicit
hypothesis, or as an arbitrary type and an arbitrary relation.

Contents

1. `escape_contradiction` / `escape_no_uniform_bound` -- the escape lemma of
   `LocalProfileWidth.md` §2.  `G` covers the external map `d` on the height
   (`G a (d a)` for every `a`), every row of `G` is bounded by one control
   function `g`, `ρ` is a `g`-closed point of the cell `T c`, `d` sends the
   cell `T c` into the disjoint cell `T (d c)`, and `d` is continuous at `ρ`
   (the abstract form of "elementary + `cf(ρ) = ω`").  Then `d ρ = ρ`, which
   contradicts the disjointness of the two cells.
2. `recover_unique` / `recover_value` / `recovers_mem_class` -- the coding
   recovery lemma of `ProfileTests.md` §4.  From `t₁ (p a) = t₂ a` and
   injectivity of `t₁`, the map is determined by the pair `(t₁,t₂)`:
   `p a` is the unique `x` with `t₁ x = t₂ a`.  A class `C` closed under this
   unique recovery contains `p` whenever it contains `t₁` and `t₂`.
3. `cofinal_image_contradiction` / `cofinal_mono_contradiction` /
   `cofinal_fixed_contradiction` -- the cofinality lower bound of
   `work/18_high_critical_external_height.md` §2.
   If a map `q` sends `h` below itself (`q[h] ⊆ h`) and above itself
   (`h < q h`), and `q` preserves the supremum of a cofinal sequence
   `f : ι → h`, contradiction.  In the paper this supremum preservation comes
   from elementarity of `q` plus `q` fixing the length `ν` of the sequence
   (`ν < crit(q)`); it is an external hypothesis here.  The pointwise-fixed
   form (`q (f i) = f i` for all `i`) is recorded separately: it is stronger
   than what the paper derives and is not needed for the paper's argument.
4. `Sharpness`: two `example`s.  Injectivity of `t₁` is needed for uniqueness;
   the continuity hypothesis `cont` of the escape lemma is not redundant.
-/

namespace LocalProfileEscape

universe u v

/-! ## 1. Escape lemma -/

section Escape

/-! `ρ` is a `g`-closed point of the cell `T c`: below `ρ`, `g` stays below
`ρ`.  `G` covers `d` and every row of `G` is bounded by `g`.  `moves` is
`d(T c) ⊆ T (d c)` and `apart` is `T c ∩ T (d c) = ∅`.  The map `cont` is the
external principle "`d[ρ] ⊆ ρ` implies `d ρ = ρ`" (elementary map plus
countable cofinality of `ρ`).  `d` is not assumed to fix `ρ`: the fixed point
is derived. -/

theorem escape_contradiction
    {X : Type u} (lt : X → X → Prop)
    (trans : ∀ a b c : X, lt a b → lt b c → lt a c)
    (G : X → X → Prop) (d g : X → X) (ρ : X)
    (cover : ∀ a : X, G a (d a))
    (row : ∀ a b : X, G a b → lt b (g a) ∨ b = g a)
    (closed : ∀ x : X, lt x ρ → lt (g x) ρ)
    (cont : (∀ x : X, lt x ρ → lt (d x) ρ) → d ρ = ρ)
    (T : X → X → Prop) (c : X)
    (inCell : T c ρ)
    (moves : ∀ x : X, T c x → T (d c) (d x))
    (apart : ∀ x : X, T c x → T (d c) x → False) : False := by
  have below : ∀ x : X, lt x ρ → lt (d x) ρ := by
    intro x hx
    cases row x (d x) (cover x) with
    | inl h => exact trans (d x) (g x) ρ h (closed x hx)
    | inr h =>
      have hg : lt (g x) ρ := closed x hx
      rw [← h] at hg
      exact hg
  have fix : d ρ = ρ := cont below
  have hmem : T (d c) (d ρ) := moves ρ inCell
  rw [fix] at hmem
  exact apart ρ inCell hmem

/-- The escape lemma in packed form: if the cell `T c` has a `g`-closed point
then no relation covering `d` can have all its rows bounded by `g`. -/
theorem escape_no_uniform_bound
    {X : Type u} (lt : X → X → Prop)
    (trans : ∀ a b c : X, lt a b → lt b c → lt a c)
    (G : X → X → Prop) (d g : X → X) (T : X → X → Prop) (c : X)
    (cover : ∀ a : X, G a (d a))
    (row : ∀ a b : X, G a b → lt b (g a) ∨ b = g a)
    (cont : ∀ ρ : X, (∀ x : X, lt x ρ → lt (d x) ρ) → d ρ = ρ)
    (moves : ∀ x : X, T c x → T (d c) (d x))
    (apart : ∀ x : X, T c x → T (d c) x → False)
    (point : ∃ ρ : X, T c ρ ∧ ∀ x : X, lt x ρ → lt (g x) ρ) : False := by
  obtain ⟨ρ, hρ, hcl⟩ := point
  exact escape_contradiction lt trans G d g ρ cover row hcl (cont ρ) T c hρ moves apart

/-- Contrapositive packaging of the escape lemma: once `T c` contains a
`g`-closed point and `d` is continuous there, `G` cannot have all its rows
bounded by the single function `g`.  This is the "common bound `< h` gives a
direct contradiction" criterion at the bottom of `LocalProfileWidth.md` §4. -/
theorem escape_not_uniform_bound
    {X : Type u} (lt : X → X → Prop)
    (trans : ∀ a b c : X, lt a b → lt b c → lt a c)
    (G : X → X → Prop) (d g : X → X) (T : X → X → Prop) (c : X)
    (cover : ∀ a : X, G a (d a))
    (cont : ∀ ρ : X, (∀ x : X, lt x ρ → lt (d x) ρ) → d ρ = ρ)
    (moves : ∀ x : X, T c x → T (d c) (d x))
    (apart : ∀ x : X, T c x → T (d c) x → False)
    (point : ∃ ρ : X, T c ρ ∧ ∀ x : X, lt x ρ → lt (g x) ρ) :
    ¬ (∀ a b : X, G a b → lt b (g a) ∨ b = g a) :=
  fun row => escape_no_uniform_bound lt trans G d g T c cover row cont moves apart point

end Escape

/-! ## 2. Coding recovery -/

section Recovery

/-- `q` recovers a map from the pair `(t₁,t₂)` if `t₁ ∘ q = t₂`. -/
def Recovers {X : Type u} (t1 t2 q : X → X) : Prop := ∀ a : X, t1 (q a) = t2 a

/-- Uniqueness: with `t₁` injective, at most one map recovers `(t₁,t₂)`. -/
theorem recover_unique {X : Type u} (t1 t2 q r : X → X)
    (inj : ∀ x y : X, t1 x = t1 y → x = y)
    (hq : Recovers t1 t2 q) (hr : Recovers t1 t2 r) :
    ∀ a : X, q a = r a := by
  intro a
  exact inj (q a) (r a) ((hq a).trans (hr a).symm)

/-- The recovery formula: `p a` is the unique `x` with `t₁ x = t₂ a`. -/
theorem recover_value {X : Type u} (t1 t2 p : X → X)
    (inj : ∀ x y : X, t1 x = t1 y → x = y)
    (hp : Recovers t1 t2 p) (a x : X) :
    t1 x = t2 a ↔ x = p a := by
  constructor
  · intro h
    exact inj x (p a) (h.trans (hp a).symm)
  · intro h
    rw [h]
    exact hp a

/-- `C` is closed under unique recovery: if `C` contains `t₁`, `t₂` and `q` is
the unique map with `t₁ ∘ q = t₂`, then `C q`. -/
theorem recovers_mem_class {X : Type u}
    (C : (X → X) → Prop) (t1 t2 p : X → X)
    (inj : ∀ x y : X, t1 x = t1 y → x = y)
    (hp : Recovers t1 t2 p)
    (closed : ∀ q : X → X, C t1 → C t2 → Recovers t1 t2 q →
      (∀ r : X → X, Recovers t1 t2 r → ∀ a : X, r a = q a) → C q)
    (ct1 : C t1) (ct2 : C t2) : C p :=
  closed p ct1 ct2 hp (fun r hr => recover_unique t1 t2 r p inj hr hp)

/-- The same for any map recovering `(t₁,t₂)`: `p` is determined up to
uniqueness, so `C` closed under unique recovery and containing `t₁,t₂`
contains every recoverer. -/
theorem recover_mem_of_recovers {X : Type u}
    (C : (X → X) → Prop) (t1 t2 q : X → X)
    (inj : ∀ x y : X, t1 x = t1 y → x = y)
    (closed : ∀ q : X → X, C t1 → C t2 → Recovers t1 t2 q →
      (∀ r : X → X, Recovers t1 t2 r → ∀ a : X, r a = q a) → C q)
    (ct1 : C t1) (ct2 : C t2) (hq : Recovers t1 t2 q) : C q :=
  recovers_mem_class C t1 t2 q inj hq closed ct1 ct2

end Recovery

/-! ## 3. Cofinality lower bound -/

section Cofinality

/-- `u` is a least upper bound of the range of `f` for the relation `le`. -/
def IsSup {X : Type u} {ι : Type v} (le : X → X → Prop) (f : ι → X) (u : X) : Prop :=
  (∀ i : ι, le (f i) u) ∧ ∀ w : X, (∀ i : ι, le (f i) w) → le u w

/-- Strict part of `le`. -/
def Strict {X : Type u} (le : X → X → Prop) (a b : X) : Prop := le a b ∧ ¬ le b a

/-- Cofinality lower bound, image form (faithful to §2 of
`work/18_high_critical_external_height.md`): `f` is a cofinal sequence in `h`,
`q` preserves its supremum (`IsSup (q ∘ f) (q h)`, from elementarity of `q`
and `ν < crit(q)`), and `q[h] ⊆ h` (`into`).  Then `q h ≤ h`, contradicting
`h < q h`. -/
theorem cofinal_image_contradiction
    {X : Type u} {ι : Type v} (le : X → X → Prop)
    (anti : ∀ a b : X, le a b → le b a → a = b)
    (q : X → X) (h : X) (f : ι → X)
    (cofinal : IsSup le f h)
    (notTop : ∀ i : ι, f i ≠ h)
    (qsup : IsSup le (fun i : ι => q (f i)) (q h))
    (into : ∀ x : X, Strict le x h → le (q x) h)
    (moved : Strict le h (q h)) : False := by
  have below : ∀ i : ι, Strict le (f i) h := by
    intro i
    refine ⟨cofinal.1 i, ?_⟩
    intro hle
    exact notTop i (anti (f i) h (cofinal.1 i) hle)
  have hle : le (q h) h := qsup.2 h (fun i => into (f i) (below i))
  exact moved.2 hle

/-- Monotone form: `q` is order-preserving (`mono`, the ordinal action of an
elementary map) and `q h` is the least upper bound of the image sequence
(`least`); the upper-bound half of the supremum preservation then comes from
monotonicity.  This is the same content as `cofinal_image_contradiction` with
`qsup` split into its two halves. -/
theorem cofinal_mono_contradiction
    {X : Type u} {ι : Type v} (le : X → X → Prop)
    (anti : ∀ a b : X, le a b → le b a → a = b)
    (q : X → X) (h : X) (f : ι → X)
    (mono : ∀ a b : X, le a b → le (q a) (q b))
    (cofinal : IsSup le f h)
    (notTop : ∀ i : ι, f i ≠ h)
    (least : ∀ w : X, (∀ i : ι, le (q (f i)) w) → le (q h) w)
    (into : ∀ x : X, Strict le x h → le (q x) h)
    (moved : Strict le h (q h)) : False :=
  cofinal_image_contradiction le anti q h f cofinal notTop
    ⟨fun i => mono (f i) h (cofinal.1 i), least⟩ into moved

/-- Pointwise-fixed variant.  This is stronger than the paper's hypothesis
(there `q` only fixes the length `ν < crit(q)` of the sequence, not its
values); it is kept because the round-fifteen task sheet states the lemma in
this form.  The faithful form is `cofinal_image_contradiction`. -/
theorem cofinal_fixed_contradiction
    {X : Type u} {ι : Type v} (le : X → X → Prop)
    (anti : ∀ a b : X, le a b → le b a → a = b)
    (q : X → X) (h : X) (f : ι → X)
    (cofinal : IsSup le f h)
    (qsup : IsSup le (fun i : ι => q (f i)) (q h))
    (fixes : ∀ i : ι, q (f i) = f i)
    (moved : h ≠ q h) : False := by
  have qsup' : IsSup le f (q h) := by
    refine ⟨?_, ?_⟩
    · intro i
      rw [← fixes i]
      exact qsup.1 i
    · intro w hw
      exact qsup.2 w (fun i => by
        show le (q (f i)) w
        rw [fixes i]
        exact hw i)
  have heq : h = q h := anti h (q h) (cofinal.2 (q h) qsup'.1) (qsup'.2 h cofinal.1)
  exact moved heq

end Cofinality

/-! ## 4. Sharpness checks -/

section Sharpness

/-- Injectivity of `t₁` is needed for uniqueness: without it two distinct maps
can recover the same pair `(t₁,t₂)`. -/
example :
    ∃ (t1 t2 q r : Nat → Nat),
      (∀ a : Nat, t1 (q a) = t2 a) ∧ (∀ a : Nat, t1 (r a) = t2 a) ∧
        ¬ (∀ a : Nat, q a = r a) := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩
  · intro a
    rfl
  · intro a
    rfl
  · intro h
    exact absurd (h 0) (by decide)

/-- `cont` cannot be dropped from `escape_contradiction`.  With `X = Nat`,
`lt = <`, `G a b := b = a + 1`, `d = succ`, `g a = a + 2`, `ρ = 0`,
`T c x := c = x`, `c = 0`: transitivity, `cover`, `row`, `closed`, `inCell`,
`moves` and `apart` all hold, while `cont` fails. -/
example :
    (∀ a b c : Nat, a < b → b < c → a < c) ∧
    (∀ a : Nat, (fun b : Nat => b = a + 1) (a + 1)) ∧
    (∀ a b : Nat, (fun b : Nat => b = a + 1) b → b < a + 2 ∨ b = a + 2) ∧
    (∀ x : Nat, x < 0 → x + 2 < 0) ∧
    (∀ x : Nat, (fun c y : Nat => c = y) 0 x →
      (fun c y : Nat => c = y) (0 + 1) (x + 1)) ∧
    (∀ x : Nat, (fun c y : Nat => c = y) 0 x →
      (fun c y : Nat => c = y) (0 + 1) x → False) ∧
    (fun c y : Nat => c = y) 0 0 ∧
    ¬ ((∀ x : Nat, x < 0 → x + 1 < 0) → (0 : Nat) + 1 = 0) := by
  refine ⟨fun a b c h1 h2 => Nat.lt_trans h1 h2, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro a
    rfl
  · intro a b h
    left
    omega
  · intro x hx
    exact absurd hx (Nat.not_lt_zero x)
  · intro x hx
    have hx' : x = 0 := hx.symm
    subst hx'
    rfl
  · intro x hx hx'
    have h1 : x = 0 := hx.symm
    have h2 : x = 1 := hx'.symm
    omega
  · intro h
    have p : ∀ x : Nat, x < 0 → x + 1 < 0 := by
      intro x hx
      exact absurd hx (Nat.not_lt_zero x)
    exact absurd (h p) (by decide)

end Sharpness

#print axioms escape_contradiction
#print axioms escape_no_uniform_bound
#print axioms escape_not_uniform_bound
#print axioms recover_unique
#print axioms recover_value
#print axioms recovers_mem_class
#print axioms recover_mem_of_recovers
#print axioms cofinal_image_contradiction
#print axioms cofinal_mono_contradiction
#print axioms cofinal_fixed_contradiction

end LocalProfileEscape
