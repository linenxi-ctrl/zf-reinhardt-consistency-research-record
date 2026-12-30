import Init
set_option autoImplicit false

/- Pure implications only. The source embeddings, rank protection, OD codes,
   stationarity in HOD and cardinal bounds are external hypotheses. -/
namespace ProfileOrbits
universe u v w
variable {I : Type u} {A : Type v} {P : Type w}

-- The seed and the ultrafilter's test set must be moved together.
theorem sameAnswers (mem : I → A → Prop) (p : I → I) (q : A → A)
    (preserve : ∀ i B, mem (p i) (q B) ↔ mem i B)
    (b : I) (e : A → A) (B : A) :
    mem (p b) ((q ∘ e) B) ↔ mem b (e B) := preserve b (e B)

theorem seedInduction (b b' : Nat → I) (p : I → I) (input input' : Nat → I)
    (pair : I → I → I) (natural : ∀ i j, pair (p i) (p j) = p (pair i j))
    (start : b' 0 = p (b 0))
    (step : ∀ n, b (n+1) = pair (b n) (input n))
    (step' : ∀ n, b' (n+1) = pair (b' n) (input' n))
    (agree : ∀ n, b' n = p (b n) → input' n = p (input n)) :
    ∀ n, b' n = p (b n) := by
  intro n
  induction n with
  | zero => exact start
  | succ n ih => rw [step', agree n ih, ih, natural, step]

def forward (S : (I → I) → Prop) (a b : I) := ∃ t, S t ∧ t a = b
def reverseAt (S : (I → I) → Prop) (b x : I) := ∃ t, S t ∧ t x = b

theorem orbitCover (S : (I → I) → Prop) (t : I → I)
    (p : P → I → I) (im : P → I → I)
    (imageMem : ∀ i, S (im i)) (postMem : ∀ i, S (p i ∘ t))
    (commute : ∀ i a, im i (p i a) = p i (t a)) (a x : I)
    (hit : ∃ i, p i a = x) :
    ∃ b, forward S a b ∧ reverseAt S b x := by
  obtain ⟨i, rfl⟩ := hit
  exact ⟨p i (t a), ⟨p i ∘ t, postMem i, rfl⟩, ⟨im i, imageMem i, commute i a⟩⟩

theorem recover (t p im : I → I)
    (inj : ∀ x y, im x = im y → x = y)
    (commute : ∀ a, im (p a) = p (t a)) (a x : I) :
    im x = (p ∘ t) a ↔ x = p a :=
  ⟨fun h => inj x (p a) (h.trans (commute a).symm), fun h => h.symm ▸ commute a⟩

-- Closure at a point of countable cofinality conflicts with a moved cell.
theorem movedCell (lt : I → I → Prop) (p g : I → I) (T : I → I → Prop)
    (c b : I) (inCell : T c b) (moves : ∀ x, T c x → T (p c) (p x))
    (apart : ∀ x, T c x → T (p c) x → False)
    (closed : ∀ x, lt x b → lt (g x) b)
    (dom : ∀ x, lt (g x) b → lt (p x) b)
    (cont : (∀ x, lt x b → lt (p x) b) → p b = b) : False := by
  have eq := cont (fun x hx => dom x (closed x hx))
  have h := moves b inCell
  rw [eq] at h
  exact apart b inCell h

-- No choice function for the approximating profiles is needed.
theorem neighborhoodCover (S : (I → I) → Prop) (t : I → I)
    (cut : I → (I → I) → Prop)
    (enlarge : ∀ i a, ∃ j, ∀ r, cut j r → cut i r ∧ r a = t a)
    (approx : ∀ j, ∃ r, S r ∧ cut j r) (i a : I) :
    forward (fun r => S r ∧ cut i r) a (t a) := by
  obtain ⟨j, h⟩ := enlarge i a
  obtain ⟨r, hs, hc⟩ := approx j
  exact ⟨r, ⟨hs, (h r hc).1⟩, (h r hc).2⟩

theorem differentAction (S : (I → I) → Prop) (t : I → I)
    (a b c : I) (hb : forward S a b) (hc : forward S a c)
    (hne : b ≠ c) (casesEq : b = t a ∨ b ≠ t a) :
    ∃ r, S r ∧ r a ≠ t a := by
  obtain ⟨r, h, e⟩ := hb
  obtain ⟨s, k, f⟩ := hc
  cases casesEq with
  | inl he => exact ⟨s, k, fun eq => hne (he.trans (eq.symm.trans f))⟩
  | inr he => exact ⟨r, h, fun eq => he (e.symm.trans eq)⟩

theorem exactTest (X Y : A → Prop) (code : P → A)
    (same : ∀ i, X (code i) ↔ Y (code i))
    (a : A) (ha : X a) (coded : ∃ i, code i = a) : Y a := by
  obtain ⟨i, rfl⟩ := coded
  exact (same i).mp ha

#print axioms sameAnswers
#print axioms seedInduction
#print axioms orbitCover
#print axioms recover
#print axioms movedCell
#print axioms neighborhoodCover
#print axioms differentAction
#print axioms exactTest
end ProfileOrbits
