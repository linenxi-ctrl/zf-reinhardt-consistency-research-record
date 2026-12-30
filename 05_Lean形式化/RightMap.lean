import Init
set_option autoImplicit false

/- Abstract implications for a family of fixed point predicates.
   The lifting, rank and ordinal-size estimates are external hypotheses. -/
namespace RightMap
universe u v w
variable {X : Type u} {P : Type v} {I : Type w}

def Holds (F : P → X → Prop) (p : P) (A : X → Prop) :=
  ∀ x, A x → F p x

def Cl (F : P → X → Prop) (A : X → Prop) (x : X) :=
  ∀ p, Holds F p A → F p x

def Same (F : P → X → Prop) (A B : X → Prop) :=
  ∀ p, Holds F p A ↔ Holds F p B

def Im (f : X → X) (A : X → Prop) (y : X) :=
  ∃ x, A x ∧ f x = y

def Single (a : X) (x : X) := x = a
def Block (r : Nat → X) (n : Nat) (x : X) := ∃ i, i ≤ n ∧ r i = x

theorem single (F : P → X → Prop) (p : P) (a : X) :
    Holds F p (Single a) ↔ F p a := by
  constructor
  · exact fun h => h _ rfl
  · intro h x hx
    change x = a at hx
    exact hx.symm ▸ h

theorem imHolds (F : P → X → Prop) (p : P) (f : X → X) (A : X → Prop) :
    Holds F p (Im f A) ↔ ∀ a, A a → F p (f a) := by
  constructor
  · exact fun h a ha => h _ ⟨a,ha,rfl⟩
  · rintro h _ ⟨a,ha,rfl⟩
    exact h a ha

theorem transportSame (F : P → X → Prop) (f : X → X) (A B : X → Prop)
    (liftA : ∀ x, Cl F A x → Cl F (Im f A) (f x))
    (liftB : ∀ x, Cl F B x → Cl F (Im f B) (f x))
    (eq : Same F A B) : Same F (Im f A) (Im f B) := by
  intro p
  constructor
  · intro hp
    refine (imHolds F p f _).mpr ?_
    exact fun b hb => liftA b (fun q hq => (eq q).mp hq b hb) p hp
  · intro hp
    refine (imHolds F p f _).mpr ?_
    exact fun a ha => liftB a (fun q hq => (eq q).mpr hq a ha) p hp

theorem blockFix (F : P → X → Prop) (p : P) (r : Nat → X) (n : Nat) :
    Holds F p (Block r (n+1)) ↔ F p (r 0) ∧ Holds F p (Block (fun i => r (i+1)) n) := by
  constructor
  · intro h
    refine ⟨h _ ⟨0,Nat.zero_le _,rfl⟩,?_⟩
    rintro x ⟨i,hi,e⟩
    exact h x ⟨i+1,Nat.succ_le_succ hi,e⟩
  · rintro ⟨h0,h⟩ x ⟨i,hi,rfl⟩
    cases i with
    | zero => exact h0
    | succ i => exact h _ ⟨i,Nat.le_of_succ_le_succ hi,rfl⟩

theorem orbitStep (F : P → X → Prop) (f : X → X)
    (a r : Nat → X) (hr : ∀ i, r (i+1) = f (r i)) (n : Nat)
    (prev : Same F (Single (a n)) (Block r n))
    (liftLeft : ∀ x, Cl F (Single (a n)) x → Cl F (Im f (Single (a n))) (f x))
    (liftRight : ∀ x, Cl F (Block r n) x → Cl F (Im f (Block r n)) (f x)) :
    Same F (Single (f (a n))) (Block (fun i => r (i+1)) n) := by
  intro p
  have tr := transportSame F f _ _ liftLeft liftRight prev p
  rw [imHolds,imHolds] at tr
  rw [single]
  constructor
  · intro h
    have h1 : ∀ x, Single (a n) x → F p (f x) := by
      intro x hx
      change x = a n at hx
      exact hx.symm ▸ h
    rintro x ⟨i,hi,rfl⟩
    change F p (r (i+1))
    rw [hr]
    exact tr.mp h1 _ ⟨i,hi,rfl⟩
  · intro h
    apply tr.mpr _ _ rfl
    rintro _ ⟨i,hi,rfl⟩
    rw [← hr i]
    exact h _ ⟨i,hi,rfl⟩

theorem orbit (F : P → X → Prop) (f : X → X)
    (a r : Nat → X) (start : a 0 = r 0) (hr : ∀ i, r (i+1) = f (r i))
    (joint : ∀ p n, F p (a (n+1)) ↔ F p (a n) ∧ F p (f (a n)))
    (liftLeft : ∀ n x, Cl F (Single (a n)) x → Cl F (Im f (Single (a n))) (f x))
    (liftRight : ∀ n x, Cl F (Block r n) x → Cl F (Im f (Block r n)) (f x))
    (n : Nat) : Same F (Single (a n)) (Block r n) := by
  induction n with
  | zero =>
    intro p
    rw [single,start]
    constructor
    · rintro h _ ⟨i,hi,rfl⟩
      rw [Nat.eq_zero_of_le_zero hi]
      exact h
    · exact fun h => h _ ⟨0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    intro p
    have right := orbitStep F f a r hr n ih (liftLeft n) (liftRight n) p
    have left := ih p
    rw [single] at right left
    rw [single, joint, left, right]
    constructor
    · rintro ⟨h,h'⟩
      exact (blockFix F p r n).mpr ⟨h _ ⟨0,Nat.zero_le _,rfl⟩,h'⟩
    · intro h
      refine ⟨?_,((blockFix F p r n).mp h).2⟩
      rintro _ ⟨i,hi,rfl⟩
      exact h _ ⟨i,Nat.le.step hi,rfl⟩

theorem orbitFresh (F : P → X → Prop) (f : X → X)
    (r : Nat → X) (hr : ∀ i, r (i+1) = f (r i)) (n : Nat)
    (noInclusion : ¬∀ p, Holds F p (Block r n) → Holds F p (Im f (Block r n))) :
    ¬Cl F (Block r n) (r (n+1)) := by
  intro h
  apply noInclusion
  intro p hp
  refine (imHolds F p f _).mpr ?_
  rintro _ ⟨i,hi,rfl⟩
  rw [← hr i]
  rcases Nat.eq_or_lt_of_le hi with e | lt
  · subst i
    exact h p hp
  · exact hp _ ⟨i+1,lt,rfl⟩

theorem earlierRight (F : P → X → Prop) (f : X → X) (a b : X)
    (old : ∀ p, F p b → F p a)
    (lift : Cl F (Single b) a → Cl F (Im f (Single b)) (f a)) :
    ∀ p, F p (f b) → F p (f a) := by
  intro p hb
  apply lift (fun q h => old q (h b rfl)) p
  rintro _ ⟨x,hx,rfl⟩
  change x = b at hx
  rw [hx]
  exact hb

theorem allEscape (F : P → X → Prop) (p : P) (a w : Nat → X)
    (start : F p (a 0)) (back : ∀ i n, i ≤ n → F p (w n) → F p (w i))
    (step : ∀ n, F p (a n) → F p (w n) → F p (a (n+1)))
    (fails : ∃ i, ¬ F p (a i)) :
    ∃ k, ∀ n, k ≤ n → ¬ F p (w n) := by
  obtain ⟨k,hk⟩ := fails
  refine ⟨k,?_⟩
  intro n hn hw
  apply hk
  clear hk
  induction k with
  | zero => exact start
  | succ k ih =>
    have le := Nat.le_of_succ_le hn
    exact step k (ih le) (back k n le hw)

theorem expandPrediction (pred : I → X) (expand : X → I → X)
    (pair : I → I → I) (l r : I → I) (left : ∀ i j, l (pair i j) = i)
    (right : ∀ i j, r (pair i j) = j) (a b : X)
    (hit : ∃ i, pred i = a) (inside : ∃ j, expand a j = b) :
    ∃ k, expand (pred (l k)) (r k) = b := by
  obtain ⟨i,hi⟩ := hit
  obtain ⟨j,hj⟩ := inside
  exact ⟨pair i j,by rw [left,right,hi,hj]⟩

theorem futureHit (F : P → X → Prop) (w : Nat → X)
    (down : ∀ p i j, i ≤ j → F p (w j) → F p (w i))
    (targets : X → Prop) (n : Nat) (hit : ∃ m, n ≤ m ∧ targets (w m)) :
    ∃ z, targets z ∧ Cl F (Single z) (w n) := by
  obtain ⟨m,hm,hz⟩ := hit
  exact ⟨w m,hz,fun p hp => down p n m hm (hp _ rfl)⟩

theorem noClosedImage (F : P → X → Prop) (f : X → X) (A : X → Prop)
    (c : P → I) (lt : I → I → Prop) (bound : I)
    (small : ∃ p, Holds F p A ∧ ¬lt bound (c p))
    (large : ∀ p, Holds F p (Im f A) → lt bound (c p)) :
    ¬∀ p, Holds F p A → Holds F p (Im f A) := by
  obtain ⟨p,hp,low⟩ := small
  exact fun h => low (large p (h p hp))

#print axioms futureHit
#print axioms noClosedImage
#print axioms single
#print axioms imHolds
#print axioms transportSame
#print axioms blockFix
#print axioms orbitStep
#print axioms orbit
#print axioms orbitFresh
#print axioms earlierRight
#print axioms allEscape
#print axioms expandPrediction
end RightMap
