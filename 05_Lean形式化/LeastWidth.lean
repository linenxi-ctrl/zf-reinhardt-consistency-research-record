import Init
set_option autoImplicit false

/- Abstract checks for repeated prediction. Cardinal arithmetic, OD selection,
   existence of the rank maps, HOD and set-theoretic ideals are external. -/
namespace LeastWidth
universe u v w
variable {X : Type u} {I : Type v} {O : Type w}

def Often (P : Nat → Prop) := ∀ k, ∃ n, k ≤ n ∧ P n
def AlwaysLater (P : Nat → Prop) := ∃ k, ∀ n, k ≤ n → P n

theorem merge (hit : Nat → I → Prop) (visible : Nat → I → Prop)
    (t : I) (wins : Often (fun n => hit n t))
    (seen : AlwaysLater (fun n => visible n t)) :
    Often (fun n => ∃ i, visible n i ∧ hit n i) := by
  obtain ⟨m,hm⟩ := seen
  intro k
  obtain ⟨n,hn,h⟩ := wins (max k m)
  have h' := Nat.max_le.mp hn
  exact ⟨n,h'.1,t,hm n h'.2,h⟩

theorem past (read : Nat → Nat → Prop) (state : Nat → X) (tag : X → I)
    (stored : ∀ n m, m ≤ n → read n m) (m : Nat) :
    AlwaysLater (fun n => ∃ k, read n k ∧ tag (state k) = tag (state m)) := by
  exact ⟨m,fun n h => ⟨m,stored n m h,rfl⟩⟩

theorem tailOfNotOften (P : Nat → Prop) (h : ¬Often P) :
    AlwaysLater (fun n => ¬P n) := by
  apply Classical.byContradiction
  intro no
  apply h
  intro k
  apply Classical.byContradiction
  intro fail
  exact no ⟨k,fun n hn pn => fail ⟨n,hn,pn⟩⟩

theorem eventualAbove (le : O → O → Prop) (p : Nat → O) (hit : Nat → Prop)
    (t : O) (bad : ¬Often (fun n => hit n ∧ le (p n) t)) :
    AlwaysLater (fun n => hit n → ¬le (p n) t) := by
  obtain ⟨k,hk⟩ := tailOfNotOften _ bad
  exact ⟨k,fun n hn h l => hk n hn ⟨h,l⟩⟩

theorem singular (le : O → O → Prop)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (p : Nat → O) (hit : Nat → Prop) (f : I → O)
    (cof : ∀ t, ∃ i, le t (f i))
    (miss : ∀ i, ¬Often (fun n => hit n ∧ le (p n) (f i))) :
    ∀ t, AlwaysLater (fun n => hit n → ¬le (p n) t) := by
  intro t
  obtain ⟨i,hi⟩ := cof t
  obtain ⟨k,hk⟩ := eventualAbove le p hit _ (miss i)
  exact ⟨k,fun n hn h l => hk n hn h (trans _ _ _ l hi)⟩

theorem laterAbove (lt : O → O → Prop) (p : Nat → O) (hit : Nat → Prop)
    (often : Often hit) (t : O)
    (esc : AlwaysLater (fun n => hit n → lt t (p n))) (m : Nat) :
    ∃ n, m ≤ n ∧ hit n ∧ lt t (p n) := by
  obtain ⟨k,hk⟩ := esc
  obtain ⟨n,hn,h⟩ := often (max m k)
  obtain ⟨mn,kn⟩ := Nat.max_le.mp hn
  exact ⟨n,mn,h,hk n kn h⟩

theorem traceGrowth (lt : O → O → Prop)
    (trans : ∀ a b c, lt a b → lt b c → lt a c)
    (a p : Nat → O) (hit : Nat → Prop) (often : Often hit)
    (below : ∀ n, hit n → lt (p n) (a (n+1)))
    (esc : ∀ m, AlwaysLater (fun n => hit n → lt (a m) (p n))) :
    ∀ m, ∃ j, m < j ∧ lt (a m) (a j) := by
  intro m
  obtain ⟨n,hn,h,hp⟩ := laterAbove lt p hit often _ (esc m) m
  exact ⟨n+1,Nat.succ_le_succ hn,trans _ _ _ hp (below n h)⟩

theorem clubHit (lt : O → O → Prop)
    (trans : ∀ a b c, lt a b → lt b c → lt a c)
    (a p d : Nat → O) (hit : Nat → Prop) (often : Often hit)
    (K : O → Prop) (A : O)
    (upper : ∀ n, hit n → lt (p n) A)
    (cof : ∀ x, lt x A → ∃ m, lt x (a m))
    (next : ∀ m, lt (a m) (d m) ∧ K (d m))
    (esc : ∀ m, AlwaysLater (fun n => hit n → lt (d m) (p n)))
    (closed : (∀ x, lt x A → ∃ y, K y ∧ lt x y ∧ lt y A) → K A) : K A := by
  apply closed
  intro x hx
  obtain ⟨m,hm⟩ := cof x hx
  obtain ⟨n,_,h,hp⟩ := laterAbove lt p hit often _ (esc m) m
  exact ⟨d m,(next m).2,trans _ _ _ hm (next m).1,trans _ _ _ hp (upper n h)⟩

-- A regressive value can be bounded by a later readable label.
theorem positiveFiber (E : X → Prop) (r : X → O) (le : O → O → Prop)
    (small : (X → Prop) → Prop) (positive : ¬small E)
    (visible : X → O → Prop)
    (bounds : ∀ x, E x → ∃ t, visible x t ∧ le (r x) t)
    (initial : (∀ i, small (fun x => E x ∧ r x = i)) →
      ∀ t, small (fun x => E x ∧ le (r x) t))
    (union : ∀ B : O → X → Prop, (∀ t, small (B t)) →
      (∀ x, E x → ∃ t, visible x t ∧ B t x) → small E) :
    ∃ i, ¬small (fun x => E x ∧ r x = i) := by
  apply Classical.byContradiction
  intro no
  have fibers : ∀ i, small (fun x => E x ∧ r x = i) :=
    fun i => Classical.byContradiction fun bad => no ⟨i,bad⟩
  apply positive
  apply union (fun t x => E x ∧ le (r x) t) (initial fibers)
  intro x hx
  obtain ⟨t,seen,h⟩ := bounds x hx
  exact ⟨t,seen,hx,h⟩

theorem diagonal (E : X → Prop) (A r : X → O) (Y : O → O → Prop)
    (small : (X → Prop) → Prop)
    (down : ∀ P Q : X → Prop, (∀ x, P x → Q x) → small Q → small P)
    (index : ∀ x, E x → Y (r x) (A x))
    (each : ∀ i, small (fun x => Y i (A x)))
    (press : ¬small E → ∃ i, ¬small (fun x => E x ∧ r x = i)) :
    small E := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,hi⟩ := press bad
  apply hi
  apply down _ _ _ (each i)
  rintro x ⟨hx,eq⟩
  rw [← eq]
  exact index x hx

-- The cofinal case needs no simultaneous choice of an index for each path.
theorem cofinalUnion (U : X → Prop) (B : I → X → Prop)
    (le : I → I → Prop) (seen : X → I → Prop) (small : (X → Prop) → Prop)
    (cof : ∀ x, U x → ∀ i, ∃ t, seen x t ∧ le i t)
    (initial : ∀ t, small (fun x => ∃ i, le i t ∧ B i x))
    (combine : ∀ L : I → X → Prop, (∀ t, small (L t)) →
      ∀ E : X → Prop, (∀ x, E x → ∃ t, seen x t ∧ L t x) → small E) :
    small (fun x => U x ∧ ∃ i, B i x) := by
  refine combine (fun t x => ∃ i, le i t ∧ B i x) initial _ ?_
  rintro x ⟨ux,i,bi⟩
  obtain ⟨t,vis,hi⟩ := cof x ux i
  exact ⟨t,vis,i,hi,bi⟩

#print axioms cofinalUnion
#print axioms merge
#print axioms past
#print axioms tailOfNotOften
#print axioms eventualAbove
#print axioms singular
#print axioms laterAbove
#print axioms traceGrowth
#print axioms clubHit
#print axioms positiveFiber
#print axioms diagonal
end LeastWidth
