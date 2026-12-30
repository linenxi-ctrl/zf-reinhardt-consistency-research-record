import Init
set_option autoImplicit false

/- A strictly increasing enumeration g is bracketed by a normal k.
   d is the downward inverse of k.  The transfer at an input x is
   allowed to differ from k precisely at x itself. -/
namespace DiscontinuousRead
universe u v
variable {O : Type u} {I : Type v}

structure Order (O : Type u) where
  le : O → O → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  antisymm : ∀ {x y}, le x y → le y x → x = y
  total : ∀ x y, le x y ∨ le y x
  split : ∀ {x y}, le x y → y = x ∨ ¬ le y x

variable (R : Order O)

def Strict (a b : O) : Prop := R.le a b ∧ ¬ R.le b a

structure Band (R : Order O) where
  g : O → O
  k : O → O
  d : O → O
  monotone : ∀ {x y}, R.le x y → R.le (d x) (d y)
  lower : ∀ y, R.le (k (d y)) y
  kMono : ∀ {x y}, R.le x y → R.le (k x) (k y)
  under : ∀ x, R.le (k x) (g x)
  separate : ∀ x y, Strict R x y → Strict R (g x) (k y)
  inverse : ∀ x, d (g x) = x

variable {R} (B : Band R)

/-- Graph of the map taking x to g(x), and r > x to k(r). -/
inductive Value (x : O) : O → O → Prop
  | atInput : Value x x (B.g x)
  | above {r} (gt : Strict R x r) : Value x r (B.k r)

theorem weak {x a b c d : O} (pa : Value B x a c) (pb : Value B x b d)
    (ab : R.le a b) : R.le c d := by
  cases pa with
  | atInput =>
    cases pb with
    | atInput => exact R.refl _
    | above h => exact (B.separate _ _ h).1
  | above ha =>
    cases pb with
    | atInput => exact False.elim (ha.2 ab)
    | above _ => exact B.kMono ab

theorem strict {x a b c d : O} (pa : Value B x a c) (pb : Value B x b d)
    (ab : Strict R a b) : Strict R c d := by
  cases pa with
  | atInput =>
    cases pb with
    | atInput => exact False.elim (ab.2 (R.refl _))
    | above _ => exact B.separate _ _ ab
  | above ha =>
    cases pb with
    | atInput => exact False.elim (ha.2 ab.1)
    | above _ =>
      exact ⟨B.kMono ab.1, fun h => (B.separate a b ab).2
        (R.trans h (B.under a))⟩

theorem exactComparison {x a b c d : O} (pa : Value B x a c)
    (pb : Value B x b d) : Strict R c d ↔ Strict R a b := by
  constructor
  · intro cd
    have no : ¬ R.le b a := fun ba => cd.2 (weak B pb pa ba)
    exact ⟨(R.total a b).resolve_right no, no⟩
  · exact strict B pa pb

structure Ceiling (R : Order O) where
  mem : O → Prop
  up : O → O
  above : ∀ x, R.le x (up x)
  inside : ∀ x, mem (up x)
  least : ∀ x y, mem y → R.le x y → R.le (up x) y

theorem reached (S : Ceiling R) (inG : ∀ y, S.mem y → S.mem (B.g y))
    {x : O} (hit : S.up x = x) : S.up (B.g x) = B.g x := by
  have mem : S.mem x := hit ▸ S.inside x
  exact R.antisymm (S.least _ _ (inG x mem) (R.refl _)) (S.above _)

theorem waiting (S : Ceiling R)
    (inK : ∀ y, S.mem y → S.mem (B.k y))
    (inD : ∀ y, S.mem y → S.mem (B.d y))
    {x : O} (miss : Strict R x (S.up x)) :
    S.up (B.g x) = B.k (S.up x) := by
  apply R.antisymm
  · exact S.least _ _ (inK _ (S.inside x)) (B.separate _ _ miss).1
  · have low := B.monotone (S.above (B.g x))
    rw [B.inverse] at low
    have le := S.least x _ (inD _ (S.inside _)) low
    exact R.trans (B.kMono le) (B.lower _)

theorem readGraph (S : Ceiling R)
    (inG : ∀ y, S.mem y → S.mem (B.g y))
    (inK : ∀ y, S.mem y → S.mem (B.k y))
    (inD : ∀ y, S.mem y → S.mem (B.d y)) (x : O) :
    Value B x (S.up x) (S.up (B.g x)) := by
  obtain hit | higher := R.split (S.above x)
  · rw [reached B S inG hit, hit]
    exact .atInput
  · have miss : Strict R x (S.up x) :=
      ⟨S.above x, higher⟩
    rw [waiting B S inK inD miss]
    exact .above miss

theorem earlyGraph (S : Ceiling R) {x b : O}
    (below : Strict R x b) (tip : B.k b = b)
    (before : S.up x = b) (after : S.up (B.g x) = b) :
    Value B x (S.up x) (S.up (B.g x)) := by
  rw [before, after]
  have h : Value B x b (B.k b) := .above below
  rw [tip] at h
  exact h

theorem preserveAll (S : I → Ceiling R) (x : O)
    (rows : ∀ i, Value B x ((S i).up x) ((S i).up (B.g x))) (i j : I) :
    Strict R ((S i).up (B.g x)) ((S j).up (B.g x)) ↔
      Strict R ((S i).up x) ((S j).up x) :=
  exactComparison B (rows i) (rows j)

#print axioms weak
#print axioms strict
#print axioms exactComparison
#print axioms reached
#print axioms waiting
#print axioms readGraph
#print axioms earlyGraph
#print axioms preserveAll
end DiscontinuousRead
