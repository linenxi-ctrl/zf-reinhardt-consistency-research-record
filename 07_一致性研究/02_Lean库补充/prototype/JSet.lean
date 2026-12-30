import JLanguage
/- 纯集合公式与其逐项语义。所有图和满射都由论域内对象编码。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {F : Type} {n : Nat}

def Sub (r : Rel M) (x y : M) := ∀ z, r z x → r z y
def Trans (r : Rel M) (x : M) := ∀ y, r y x → Sub r y x
def Ord (r : Rel M) (x : M) := Trans r x ∧ ∀ y, r y x → Trans r y
def EmptySet (r : Rel M) (x : M) := ∀ z, r z x → False
def Pair (r : Rel M) (p x y : M) := ∀ z, r z p ↔ z = x ∨ z = y
def UnionSet (r : Rel M) (b a : M) := ∀ x, r x b ↔ ∃ z, r z a ∧ r x z
def Power (r : Rel M) (b a : M) := ∀ x, r x b ↔ Sub r x a
def Succ (r : Rel M) (y x : M) := ∀ z, r z y ↔ r z x ∨ z = x
def InductiveSet (r : Rel M) (w : M) :=
  (∃ e, r e w ∧ EmptySet r e) ∧ ∀ x, r x w → ∃ y, r y w ∧ Succ r y x
def Minimal (r : Rel M) (x a : M) := r x a ∧ ∀ y, r y a → r y x → False
def KPair (r : Rel M) (p x y : M) :=
  ∃ s d, Pair r s x x ∧ Pair r d x y ∧ Pair r p s d
def Entry (r : Rel M) (c x y : M) := ∃ p, r p c ∧ KPair r p x y
def RangeOn (r : Rel M) (c a b : M) :=
  ∀ y, r y b ↔ ∃ x, r x a ∧ Entry r c x y
def SingleOn (r : Rel M) (c a : M) :=
  ∀ x, r x a → ∀ y z, Entry r c x y → Entry r c x z → y = z
def Onto (r : Rel M) (c a b : M) :=
  SingleOn r c a ∧ RangeOn r c a b ∧
  (∀ x, r x a → ∃ y, Entry r c x y) ∧
  (∀ p, r p c → ∃ x y, r x a ∧ KPair r p x y)
def IsCardinal (r : Rel M) (κ : M) :=
  Ord r κ ∧ ∀ μ, Ord r μ → r μ κ → ∀ c, ¬ Onto r c μ κ

structure Core (r : Rel M) : Prop where
  ext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y
  empty : ∃ x, EmptySet r x
  pair : ∀ x y, ∃ p, Pair r p x y
  union : ∀ a, ∃ b, UnionSet r b a
  power : ∀ a, ∃ b, Power r b a
  infinity : ∃ w, InductiveSet r w
  foundation : ∀ a, (∃ x, r x a) → ∃ x, Minimal r x a

namespace Q
open Formula
abbrev v0 : Term F (n+1) := .var 0
abbrev v1 : Term F (n+2) := .var ⟨1, by omega⟩
abbrev v2 : Term F (n+3) := .var ⟨2, by omega⟩
abbrev v3 : Term F (n+4) := .var ⟨3, by omega⟩

def sub (x y : Term F n) : Formula F n := all (imp (mem v0 x.up) (mem v0 y.up))
def trans (x : Term F n) : Formula F n := all (imp (mem v0 x.up) (sub v0 x.up))
def ord (x : Term F n) : Formula F n := conj (trans x) (all (imp (mem v0 x.up) (trans v0)))
def empty (x : Term F n) : Formula F n := all (imp (mem v0 x.up) bot)
def pair (p x y : Term F n) : Formula F n :=
  all (iff (mem v0 p.up) (disj (eq v0 x.up) (eq v0 y.up)))
def union (b a : Term F n) : Formula F n :=
  all (iff (mem v0 b.up) (ex (conj (mem v0 a.up.up) (mem v1 v0))))
def power (b a : Term F n) : Formula F n :=
  all (iff (mem v0 b.up) (sub v0 a.up))
def succ (y x : Term F n) : Formula F n :=
  all (iff (mem v0 y.up) (disj (mem v0 x.up) (eq v0 x.up)))
def inductiveSet (w : Term F n) : Formula F n :=
  conj (ex (conj (mem v0 w.up) (empty v0)))
    (all (imp (mem v0 w.up) (ex (conj (mem v0 w.up.up) (succ v0 v1)))))
def minimal (x a : Term F n) : Formula F n :=
  conj (mem x a) (all (imp (mem v0 a.up) (imp (mem v0 x.up) bot)))
def kpair (p x y : Term F n) : Formula F n :=
  ex (ex (conj (pair v1 x.up.up x.up.up)
    (conj (pair v0 x.up.up y.up.up) (pair p.up.up v1 v0))))
def entry (c x y : Term F n) : Formula F n :=
  ex (conj (mem v0 c.up) (kpair v0 x.up y.up))
def rangeOn (c a b : Term F n) : Formula F n :=
  all (iff (mem v0 b.up) (ex (conj (mem v0 a.up.up) (entry c.up.up v0 v1))))
def singleOn (c a : Term F n) : Formula F n :=
  all (imp (mem v0 a.up) (all (all
    (imp (entry c.up.up.up v2 v1) (imp (entry c.up.up.up v2 v0) (eq v1 v0))))))
def onto (c a b : Term F n) : Formula F n :=
  conj (singleOn c a) (conj (rangeOn c a b) (conj
    (all (imp (mem v0 a.up) (ex (entry c.up.up v1 v0))))
    (all (imp (mem v0 c.up) (ex (ex (conj (mem v1 a.up.up.up) (kpair v2 v1 v0))))))))

variable (A : Structure F M) (ρ : Val M n)
@[simp] theorem holds_sub (x y : Term F n) :
    (sub x y).holds A ρ ↔ Sub A.mem (x.eval A ρ) (y.eval A ρ) := by
  simp only [sub, Sub, holds, Term.eval_up] <;> rfl

@[simp] theorem holds_trans (x : Term F n) :
    (trans x).holds A ρ ↔ Trans A.mem (x.eval A ρ) := by
  simp only [trans, Trans, holds, Term.eval_up, holds_sub] <;> rfl

@[simp] theorem holds_ord (x : Term F n) :
    (ord x).holds A ρ ↔ Ord A.mem (x.eval A ρ) := by
  simp only [ord, Ord, holds, Term.eval_up, holds_trans] <;> rfl

@[simp] theorem holds_empty (x : Term F n) :
    (empty x).holds A ρ ↔ EmptySet A.mem (x.eval A ρ) := by
  simp only [empty, EmptySet, holds, Term.eval_up] <;> rfl

@[simp] theorem holds_pair (p x y : Term F n) :
    (pair p x y).holds A ρ ↔ Pair A.mem (p.eval A ρ) (x.eval A ρ) (y.eval A ρ) := by
  simp only [pair, Pair, holds, Term.eval_up] <;> rfl

@[simp] theorem holds_union (b a : Term F n) :
    (union b a).holds A ρ ↔ UnionSet A.mem (b.eval A ρ) (a.eval A ρ) := by
  simp only [union, UnionSet, holds, Term.eval_up] <;> rfl

@[simp] theorem holds_power (b a : Term F n) :
    (power b a).holds A ρ ↔ Power A.mem (b.eval A ρ) (a.eval A ρ) := by
  simp only [power, Power, holds, Term.eval_up, holds_sub] <;> rfl

@[simp] theorem holds_succ (y x : Term F n) :
    (succ y x).holds A ρ ↔ Succ A.mem (y.eval A ρ) (x.eval A ρ) := by
  simp only [succ, Succ, holds, Term.eval_up] <;> rfl

@[simp] theorem holds_inductiveSet (w : Term F n) :
    (inductiveSet w).holds A ρ ↔ InductiveSet A.mem (w.eval A ρ) := by
  simp only [inductiveSet, InductiveSet, holds, Term.eval_up, holds_empty, holds_succ] <;> rfl

@[simp] theorem holds_minimal (x a : Term F n) :
    (minimal x a).holds A ρ ↔ Minimal A.mem (x.eval A ρ) (a.eval A ρ) := by
  simp only [minimal, Minimal, holds, Term.eval_up] <;> rfl

@[simp] theorem holds_kpair (p x y : Term F n) :
    (kpair p x y).holds A ρ ↔ KPair A.mem (p.eval A ρ) (x.eval A ρ) (y.eval A ρ) := by
  simp only [kpair, KPair, holds, Term.eval_up, holds_pair] <;> rfl

@[simp] theorem holds_entry (c x y : Term F n) :
    (entry c x y).holds A ρ ↔ Entry A.mem (c.eval A ρ) (x.eval A ρ) (y.eval A ρ) := by
  simp only [entry, Entry, holds, Term.eval_up, holds_kpair] <;> rfl

@[simp] theorem holds_rangeOn (c a b : Term F n) :
    (rangeOn c a b).holds A ρ ↔ RangeOn A.mem (c.eval A ρ) (a.eval A ρ) (b.eval A ρ) := by
  simp only [rangeOn, RangeOn, holds, Term.eval_up, holds_entry] <;> rfl

@[simp] theorem holds_singleOn (c a : Term F n) :
    (singleOn c a).holds A ρ ↔ SingleOn A.mem (c.eval A ρ) (a.eval A ρ) := by
  simp only [singleOn, SingleOn, holds, Term.eval_up, holds_entry] <;> rfl

@[simp] theorem holds_onto (c a b : Term F n) :
    (onto c a b).holds A ρ ↔ Onto A.mem (c.eval A ρ) (a.eval A ρ) (b.eval A ρ) := by
  simp only [onto, Onto, holds, Term.eval_up, holds_kpair, holds_entry, holds_rangeOn, holds_singleOn] <;> rfl

def core : Sentence F :=
  conj (all (all (imp (all (iff (mem v0 v2) (mem v0 v1))) (eq v1 v0))))
  (conj (ex (empty v0))
  (conj (all (all (ex (pair v0 v2 v1))))
  (conj (all (ex (union v0 v1)))
  (conj (all (ex (power v0 v1)))
  (conj (ex (inductiveSet v0))
    (all (imp (ex (mem v0 v1)) (ex (minimal v0 v1)))))))))

theorem holds_core (τ : Val M 0) : core.holds A τ ↔ Core A.mem := by
  simp only [core, holds, holds_empty, holds_pair, holds_union, holds_power, holds_inductiveSet,
    holds_minimal]
  constructor
  · rintro ⟨a,b,c,d,e,f,g⟩
    exact ⟨a,b,c,d,e,f,g⟩
  · intro h
    exact ⟨h.ext, h.empty, h.pair, h.union, h.power, h.infinity, h.foundation⟩
end Q

#print axioms Q.holds_core
#print axioms Q.holds_onto
#check Core
end RJ
