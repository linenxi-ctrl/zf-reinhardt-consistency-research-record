import JCritical
/- 分离与替代保留任意有限个参数。替代公式上下文的顺序为 y、x、其余参数。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {F G : Type} {M : Type u} {n m : Nat}

def Separates (r : Rel M) (a : M) (P : M → Prop) :=
  ∃ b, ∀ x, r x b ↔ r x a ∧ P x
def Functional (r : Rel M) (a : M) (P : Rel M) :=
  ∀ x, r x a → ∃ y, P x y ∧ ∀ z, P x z → z = y
def ImageSet (r : Rel M) (a b : M) (P : Rel M) :=
  ∀ y, r y b ↔ ∃ x, r x a ∧ P x y
def Replaces (r : Rel M) (a : M) (P : Rel M) :=
  Functional r a P → ∃ b, ImageSet r a b P
def Separation (A : Structure F M) :=
  ∀ {n} (p : Formula F (n+1)) (ρ : Val M n) (a : M),
    Separates A.mem a (fun x => p.holds A (push x ρ))
def Replacement (A : Structure F M) :=
  ∀ {n} (p : Formula F (n+2)) (ρ : Val M n) (a : M),
    Replaces A.mem a (fun x y => p.holds A (push y (push x ρ)))

namespace Q
open Formula

def pars (n : Nat) : (k : Nat) → Fin n → Term F (n+k)
  | 0 => Term.var
  | k+1 => fun i => (pars n k i).up

def values (A : Structure F M) (ρ : Val M m) (t : Fin n → Term F m) : Val M n :=
  fun i => (t i).eval A ρ

@[simp] theorem val_push (A : Structure F M) (ρ : Val M m) (t : Term F m)
    (s : Fin n → Term F m) :
    values A ρ (push t s) = push (t.eval A ρ) (values A ρ s) := by
  funext i
  cases i using Fin.cases <;> rfl

@[simp] theorem val_pars_succ (A : Structure F M) (k : Nat)
    (ρ : Val M (n+k)) (x : M) :
    values A (push x ρ) (pars n (k+1)) = values A ρ (pars n k) := by
  funext i
  exact Term.eval_up _ _ _ _

@[simp] theorem val_pars_zero (A : Structure F M) (ρ : Val M n) :
    values A ρ (pars n 0) = ρ := rfl

theorem holds_plug (p : Formula F n) (A : Structure F M)
    (ρ : Val M m) (s : Fin n → Term F m) :
    (p.subst id s).holds A ρ ↔ p.holds A (values A ρ s) :=
  p.holds_inst A s ρ

def sepOpen (p : Formula F (n+1)) : Formula F n :=
  all (ex (all (iff (mem v0 v1) (conj (mem v0 v2)
    (p.subst id (push v0 (pars n 3)))))))

def repOpen (p : Formula F (n+2)) : Formula F n :=
  all (imp
    (all (imp (mem v0 v1) (ex (conj
      (p.subst id (push v0 (push v1 (pars n 3))))
      (all (imp (p.subst id (push v0 (push v2 (pars n 4)))) (eq v0 v1)))))))
    (ex (all (iff (mem v0 v1)
      (ex (conj (mem v0 v3) (p.subst id (push v1 (push v0 (pars n 4))))))))))

def sep (p : Formula F (n+1)) : Sentence F := (sepOpen p).close
def rep (p : Formula F (n+2)) : Sentence F := (repOpen p).close

theorem holds_sepOpen (A : Structure F M) (p : Formula F (n+1)) (ρ : Val M n) :
    (sepOpen p).holds A ρ ↔ ∀ a, Separates A.mem a (fun x => p.holds A (push x ρ)) := by
  simp only [sepOpen, holds, holds_plug, val_push]
  rfl

theorem holds_repOpen (A : Structure F M) (p : Formula F (n+2)) (ρ : Val M n) :
    (repOpen p).holds A ρ ↔
      ∀ a, Replaces A.mem a (fun x y => p.holds A (push y (push x ρ))) := by
  simp only [repOpen, holds, holds_plug, val_push]
  rfl

theorem holds_sep (A : Structure F M) (p : Formula F (n+1)) (τ : Val M 0) :
    (sep p).holds A τ ↔ ∀ (ρ : Val M n) a,
      Separates A.mem a (fun x => p.holds A (push x ρ)) := by
  simp only [sep, holds_close, holds_sepOpen]

theorem holds_rep (A : Structure F M) (p : Formula F (n+2)) (τ : Val M 0) :
    (rep p).holds A τ ↔ ∀ (ρ : Val M n) a,
      Replaces A.mem a (fun x y => p.holds A (push y (push x ρ))) := by
  simp only [rep, holds_close, holds_repOpen]

theorem reduct_empty (A : Structure F M) : A.reduct Empty.elim = pureStruct A.mem := by
  unfold Structure.reduct pureStruct
  have h : A.op ∘ (Empty.elim : Empty → F) = (Empty.elim : Empty → M → M) :=
    funext (fun i => nomatch i)
  rw [h]

def elem (f : F) (p : Formula Empty n) : Sentence F :=
  (iff (p.subst Empty.elim (fun i => .app f (.var i)))
       (p.subst Empty.elim Term.var)).close

theorem holds_elem (A : Structure F M) (f : F) (p : Formula Empty n) (τ : Val M 0) :
    (elem f p).holds A τ ↔ ∀ ρ : Val M n,
      p.holds (pureStruct A.mem) (A.op f ∘ ρ) ↔ p.holds (pureStruct A.mem) ρ := by
  simp only [elem, holds_close, holds, holds_subst, reduct_empty]
  rfl

def moved (f : F) : Sentence F := ex (imp (eq (.app f v0) v0) bot)
def critAt (f : F) (κ : Term F n) : Formula F n :=
  conj (ord κ) (conj (all (imp (mem v0 κ.up) (eq (.app f v0) v0))) (mem κ (.app f κ)))
def crit (f : F) : Sentence F := ex (critAt f v0)

theorem holds_moved (A : Structure F M) (f : F) (τ : Val M 0) :
    (moved f).holds A τ ↔ ∃ x, A.op f x ≠ x := Iff.rfl

theorem holds_critAt (A : Structure F M) (f : F) (κ : Term F n) (ρ : Val M n) :
    (critAt f κ).holds A ρ ↔
      Ord A.mem (κ.eval A ρ) ∧ FixesBelow A.mem (A.op f) (κ.eval A ρ) ∧
        A.mem (κ.eval A ρ) (A.op f (κ.eval A ρ)) := by
  simp only [critAt, holds, holds_ord, Term.eval_up]
  rfl

theorem holds_crit (A : Structure F M) (f : F) (τ : Val M 0) :
    (crit f).holds A τ ↔ CriticalWitness A.mem (A.op f) := by
  simp only [crit, holds, holds_critAt]
  rfl

end Q

#print axioms Q.holds_sep
#print axioms Q.holds_rep
#print axioms Q.holds_elem
#print axioms Q.holds_crit
end RJ
