/- 一元函数符号族 F、二元成员关系和逻辑等号。有限上下文直接排除未绑定变量。 -/
set_option autoImplicit false
namespace RJ
universe u

abbrev Val (M : Type u) (n : Nat) := Fin n → M
def push {M : Type u} {n : Nat} (x : M) (ρ : Val M n) : Val M (n+1) := Fin.cases x ρ
@[simp] theorem push_zero {M : Type u} {n : Nat} (x : M) (ρ : Val M n) :
    push x ρ 0 = x := rfl
@[simp] theorem push_succ {M : Type u} {n : Nat} (x : M) (ρ : Val M n) (i : Fin n) :
    push x ρ i.succ = ρ i := rfl

theorem push_map {M N : Type u} {n : Nat} (f : M → N) (x : M) (ρ : Val M n) :
    f ∘ push x ρ = push (f x) (f ∘ ρ) := by
  funext i
  exact Fin.cases (motive := fun i => (f ∘ push x ρ) i = push (f x) (f ∘ ρ) i)
    rfl (fun _ => rfl) i

inductive Term (F : Type) (n : Nat) where
  | var (i : Fin n)
  | app (f : F) (t : Term F n)

inductive Formula (F : Type) : Nat → Type where
  | bot {n} : Formula F n
  | eq {n} : Term F n → Term F n → Formula F n
  | mem {n} : Term F n → Term F n → Formula F n
  | conj {n} : Formula F n → Formula F n → Formula F n
  | disj {n} : Formula F n → Formula F n → Formula F n
  | imp {n} : Formula F n → Formula F n → Formula F n
  | iff {n} : Formula F n → Formula F n → Formula F n
  | all {n} : Formula F (n+1) → Formula F n
  | ex {n} : Formula F (n+1) → Formula F n

abbrev Sentence (F : Type) := Formula F 0
abbrev Theory (F : Type) := Sentence F → Prop
abbrev Rel (M : Type u) := M → M → Prop
structure Structure (F : Type) (M : Type u) where
  mem : Rel M
  op : F → M → M

abbrev SetStructure (M : Type u) := Structure Unit M
abbrev pureStruct {M : Type u} (r : Rel M) : Structure Empty M := ⟨r, Empty.elim⟩

variable {F G : Type} {M : Type u} {n m : Nat}

def Structure.j (A : SetStructure M) : M → M := A.op ()

def Term.eval (A : Structure F M) (ρ : Val M n) : Term F n → M
  | .var i => ρ i
  | .app f t => A.op f (eval A ρ t)

def Formula.holds (A : Structure F M) {n : Nat} (ρ : Val M n) : Formula F n → Prop
  | .bot => False
  | .eq t s => t.eval A ρ = s.eval A ρ
  | .mem t s => A.mem (t.eval A ρ) (s.eval A ρ)
  | .conj p q => holds A ρ p ∧ holds A ρ q
  | .disj p q => holds A ρ p ∨ holds A ρ q
  | .imp p q => holds A ρ p → holds A ρ q
  | .iff p q => holds A ρ p ↔ holds A ρ q
  | .all p => ∀ x, holds A (push x ρ) p
  | .ex p => ∃ x, holds A (push x ρ) p

def Structure.models (A : Structure F M) (T : Theory F) : Prop :=
  Nonempty M ∧ ∀ σ, T σ → ∀ ρ : Val M 0, σ.holds A ρ

def Formula.close : {n : Nat} → Formula F n → Sentence F
  | 0, p => p
  | _+1, p => close (.all p)

theorem Formula.holds_close (A : Structure F M) (p : Formula F n) (τ : Val M 0) :
    p.close.holds A τ ↔ ∀ ρ, p.holds A ρ := by
  induction n with
  | zero =>
    have h : ∀ ρ : Val M 0, ρ = τ := fun _ => funext (fun i => Fin.elim0 i)
    exact ⟨fun hp ρ => h ρ ▸ hp, fun hp => hp τ⟩
  | succ n ih =>
    rw [close, ih]
    constructor
    · intro h ρ
      have e : push (ρ 0) (ρ ∘ Fin.succ) = ρ := by
        funext i
        cases i using Fin.cases <;> rfl
      have v : p.holds A (push (ρ 0) (ρ ∘ Fin.succ)) := h (ρ ∘ Fin.succ) (ρ 0)
      exact e ▸ v
    · exact fun h _ _ => h _

def Elementary (r : Rel M) (e : M → M) : Prop :=
  ∀ {n} (p : Formula Empty n) (ρ : Val M n),
    p.holds (pureStruct r) (e ∘ ρ) ↔ p.holds (pureStruct r) ρ

structure Embedding (r : Rel M) (e : M → M) : Prop where
  injective : Function.Injective e
  map_mem : ∀ x y, r (e x) (e y) ↔ r x y

theorem Elementary.embedding {r : Rel M} {e : M → M} (h : Elementary r e) :
    Embedding r e := by
  let ρ (x y : M) : Val M 2 := push x (push y Fin.elim0)
  constructor
  · intro x y
    exact (h (.eq (.var 0) (.var 1)) (ρ x y)).mp
  · intro x y
    exact h (.mem (.var 0) (.var 1)) (ρ x y)

/- 代入一次完成符号翻译与参数替换。量词处显式提升，绝不替换新绑定的 0。 -/
def Term.rename (r : Fin n → Fin m) : Term F n → Term F m
  | .var i => .var (r i)
  | .app f t => .app f (rename r t)

abbrev Term.up (t : Term F n) : Term F (n+1) := t.rename Fin.succ

def Term.subst (f : F → G) (s : Fin n → Term G m) : Term F n → Term G m
  | .var i => s i
  | .app a t => .app (f a) (subst f s t)

def liftSub (s : Fin n → Term G m) : Fin (n+1) → Term G (m+1) :=
  push (.var 0) (fun i => (s i).up)

def Formula.subst (f : F → G) {n m : Nat} (s : Fin n → Term G m) : Formula F n → Formula G m
  | .bot => .bot
  | .eq t u => .eq (t.subst f s) (u.subst f s)
  | .mem t u => .mem (t.subst f s) (u.subst f s)
  | .conj p q => .conj (subst f s p) (subst f s q)
  | .disj p q => .disj (subst f s p) (subst f s q)
  | .imp p q => .imp (subst f s p) (subst f s q)
  | .iff p q => .iff (subst f s p) (subst f s q)
  | .all p => .all (subst f (liftSub s) p)
  | .ex p => .ex (subst f (liftSub s) p)

def Structure.reduct (A : Structure G M) (f : F → G) : Structure F M :=
  ⟨A.mem, A.op ∘ f⟩

@[simp] theorem Term.eval_rename (t : Term F n) (r : Fin n → Fin m) (A : Structure F M)
    (ρ : Val M m) : (t.rename r).eval A ρ = t.eval A (ρ ∘ r) := by
  induction t <;> simp [eval, rename, *]

@[simp] theorem Term.eval_up (t : Term F n) (A : Structure F M) (x : M) (ρ : Val M n) :
    t.up.eval A (push x ρ) = t.eval A ρ := by
  rw [up, eval_rename]
  rfl

theorem Term.eval_subst (t : Term F n) (A : Structure G M) (f : F → G)
    (s : Fin n → Term G m) (ρ : Val M m) :
    (t.subst f s).eval A ρ = t.eval (A.reduct f) (fun i => (s i).eval A ρ) := by
  induction t <;> simp [subst, eval, Structure.reduct, *]

theorem eval_liftSub (A : Structure G M) (s : Fin n → Term G m) (x : M) (ρ : Val M m) :
    (fun i => (liftSub s i).eval A (push x ρ)) =
      push x (fun i => (s i).eval A ρ) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact Term.eval_up (s i) A x ρ

theorem Formula.holds_subst (p : Formula F n) (A : Structure G M) (f : F → G)
    (s : Fin n → Term G m) (ρ : Val M m) :
    (p.subst f s).holds A ρ ↔ p.holds (A.reduct f) (fun i => (s i).eval A ρ) := by
  induction p generalizing m <;>
    simp only [subst, holds, Term.eval_subst, eval_liftSub, *] <;> rfl

theorem Formula.holds_inst (p : Formula F n) (A : Structure F M)
    (s : Fin n → Term F m) (ρ : Val M m) :
    (p.subst id s).holds A ρ ↔ p.holds A (fun i => (s i).eval A ρ) :=
  holds_subst p A id s ρ

#print axioms Formula.holds_close
#print axioms Formula.holds_subst
#print axioms Elementary.embedding
#check Structure.models
end RJ
