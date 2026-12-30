import FineMeasure
/- 给标准有限个参数同时做收集和正规对角交。固定参数在赋值栈的末尾。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {F : Type} {n m : Nat} {D : M}

def InSet (r : Rel M) (D : M) (τ : Val M n) := ∀ i, r (τ i) D

def join (ρ : Val M m) : {n : Nat} → Val M n → Val M (m+n)
  | 0, _ => ρ
  | _+1, τ => push (τ 0) (join ρ (τ ∘ Fin.succ))

theorem push_eta (τ : Val M (n+1)) : push (τ 0) (τ ∘ Fin.succ) = τ := by
  funext i
  cases i using Fin.cases <;> rfl

theorem in_push {x : M} {τ : Val M n} :
    InSet r D (push x τ) ↔ r x D ∧ InSet r D τ := by
  constructor
  · exact fun h => ⟨h 0,fun i => h i.succ⟩
  · rintro ⟨hx,h⟩ i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => exact h i

@[simp] theorem join_push (ρ : Val M m) (x : M) (τ : Val M n) :
    join ρ (push x τ) = push x (join ρ τ) := rfl

theorem InSet.mono {τ : Val M n} {E : M} (h : InSet r D τ) (de : Sub r D E) : InSet r E τ :=
  fun i => de _ (h i)

theorem InSet.pair {τ : Val M n} {E : M} (h : InSet r D τ) (k : InSet r E τ)
    {K : M} (e : Meet r K D E) : InSet r K τ :=
  fun i => (e _).mpr ⟨h i,k i⟩

theorem InSet.push {τ : Val M n} {x : M} (h : InSet r D τ) (hx : r x D) :
    InSet r D (RJ.push x τ) := in_push.mpr ⟨hx,h⟩

theorem tuple_cover (z : ZFBase r) (τ : Val M n) :
    ∃ D, InSet r D τ := by
  induction n with
  | zero => exact ⟨z.core.empty.choose,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨E,he⟩ := ih (τ ∘ Fin.succ)
    obtain ⟨p,hp⟩ := z.core.pair E (τ 0)
    obtain ⟨D,hd,tr⟩ := z.transitive_cover p
    have hE := tr p hd E ((hp E).mpr (.inl rfl))
    have h0 := tr p hd (τ 0) ((hp _).mpr (.inr rfl))
    refine ⟨D,?_⟩
    exact push_eta τ ▸ (he.mono (tr _ hE)).push h0

namespace Q
def skip (F : Type) (m : Nat) : (n : Nat) → Fin (m+n) → Term F (m+1+n)
  | 0 => fun i => .var i.succ
  | k+1 => liftSub (skip F m k)

def behind (t : Term F m) : (n : Nat) → Term F (m+n)
  | 0 => t
  | k+1 => (behind t k).up

variable (A : Structure F M)
@[simp] theorem eval_skip (ρ : Val M m) (τ : Val M n) (x : M) :
    values A (join (push x ρ) τ) (skip F m n) = join ρ τ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← push_eta τ,join_push,join_push,skip]
    change (fun i => (liftSub _ i).eval A _) = _
    rw [eval_liftSub]
    exact congrArg (push (τ 0)) (ih _)

@[simp] theorem eval_behind (ρ : Val M m) (τ : Val M n) (t : Term F m) :
    (behind t n).eval A (join ρ τ) = t.eval A ρ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← push_eta τ,join_push,behind,Term.eval_up]
    exact ih _

theorem values_up (ts : Fin n → Term F m) (ρ : Val M m) (x : M) :
    values A (push x ρ) (fun i => (ts i).up) = values A ρ ts := by
  funext i
  exact Term.eval_up _ _ _ _

@[simp] theorem values_lift (ts : Fin n → Term F m) (ρ : Val M m) (x : M) :
    values A (push x ρ) (liftSub ts) = push x (values A ρ ts) :=
  eval_liftSub _ _ _ _
end Q

#print axioms in_push
#print axioms tuple_cover
#print axioms Q.eval_skip
#print axioms Q.eval_behind
end RJ.UF

