import TupleScope
/- 谓词的参数是任意标准有限元组。逐坐标收集集合界，未作见证函数选择。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {F : Type} {A : Structure F M} {n m : Nat}

namespace Q
open Formula
def front (F : Type) (m : Nat) : (n : Nat) → Fin n → Term F (m+n)
  | 0 => Fin.elim0
  | k+1 => liftSub (front F m k)

@[simp] theorem eval_front (B : Structure F M) (ρ : Val M m) (τ : Val M n) :
    values B (join ρ τ) (front F m n) = τ := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [← push_eta τ,join_push,front,values_lift,ih]

/- p 的栈为 y, x, τ, ρ。结果栈为 B, τ, D, ρ。 -/
def collectFirst (m n : Nat) (p : Formula F (m+n+2)) : Formula F (m+1+n+1) :=
  let p' := p.subst id (liftSub (liftSub (fun i => (skip F m n i).up)))
  all (imp (mem v0 (behind v0 n).up.up)
    (imp (ex p') (ex (conj (mem v0 v2) p'))))

theorem holds_collectFirst (B : Structure F M) (p : Formula F (m+n+2))
    (ρ : Val M m) (τ : Val M n) (D b : M) :
    (collectFirst m n p).holds B (push b (join (push D ρ) τ)) ↔
      ∀ x, B.mem x D → (∃ y, p.holds B (push y (push x (join ρ τ)))) →
        ∃ y, B.mem y b ∧ p.holds B (push y (push x (join ρ τ))) := by
  simp only [collectFirst,holds,holds_plug,values_lift,values_up,eval_skip,Term.eval_up,eval_behind]
  rfl
end Q

theorem collect_tuple (z : ZFExpansion A) (p : Formula F (m+n+1)) (ρ : Val M m)
    (D : M) :
    ∃ b, ∀ τ : Val M n, InSet A.mem D τ →
      (∃ y, p.holds A (push y (join ρ τ))) →
        ∃ y, A.mem y b ∧ p.holds A (push y (join ρ τ)) := by
  induction n generalizing m with
  | zero =>
    rcases Classical.em (∃ y, p.holds A (push y ρ)) with ⟨y,hy⟩ | no
    · obtain ⟨b,hb⟩ := z.core.pair y y
      exact ⟨b,fun _ _ _ => ⟨y,(hb _).mpr (.inl rfl),hy⟩⟩
    · exact ⟨D,fun _ _ ex => (no ex).elim⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih (Q.collectFirst m n p) (push D ρ)
    obtain ⟨C,hC⟩ := z.core.union b
    refine ⟨C,?_⟩
    intro τ hτ ex
    have d : InSet A.mem D (τ ∘ Fin.succ) := fun i => hτ i.succ
    obtain ⟨B,bound⟩ := z.collection p (join ρ (τ ∘ Fin.succ)) D
    obtain ⟨b',h',bd⟩ := hb _ d ⟨B,(Q.holds_collectFirst A p ρ _ D B).mpr bound⟩
    obtain ⟨y,hy,py⟩ := (Q.holds_collectFirst A p ρ _ D b').mp bd (τ 0) (hτ 0) ex
    exact ⟨y,(hC y).mpr ⟨b',h',hy⟩,py⟩

theorem uniform_witness (z : ZFExpansion A) (p : Formula F (n+1)) (D : M) :
    ∃ b, ∀ τ : Val M n, InSet A.mem D τ →
      (∃ y, p.holds A (push y τ)) → ∃ y, A.mem y b ∧ p.holds A (push y τ) := by
  let q := p.subst id (liftSub (Q.front F 0 n))
  obtain ⟨b,hb⟩ := collect_tuple (n := n) z q Fin.elim0 D
  simp only [q,holds_plug,Q.values_lift,Q.eval_front] at hb
  exact ⟨b,hb⟩

#print axioms Q.eval_front
#print axioms Q.holds_collectFirst
#print axioms collect_tuple
#print axioms uniform_witness
end RJ.UF

