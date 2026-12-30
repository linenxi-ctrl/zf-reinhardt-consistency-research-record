import ReflectionCut
/- 统一表达任意指定元数的全部参数测试。由一张高层集合图解释两层操作。 -/
set_option autoImplicit false
namespace RJ.Reflection
open RJ.Q RJ.UF RJ.UF.Q Formula
universe u
variable {M : Type u} {F : Type} {m n : Nat} {r : Rel M} {D E G : M}

def allOver (d : Term F m) : (n : Nat) → Formula F (m+n) → Formula F m
  | 0, p => p
  | k+1, p => allOver d k (all (imp (mem v0 (behind d k).up) p))

theorem holds_allOver (A : Structure F M) (d : Term F m) (p : Formula F (m+n)) (ρ : Val M m) :
    (allOver d n p).holds A ρ ↔ ∀ τ : Val M n, InSet A.mem (d.eval A ρ) τ →
      p.holds A (join ρ τ) := by
  induction n with
  | zero =>
    exact ⟨fun h _ _ => h,fun h => h Fin.elim0 (fun i => Fin.elim0 i)⟩
  | succ k ih =>
    rw [allOver,ih]
    simp only [holds,Term.eval_up,eval_behind]
    constructor
    · intro h τ ht
      exact h (τ ∘ Fin.succ) (fun i => ht i.succ) (τ 0) (ht 0)
    · intro h τ ht x hx
      exact h (push x τ) (ht.push hx)

def agreeOn (d b g : Term Empty m) (p : Formula Unit n) : Formula Empty m :=
  let test (u : Term Empty m) :=
    Formula.eraseOp (behind u n) (behind u n) (behind g n) (front Empty m n) p
  allOver d n (iff (test b) (test d))

def inclusion (de : Sub r D E) (x : Inside r D) : Inside r E := ⟨x.val,de _ x.property⟩

variable {f : Inside r D → Inside r D} {h : Inside r E → Inside r E}

theorem eval_test (cf : Represents r D G f) (p : Formula Unit n) (d g : Term Empty m)
    (ρ : Val M m) (hd : d.eval (pureStruct r) ρ = D) (hg : g.eval (pureStruct r) ρ = G)
    (τ : Val M n) (η : Val (Inside r D) n) (eq : ∀ i, τ i = (η i).val) :
    (Formula.eraseOp (behind d n) (behind d n) (behind g n) (front Empty m n) p).holds
      (pureStruct r) (join ρ τ) ↔ p.holds (func r D f) η := by
  apply Formula.erase_spec cf.code (fun _ u => u) p _ _ _ _ _ _
    ((eval_behind _ _ _ _).trans hd) ((eval_behind _ _ _ _).trans hd)
    ((eval_behind _ _ _ _).trans hg)
  intro i
  exact (congrFun (eval_front (pureStruct r) ρ τ) i).trans (eq i)

theorem holds_agreeOn (cf : Represents r D G f) (ch : Represents r E G h)
    (de : Sub r D E) (p : Formula Unit n) (d b g : Term Empty m) (ρ : Val M m)
    (hd : d.eval (pureStruct r) ρ = D) (hb : b.eval (pureStruct r) ρ = E)
    (hg : g.eval (pureStruct r) ρ = G) :
    (agreeOn d b g p).holds (pureStruct r) ρ ↔
      ∀ η : Val (Inside r D) n, p.holds (func r E h) (inclusion de ∘ η) ↔
        p.holds (func r D f) η := by
  rw [agreeOn,holds_allOver,hd]
  simp only [holds]
  constructor
  · intro a η
    let τ := Subtype.val ∘ η
    exact (eval_test ch p b g ρ hb hg τ (inclusion de ∘ η) (fun _ => rfl)).symm.trans
      ((a τ (fun i => (η i).property)).trans (eval_test cf p d g ρ hd hg τ η (fun _ => rfl)))
  · intro a τ ht
    let η : Val (Inside r D) n := fun i => ⟨τ i,ht i⟩
    exact (eval_test ch p b g ρ hb hg τ (inclusion de ∘ η) (fun _ => rfl)).trans
      ((a η).trans (eval_test cf p d g ρ hd hg τ η (fun _ => rfl)).symm)

#print axioms holds_allOver
#print axioms eval_test
#print axioms holds_agreeOn
end RJ.Reflection
