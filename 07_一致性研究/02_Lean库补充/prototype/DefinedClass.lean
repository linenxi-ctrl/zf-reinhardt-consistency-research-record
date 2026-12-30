import OmegaOrbit
/- 同一论域上，以二元公式定义新的函数符号。用于 U 到 j、j 到 U 两个方向。 -/
set_option autoImplicit false
namespace RJ
open Q
universe u
variable {M : Type u} {A B : SetStructure M} {n m : Nat}

def expand (r : Rel M) (f : M → M) : SetStructure M := ⟨r,fun _ => f⟩

structure DefinesOp (A B : SetStructure M) (q : Formula Unit 2) : Prop where
  same : A.mem = B.mem
  value : ∀ x y, q.holds A (push y (push x Fin.elim0)) ↔ B.j x = y

def Q.applyDef (q : Formula Unit 2) (x y : Term Unit n) : Formula Unit n :=
  q.subst id (push y (push x Fin.elim0))

def Term.byDef (q : Formula Unit 2) {m : Nat}
    (ts : Fin n → Term Unit m) (y : Term Unit m) : Term Unit n → Formula Unit m
  | .var i => .eq (ts i) y
  | .app _ t => .ex (.conj (byDef q (fun i => (ts i).up) v0 t) (applyDef q v0 y.up))

def Formula.byDef (q : Formula Unit 2) {n m : Nat}
    (ts : Fin n → Term Unit m) : Formula Unit n → Formula Unit m
  | .bot => .bot
  | .eq t s => .ex (.conj (Term.byDef q (fun i => (ts i).up) v0 t)
      (Term.byDef q (fun i => (ts i).up) v0 s))
  | .mem t s => .ex (.ex (.conj (Term.byDef q (fun i => (ts i).up.up) v1 t)
      (.conj (Term.byDef q (fun i => (ts i).up.up) v0 s) (.mem v1 v0))))
  | .conj p u => .conj (byDef q ts p) (byDef q ts u)
  | .disj p u => .disj (byDef q ts p) (byDef q ts u)
  | .imp p u => .imp (byDef q ts p) (byDef q ts u)
  | .iff p u => .iff (byDef q ts p) (byDef q ts u)
  | .all p => .all (byDef q (liftSub ts) p)
  | .ex p => .ex (byDef q (liftSub ts) p)

variable {q : Formula Unit 2} (d : DefinesOp A B q)
namespace DefinesOp
include d

theorem apply (x y : Term Unit m) (ρ : Val M m) :
    (applyDef q x y).holds A ρ ↔ B.j (x.eval A ρ) = y.eval A ρ := by
  simp only [applyDef,holds_plug,val_push,val_nil]
  exact d.value _ _

theorem term (t : Term Unit n) (ts : Fin n → Term Unit m) (y : Term Unit m)
    (ρ : Val M m) :
    (Term.byDef q ts y t).holds A ρ ↔ t.eval B (values A ρ ts) = y.eval A ρ := by
  induction t generalizing m with
  | var i => rfl
  | app f t ih =>
    cases f
    simp only [Term.byDef,Formula.holds,apply d,Term.eval_up]
    let a := t.eval B (values A ρ ts)
    have val (x : M) : values A (push x ρ) (fun i => (ts i).up) = values A ρ ts :=
      funext fun _ => Term.eval_up _ _ _ _
    have step (x : M) :
        (Term.byDef q (fun i => (ts i).up) v0 t).holds A (push x ρ) ↔ a = x := by
      rw [ih,val]
      rfl
    constructor
    · rintro ⟨x,h,e⟩
      have eq := (step x).mp h
      subst x
      exact e
    · exact fun e => ⟨a,(step a).mpr rfl,e⟩

theorem formula (p : Formula Unit n) (ts : Fin n → Term Unit m) (ρ : Val M m) :
    (Formula.byDef q ts p).holds A ρ ↔ p.holds B (values A ρ ts) := by
  induction p generalizing m with
  | bot => rfl
  | eq t s =>
    have val (x : M) : values A (push x ρ) (fun i => (ts i).up) = values A ρ ts :=
      funext fun _ => Term.eval_up _ _ _ _
    simp only [Formula.byDef,Formula.holds,term d,val]
    exact ⟨fun ⟨_,h,k⟩ => h.trans k.symm,fun e => ⟨_,rfl,e.symm⟩⟩
  | mem t s =>
    have val (x y : M) :
        values A (push y (push x ρ)) (fun i => (ts i).up.up) = values A ρ ts := by
      funext i
      unfold values
      simp only [Term.eval_up]
    simp only [Formula.byDef,Formula.holds,term d,val]
    change (∃ x y, t.eval B (values A ρ ts) = x ∧ s.eval B (values A ρ ts) = y ∧
      A.mem x y) ↔ _
    rw [d.same]
    exact ⟨fun ⟨_,_,e,f,h⟩ => e.symm ▸ f.symm ▸ h,fun h => ⟨_,_,rfl,rfl,h⟩⟩
  | conj p u ih jh | disj p u ih jh | imp p u ih jh | iff p u ih jh =>
    simp only [Formula.byDef,Formula.holds,ih,jh]
  | all p ih =>
    apply forall_congr'
    intro x
    rw [ih]
    exact congrArg (fun v => p.holds B v) (eval_liftSub A ts x ρ) |>.to_iff
  | ex p ih =>
    apply exists_congr
    intro x
    rw [ih]
    exact congrArg (fun v => p.holds B v) (eval_liftSub A ts x ρ) |>.to_iff

theorem holds (p : Formula Unit n) (ρ : Val M n) :
    (Formula.byDef q Term.var p).holds A ρ ↔ p.holds B ρ :=
  d.formula p Term.var ρ

theorem expansion (z : ZFExpansion A) : ZFExpansion B := by
  refine ⟨d.same ▸ z.core,?_,?_⟩
  · intro n p ρ a
    have h := z.sep (Formula.byDef q Term.var p) ρ a
    simp only [d.holds,d.same] at h
    exact h
  · intro n p ρ a
    have h := z.rep (Formula.byDef q Term.var p) ρ a
    simp only [d.holds,d.same] at h
    exact h

#print axioms term
#print axioms formula
#print axioms holds
#print axioms expansion
end DefinesOp
end RJ

