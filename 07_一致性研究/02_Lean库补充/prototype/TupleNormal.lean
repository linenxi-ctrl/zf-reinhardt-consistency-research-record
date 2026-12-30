import TupleCollection
import NormalValue
/- 对每个固定标准元数从一元正规性取得对角交。
   细性逐参数得到见证事件，未假设模型中存在统一的见证函数。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {F : Type} {A : Structure F M} {n m : Nat} {X d E : M}

namespace Q
open Formula
def diagFirst (p : Formula F (n+2)) : Formula F (n+1) :=
  all (imp (mem v0 v1) (p.subst id (push v1 (push v0 (pars n 2)))))

theorem holds_diagFirst (B : Structure F M) (p : Formula F (n+2))
    (ρ : Val M n) (H : M) :
    (diagFirst p).holds B (push H ρ) ↔
      ∀ x, B.mem x H → p.holds B (push H (push x ρ)) := by
  simp only [diagFirst,holds,holds_plug,val_push]
  rfl

def witnessEvent (p : Formula F (n+1)) : Formula F (1+n+1) :=
  let p' := p.subst id (liftSub fun i => (front F 1 n i).up)
  let bound := mem v0 (behind v0 n).up.up
  imp (ex (conj bound p')) (ex (conj (mem v0 v1) (conj bound p')))

theorem holds_witnessEvent (B : Structure F M) (p : Formula F (n+1))
    (τ : Val M n) (E H : M) :
    (witnessEvent p).holds B (push H (join (push E Fin.elim0) τ)) ↔
      ((∃ y, B.mem y E ∧ p.holds B (push y τ)) →
        ∃ y, B.mem y H ∧ B.mem y E ∧ p.holds B (push y τ)) := by
  simp only [witnessEvent,holds,holds_plug,values_lift,values_up,eval_front,Term.eval_up,eval_behind]
  rfl
end Q

theorem Measure.diag_tuple (q : Measure A.mem X d) (z : ZFExpansion A)
    (p : Formula F (m+n+1)) (ρ : Val M m)
    (h : ∀ τ : Val M n, InSet A.mem X τ →
      Large A.mem d (fun H => p.holds A (push H (join ρ τ)))) :
    Large A.mem d (fun H => ∀ τ : Val M n, InSet A.mem H τ →
      p.holds A (push H (join ρ τ))) := by
  induction n with
  | zero =>
    have base := h Fin.elim0 (fun i => Fin.elim0 i)
    exact base.mono (fun _ hh _ _ => hh)
  | succ n ih =>
    have outer (τ : Val M n) (ht : InSet A.mem X τ) :
        Large A.mem d (fun H => (Q.diagFirst p).holds A (push H (join ρ τ))) := by
      have aux : Large A.mem d (fun H => ∀ x, A.mem x H →
          p.holds A (push H (push x (join ρ τ)))) :=
        q.diag z p (join ρ τ) (fun _ _ => Iff.rfl)
          (fun x hx => h (push x τ) (ht.push hx))
      exact aux.mono fun _ a => (Q.holds_diagFirst _ _ _ _).mpr a
    refine (ih (Q.diagFirst p) outer).mono ?_
    intro H hH τ ht
    exact (Q.holds_diagFirst A p _ H).mp
      (hH (τ ∘ Fin.succ) (fun i => ht i.succ)) (τ 0) (ht 0)

def ClosedWitness (A : Structure F M) (p : Formula F (n+1)) (E H : M) :=
  ∀ τ : Val M n, InSet A.mem H τ →
    (∃ y, A.mem y E ∧ p.holds A (push y τ)) →
      ∃ y, A.mem y H ∧ A.mem y E ∧ p.holds A (push y τ)

theorem Measure.witnesses (q : Measure A.mem X d) (z : ZFExpansion A)
    (p : Formula F (n+1)) (sub : Sub A.mem E X) :
    Large A.mem d (ClosedWitness A p E) := by
  let ρ := push E Fin.elim0
  have point (τ : Val M n) (_ht : InSet A.mem X τ) :
      Large A.mem d (fun H => (Q.witnessEvent p).holds A (push H (join ρ τ))) := by
    rcases Classical.em (∃ y, A.mem y E ∧ p.holds A (push y τ)) with ⟨y,hy,py⟩ | no
    · exact (q.fine y (sub y hy)).mono fun H h =>
        (Q.holds_witnessEvent A p τ E H).mpr (fun _ => ⟨y,h,hy,py⟩)
    · exact q.always fun H _ => (Q.holds_witnessEvent A p τ E H).mpr (fun ex => (no ex).elim)
  exact (q.diag_tuple (n := n) z (Q.witnessEvent p) ρ point).mono
    (fun H h τ ht => (Q.holds_witnessEvent _ _ _ _ _).mp (h τ ht))

#print axioms Q.holds_diagFirst
#print axioms Q.holds_witnessEvent
#print axioms Measure.diag_tuple
#print axioms Measure.witnesses
end RJ.UF

