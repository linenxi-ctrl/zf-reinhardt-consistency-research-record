import OrderCollapse
/- 支撑含整个内部 ω 时，用细性、继承后继的对角交和内部归纳取得可数交。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {F : Type} {A : Structure F M} {n : Nat}
  {w X m : M}

theorem Measure.contains_omega (q : Measure r X m) (z : ZFBase r)
    (o : Omega r w) (sub : Sub r w X) :
    Large r m (fun H => Sub r w H) := by
  let p : Formula Empty 3 := .imp (.mem v1 v2) (.all (.imp (succ v0 v2) (.mem v0 v1)))
  have d : Large r m (fun H => ∀ x, r x H → r x w → ∀ y, Succ r y x → r y H) := by
    refine q.diag z.expansion p (push w Fin.elim0) ?_ ?_
    · intro i H
      simp only [p,Formula.holds,holds_succ]
      rfl
    · intro i _
      rcases Classical.em (r i w) with iw | no
      · obtain ⟨v,vw,su⟩ := o.1.2 i iw
        exact (q.fine v (sub _ vw)).mono fun _ h _ y sy => (su.unique sy z.core) ▸ h
      · exact q.always fun _ _ h => (no h).elim
  obtain ⟨e,ew,em⟩ := o.1.1
  refine (d.and q (q.fine _ (sub _ ew))).mono ?_
  rintro H ⟨step,eh⟩
  exact o.induct z.expansion (.mem v0 v1) (push H Fin.elim0) (fun _ => Iff.rfl)
    (fun v hv => (em.unique hv z.core) ▸ eh) (fun i iw ih => step i ih iw)

theorem Measure.countable (q : Measure A.mem X m) (z : ZFExpansion A)
    (o : Omega A.mem w) (sub : Sub A.mem w X)
    {P : Rel M} (p : Formula F (n+2)) (ρ : Val M n)
    (spec : ∀ i H, p.holds A (push H (push i ρ)) ↔ P i H)
    (big : ∀ i, A.mem i w → Large A.mem m (P i)) :
    Large A.mem m (fun H => ∀ i, A.mem i w → P i H) := by
  let t := p.subst id (push v0 (push v1 (pars n 3)))
  have diag : Large A.mem m (fun H => ∀ i, A.mem i H → A.mem i w → P i H) := by
    refine q.diag z (.imp (.mem v1 v2) t) (push w ρ) ?_ ?_
    · intro i H
      simp only [t,Formula.holds,holds_plug,val_push]
      exact imp_congr_right (fun _ => spec i H)
    · intro i _
      rcases Classical.em (A.mem i w) with yes | no
      · exact (big i yes).mono fun _ h _ => h
      · exact q.always fun _ _ h => (no h).elim
  exact (diag.and q (q.contains_omega z.base o sub)).mono
    fun _ h i hi => h.1 i (h.2 i hi) hi

#print axioms Measure.contains_omega
#print axioms Measure.countable
#check Measure.countable
end RJ.UF

