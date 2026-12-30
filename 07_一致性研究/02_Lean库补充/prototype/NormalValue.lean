import MeasureFormulas
/- 用实际分离实例形成事件和事件族。对逆坍缩的每个输⼊取得唯一常值。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {F : Type} {A : Structure F M} {n : Nat}
  {m X D x u v : M}

theorem Measure.split (q : Measure A.mem X m) (z : ZFExpansion A)
    {P : M → Prop} (p : Formula F (n+1)) (ρ : Val M n)
    (spec : ∀ H, p.holds A (push H ρ) ↔ P H) :
    Large A.mem m P ∨ Large A.mem m (fun H => ¬ P H) := by
  obtain ⟨S,hs⟩ := z.core.power X
  obtain ⟨B,hb⟩ := z.sep p ρ S
  rcases q.ultra B with yes | no
  · exact .inl (yes.mono fun H h => (spec H).mp ((hb H).mp h).2)
  · exact .inr ((no.and q q.univ).mono fun H h a =>
      h.1 ((hb H).mpr ⟨(hs H).mpr h.2,(spec H).mpr a⟩))

theorem Measure.diag (q : Measure A.mem X m) (z : ZFExpansion A)
    {P : Rel M} (p : Formula F (n+2)) (ρ : Val M n)
    (spec : ∀ x H, p.holds A (push H (push x ρ)) ↔ P x H)
    (h : ∀ x, A.mem x X → Large A.mem m (P x)) :
    Large A.mem m (fun H => ∀ x, A.mem x H → P x H) := by
  obtain ⟨S,hs⟩ := z.core.power X
  obtain ⟨g,hg⟩ := record_by_separation z.core z.sep p ρ X S
  have all (x : M) (hx : A.mem x X) : Large A.mem m (fun H => Entry A.mem g x H) :=
    ((h x hx).and q q.univ).mono (fun H a =>
      (hg x H).mpr ⟨hx,(hs H).mpr a.2,(spec x H).mpr a.1⟩)
  exact (q.normal g all).mono (fun H a x hx => (spec x H).mp ((hg x H).mp (a x hx)).2.2)

def LocalValue (r : Rel M) (D m x u : M) := Large r m (fun H => Lift r D H x u)

theorem Good.value (g : Good r D m) (z : ZFBase r) (q : Measure r D m)
    (hx : r x D) : ∃ u, LocalValue r D m x u := by
  apply Classical.byContradiction
  intro no
  have avoid (u : M) (_hu : r u D) : Large r m (fun H => ¬ Lift r D H x u) := by
    have split : Large r m (fun H => Lift r D H x u) ∨ Large r m (fun H => ¬ Lift r D H x u) :=
      q.split z.expansion (Q.liftValue v1 v0 v2 v3)
        (push D (push x (push u Fin.elim0))) (fun _ => Q.holds_liftValue _ _ _ _ _ _)
    exact split.resolve_left fun h => no ⟨u,h⟩
  have d : Large r m (fun H => ∀ u, r u H → ¬ Lift r D H x u) :=
    q.diag z.expansion (.imp (Q.liftValue v2 v0 v3 v1) .bot)
      (push D (push x Fin.elim0)) (fun _ _ => not_congr (Q.holds_liftValue _ _ _ _ _ _)) avoid
  obtain ⟨H,bad,iso⟩ := d.compatible q g.2
  obtain ⟨u,h⟩ := iso.lift hx
  exact bad u h.1 h

theorem LocalValue.member (h : LocalValue r D m x u) (q : Measure r D m) : r u D := by
  obtain ⟨H,hH,sub⟩ := h.compatible q q.univ
  exact sub u hH.1

theorem LocalValue.unique (h : LocalValue r D m x u) (k : LocalValue r D m x v)
    (z : ZFBase r) (q : Measure r D m) : u = v := by
  obtain ⟨_,a,b⟩ := h.compatible q k
  exact a.unique b z

theorem LocalValue.project {E d : M} (h : LocalValue r D m x u) (k : LocalValue r E d x v)
    (z : ZFBase r) (q : Measure r E d) (pr : Projects r D m d) (tr : Trans r D) : u = v := by
  obtain ⟨_,⟨_,meet,a⟩,b⟩ := (h.pull pr).compatible q k
  exact a.eq_on b z (meet.section tr)

theorem Good.principal_of_fixed (g : Good r D m) (z : ZFBase r) (q : Measure r D m)
    (fix : ∀ x, r x D → LocalValue r D m x x) :
    Large r m (fun H => H = D) := by
  have d : Large r m (fun H => ∀ x, r x H → Lift r D H x x) :=
    q.diag z.expansion (Q.liftValue v2 v0 v1 v1) (push D Fin.elim0)
      (fun _ _ => Q.holds_liftValue _ _ _ _ _ _) fix
  refine ((d.and q g.2).and q q.univ).mono ?_
  rintro H ⟨⟨h,iso⟩,sub⟩
  apply z.core.ext
  intro x
  refine ⟨sub x,?_⟩
  intro hx
  obtain ⟨u,hu⟩ := iso.lift hx
  have xu := hu.injective (h u hu.1) z
  exact xu.symm ▸ hu.1

#print axioms Measure.split
#print axioms Measure.diag
#print axioms Good.value
#print axioms LocalValue.unique
#print axioms LocalValue.project
#print axioms Good.principal_of_fixed
end RJ.UF

