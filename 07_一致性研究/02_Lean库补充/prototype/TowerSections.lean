import TupleNormal
import TowerFunction
/- 在任意足够高的合格层上，几乎所有逆坍缩都把低层 D 双射到其样本截面。
   用同一个上层样本同时处理有限多个截面。 -/
set_option autoImplicit false
namespace RJ.UF
universe u
variable {M : Type u} {r U' : Rel M} {U j : M → M} {D E T H K x u : M}
  {P R : M → M → Prop} {n : Nat}

def Eventually (r : Rel M) (U : M → M) (P : M → M → Prop) :=
  ∃ B, ∀ T, Good r T (U T) → Sub r B T → Large r (U T) (P T)

def Covers (r : Rel M) (D T H : M) :=
  IsCopy r T H ∧ ∃ K, Meet r K H D ∧ IsCopy r D K

def Linked (r : Rel M) (T H : M) (τ σ : Val M n) :=
  ∀ i, Lift r T H (τ i) (σ i)

theorem Eventually.mono (p : Eventually r U P) (le : ∀ T H, P T H → R T H) :
    Eventually r U R := by
  obtain ⟨B,h⟩ := p
  exact ⟨B,fun T g b => (h T g b).mono (le T)⟩

theorem Eventually.and (p : Eventually r U P) (c : Coherent r U) (z : ZFBase r)
    (q : Eventually r U R) : Eventually r U (fun T H => P T H ∧ R T H) := by
  obtain ⟨B,h⟩ := p
  obtain ⟨C,k⟩ := q
  obtain ⟨D,_,bd,cd⟩ := c.common z B C
  refine ⟨D,?_⟩
  intro T g sub
  exact (h T g (fun x hx => sub x (bd x hx))).and (c.measure T)
    (k T g (fun x hx => sub x (cd x hx)))

theorem Coherent.covers (c : Coherent r U) (g : Good r D (U D)) :
    Eventually r U (Covers r D) :=
  ⟨D,fun T h sub => h.2.and (c.measure T) (g.2.pull (c.project D T sub))⟩

theorem Lift.up (h : Lift r D K x u) (z : ZFBase r) (sub : Section r K H)
    (iso : IsCopy r T H) : Lift r T H x u := by
  obtain ⟨f,k⟩ := iso
  exact ⟨sub.1 _ h.1,f,k,h.common k z sub⟩

theorem Covers.left (s : Covers r D T H) (z : ZFBase r) (tr : Trans r D) (hx : r x D) :
    ∃ u, r u D ∧ Lift r T H x u := by
  obtain ⟨iso,K,k,a⟩ := s
  obtain ⟨u,hu⟩ := a.lift hx
  exact ⟨u,((k u).mp hu.1).2,hu.up z (k.section tr) iso⟩

theorem Covers.right (s : Covers r D T H) (z : ZFBase r) (tr : Trans r D)
    (hu : r u H) (ud : r u D) :
    ∃ x, r x D ∧ Lift r T H x u := by
  obtain ⟨iso,K,k,a⟩ := s
  obtain ⟨x,hx,h⟩ := a.lower ((k u).mpr ⟨hu,ud⟩)
  exact ⟨x,hx,h.up z (k.section tr) iso⟩

theorem Covers.maps (s : Covers r D T H) (z : ZFBase r) (tr : Trans r D)
    (hx : r x D) (h : Lift r T H x u) : r u D := by
  obtain ⟨v,hv,e⟩ := s.left z tr hx
  exact (e.unique h z) ▸ hv

theorem Linked.in_sample {τ σ : Val M n} (l : Linked r T H τ σ) : InSet r H σ :=
  fun i => (l i).1

theorem Linked.in_layer {τ σ : Val M n} (l : Linked r T H τ σ) (s : Covers r D T H)
    (z : ZFBase r) (tr : Trans r D) (h : InSet r D τ) : InSet r D σ :=
  fun i => s.maps z tr (h i) (l i)

theorem Linked.push {τ σ : Val M n} (l : Linked r T H τ σ) (h : Lift r T H x u) :
    Linked r T H (RJ.push x τ) (RJ.push u σ) := by
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ i => exact l i

theorem Reconstruct.linked (h : Reconstruct r U j) (c : Coherent r U)
    (g : Good r T (U T)) (τ : Val M n) (inT : InSet r T τ) :
    Large r (U T) (fun H => Linked r T H τ (j ∘ τ)) := by
  induction n with
  | zero => exact (c.measure T).always (fun _ _ i => Fin.elim0 i)
  | succ n ih =>
    have t := ih (τ ∘ Fin.succ) (fun i => inT i.succ)
    refine (t.and (c.measure T) (h T g _ (inT 0))).mono ?_
    rintro H ⟨l,a⟩ i
    cases i using Fin.cases with
    | zero => exact a
    | succ i => exact l i

#print axioms Eventually.and
#print axioms Coherent.covers
#print axioms Covers.left
#print axioms Covers.right
#print axioms Linked.in_layer
#print axioms Reconstruct.linked
end RJ.UF

