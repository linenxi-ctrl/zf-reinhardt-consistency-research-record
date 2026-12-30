import TowerSections
/- 满足关系始终在整个来源域上。存在量词正向用收集，反向再用正规性和低层截面的满性。
   不进行带选择的 Łoś 推导，也不把秩段初等性直接取并。 -/
set_option autoImplicit false
namespace RJ.UF
universe u
variable {M : Type u} {r : Rel M} {U j : M → M} {D E T H : M}
  {n : Nat} {p q : Formula Empty n}

def Agrees (r : Rel M) (D : M) (p : Formula Empty n) (T H : M) :=
  ∀ τ σ : Val M n, InSet r D τ → Linked r T H τ σ →
    (p.holds (pureStruct r) σ ↔ p.holds (pureStruct r) τ)

def Uniform (r : Rel M) (U : M → M) (p : Formula Empty n) :=
  ∀ D, Good r D (U D) → Eventually r U (Agrees r D p)

theorem Linked.term {τ σ : Val M n} (l : Linked r T H τ σ) (t : Term Empty n) :
    Lift r T H (t.eval (pureStruct r) τ) (t.eval (pureStruct r) σ) := by
  cases t with
  | var i => exact l i
  | app a _ => exact nomatch a

theorem Uniform.binary (c : Coherent r U) (z : ZFBase r)
    (hp : Uniform r U p) (hq : Uniform r U q)
    {b : Formula Empty n}
    (step : ∀ τ σ : Val M n,
      (p.holds (pureStruct r) σ ↔ p.holds (pureStruct r) τ) →
      (q.holds (pureStruct r) σ ↔ q.holds (pureStruct r) τ) →
      (b.holds (pureStruct r) σ ↔ b.holds (pureStruct r) τ)) : Uniform r U b := by
  intro D g
  exact ((hp D g).and c z (hq D g)).mono fun _ _ h τ σ d l =>
    step τ σ (h.1 τ σ d l) (h.2 τ σ d l)

theorem Coherent.eventually_true (c : Coherent r U) (P : M → M → Prop)
    (h : ∀ T H, P T H) : Eventually r U P :=
  ⟨c.properLevel.choose,fun T _ _ => (c.measure T).always (fun H _ => h T H)⟩

theorem Coherent.witnesses (c : Coherent r U) (z : ZFBase r)
    (p : Formula Empty (n+1)) (E : M) :
    Eventually r U (fun _ H => ClosedWitness (pureStruct r) p E H) :=
  ⟨E,fun T _ sub => (c.measure T).witnesses z.expansion p sub⟩

theorem Uniform.exists_step (c : Coherent r U) (z : ZFBase r)
    {s : Formula Empty (n+1)} (h : Uniform r U s) : Uniform r U (.ex s) := by
  intro D g
  obtain ⟨b,bd⟩ := uniform_witness z.expansion s D
  obtain ⟨E,k,de,be⟩ := c.common z D b
  have all := (((h E k).and c z (c.covers g)).and c z (c.covers k)).and c z
    (c.witnesses z s E)
  refine all.mono ?_
  rintro T H ⟨⟨⟨ih,hD⟩,hE⟩,w⟩ τ σ ht l
  have hs := l.in_layer hD z g.trans ht
  have he := ht.mono de
  constructor
  · intro ex
    obtain ⟨y,yb,py⟩ := bd σ hs ex
    obtain ⟨u,uh,ue,pu⟩ := w σ l.in_sample ⟨y,be y yb,py⟩
    obtain ⟨x,xe,xu⟩ := hE.right z k.trans uh ue
    exact ⟨x,(ih _ _ (he.push xe) (l.push xu)).mp pu⟩
  · intro ex
    obtain ⟨x,xb,px⟩ := bd τ ht ex
    obtain ⟨u,_,xu⟩ := hE.left z k.trans (be x xb)
    exact ⟨u,(ih _ _ (he.push (be x xb)) (l.push xu)).mpr px⟩

theorem Uniform.forall_step (c : Coherent r U) (z : ZFBase r)
    {s : Formula Empty (n+1)} (h : Uniform r U s) : Uniform r U (.all s) := by
  have neg : Uniform r U (.imp s .bot) := by
    intro D g
    exact (h D g).mono fun _ _ ih τ σ ht l => not_congr (ih τ σ ht l)
  have ex := Uniform.exists_step c z neg
  intro D g
  refine (ex D g).mono ?_
  intro T H ih τ σ ht l
  have e := ih τ σ ht l
  constructor
  · intro a x
    exact Classical.byContradiction (fun nx => by
      obtain ⟨v,nv⟩ := e.mpr ⟨x,nx⟩
      exact nv (a v))
  · intro a x
    exact Classical.byContradiction (fun nx => by
      obtain ⟨v,nv⟩ := e.mp ⟨x,nx⟩
      exact nv (a v))

theorem Coherent.uniform (c : Coherent r U) (z : ZFBase r) (p : Formula Empty n) :
    Uniform r U p := by
  induction p with
  | bot => exact fun _ _ => c.eventually_true _ (fun _ _ _ _ _ _ => Iff.rfl)
  | eq s t =>
    intro D _
    refine c.eventually_true _ ?_
    intro T H τ σ _ l
    have hs := l.term s
    have ht := l.term t
    simp only [Formula.holds]
    constructor
    · intro e
      rw [e] at hs
      exact hs.injective ht z
    · intro e
      rw [e] at hs
      exact hs.unique ht z
  | mem s t =>
    exact fun _ _ => c.eventually_true _
      (fun _ _ _ _ _ l => (l.term s).mem_iff (l.term t) z)
  | conj _ _ h k => exact Uniform.binary c z h k (fun _ _ a b => and_congr a b)
  | disj _ _ h k => exact Uniform.binary c z h k (fun _ _ a b => or_congr a b)
  | imp _ _ h k => exact Uniform.binary c z h k (fun _ _ a b => imp_congr a b)
  | iff _ _ h k => exact Uniform.binary c z h k (fun _ _ a b => iff_congr a b)
  | all _ h => exact Uniform.forall_step c z h
  | ex _ h => exact Uniform.exists_step c z h

theorem Reconstruct.elementary (h : Reconstruct r U j) (c : Coherent r U) (z : ZFBase r) :
    Elementary r j := by
  intro n p τ
  obtain ⟨a,ha⟩ := tuple_cover z τ
  obtain ⟨D,ad,g⟩ := c.cofinal a
  have hd := ha.mono (g.trans a ad)
  obtain ⟨B,b⟩ := c.uniform z p D g
  obtain ⟨T,k,bt,dt⟩ := c.common z B D
  obtain ⟨H,s,l⟩ := (b T k bt).compatible (c.measure T) (h.linked c k τ (hd.mono dt))
  exact s τ (j ∘ τ) hd l

#print axioms Uniform.exists_step
#print axioms Uniform.forall_step
#print axioms Coherent.uniform
#print axioms Reconstruct.elementary
#check Reconstruct.elementary
end RJ.UF

