import StackSemantics
/- 见证关系只需在有效栈上正确。全部纯公式由原子、假、蕴涵和全称量词生成。 -/
set_option autoImplicit false
namespace RJ
namespace Sat
universe u
variable {M : Type u} {r : Rel M} {D U P F L G : M} {n : Nat}

def Atoms (r : Rel M) (D U P F : M) (R : Rel M) :=
  ∀ p q, r p P → r q P → ∃ a, r a F ∧ ∀ s, r s U →
    (r s a ↔ ∃ x y, r x D ∧ r y D ∧ Entry r p s x ∧ Entry r q s y ∧ R x y)
def Bottom (r : Rel M) (U F : M) := ∃ a, r a F ∧ ∀ s, r s U → ¬r s a
def Implies (r : Rel M) (U F : M) :=
  ∀ a b, r a F → r b F → ∃ c, r c F ∧ ∀ s, r s U → (r s c ↔ (r s a → r s b))
def ForallD (r : Rel M) (D U F : M) :=
  ∀ a, r a F → ∃ b, r b F ∧ ∀ s, r s U →
    (r s b ↔ ∀ x, r x D → ∀ t, KPair r t x s → r t a)
def Preserve (r : Rel M) (U F L : M) :=
  ∀ s t, r s U → r t U → Entry r L s t → ∀ a, r a F → (r t a ↔ r s a)

structure Family (r : Rel M) (D U P F : M) : Prop where
  stacks : Stacks r D U
  heads : Heads r D U P
  shifts : Shifts r D U P
  eq : Atoms r D U P F Eq
  mem : Atoms r D U P F r
  bot : Bottom r U F
  imp : Implies r U F
  all : ForallD r D U F

def Expresses (r : Rel M) (D U F : M) (φ : Val (Inside r D) n → Prop) :=
  ∃ a, r a F ∧ ∀ ρ s, Stack r D U ρ s → (r s a ↔ φ ρ)

theorem Expresses.congr {φ ψ : Val (Inside r D) n → Prop}
    (h : Expresses r D U F φ) (eq : ∀ ρ, φ ρ ↔ ψ ρ) : Expresses r D U F ψ := by
  obtain ⟨a,ha,t⟩ := h
  exact ⟨a,ha,fun ρ s hs => (t ρ s hs).trans (eq ρ)⟩

theorem Family.atom (f : Family r D U P F) {R : Rel M}
    (atom : Atoms r D U P F R) (x y : Term Empty n) :
    Expresses r D U F (fun ρ =>
      R (x.eval (pureStruct (insideRel r D)) ρ).val (y.eval (pureStruct (insideRel r D)) ρ).val) := by
  obtain ⟨p,hp,hx⟩ := Stack.project_term f.stacks f.heads f.shifts x
  obtain ⟨q,hq,hy⟩ := Stack.project_term f.stacks f.heads f.shifts y
  obtain ⟨a,ha,t⟩ := atom p q hp hq
  refine ⟨a,ha,?_⟩
  intro ρ s hs
  refine (t s (hs.mem f.stacks)).trans ?_
  constructor
  · rintro ⟨u,v,hu,hv,pu,qv,rel⟩
    rw [(hx ρ s hs u hu).mp pu,(hy ρ s hs v hv).mp qv]
    exact rel
  · intro rel
    let X := x.eval (pureStruct (insideRel r D)) ρ
    let Y := y.eval (pureStruct (insideRel r D)) ρ
    exact ⟨_,_,X.property,Y.property,(hx ρ s hs _ X.property).mpr rfl,
      (hy ρ s hs _ Y.property).mpr rfl,rel⟩

theorem Family.false_pred (f : Family r D U P F) :
    Expresses (n := n) r D U F (fun _ => False) := by
  obtain ⟨a,ha,b⟩ := f.bot
  exact ⟨a,ha,fun _ s hs => ⟨b s (hs.mem f.stacks),False.elim⟩⟩

variable {φ ψ : Val (Inside r D) n → Prop}

theorem Family.imply (f : Family r D U P F) (h : Expresses r D U F φ)
    (k : Expresses r D U F ψ) : Expresses r D U F (fun ρ => φ ρ → ψ ρ) := by
  obtain ⟨a,ha,sa⟩ := h
  obtain ⟨b,hb,sb⟩ := k
  obtain ⟨c,hc,t⟩ := f.imp a b ha hb
  refine ⟨c,hc,?_⟩
  intro ρ s hs
  rw [t s (hs.mem f.stacks),sa ρ s hs,sb ρ s hs]

theorem Family.neg (f : Family r D U P F) (h : Expresses r D U F φ) :
    Expresses r D U F (fun ρ => ¬φ ρ) := f.imply h f.false_pred

theorem Family.and_pred (f : Family r D U P F) (h : Expresses r D U F φ)
    (k : Expresses r D U F ψ) : Expresses r D U F (fun ρ => φ ρ ∧ ψ ρ) := by
  refine (f.neg (f.imply h (f.neg k))).congr ?_
  intro ρ
  exact ⟨fun t => ⟨Classical.byContradiction fun a => t fun x => (a x).elim,
    Classical.byContradiction fun b => t fun _ => b⟩,fun ⟨a,b⟩ t => t a b⟩

theorem Family.forall_pred (f : Family r D U P F) (c : Core r)
    {q : Val (Inside r D) (n+1) → Prop} (h : Expresses r D U F q) :
    Expresses r D U F (fun ρ => ∀ x, q (push x ρ)) := by
  obtain ⟨a,ha,sa⟩ := h
  obtain ⟨b,hb,t⟩ := f.all a ha
  refine ⟨b,hb,?_⟩
  intro ρ s hs
  refine (t s (hs.mem f.stacks)).trans ?_
  constructor
  · intro all x
    obtain ⟨v,hv⟩ := c.kpair x.val s
    exact (sa _ v (.cons x hs hv)).mp (all _ x.property v hv)
  · intro all x hx v hv
    exact (sa _ v (.cons ⟨x,hx⟩ hs hv)).mpr (all ⟨x,hx⟩)

theorem Family.express (f : Family r D U P F) (c : Core r) (p : Formula Empty n) :
    Expresses r D U F (fun ρ => p.holds (pureStruct (insideRel r D)) ρ) := by
  induction p with
  | bot => exact f.false_pred
  | eq x y => exact (f.atom f.eq x y).congr fun _ => ⟨Subtype.ext,congrArg Subtype.val⟩
  | mem x y => exact f.atom f.mem x y
  | conj _ _ ih ik => exact f.and_pred ih ik
  | disj _ _ ih ik =>
    refine (f.imply (f.neg ih) ik).congr ?_
    intro ρ
    exact ⟨fun t => (Classical.em _).elim Or.inl (fun no => Or.inr (t no)),
      fun h no => Or.resolve_left h no⟩
  | imp _ _ ih ik => exact f.imply ih ik
  | iff _ _ ih ik =>
    exact (f.and_pred (f.imply ih ik) (f.imply ik ih)).congr fun _ =>
      ⟨fun ⟨a,b⟩ => ⟨a,b⟩,fun h => ⟨Iff.mp h,Iff.mpr h⟩⟩
  | all _ ih => exact f.forall_pred c ih
  | ex _ ih =>
    refine (f.neg (f.forall_pred c (f.neg ih))).congr ?_
    intro ρ
    exact ⟨fun h => Classical.byContradiction fun no => h fun x hx => no ⟨x,hx⟩,
      fun ⟨x,hx⟩ h => h x hx⟩

def InternalElem (r : Rel M) (D G : M) :=
  ∃ U P F L, Family r D U P F ∧ Start r U L ∧ Lift r D G U L ∧ Preserve r U F L

theorem InternalElem.elementary (e : InternalElem r D G) (c : Core r)
    {g : Inside r D → Inside r D} (hg : Represents r D G g) :
    Elementary (insideRel r D) g := by
  obtain ⟨U,P,F,L,f,init,step,keep⟩ := e
  intro n p ρ
  obtain ⟨a,ha,t⟩ := f.express c p
  obtain ⟨s,b,hs,hb,h⟩ := matched c f.stacks init step hg ρ
  exact (t _ b hb).symm.trans ((keep s b (hs.mem f.stacks) (hb.mem f.stacks) h a ha).trans
    (t _ s hs))

#print axioms Family.atom
#print axioms Family.forall_pred
#print axioms Family.express
#print axioms InternalElem.elementary
#check InternalElem.elementary
end Sat
end RJ
