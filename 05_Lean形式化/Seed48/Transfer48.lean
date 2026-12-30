import Pure48
/- 所有转移都从纯 Formula 的保持推出。 -/
set_option autoImplicit false
namespace Bk.SeedProof
noncomputable section
variable {V : Type} [ZF V] {I A : Type} {v : I → A → V}
variable {x y z w t q : I → V}
def fiber (k f a : V) := sep k (fun i => app f i = a)
def tail (k a : V) := sep k (fun i => a ∈ i)
def AllLow (k U : V) : Prop :=
  ∀ i : V, i ∈ k → ∀ f : V, IsFun f k (pow (pow i)) →
    ∃ E, E ∈ pow (pow i) ∧ fiber k f E ∈ U
def AllTails (k U : V) : Prop := ∀ b, b ∈ k → tail k b ∈ U
def Rows (k r M P : V) : Prop :=
  ∀ f : V, f ∈ P ↔ IsFun f k M ∧ ∀ i, i ∈ k → app f i ∈ app r i
def Ranking (k U P χ Q : V) : Prop :=
  IsFun Q P χ ∧ (∀ ξ, ξ ∈ χ → ∃ f, f ∈ P ∧ app Q f = ξ) ∧
  ∀ f, f ∈ P → ∀ g, g ∈ P → (app Q f ∈ app Q g ↔ less k f g ∈ U)
def Cof (a b f : V) : Prop :=
  IsFun f a b ∧ (∀ x, x ∈ a → ∀ y, y ∈ a → x ∈ y → app f x ∈ app f y) ∧
  ∀ z, z ∈ b → ∃ x, x ∈ a ∧ z ∈ app f x

theorem Tr.fib (a : Tr v x) (b : Tr v y) (c : Tr v z) :
    Tr v (fun i => fiber (x i) (y i) (z i)) :=
  a.sep (r := fun i t => Bk.app (y i) t = z i) ((b.old.app Tr.last).eq c.old)
theorem Tr.lt (a : Tr v x) (b : Tr v y) (c : Tr v z) :
    Tr v (fun i => less (x i) (y i) (z i)) :=
  a.sep (r := fun i t => Bk.app (y i) t ∈ Bk.app (z i) t)
    ((b.old.app Tr.last).mem (c.old.app Tr.last))
theorem Tr.cap (a : Tr v x) (b : Tr v y) :
    Tr v (fun i => Bk.cap (x i) (y i)) :=
  a.sep (r := fun i t => t ∈ y i) (Tr.last.mem b.old)
theorem Tr.diff (a : Tr v x) (b : Tr v y) :
    Tr v (fun i => Bk.diff (x i) (y i)) :=
  a.sep (r := fun i t => t ∉ y i) (Tr.last.mem b.old).neg
theorem Tr.ord (a : Tr v x) : Pr v (fun i => Ord (x i)) := by
  have TS {I' A' : Type} {u : I' → A' → V} {f : I' → V} (d : Tr u f) :
      Pr u (fun i => TransSet (f i)) :=
    Pr.all (r := fun i t => t ∈ f i → t ⊆ f i)
      ((Tr.last.mem d.old).imp (Tr.last.sub d.old))
  exact (TS a).and (Pr.all (r := fun i t => t ∈ x i → TransSet t)
    ((Tr.last.mem a.old).imp (TS Tr.last)))
theorem Tr.ultra (a : Tr v x) (b : Tr v y) : Pr v (fun i => Ultra (x i) (y i)) := by
  unfold Ultra
  refine (b.sub a.pow).and ((a.mem b).and (Pr.and ?_ ?_))
  · apply Pr.all
    apply Pr.all
    exact (Tr.last.old.sub a.old.old).imp ((Tr.last.sub a.old.old).imp
      (((Tr.last.old.cap Tr.last).mem b.old.old).iff
        ((Tr.last.old.mem b.old.old).and (Tr.last.mem b.old.old))))
  · apply Pr.all
    exact (Tr.last.sub a.old).imp (((a.old.diff Tr.last).mem b.old).iff
      (Tr.last.mem b.old).neg)
theorem Tr.low (a : Tr v x) (b : Tr v y) : Pr v (fun i => AllLow (x i) (y i)) := by
  unfold AllLow
  apply Pr.all
  apply Pr.imp (Tr.last.mem a.old)
  apply Pr.all
  apply Pr.imp (Tr.last.funGraph a.old.old Tr.last.old.pow.pow)
  apply Pr.ex
  exact (Tr.last.mem Tr.last.old.old.pow.pow).and
    ((a.old.old.old.fib Tr.last.old Tr.last).mem b.old.old.old)
theorem Tr.tails (a : Tr v x) (b : Tr v y) : Pr v (fun i => AllTails (x i) (y i)) := by
  unfold AllTails tail
  apply Pr.all
  apply Pr.imp (Tr.last.mem a.old)
  apply Tr.mem _ b.old
  apply Tr.sep a.old
  exact Tr.last.old.mem Tr.last
theorem Tr.rows (a : Tr v x) (b : Tr v y) (c : Tr v z) (d : Tr v w) :
    Pr v (fun i => Rows (x i) (y i) (z i) (w i)) := by
  unfold Rows
  apply Pr.all
  apply Pr.iff (Tr.last.mem d.old)
  apply Pr.and (Tr.last.funGraph a.old c.old)
  apply Pr.all
  exact (Tr.last.mem a.old.old).imp
    ((Tr.last.old.app Tr.last).mem (b.old.old.app Tr.last))
theorem Tr.ranking (a : Tr v x) (b : Tr v y) (c : Tr v z) (d : Tr v w) (e : Tr v q) :
    Pr v (fun i => Ranking (x i) (y i) (z i) (w i) (q i)) := by
  unfold Ranking
  refine (e.funGraph c d).and (Pr.and ?_ ?_)
  · apply Pr.all
    apply Pr.imp (Tr.last.mem d.old)
    apply Pr.ex
    exact (Tr.last.mem c.old.old).and ((e.old.old.app Tr.last).eq Tr.last.old)
  · apply Pr.all
    apply Pr.imp (Tr.last.mem c.old)
    apply Pr.all
    apply Pr.imp (Tr.last.mem c.old.old)
    exact ((e.old.old.app Tr.last.old).mem (e.old.old.app Tr.last)).iff
      ((a.old.old.lt Tr.last.old Tr.last).mem b.old.old)
theorem Tr.cof (a : Tr v x) (b : Tr v y) (c : Tr v z) :
    Pr v (fun i => Cof (x i) (y i) (z i)) := by
  unfold Cof
  refine (c.funGraph a b).and (Pr.and ?_ ?_)
  · apply Pr.all
    apply Pr.imp (Tr.last.mem a.old)
    apply Pr.all
    apply Pr.imp (Tr.last.mem a.old.old)
    exact (Tr.last.old.mem Tr.last).imp
      ((c.old.old.app Tr.last.old).mem (c.old.old.app Tr.last))
  · apply Pr.all
    apply Pr.imp (Tr.last.mem b.old)
    apply Pr.ex
    exact (Tr.last.mem a.old.old).and (Tr.last.old.mem (c.old.old.app Tr.last))

theorem fiber_df {Γ : Ctx V} {k f a : Γ.I → V} (dk : DT Γ k) (df : DT Γ f) (da : DT Γ a) :
    DT Γ (fun i => fiber (k i) (f i) (a i)) := by unfold fiber; definable
theorem tail_df {Γ : Ctx V} {k a : Γ.I → V} (dk : DT Γ k) (da : DT Γ a) :
    DT Γ (fun i => tail (k i) (a i)) := by unfold tail; definable
theorem mem_fiber {k f a u : V} : u ∈ fiber k f a ↔ u ∈ k ∧ app f u = a := by
  unfold fiber
  apply mem_sep
  definable
theorem mem_tail {k a u : V} : u ∈ tail k a ↔ u ∈ k ∧ a ∈ u := by
  unfold tail
  apply mem_sep
  definable
end
end Bk.SeedProof
