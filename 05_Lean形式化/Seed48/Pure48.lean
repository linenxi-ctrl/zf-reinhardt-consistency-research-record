import Models
import KetonenBase
import Rank

/- 第 48 轮。纯公式用显式赋值，不接受隐藏的常元或外部函数。 -/
set_option autoImplicit false
namespace Bk.SeedProof
noncomputable section
variable {V : Type} [ZF V] {I A : Type}

def More (v : I → A → V) (i : I × V) := extendEnv (v i.1) i.2
def Pr (v : I → A → V) (p : I → Prop) : Prop :=
  ∃ φ : Formula A, ∀ i, φ.holds (v i) ↔ p i
def Tr (v : I → A → V) (x : I → V) : Prop :=
  ∃ φ : Formula (Option A), ∀ i y, φ.holds (extendEnv (v i) y) ↔ y = x i

variable {v : I → A → V} {x y : I → V} {p q : I → Prop}
theorem Tr.name (a : A) : Tr v (fun i => v i a) :=
  ⟨.eq none (some a), fun _ _ => Iff.rfl⟩
theorem Tr.last : Tr (More v) (fun i => i.2) :=
  ⟨.eq none (some none),fun _ _ => Iff.rfl⟩
theorem Tr.old (d : Tr v x) : Tr (More v) (fun i => x i.1) := by
  obtain ⟨φ,h⟩ := d
  refine ⟨φ.ren (Option.map some),fun i z => ?_⟩
  refine Iff.trans (Formula.holds_ren _ _ ?_) (h i.1 z)
  intro a
  cases a <;> rfl
theorem Tr.eq (a : Tr v x) (b : Tr v y) : Pr v (fun i => x i = y i) := by
  obtain ⟨φ,h⟩ := a
  obtain ⟨ψ,k⟩ := b
  exact ⟨.compare φ ψ (.eq (some none) none),by
    intro i
    simp [Formula.holds_compare,Formula.holds,extendEnv,h,k]⟩
theorem Tr.mem (a : Tr v x) (b : Tr v y) : Pr v (fun i => x i ∈ y i) := by
  obtain ⟨φ,h⟩ := a
  obtain ⟨ψ,k⟩ := b
  exact ⟨.compare φ ψ (.mem (some none) none),by
    intro i
    simp [Formula.holds_compare,Formula.holds,extendEnv,h,k]⟩
theorem Pr.neg (a : Pr v p) : Pr v (fun i => ¬ p i) := by
  obtain ⟨φ,h⟩ := a
  exact ⟨.neg φ,fun i => not_congr (h i)⟩
theorem Pr.and (a : Pr v p) (b : Pr v q) : Pr v (fun i => p i ∧ q i) := by
  obtain ⟨φ,h⟩ := a
  obtain ⟨ψ,k⟩ := b
  exact ⟨.and φ ψ, fun i => and_congr (h i) (k i)⟩
theorem Pr.or (a : Pr v p) (b : Pr v q) : Pr v (fun i => p i ∨ q i) := by
  obtain ⟨φ,h⟩ := a
  obtain ⟨ψ,k⟩ := b
  exact ⟨.or φ ψ, fun i => Formula.holds_or.trans (or_congr (h i) (k i))⟩
theorem Pr.iff (a : Pr v p) (b : Pr v q) : Pr v (fun i => p i ↔ q i) := by
  obtain ⟨φ,h⟩ := a
  obtain ⟨ψ,k⟩ := b
  exact ⟨.equiv φ ψ, fun i => Formula.holds_equiv.trans (iff_congr (h i) (k i))⟩
theorem Pr.imp (a : Pr v p) (b : Pr v q) : Pr v (fun i => p i → q i) := by
  obtain ⟨φ,h⟩ := a
  obtain ⟨ψ,k⟩ := b
  exact ⟨.imp φ ψ, fun i => Formula.holds_imp.trans (imp_congr (h i) (k i))⟩
theorem Pr.all {r : I → V → Prop} (a : Pr (More v) (fun i => r i.1 i.2)) :
    Pr v (fun i => ∀ z, r i z) := by
  obtain ⟨φ,h⟩ := a
  exact ⟨.all φ,fun i => forall_congr' fun z => h (i,z)⟩
theorem Pr.ex {r : I → V → Prop} (a : Pr (More v) (fun i => r i.1 i.2)) :
    Pr v (fun i => ∃ z, r i z) := by
  obtain ⟨φ,h⟩ := a
  exact ⟨.ex φ,fun i => Formula.holds_ex.trans (exists_congr fun z => h (i,z))⟩
theorem Tr.sub (dx : Tr v x) (dy : Tr v y) : Pr v (fun i => x i ⊆ y i) :=
  Pr.all (r := fun i z => z ∈ x i → z ∈ y i)
    ((Tr.last.mem dx.old).imp (Tr.last.mem dy.old))
theorem Tr.unique {r : I → V → Prop} (a : Pr (More v) (fun i => r i.1 i.2))
    (uniq : ∀ i z, r i z ↔ z = x i) : Tr v x := by
  obtain ⟨φ,h⟩ := a
  exact ⟨φ,fun i z => (h (i,z)).trans (uniq i z)⟩
theorem Pr.skip {q : I × V → Prop} (a : Pr (More v) q) :
    Pr (More (More v)) (fun i => q (i.1.1,i.2)) := by
  obtain ⟨φ,h⟩ := a
  refine ⟨φ.ren (Option.map some),fun i => ?_⟩
  refine Iff.trans (Formula.holds_ren _ _ ?_) (h (i.1.1,i.2))
  intro t
  cases t <;> rfl
theorem Pr.shift {q : I × V → Prop} (a : Pr (More v) q) :
    Pr (More (More v)) (fun i => q i.1) := by
  obtain ⟨φ,h⟩ := a
  exact ⟨φ.ren some,fun i => (Formula.holds_ren φ some (fun _ => rfl)).trans (h i.1)⟩
theorem Tr.empty : Tr v (fun _ => (∅ : V)) := by
  refine Tr.unique (r := fun _ z => ∀ t, t ∉ z)
    (Pr.all (r := fun (i : I × V) t => t ∉ i.2) (Tr.last.mem Tr.last.old).neg) ?_
  intro _ z
  exact ⟨fun h => ext fun t => iff_of_false (h t) (not_mem_empty t),
    fun hz t => hz.symm ▸ not_mem_empty t⟩
theorem Tr.desc {r : I → V → Prop} (dr : Pr (More v) (fun i => r i.1 i.2)) :
    Tr v (fun i => Bk.desc (r i)) := by
  let E := fun i w => ∀ z, r i z ↔ z = w
  have dE : Pr (More v) (fun i => E i.1 i.2) :=
    Pr.all (r := fun (i : I × V) z => r i.1 z ↔ z = i.2) (dr.skip.iff (Tr.last.eq Tr.last.old))
  have dEx : Pr v (fun i => ∃ z, E i z) := Pr.ex (r := E) dE
  have oldEx : Pr (More v) (fun i => ∃ z, E i.1 z) := by
    obtain ⟨φ,h⟩ := dEx
    exact ⟨φ.ren some,fun i => (Formula.holds_ren φ some (fun _ => rfl)).trans (h i.1)⟩
  refine Tr.unique (r := fun i w => E i w ∨ (¬(∃ z,E i z) ∧ w = ∅))
    (dE.or (oldEx.neg.and (Tr.last.eq Tr.empty))) ?_
  intro i z
  by_cases h : ∃ z, E i z
  · obtain ⟨t,ht⟩ := h
    have u : Bk.desc (r i) = t :=
      desc_eq ((ht t).mpr rfl) fun y => (ht y).mp
    rw [u]
    exact ⟨fun a => a.elim (fun hz => (ht z).mp ((hz z).mpr rfl))
      (fun hn => (hn.1 ⟨t,ht⟩).elim),fun e => Or.inl (e.symm ▸ ht)⟩
  · unfold E at *
    rw [Bk.desc, dif_neg h]
    exact ⟨fun a => a.elim (fun e => (h ⟨z,e⟩).elim) And.right,fun e => .inr ⟨h,e⟩⟩
theorem Tr.up (dx : Tr v x) (dy : Tr v y) :
    Tr v (fun i => Bk.up (x i) (y i)) :=
  Tr.unique (r := fun i z => ∀ t, t ∈ z ↔ t = x i ∨ t = y i)
    (Pr.all (r := fun (i : I × V) t => t ∈ i.2 ↔ t = x i.1 ∨ t = y i.1)
      ((Tr.last.mem Tr.last.old).iff
        ((Tr.last.eq dx.old.old).or (Tr.last.eq dy.old.old))))
    (fun _ _ => elem_iff fun _ => mem_up)
theorem Tr.op (dx : Tr v x) (dy : Tr v y) :
    Tr v (fun i => Bk.op (x i) (y i)) :=
  (dx.up dx).up (dx.up dy)
theorem Tr.app (dx : Tr v x) (dy : Tr v y) :
    Tr v (fun i => Bk.app (x i) (y i)) :=
  Tr.desc (r := fun i z => Bk.op (y i) z ∈ x i)
    ((dy.old.op Tr.last).mem dx.old)
theorem Tr.pow (dx : Tr v x) : Tr v (fun i => Bk.pow (x i)) :=
  Tr.unique (r := fun i z => ∀ t, t ∈ z ↔ t ⊆ x i)
    (Pr.all (r := fun (i : I × V) t => t ∈ i.2 ↔ t ⊆ x i.1)
      ((Tr.last.mem Tr.last.old).iff (Tr.last.sub dx.old.old)))
    (fun _ _ => elem_iff fun _ => mem_pow)
theorem Tr.sep {r : I → V → Prop} (dx : Tr v x)
    (dr : Pr (More v) (fun i => r i.1 i.2)) :
    Tr v (fun i => Bk.sep (x i) (r i)) :=
  Tr.desc (r := fun i w => ∀ z, z ∈ w ↔ z ∈ x i ∧ r i z)
    (Pr.all (r := fun (i : I × V) z => z ∈ i.2 ↔ z ∈ x i.1 ∧ r i.1 z)
      ((Tr.last.mem Tr.last.old).iff ((Tr.last.mem dx.old.old).and dr.skip)))
theorem Tr.funGraph {g a b : I → V} (dg : Tr v g) (da : Tr v a) (db : Tr v b) :
    Pr v (fun i => IsFun (g i) (a i) (b i)) := by
  let s := fun i z => ∃ t, t ∈ a i ∧ z = Bk.op t (Bk.app (g i) t)
  have ds : Pr (More v) (fun i => s i.1 i.2) :=
    Pr.ex (r := fun (i : I × V) t => t ∈ a i.1 ∧ i.2 = Bk.op t (Bk.app (g i.1) t))
      ((Tr.last.mem da.old.old).and (Tr.last.old.eq (Tr.last.op (dg.old.old.app Tr.last))))
  have dgraph : Tr v (fun i => graph (a i) (Bk.app (g i))) := by
    refine Tr.unique (r := fun i z => ∀ t, t ∈ z ↔ s i t)
      (Pr.all (r := fun (i : I × V) t => t ∈ i.2 ↔ s i.1 t)
        ((Tr.last.mem Tr.last.old).iff ds.skip)) ?_
    exact fun _ _ => elem_iff fun _ => mem_graph (by definable)
  exact (dg.eq dgraph).and (Pr.all (r := fun i t => t ∈ a i → Bk.app (g i) t ∈ b i)
    ((Tr.last.mem da.old).imp ((dg.old.app Tr.last).mem db.old)))

structure Map (j : V → V) : Prop where
  elementary : ∀ {α : Type} (φ : Formula α) (v : α → V),
    φ.holds v ↔ φ.holds (fun a => j (v a))
  restrictGraph : ∀ a : V, ∃ G : V, ∀ x, x ∈ a → app G x = j x

def vars (V : Type) : (V → V) → V → V := id
theorem name (x : V) : Tr (vars V) (fun v => v x) := Tr.name x

namespace Map
variable {j : V → V} (J : Map j)
include J
theorem formula {p : (V → V) → Prop} (h : Pr (vars V) p) : p id ↔ p j := by
  obtain ⟨φ,hφ⟩ := h
  exact (hφ id).symm.trans ((J.elementary φ id).trans (hφ j))
theorem term {x : (V → V) → V} (h : Tr (vars V) x) : j (x id) = x j := by
  obtain ⟨φ,hφ⟩ := h
  have ha := (J.elementary φ (extendEnv id (x id))).mp ((hφ id (x id)).mpr rfl)
  apply (hφ j (j (x id))).mp
  have eq : (fun a => j (extendEnv id (x id) a)) =
      extendEnv (vars V j) (j (x id)) := by funext i; cases i <;> rfl
  rw [←eq]
  exact ha
theorem mem (x y : V) : x ∈ y ↔ j x ∈ j y :=
  J.formula ((name x).mem (name y))
theorem eq (x y : V) : x = y ↔ j x = j y :=
  J.formula ((name x).eq (name y))
theorem app (x y : V) : j (Bk.app x y) = Bk.app (j x) (j y) :=
  J.term ((name x).app (name y))
theorem pow (x : V) : j (Bk.pow x) = Bk.pow (j x) :=
  J.term (name x).pow
theorem sub (x y : V) : x ⊆ y ↔ j x ⊆ j y :=
  J.formula ((name x).sub (name y))
theorem funGraph (g a b : V) : IsFun g a b ↔ IsFun (j g) (j a) (j b) :=
  J.formula ((name g).funGraph (name a) (name b))
end Map
end
end Bk.SeedProof
