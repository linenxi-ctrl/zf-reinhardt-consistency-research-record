import NestedEmbedding
import JCompact
/- 来源语言只有 ∈。每一有限组初等性测试要求同一组 δ,D,t,κ,B,H,G。
   通过 Hilbert 有限支持与 Henkin 构造在一个模型中实现全部标准测试。 -/
set_option autoImplicit false
namespace RJ
inductive Zermelo : Theory Empty where
  | core : Zermelo Q.core
  | sep {n} (p : Formula Empty (n+1)) : Zermelo (Q.sep p)

inductive ZF : Theory Empty where
  | base {p} : Zermelo p → ZF p
  | rep {n} (p : Formula Empty (n+2)) : ZF (Q.rep p)

namespace Diagram
variable {n : Nat} {M : Type}
def promote (n : Nat) (p : Sentence Empty) : Formula Empty n := p.subst id Fin.elim0

theorem holds_promote (r : Rel M) (p : Sentence Empty) (ρ : Val M n) (τ : Val M 0) :
    (promote n p).holds (pureStruct r) ρ ↔ p.holds (pureStruct r) τ := by
  rw [promote,Formula.holds_inst]
  have h : (fun i : Fin 0 => Term.eval (pureStruct r) ρ (Fin.elim0 i)) = τ :=
    funext fun i => Fin.elim0 i
  rw [h]

def combined (T : Theory Empty) (P : Formula Empty n → Prop) (q : Formula Empty n) :=
  (∃ s, T s ∧ promote n s = q) ∨ P q

def overBase (T : Theory Empty) (P : Formula Empty n → Prop) : Theory Empty :=
  fun s => T s ∨ finiteTheory P s

theorem overBase_realize {T : Theory Empty} {P : Formula Empty n → Prop}
    (h : Y.Con (overBase T P)) :
    ∃ (D : Type) (r : Rel D) (ρ : Val D n),
      (pureStruct r).models T ∧ ∀ p, P p → p.holds (pureStruct r) ρ := by
  classical
  obtain ⟨U,A,ne,m⟩ := Y.completeness Y.emptyCode h
  have e : A = pureStruct A.mem := congrArg (Structure.mk A.mem)
    (show A.op = Empty.elim from funext fun i => nomatch i)
  have hm : (pureStruct A.mem).models (overBase T P) := e ▸ (show A.models (overBase T P) from ⟨ne,m⟩)
  have sat : (pureStruct A.mem).models (finiteTheory (combined T P)) := by
    refine ⟨ne,?_⟩
    rintro _ ⟨L,hL,rfl⟩ τ
    let J := L.filter (fun p => decide (P p))
    have hj : ∀ p ∈ J, P p := fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2
    have ex := hm.2 _ (.inr ⟨J,hj,rfl⟩) τ
    obtain ⟨ρ,hρ⟩ := (holds_existential _ _ τ).mp ex
    refine (holds_existential _ _ τ).mpr ⟨ρ,(holds_conjList _ L ρ).mpr ?_⟩
    intro p hp
    rcases hL p hp with ⟨s,hs,rfl⟩ | hq
    · exact (holds_promote _ _ ρ τ).mpr (hm.2 s (.inl hs) τ)
    · exact (holds_conjList _ J ρ).mp hρ p (List.mem_filter.mpr ⟨hp,decide_eq_true hq⟩)
  obtain ⟨D,r,ρ,non,hs⟩ := realize (Y.soundness sat)
  exact ⟨D,r,ρ,⟨non,fun s ht τ => (holds_promote r s ρ τ).mp
    (hs _ (.inl ⟨s,ht,rfl⟩))⟩,fun p hp => hs p (.inr hp)⟩

end Diagram

namespace Q
open Formula
variable {n : Nat} {M : Type}
def stage (δ D t κ B : Term Empty n) : Formula Empty n :=
  conj (tower t δ D) (conj (lim δ) (conj (mem κ δ) (conj (mem κ D)
    (conj (entry t κ B) (ex (conj (mem v0 B.up) (inductiveSet v0)))))))

theorem holds_stage (r : Rel M) (ρ : Val M n) (δ D t κ B : Term Empty n) :
    (stage δ D t κ B).holds (pureStruct r) ρ ↔
      Stage r (δ.eval (pureStruct r) ρ) (D.eval (pureStruct r) ρ)
        (t.eval (pureStruct r) ρ) (κ.eval (pureStruct r) ρ) (B.eval (pureStruct r) ρ) := by
  simp only [stage, holds, holds_tower, holds_lim, holds_entry, holds_inductiveSet, Term.eval_up]
  exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,
    fun s => ⟨s.tower,s.limit,s.below,s.inDomain,s.layer,s.infinity⟩⟩

def highCrit (D H κ : Term Empty n) : Formula Empty n :=
  Formula.eraseOp D D H (push κ Fin.elim0) (critAt () v0)
end Q

namespace Nested
abbrev x (i : Fin 7) : Term Empty 7 := .var i

inductive Test : Formula Empty 7 → Prop where
  | stage : Test (Q.stage (x 0) (x 1) (x 2) (x 3) (x 4))
  | hiGraph : Test (Q.graphFn (x 1) (x 5))
  | loGraph : Test (Q.graphFn (x 4) (x 6))
  | high : Test (Q.highCrit (x 1) (x 5) (x 3))
  | low : Test (Q.over (Q.crit ()) (x 4) (x 6))
  | eh {n} (p : Formula Empty n) : Test (Q.over (Q.elem () p) (x 1) (x 5))
  | eg {n} (p : Formula Empty n) : Test (Q.over (Q.elem () p) (x 4) (x 6))

abbrev source (T : Theory Empty) := Diagram.overBase T Test

variable {M : Type} {r : Rel M} {ρ : Val M 7}
theorem interpret (base : (pureStruct r).models Zermelo)
    (tests : ∀ p, Test p → p.holds (pureStruct r) ρ) :
    ∃ g, Represents r (ρ 4) (ρ 6) g ∧ ModelOfZFJ (func r (ρ 4) g) := by
  have co := (Q.holds_core _ Fin.elim0).mp (base.2 _ .core Fin.elim0)
  have sep : Separation (pureStruct r) :=
    fun p => (Q.holds_sep _ p Fin.elim0).mp (base.2 _ (.sep p) Fin.elim0)
  have s : Stage r (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) :=
    (Q.holds_stage _ _ _ _ _ _ _).mp (tests _ .stage)
  have hi : GraphFn r (ρ 1) (ρ 5) := (Q.holds_graphFn _ _ _ _).mp (tests _ .hiGraph)
  have lo : GraphFn r (ρ 4) (ρ 6) := (Q.holds_graphFn _ _ _ _).mp (tests _ .loGraph)
  obtain ⟨h,hc⟩ := hi.function
  obtain ⟨g,gc⟩ := lo.function
  have eh : Elementary (insideRel r (ρ 1)) h := by
    intro n p
    have t := (hc.over_iff (Q.elem () p) (x 1) (x 5) ρ rfl rfl Fin.elim0).mp (tests _ (.eh p))
    exact (Q.holds_elem _ _ _ _).mp t
  have eg : Elementary (insideRel r (ρ 4)) g := by
    intro n p
    have t := (gc.over_iff (Q.elem () p) (x 4) (x 6) ρ rfl rfl Fin.elim0).mp (tests _ (.eg p))
    exact (Q.holds_elem _ _ _ _).mp t
  let k : Inside r (ρ 1) := ⟨ρ 3,s.inDomain⟩
  have high := (Formula.erase_spec hc.code (fun _ u => u) (Q.critAt () Q.v0)
    (x 1) (x 1) (x 5) (push (x 3) Fin.elim0) ρ (push k Fin.elim0)
      rfl rfl rfl (by intro i; cases i using Fin.cases with
                      | zero => rfl
                      | succ j => exact Fin.elim0 j)).mp (tests _ .high)
  have hh := (Q.holds_critAt _ _ _ _).mp high
  have low := (gc.over_iff (Q.crit ()) (x 4) (x 6) ρ rfl rfl Fin.elim0).mp (tests _ .low)
  exact ⟨g,gc,s.model co sep hc eh hh.2.1 hh.2.2 gc eg ((Q.holds_crit _ _ _).mp low)⟩

theorem from_consistency (c : Y.Con (source Zermelo)) :
    ∃ (M : Type) (r : Rel M) (ρ : Val M 7) (g : Inside r (ρ 4) → Inside r (ρ 4)),
      (pureStruct r).models Zermelo ∧ (∀ p, Test p → p.holds (pureStruct r) ρ) ∧
      Represents r (ρ 4) (ρ 6) g ∧ ModelOfZFJ (func r (ρ 4) g) := by
  obtain ⟨M,r,ρ,base,tests⟩ := Diagram.overBase_realize c
  obtain ⟨g,hg,t⟩ := interpret base tests
  exact ⟨M,r,ρ,g,base,tests,hg,t⟩

theorem relative : Y.Con (source Zermelo) → Y.Con ZFJ := by
  intro c
  obtain ⟨_,_,_,_,_,_,_,m⟩ := from_consistency c
  exact Y.model_implies_consistent m

theorem relative_ZF : Y.Con (source ZF) → Y.Con ZFJ := by
  intro c
  exact relative (Y.con_mono c (fun _ h => h.imp (fun t => .base t) id))
#print axioms Diagram.overBase_realize
#print axioms interpret
#print axioms from_consistency
#print axioms relative
#print axioms relative_ZF
#check relative
#check relative_ZF
end Nested
end RJ
