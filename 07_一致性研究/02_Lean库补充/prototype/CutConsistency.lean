import CutCore
import YBridge
/- 双嵌入的一阶来源。符号 false 解释 g，true 解释 h。仅对 g 扩充分离。
   这里没有外层替代，也没有把满足目标作为来源公理。 -/
set_option autoImplicit false
namespace RJ
universe u
namespace Q
open Formula
def lowSym (_ : Unit) : Bool := false

def outerSep {n : Nat} (p : Formula Unit (n+1)) : Sentence Bool :=
  (sep p).subst lowSym Fin.elim0

def cutAt {n : Nat} (b : Term Bool n) : Formula Bool n :=
  conj (trans b) (conj
    (all (imp (mem v0 b.up) (eq (.app true v0) v0)))
    (all (imp (sub v0 b.up) (imp (eq (.app true v0) v0) (mem v0 b.up)))))

def lowerAt {n : Nat} (b : Term Bool n) : Formula Bool n :=
  conj (eq (.app false b) b) (ex (conj (mem v0 b.up) (critAt false v0)))

def cutSentence : Sentence Bool :=
  ex (conj (cutAt v0) (conj (lowerAt v0)
    (ex (conj (mem v0 v1) (inductiveSet v0)))))

variable {M : Type u} (A : Structure Bool M)

theorem holds_outerSep {n : Nat} (p : Formula Unit (n+1)) (τ : Val M 0) :
    (outerSep p).holds A τ ↔ ∀ ρ : Val M n, ∀ a,
      Separates A.mem a (fun x => p.holds (A.reduct lowSym) (push x ρ)) := by
  rw [outerSep, holds_subst, holds_sep]
  rfl

theorem holds_cutAt {n : Nat} (b : Term Bool n) (ρ : Val M n) :
    (cutAt b).holds A ρ ↔ Cut A.mem (A.op true) (b.eval A ρ) := by
  simp only [cutAt, holds, holds_trans, holds_sub, Term.eval_up]
  exact ⟨fun ⟨x,y,z⟩ => ⟨x,y,z⟩, fun k => ⟨k.trans,k.fix,k.absorb⟩⟩

theorem holds_lowerAt {n : Nat} (b : Term Bool n) (ρ : Val M n) :
    (lowerAt b).holds A ρ ↔ Lower A.mem (A.op false) (b.eval A ρ) := by
  simp only [lowerAt, holds, holds_critAt, Term.eval_up]
  exact ⟨fun ⟨x,y⟩ => ⟨x,y⟩, fun k => ⟨k.fixed,k.small⟩⟩

theorem holds_cutSentence (τ : Val M 0) :
    cutSentence.holds A τ ↔ ∃ B, Cut A.mem (A.op true) B ∧ Lower A.mem (A.op false) B ∧
      ∃ w, A.mem w B ∧ InductiveSet A.mem w := by
  simp only [cutSentence, holds, holds_cutAt, holds_lowerAt, holds_inductiveSet]
  rfl
end Q

inductive SCut : Theory Bool where
  | core : SCut Q.core
  | sep {n} (p : Formula Unit (n+1)) : SCut (Q.outerSep p)
  | elem {n} (f : Bool) (p : Formula Empty n) : SCut (Q.elem f p)
  | cut : SCut Q.cutSentence

variable {M : Type u}
structure CutSource (A : Structure Bool M) : Prop where
  core : Core A.mem
  sep : Separation (A.reduct Q.lowSym)
  elem : ∀ f, Elementary A.mem (A.op f)
  witness : ∃ B, Cut A.mem (A.op true) B ∧ Lower A.mem (A.op false) B ∧
    ∃ w, A.mem w B ∧ InductiveSet A.mem w

theorem scut_iff (A : Structure Bool M) : A.models SCut ↔ CutSource A := by
  constructor
  · rintro ⟨_,h⟩
    exact ⟨(Q.holds_core A Fin.elim0).mp (h _ .core Fin.elim0),
      fun p => (Q.holds_outerSep A p Fin.elim0).mp (h _ (.sep p) Fin.elim0),
      fun f {_} p => (Q.holds_elem A f p Fin.elim0).mp (h _ (.elem f p) Fin.elim0),
      (Q.holds_cutSentence A Fin.elim0).mp (h _ .cut Fin.elim0)⟩
  · intro h
    obtain ⟨b,_⟩ := h.witness
    refine ⟨⟨b⟩,?_⟩
    intro p hp τ
    cases hp with
    | core => exact (Q.holds_core A τ).mpr h.core
    | sep p => exact (Q.holds_outerSep A p τ).mpr (h.sep p)
    | elem f p => exact (Q.holds_elem A f p τ).mpr (h.elem f p)
    | cut => exact (Q.holds_cutSentence A τ).mpr h.witness

theorem scut_interpret {A : Structure Bool M} (h : A.models SCut) :
    ∃ (B : M) (s : Stable (A.reduct Q.lowSym) B),
      ModelOfZFJ ((A.reduct Q.lowSym).slice B s) := by
  have c := (scut_iff A).mp h
  obtain ⟨b,k,l,i⟩ := c.witness
  exact ⟨b, _, Cut.model (A := A.reduct Q.lowSym) k c.core (c.elem true)
    (c.elem false) c.sep i l⟩

theorem con_scut_implies_con_zfj : Y.Con SCut → Y.Con ZFJ := by
  intro c
  obtain ⟨M,A,h⟩ := Y.completeness Y.boolCode c
  obtain ⟨B,s,t⟩ := scut_interpret h
  exact Y.model_implies_consistent t

#print axioms scut_iff
#print axioms scut_interpret
#print axioms con_scut_implies_con_zfj
#check scut_interpret
#check con_scut_implies_con_zfj
end RJ
