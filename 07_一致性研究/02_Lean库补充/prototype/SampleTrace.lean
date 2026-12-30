import ProjectedChoice
/- 若更大支撑上有一个几乎处处的子集选择，则其在样本上的截面可以由一个固定集合描述。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {U : M → M} {m X D Y g B : M}

def Trace (r : Rel M) (X H : M) :=
  ∀ a, Sub r a H → Sub r a X → ∃ B, r B H ∧ Sub r B X ∧ Meet r a B H
def Missing (r : Rel M) (X H a : M) :=
  Sub r a H ∧ Sub r a X ∧ ¬ ∃ B, r B H ∧ Sub r B X ∧ Meet r a B H
def Reads (r : Rel M) (g x K : M) :=
  ∃ a, Entry r g K a ∧ r x a

namespace Q
open Formula
variable {F : Type} {n : Nat}
def realized (X H a : Term F n) :=
  ex (conj (mem v0 H.up) (conj (sub v0 X.up) (meet a.up v0 H.up)))
def missing (X H a : Term F n) :=
  conj (sub a H) (conj (sub a X) (imp (realized X H a) bot))
def trace (X H : Term F n) :=
  all (imp (sub v0 H.up) (imp (sub v0 X.up) (realized X.up H.up v0)))
def reads (g x K : Term F n) :=
  ex (conj (entry g.up K.up v0) (mem x.up v0))

variable (A : Structure F M) (ρ : Val M n)
@[simp] theorem holds_realized (X H a : Term F n) :
    (realized X H a).holds A ρ ↔ ∃ B, A.mem B (H.eval A ρ) ∧
      Sub A.mem B (X.eval A ρ) ∧ Meet A.mem (a.eval A ρ) B (H.eval A ρ) := by
  simp only [realized,holds,holds_sub,holds_meet,Term.eval_up]
  rfl
@[simp] theorem holds_missing (X H a : Term F n) :
    (missing X H a).holds A ρ ↔ Missing A.mem (X.eval A ρ) (H.eval A ρ) (a.eval A ρ) := by
  simp only [missing,holds,holds_sub,holds_realized]
  rfl
@[simp] theorem holds_trace (X H : Term F n) :
    (trace X H).holds A ρ ↔ Trace A.mem (X.eval A ρ) (H.eval A ρ) := by
  simp only [trace,holds,holds_realized,holds_sub,Term.eval_up]
  rfl
@[simp] theorem holds_reads (g x K : Term F n) :
    (reads g x K).holds A ρ ↔ Reads A.mem (g.eval A ρ) (x.eval A ρ) (K.eval A ρ) := by
  simp only [reads,holds,holds_entry,Term.eval_up]
  rfl
end Q

theorem read_set (z : ZFBase r) (m X g : M) :
    ∃ B, Sub r B X ∧ ∀ x, r x B ↔ r x X ∧ Large r m (Reads r g x) := by
  obtain ⟨B,hb⟩ := z.sep (Q.large v1 (Q.reads v3 v1 v0))
    (push m (push g Fin.elim0)) X
  refine ⟨B,fun x hx => ((hb x).mp hx).1,?_⟩
  intro x
  refine (hb x).trans (and_congr_right fun _ => ?_)
  simp only [Q.holds_large,Q.holds_reads]
  rfl

theorem Measure.fixed_trace (q : Measure r Y m) (z : ZFBase r) (X g : M) :
    ∃ B, Sub r B X ∧ Large r m (fun K =>
      ∀ x, r x K → r x X → (r x B ↔ Reads r g x K)) := by
  obtain ⟨B,sub,hb⟩ := read_set z m X g
  refine ⟨B,sub,?_⟩
  let p : Formula Empty 5 :=
    .imp (.mem v1 v2) (.iff (.mem v1 v3) (Q.reads v4 v1 v0))
  refine q.diag z.expansion p (push X (push B (push g Fin.elim0))) ?_ ?_
  · intro x H
    simp only [p,Formula.holds,Q.holds_reads]
    rfl
  · intro x _
    have split : Large r m (Reads r g x) ∨ Large r m (fun K => ¬ Reads r g x K) :=
      q.split z.expansion (Q.reads v1 v2 v0) (push g (push x Fin.elim0))
        (fun _ => Q.holds_reads _ _ _ _ _)
    rcases split with yes | no
    · exact yes.mono fun K h hx => ⟨fun _ => h,fun _ => (hb x).mpr ⟨hx,yes⟩⟩
    · have absent : ¬ r x B := by
        intro xb
        obtain ⟨_,a,b⟩ := no.compatible q ((hb x).mp xb).2
        exact a b
      exact no.mono fun K h _ => ⟨fun b => (absent b).elim,fun a => (h a).elim⟩

#print axioms Q.holds_trace
#print axioms Q.holds_missing
#print axioms read_set
#print axioms Measure.fixed_trace
end RJ.UF

