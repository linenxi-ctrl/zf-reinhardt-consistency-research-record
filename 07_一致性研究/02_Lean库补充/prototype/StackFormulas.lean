import RelationSemantics
/- 栈、投影和同步代入的纯成员语言公式。 -/
set_option autoImplicit false
namespace RJ
namespace Q
open Formula
universe u
variable {M : Type u} {n : Nat}
abbrev v5 {F : Type} : Term F (n+6) := .var ⟨5, by omega⟩
abbrev v6 {F : Type} : Term F (n+7) := .var ⟨6, by omega⟩
abbrev v7 {F : Type} : Term F (n+8) := .var ⟨7, by omega⟩
abbrev v8 {F : Type} : Term F (n+9) := .var ⟨8, by omega⟩

def stacks (D U : Term Empty n) : Formula Empty n :=
  all (imp (mem v0 U.up)
      (all (imp (mem v0 D.up.up) (all (imp (kpair v0 v1 v2) (mem v0 U.up.up.up))))))

@[simp] theorem holds_stacks (r : Rel M) (ρ : Val M n) (D U : Term Empty n) :
    (stacks D U).holds (pureStruct r) ρ ↔
      Sat.Stacks r (D.eval (pureStruct r) ρ) (U.eval (pureStruct r) ρ) := by
  simp only [stacks,holds,holds_kpair,Term.eval_up]
  rfl

def heads (D U P : Term Empty n) : Formula Empty n :=
  ex (conj (mem v0 P.up)
      (all (imp (mem v0 U.up.up)
          (all (imp (mem v0 D.up.up.up)
              (all (imp (kpair v0 v1 v2)
                  (all (imp (mem v0 D.up.up.up.up.up) (iff (entry v4 v1 v0) (eq v2 v0)))))))))))

@[simp] theorem holds_heads (r : Rel M) (ρ : Val M n) (D U P : Term Empty n) :
    (heads D U P).holds (pureStruct r) ρ ↔
      Sat.Heads r (D.eval (pureStruct r) ρ) (U.eval (pureStruct r) ρ) (P.eval (pureStruct r) ρ) := by
  simp only [heads,holds,holds_kpair,holds_entry,Term.eval_up]
  rfl

def shifts (D U P : Term Empty n) : Formula Empty n :=
  all (imp (mem v0 P.up)
      (ex (conj (mem v0 P.up.up)
          (all (imp (mem v0 U.up.up.up)
              (all (imp (mem v0 D.up.up.up.up)
                  (all (imp (kpair v0 v1 v2)
                      (all (imp (mem v0 D.up.up.up.up.up.up)
                      (iff (entry v4 v1 v0) (entry v5 v3 v0)))))))))))))

@[simp] theorem holds_shifts (r : Rel M) (ρ : Val M n) (D U P : Term Empty n) :
    (shifts D U P).holds (pureStruct r) ρ ↔
      Sat.Shifts r (D.eval (pureStruct r) ρ) (U.eval (pureStruct r) ρ) (P.eval (pureStruct r) ρ) := by
  simp only [shifts,holds,holds_kpair,holds_entry,Term.eval_up]
  rfl

def starts (U L : Term Empty n) : Formula Empty n :=
  ex (ex (conj (mem v1 U.up.up) (conj (mem v0 U.up.up) (entry L.up.up v1 v0))))

@[simp] theorem holds_starts (r : Rel M) (ρ : Val M n) (U L : Term Empty n) :
    (starts U L).holds (pureStruct r) ρ ↔
      Sat.Start r (U.eval (pureStruct r) ρ) (L.eval (pureStruct r) ρ) := by
  simp only [starts,holds,holds_entry,Term.eval_up]
  rfl

def lifts (D G U L : Term Empty n) : Formula Empty n :=
  all (all (imp (mem v1 U.up.up)
        (imp (mem v0 U.up.up)
          (imp (entry L.up.up v1 v0)
            (all (all (imp (mem v1 D.up.up.up.up)
                  (imp (mem v0 D.up.up.up.up)
                    (imp (entry G.up.up.up.up v1 v0)
                      (all (all (imp (kpair v1 v3 v5)
                      (imp (kpair v0 v2 v4) (entry L.up.up.up.up.up.up v1 v0))))))))))))))

@[simp] theorem holds_lifts (r : Rel M) (ρ : Val M n) (D G U L : Term Empty n) :
    (lifts D G U L).holds (pureStruct r) ρ ↔
      Sat.Lift r (D.eval (pureStruct r) ρ) (G.eval (pureStruct r) ρ) (U.eval (pureStruct r) ρ) (L.eval (pureStruct r) ρ) := by
  simp only [lifts,holds,holds_entry,holds_kpair,Term.eval_up]
  rfl

#print axioms holds_stacks
#print axioms holds_heads
#print axioms holds_shifts
#print axioms holds_starts
#print axioms holds_lifts
end Q
end RJ
