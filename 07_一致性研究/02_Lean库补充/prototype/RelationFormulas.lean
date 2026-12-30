import StackFormulas
/- 有限个一阶条件表达集合域上的初等性。没有外部公式码或真类参数。 -/
set_option autoImplicit false
namespace RJ
namespace Q
open Formula
universe u
variable {M : Type u} {n : Nat}

def atomsEq (D U P F : Term Empty n) : Formula Empty n :=
  all (all (imp (mem v1 P.up.up)
        (imp (mem v0 P.up.up)
          (ex (conj (mem v0 F.up.up.up)
              (all (imp (mem v0 U.up.up.up.up)
                  (iff (mem v0 v1)
                    (ex (ex (conj (mem v1 D.up.up.up.up.up.up)
                      (conj (mem v0 D.up.up.up.up.up.up)
                      (conj (entry v5 v2 v1) (conj (entry v4 v2 v0) (eq v1 v0)))))))))))))))

@[simp] theorem holds_atomsEq (r : Rel M) (ρ : Val M n) (D U P F : Term Empty n) :
    (atomsEq D U P F).holds (pureStruct r) ρ ↔
      Sat.Atoms r (D.eval (pureStruct r) ρ) (U.eval (pureStruct r) ρ) (P.eval (pureStruct r) ρ) (F.eval (pureStruct r) ρ) Eq := by
  simp only [atomsEq,holds,holds_entry,Term.eval_up]
  rfl

def atomsMem (D U P F : Term Empty n) : Formula Empty n :=
  all (all (imp (mem v1 P.up.up)
        (imp (mem v0 P.up.up)
          (ex (conj (mem v0 F.up.up.up)
              (all (imp (mem v0 U.up.up.up.up)
                  (iff (mem v0 v1)
                    (ex (ex (conj (mem v1 D.up.up.up.up.up.up)
                      (conj (mem v0 D.up.up.up.up.up.up)
                      (conj (entry v5 v2 v1) (conj (entry v4 v2 v0) (mem v1 v0)))))))))))))))

@[simp] theorem holds_atomsMem (r : Rel M) (ρ : Val M n) (D U P F : Term Empty n) :
    (atomsMem D U P F).holds (pureStruct r) ρ ↔
      Sat.Atoms r (D.eval (pureStruct r) ρ) (U.eval (pureStruct r) ρ) (P.eval (pureStruct r) ρ) (F.eval (pureStruct r) ρ) r := by
  simp only [atomsMem,holds,holds_entry,Term.eval_up]
  rfl

def bottomRel (U F : Term Empty n) : Formula Empty n :=
  ex (conj (mem v0 F.up) (all (imp (mem v0 U.up.up) (imp (mem v0 v1) bot))))

@[simp] theorem holds_bottomRel (r : Rel M) (ρ : Val M n) (U F : Term Empty n) :
    (bottomRel U F).holds (pureStruct r) ρ ↔
      Sat.Bottom r (U.eval (pureStruct r) ρ) (F.eval (pureStruct r) ρ) := by
  simp only [bottomRel,holds,Term.eval_up]
  rfl

def impRel (U F : Term Empty n) : Formula Empty n :=
  all (all (imp (mem v1 F.up.up)
        (imp (mem v0 F.up.up)
          (ex (conj (mem v0 F.up.up.up)
              (all
                (imp (mem v0 U.up.up.up.up) (iff (mem v0 v1) (imp (mem v0 v3) (mem v0 v2))))))))))

@[simp] theorem holds_impRel (r : Rel M) (ρ : Val M n) (U F : Term Empty n) :
    (impRel U F).holds (pureStruct r) ρ ↔
      Sat.Implies r (U.eval (pureStruct r) ρ) (F.eval (pureStruct r) ρ) := by
  simp only [impRel,holds,Term.eval_up]
  rfl

def allRel (D U F : Term Empty n) : Formula Empty n :=
  all (imp (mem v0 F.up)
      (ex (conj (mem v0 F.up.up)
          (all (imp (mem v0 U.up.up.up)
              (iff (mem v0 v1)
                (all (imp (mem v0 D.up.up.up.up) (all (imp (kpair v0 v1 v2) (mem v0 v4)))))))))))

@[simp] theorem holds_allRel (r : Rel M) (ρ : Val M n) (D U F : Term Empty n) :
    (allRel D U F).holds (pureStruct r) ρ ↔
      Sat.ForallD r (D.eval (pureStruct r) ρ) (U.eval (pureStruct r) ρ) (F.eval (pureStruct r) ρ) := by
  simp only [allRel,holds,holds_kpair,Term.eval_up]
  rfl

def preserve (U F L : Term Empty n) : Formula Empty n :=
  all (all (imp (mem v1 U.up.up)
        (imp (mem v0 U.up.up)
          (imp (entry L.up.up v1 v0)
            (all (imp (mem v0 F.up.up.up) (iff (mem v1 v0) (mem v2 v0))))))))

@[simp] theorem holds_preserve (r : Rel M) (ρ : Val M n) (U F L : Term Empty n) :
    (preserve U F L).holds (pureStruct r) ρ ↔
      Sat.Preserve r (U.eval (pureStruct r) ρ) (F.eval (pureStruct r) ρ) (L.eval (pureStruct r) ρ) := by
  simp only [preserve,holds,holds_entry,Term.eval_up]
  rfl

def relFamily (D U P F : Term Empty n) : Formula Empty n :=
  conj (stacks D U)
    (conj (heads D U P)
      (conj (shifts D U P)
        (conj (atomsEq D U P F)
          (conj (atomsMem D U P F) (conj (bottomRel U F) (conj (impRel U F) (allRel D U F)))))))

@[simp] theorem holds_relFamily (r : Rel M) (ρ : Val M n) (D U P F : Term Empty n) :
    (relFamily D U P F).holds (pureStruct r) ρ ↔
      Sat.Family r (D.eval (pureStruct r) ρ) (U.eval (pureStruct r) ρ) (P.eval (pureStruct r) ρ) (F.eval (pureStruct r) ρ) := by
  simp only [relFamily,holds,holds_stacks,holds_heads,holds_shifts,holds_atomsEq,holds_atomsMem,holds_bottomRel,holds_impRel,holds_allRel]
  exact ⟨fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩,
    fun h => ⟨h.stacks,h.heads,h.shifts,h.eq,h.mem,h.bot,h.imp,h.all⟩⟩

def internalElem (D G : Term Empty n) : Formula Empty n :=
  ex (ex (ex (ex (conj (relFamily D.up.up.up.up v3 v2 v1)
            (conj (starts v3 v0)
              (conj (lifts D.up.up.up.up G.up.up.up.up v3 v0) (preserve v3 v1 v0)))))))

@[simp] theorem holds_internalElem (r : Rel M) (ρ : Val M n) (D G : Term Empty n) :
    (internalElem D G).holds (pureStruct r) ρ ↔
      Sat.InternalElem r (D.eval (pureStruct r) ρ) (G.eval (pureStruct r) ρ) := by
  simp only [internalElem,holds,holds_relFamily,holds_starts,holds_lifts,holds_preserve,Term.eval_up]
  rfl

#print axioms holds_atomsEq
#print axioms holds_atomsMem
#print axioms holds_bottomRel
#print axioms holds_impRel
#print axioms holds_allRel
#print axioms holds_preserve
#print axioms holds_relFamily
#print axioms holds_internalElem
end Q
end RJ
