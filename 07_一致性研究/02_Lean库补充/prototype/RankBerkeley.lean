import RelationFormulas
/- Goldberg §2.2 的非退化版本。每个高度、每个临界点下界单独取一张集合图。
   只对秩段量化，不对任意传递集量化，也没有预先指定目标模型。 -/
set_option autoImplicit false
namespace RJ

universe u
variable {M : Type u}
def UncountableCard (r : Rel M) (κ : M) :=
  IsCardinal r κ ∧ ∃ w, r w κ ∧ InductiveSet r w

def GraphCritical (r : Rel M) (D G κ : M) :=
  r κ D ∧ Ord r κ ∧ (∀ x, r x κ → Entry r G x x) ∧
    ∃ y, r y D ∧ Entry r G κ y ∧ r κ y

def SelfGraph (r : Rel M) (D G κ : M) :=
  GraphFn r D G ∧ GraphCritical r D G κ ∧ Sat.InternalElem r D G

def RankBerkeley (r : Rel M) (b : M) :=
  UncountableCard r b ∧ ∀ a δ, r a b → Ord r δ → (b = δ ∨ r b δ) →
    ∀ D, RankAt r δ D → ∃ κ G, r a κ ∧ r κ b ∧ SelfGraph r D G κ

def TwoRB (r : Rel M) :=
  ∃ b d, r b d ∧ RankBerkeley r b ∧ RankBerkeley r d

namespace Q
open Formula
variable {n : Nat}

def isCardinal (b : Term Empty n) : Formula Empty n :=
  conj (ord b) (all (imp (ord v0) (imp (mem v0 b.up) (all (imp (onto v0 v1 b.up.up) bot)))))

@[simp] theorem holds_isCardinal (r : Rel M) (ρ : Val M n) (b : Term Empty n) :
    (isCardinal b).holds (pureStruct r) ρ ↔
      IsCardinal r (b.eval (pureStruct r) ρ) := by
  simp only [isCardinal,holds,holds_ord,holds_onto,Term.eval_up]
  rfl

def uncountableCard (b : Term Empty n) : Formula Empty n :=
  conj (isCardinal b) (ex (conj (mem v0 b.up) (inductiveSet v0)))

@[simp] theorem holds_uncountableCard (r : Rel M) (ρ : Val M n) (b : Term Empty n) :
    (uncountableCard b).holds (pureStruct r) ρ ↔
      UncountableCard r (b.eval (pureStruct r) ρ) := by
  simp only [uncountableCard,holds,holds_isCardinal,holds_inductiveSet,Term.eval_up]
  rfl

def graphCritical (D G k : Term Empty n) : Formula Empty n :=
  conj (mem k D)
    (conj (ord k)
      (conj (all (imp (mem v0 k.up) (entry G.up v0 v0)))
        (ex (conj (mem v0 D.up) (conj (entry G.up k.up v0) (mem k.up v0))))))

@[simp] theorem holds_graphCritical (r : Rel M) (ρ : Val M n) (D G k : Term Empty n) :
    (graphCritical D G k).holds (pureStruct r) ρ ↔
      GraphCritical r (D.eval (pureStruct r) ρ) (G.eval (pureStruct r) ρ) (k.eval (pureStruct r) ρ) := by
  simp only [graphCritical,holds,holds_ord,holds_entry,Term.eval_up]
  rfl

def selfGraph (D G k : Term Empty n) : Formula Empty n :=
  conj (graphFn D G) (conj (graphCritical D G k) (internalElem D G))

@[simp] theorem holds_selfGraph (r : Rel M) (ρ : Val M n) (D G k : Term Empty n) :
    (selfGraph D G k).holds (pureStruct r) ρ ↔
      SelfGraph r (D.eval (pureStruct r) ρ) (G.eval (pureStruct r) ρ) (k.eval (pureStruct r) ρ) := by
  simp only [selfGraph,holds,holds_graphFn,holds_graphCritical,holds_internalElem]
  rfl

def rankBerkeley (b : Term Empty n) : Formula Empty n :=
  conj (uncountableCard b)
    (all (all (imp (mem v1 b.up.up)
          (imp (ord v0)
            (imp (disj (eq b.up.up v0) (mem b.up.up v0))
              (all (imp (rankAt v1 v0)
                  (ex (ex
                      (conj (mem v4 v1) (conj (mem v1 b.up.up.up.up.up) (selfGraph v2 v0 v1))))))))))))

@[simp] theorem holds_rankBerkeley (r : Rel M) (ρ : Val M n) (b : Term Empty n) :
    (rankBerkeley b).holds (pureStruct r) ρ ↔
      RankBerkeley r (b.eval (pureStruct r) ρ) := by
  simp only [rankBerkeley,holds,holds_uncountableCard,holds_ord,holds_rankAt,holds_selfGraph,Term.eval_up]
  rfl

def twoRB : Sentence Empty :=
  ex (ex (conj (mem v1 v0) (conj (rankBerkeley v1) (rankBerkeley v0))))

theorem holds_twoRB (r : Rel M) (τ : Val M 0) :
    twoRB.holds (pureStruct r) τ ↔ TwoRB r := by
  simp only [twoRB,holds,holds_rankBerkeley]
  rfl
end Q

def extendZF (q : Sentence Empty) : Theory Empty := fun p => ZF p ∨ p = q

theorem extendZF_iff {q : Sentence Empty} {r : Rel M} :
    (pureStruct r).models (extendZF q) ↔ ZFBase r ∧ q.holds (pureStruct r) Fin.elim0 := by
  constructor
  · intro h
    exact ⟨ZFBase.iff_models.mpr ⟨h.1,fun p hp => h.2 p (.inl hp)⟩,
      h.2 _ (.inr rfl) Fin.elim0⟩
  · rintro ⟨z,s⟩
    refine ⟨(ZFBase.iff_models.mp z).1,?_⟩
    rintro p (h | rfl) τ
    · exact (ZFBase.iff_models.mp z).2 p h τ
    · have e : τ = Fin.elim0 := funext fun i => Fin.elim0 i
      exact e.symm ▸ s

abbrev S_twoRB : Theory Empty := extendZF Q.twoRB

#print axioms Q.holds_isCardinal
#print axioms Q.holds_uncountableCard
#print axioms Q.holds_graphCritical
#print axioms Q.holds_selfGraph
#print axioms Q.holds_rankBerkeley
#print axioms Q.holds_twoRB
#print axioms extendZF_iff
#check S_twoRB
end RJ
