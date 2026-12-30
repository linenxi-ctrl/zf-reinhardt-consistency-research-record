import StandardRankModel
/- 将标准函数语言中的局部图条件翻译成同一张集合图的 StandardSelfGraph。
   该接口不声称来源句子已给出这些字段，也不包含任何目标理论公理。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {δ D G κ t : M} {j : M → M}

def JGraph (r : Rel M) (j : M → M) (D G : M) : Prop :=
  ∀ x y, Entry r G x y ↔ r x D ∧ r y D ∧ j x = y

def JLocal (r : Rel M) (j : M → M) (D κ : M) : Prop :=
  r κ D ∧ Ord r κ ∧ (∀ x, r x κ → j x = x) ∧ r κ (j κ) ∧
    (∀ x, r x D → r (j x) D)

namespace Q
open Formula
variable {n : Nat}

def jLocal (D κ : Term Unit n) : Formula Unit n :=
  conj (mem κ D)
    (conj (ord κ)
      (conj (all (imp (mem v0 κ.up) (eq (.app () v0) v0)))
        (conj (mem κ (.app () κ))
          (all (imp (mem v0 D.up) (mem (.app () v0) D.up))))))

@[simp] theorem holds_jLocal (A : Structure Unit M) (ρ : Val M n)
    (D κ : Term Unit n) :
    (jLocal D κ).holds A ρ ↔
      JLocal A.mem (A.op ()) (D.eval A ρ) (κ.eval A ρ) := by
  simp only [jLocal,holds,holds_ord,Term.eval_up]
  rfl

def jGraph (D G : Term Unit n) : Formula Unit n :=
  all (all (iff (entry G.up.up v1 v0)
    (conj (mem v1 D.up.up)
      (conj (mem v0 D.up.up) (eq (.app () v1) v0)))))

@[simp] theorem holds_jGraph (A : Structure Unit M) (ρ : Val M n)
    (D G : Term Unit n) :
    (jGraph D G).holds A ρ ↔
      JGraph A.mem (A.op ()) (D.eval A ρ) (G.eval A ρ) := by
  simp only [jGraph,holds,holds_entry,Term.eval_up]
  rfl

end Q

def restrictFunction (r : Rel M) (j : M → M) (D : M)
    (closed : ∀ x, r x D → r (j x) D) : Inside r D → Inside r D :=
  fun x => ⟨j x.val, closed x.val x.property⟩

theorem JGraph.represents (hg : JGraph r j D G)
    (closed : ∀ x, r x D → r (j x) D) :
    Represents r D G (restrictFunction r j D closed) := by
  intro x y
  rw [hg]
  constructor
  · rintro ⟨_,_,e⟩
    exact Subtype.ext e
  · intro e
    exact ⟨x.property,y.property,congrArg Subtype.val e⟩

theorem JLocal.graphCritical (hl : JLocal r j D κ)
    (hg : JGraph r j D G) (tr : Trans r D) :
    GraphCritical r D G κ := by
  rcases hl with ⟨κD,ord,fix,up,closed⟩
  refine ⟨κD,ord,?_,?_⟩
  · intro x hx
    apply (hg x x).mpr
    exact ⟨tr κ κD x hx, tr κ κD x hx, fix x hx⟩
  · refine ⟨j κ,closed κ κD,(hg κ (j κ)).mpr ⟨κD,closed κ κD,rfl⟩,up⟩

theorem JLocal.standardSelfGraph (hl : JLocal r j D κ)
    (hg : JGraph r j D G)
    (tr : Trans r D)
    (el : Elementary (insideRel r D)
      (restrictFunction r j D hl.2.2.2.2)) :
    StandardSelfGraph r D G κ := by
  refine ⟨restrictFunction r j D hl.2.2.2.2, hg.represents hl.2.2.2.2, el, ?_⟩
  exact hl.graphCritical hg tr

theorem JLocal.criticalWitness (hl : JLocal r j D κ) :
    CriticalWitness (insideRel r D) (restrictFunction r j D hl.2.2.2.2) := by
  rcases hl with ⟨κD,ord,fix,up,closed⟩
  let k : Inside r D := ⟨κ,κD⟩
  have ok : Ord (insideRel r D) k := Ord.down ord
  have fk : FixesBelow (insideRel r D) (restrictFunction r j D closed) k := by
    intro x hx
    apply Subtype.ext
    exact fix x.val hx
  have uk : insideRel r D k (restrictFunction r j D closed k) := by
    change r κ (j κ)
    exact up
  exact ⟨k,ok,fk,uk⟩

theorem Tower.standard_model_of_jlocal (s : Tower r t δ D) (lim : LimitHeight r δ)
    (c : Core r) (sep : Separation (pureStruct r))
    (inf : ∃ z, r z D ∧ InductiveSet r z) (bound : NoCofinal r D δ)
    (hl : JLocal r j D κ) (hg : JGraph r j D G)
    (el : Elementary (insideRel r D)
      (restrictFunction r j D hl.2.2.2.2)) :
    ModelOfZFJ (func r D (restrictFunction r j D hl.2.2.2.2)) := by
  let g := restrictFunction r j D hl.2.2.2.2
  have cod : Represents r D G g := hg.represents hl.2.2.2.2
  have cp : CriticalWitness (insideRel r D) g := hl.criticalWitness
  exact (s.rank_model lim c sep inf bound cod el cp).2.2.2

#print axioms JGraph.represents
#print axioms JLocal.graphCritical
#print axioms JLocal.standardSelfGraph
#print axioms JLocal.criticalWitness
#print axioms Tower.standard_model_of_jlocal
#print axioms Q.holds_jLocal
#print axioms Q.holds_jGraph
#check JLocal.standardSelfGraph
end RJ
