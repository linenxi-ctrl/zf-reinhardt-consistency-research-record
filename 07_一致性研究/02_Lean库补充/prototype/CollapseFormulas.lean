import CollapseGraph
/- 所有副本和坍缩图都由模型内集合量化。公式不提及全域函数。 -/
set_option autoImplicit false
namespace RJ.UF.Q
open RJ.Q Formula
universe u
variable {M : Type u} {F : Type} {n : Nat}

def predImage (H g u x : Term F n) :=
  all (iff (mem v0 x.up)
    (ex (conj (mem v0 H.up.up) (conj (mem v0 u.up.up) (entry g.up.up v0 v1)))))

def injectiveOn (g H : Term F n) :=
  all (imp (mem v0 H.up) (all (imp (mem v0 H.up.up) (all
    (imp (entry g.up.up.up v2 v0) (imp (entry g.up.up.up v1 v0) (eq v2 v1)))))))

def collapse (D H g : Term F n) :=
  conj (singleOn g H)
    (conj (all (imp (mem v0 H.up)
      (ex (conj (entry g.up.up v1 v0) (predImage H.up.up g.up.up v1 v0)))))
    (conj (injectiveOn g H) (rangeOn g H D)))

def isCopy (D H : Term F n) :=
  ex (collapse D.up H.up v0)

def liftValue (D H x u : Term F n) :=
  conj (mem u H) (ex (conj (collapse D.up H.up v0) (entry v0 u.up x.up)))

variable (A : Structure F M) (ρ : Val M n)
@[simp] theorem holds_predImage (H g u x : Term F n) :
    (predImage H g u x).holds A ρ ↔
    PredImage A.mem (H.eval A ρ) (g.eval A ρ) (u.eval A ρ) (x.eval A ρ) := by
  simp only [predImage,holds,holds_entry,Term.eval_up]
  rfl

@[simp] theorem holds_injectiveOn (g H : Term F n) :
    (injectiveOn g H).holds A ρ ↔ InjectiveOn A.mem (g.eval A ρ) (H.eval A ρ) := by
  simp only [injectiveOn,holds,holds_entry,Term.eval_up]
  rfl

@[simp] theorem holds_collapse (D H g : Term F n) :
    (collapse D H g).holds A ρ ↔ Collapse A.mem (D.eval A ρ) (H.eval A ρ) (g.eval A ρ) := by
  simp only [collapse,holds,holds_singleOn,holds_entry,holds_predImage,holds_injectiveOn,
    holds_rangeOn,Term.eval_up]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,b,c,d⟩
  · intro h
    exact ⟨h.single,h.total,h.inj,h.onto⟩

@[simp] theorem holds_isCopy (D H : Term F n) :
    (isCopy D H).holds A ρ ↔ IsCopy A.mem (D.eval A ρ) (H.eval A ρ) := by
  simp only [isCopy,holds,holds_collapse,Term.eval_up]
  rfl

@[simp] theorem holds_liftValue (D H x u : Term F n) :
    (liftValue D H x u).holds A ρ ↔
    Lift A.mem (D.eval A ρ) (H.eval A ρ) (x.eval A ρ) (u.eval A ρ) := by
  simp only [liftValue,holds,holds_collapse,holds_entry,Term.eval_up]
  rfl

#print axioms holds_collapse
#print axioms holds_isCopy
#print axioms holds_liftValue
end RJ.UF.Q

