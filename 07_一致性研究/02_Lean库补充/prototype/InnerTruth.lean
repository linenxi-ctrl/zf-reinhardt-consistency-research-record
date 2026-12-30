import DualWagner
/- 使用 j 的各个值的并作为候选内模型。初等性比较外域和这个类中相对化的真值。
   只有证明类覆盖全域以后，才能改称自嵌入。 -/
set_option autoImplicit false
namespace RJ.Inner
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {A : SetStructure M} {H : M → Prop} {n m : Nat}

def Hull (A : SetStructure M) (x : M) := ∃ y, A.mem x (A.j y)
def Lands (A : SetStructure M) := ∀ x, Hull A (A.j x)
def into (A : SetStructure M) (h : Lands A) (x : M) : Dom (Hull A) := ⟨A.j x,h x⟩

def inHull (x : Term Unit n) : Formula Unit n := ex (mem x.up (.app () v0))

@[simp] theorem holds_inHull (ρ : Val M n) (x : Term Unit n) :
    (inHull x).holds A ρ ↔ Hull A (x.eval A ρ) := by
  simp only [inHull,holds,Term.eval_up]
  rfl

def rel {n m : Nat} (ts : Fin n → Term Unit m) : Formula Empty n → Formula Unit m
  | .bot => .bot
  | .eq t u => .eq (t.subst Empty.elim ts) (u.subst Empty.elim ts)
  | .mem t u => .mem (t.subst Empty.elim ts) (u.subst Empty.elim ts)
  | .conj p q => .conj (rel ts p) (rel ts q)
  | .disj p q => .disj (rel ts p) (rel ts q)
  | .imp p q => .imp (rel ts p) (rel ts q)
  | .iff p q => .iff (rel ts p) (rel ts q)
  | .all p => .all (.imp (inHull v0) (rel (liftSub ts) p))
  | .ex p => .ex (.conj (inHull v0) (rel (liftSub ts) p))

def pureH (r : Rel M) (H : M → Prop) := pureStruct (relation r H)

theorem term_rel (t : Term Empty n) (ts : Fin n → Term Unit m) (ρ : Val M m)
    (η : Val (Dom H) n) (ag : ∀ i, (ts i).eval A ρ = (η i).val) :
    (t.subst Empty.elim ts).eval A ρ = (t.eval (pureH r H) η).val := by
  cases t with
  | var i => exact ag i
  | app f _ => exact nomatch f

theorem holds_rel (p : Formula Empty n) (ts : Fin n → Term Unit m) (ρ : Val M m)
    (η : Val (Dom (Hull A)) n) (ag : ∀ i, (ts i).eval A ρ = (η i).val) :
    (rel ts p).holds A ρ ↔ p.holds (pureH A.mem (Hull A)) η := by
  have under {m n : Nat} (ts : Fin n → Term Unit m) (ρ : Val M m)
      (η : Val (Dom (Hull A)) n) (ag : ∀ i, (ts i).eval A ρ = (η i).val)
      (x : Dom (Hull A)) :
      ∀ i, (liftSub ts i).eval A (push x.val ρ) = (push x η i).val := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact (Term.eval_up _ _ _ _).trans (ag i)
  induction p generalizing m with
  | bot => rfl
  | eq t u =>
    rw [rel,holds,term_rel (r := A.mem) t ts ρ η ag,term_rel (r := A.mem) u ts ρ η ag,holds]
    exact ⟨Subtype.ext,congrArg Subtype.val⟩
  | mem t u =>
    rw [rel,holds,term_rel (r := A.mem) t ts ρ η ag,term_rel (r := A.mem) u ts ρ η ag]
    rfl
  | conj p q ih jh | disj p q ih jh | imp p q ih jh | iff p q ih jh =>
    simp only [rel,holds,ih ts ρ η ag,jh ts ρ η ag]
  | all p ih =>
    simp only [rel,holds,holds_inHull]
    exact ⟨fun h x => (ih _ _ _ (under _ _ _ ag x)).mp (h x.val x.property),
      fun h x hx => (ih _ _ _ (under _ _ _ ag ⟨x,hx⟩)).mpr (h _)⟩
  | ex p ih =>
    simp only [rel,holds,holds_inHull]
    exact ⟨fun ⟨x,hx,v⟩ => ⟨⟨x,hx⟩,(ih _ _ _ (under _ _ _ ag ⟨x,hx⟩)).mp v⟩,
      fun ⟨x,v⟩ => ⟨x.val,x.property,(ih _ _ _ (under _ _ _ ag x)).mpr v⟩⟩

def IntoElem (A : SetStructure M) (h : Lands A) :=
  ∀ {n} (p : Formula Empty n) (ρ : Val M n),
    p.holds (pureH A.mem (Hull A)) (into A h ∘ ρ) ↔ p.holds (pureStruct A.mem) ρ

def intoElem (p : Formula Empty n) : Sentence Unit :=
  (iff (rel (fun i => .app () (.var i)) p) (p.subst Empty.elim Term.var)).close

theorem holds_intoElem (h : Lands A) (p : Formula Empty n) (τ : Val M 0) :
    (intoElem p).holds A τ ↔ ∀ ρ : Val M n,
      p.holds (pureH A.mem (Hull A)) (into A h ∘ ρ) ↔ p.holds (pureStruct A.mem) ρ := by
  rw [intoElem,holds_close]
  apply forall_congr'
  intro ρ
  rw [holds,holds_rel p _ ρ (into A h ∘ ρ) (fun _ => rfl),holds_subst,reduct_empty]
  rfl

theorem IntoElem.sentence {h : Lands A} (el : IntoElem A h) (p : Sentence Empty)
    (τ : Val (Dom (Hull A)) 0) :
    p.holds (pureH A.mem (Hull A)) τ ↔ p.holds (pureStruct A.mem) Fin.elim0 := by
  have eq : τ = into A h ∘ Fin.elim0 := funext (fun i => Fin.elim0 i)
  rw [eq]
  exact el p _

theorem IntoElem.base {h : Lands A} (el : IntoElem A h) (z : ZFBase A.mem) :
    ZFBase (relation A.mem (Hull A)) := by
  obtain ⟨x,_⟩ := z.core.empty
  exact ZFBase.iff_models.mpr ⟨⟨into A h x⟩,fun p hp τ => (el.sentence p τ).mpr
    ((ZFBase.iff_models.mp z).2 _ hp Fin.elim0)⟩

theorem IntoElem.dual {h : Lands A} (el : IntoElem A h) (k : DualKW A.mem) :
    DualKW (relation A.mem (Hull A)) :=
  (holds_dualKW (pureH A.mem (Hull A)) Fin.elim0).mp
    ((el.sentence dualKW Fin.elim0).mpr ((holds_dualKW _ _).mpr k))

#print axioms holds_rel
#print axioms holds_intoElem
#print axioms IntoElem.sentence
#print axioms IntoElem.base
#print axioms IntoElem.dual
end RJ.Inner
