import ReinhardtPrototype
import YesMetaZFC.Model.Henkin.StrongCompleteness
import YesMetaZFC.Model.Henkin.SyntaxNatCoding
/- 将全部参数编入 YesMetaZFC 的 bound 栈。闭句使用唯一的空环境。 -/
set_option autoImplicit false
namespace RJ.Y
open YesMetaZFC.Logic
open YesMetaZFC.Automation.SyntaxNatCoding
universe u
variable {F : Type} {M : Type u} {n : Nat}
abbrev sig (F : Type) : Signature where
  SortSymbol := Unit
  FuncSymbol := F
  RelSymbol := Unit
  funcDomain := fun _ => [()]
  funcCodomain := fun _ => ()
  relDomain := fun _ => [(),()]

def stack : Nat → List Unit
  | 0 => []
  | k+1 => () :: stack k

def slot : {n : Nat} → Fin n → FirstOrder.Variable (stack n) ()
  | 0, i => Fin.elim0 i
  | k+1, i => Fin.cases .here (fun j : Fin k => .there (slot j)) i

def trTerm : Term F n → FirstOrder.Term (sig F) (stack n) [] ()
  | .var i => .bvar (slot i)
  | .app f t => .app f (.cons (trTerm t) .nil)

def tr : {n : Nat} → Formula F n → FirstOrder.Formula (sig F) (stack n) []
  | _, .bot => .falsum
  | _, .eq t s => .equal (trTerm t) (trTerm s)
  | _, .mem t s => .rel () (.cons (trTerm t) (.cons (trTerm s) .nil))
  | _, .conj p q => .conj (tr p) (tr q)
  | _, .disj p q => .disj (tr p) (tr q)
  | _, .imp p q => .imp (tr p) (tr q)
  | _, .iff p q => .iff (tr p) (tr q)
  | _, .all p => .forallE () (tr p)
  | _, .ex p => .existsE () (tr p)

def theory (T : Theory F) : FirstOrder.Theory (sig F) :=
  fun s => ∃ p, T p ∧ tr p = s

abbrev YStruct (F : Type) := FirstOrder.Structure.{0,0,0,u} (sig F)
variable (B : YStruct.{u} F)
def read : Structure F (B.Carrier ()) where
  mem x y := B.relInterp () (.cons x (.cons y .nil))
  op f x := B.funcInterp f (.cons x .nil)

def present (A : Structure F M) (ne : Nonempty M) : YStruct.{u} F where
  Carrier := fun _ => M
  nonempty := fun _ => ne
  funcInterp f xs := match xs with | .cons x .nil => A.op f x
  relInterp _ xs := match xs with | .cons x (.cons y .nil) => A.mem x y

theorem read_present (A : Structure F M) (ne : Nonempty M) :
    read (present A ne) = A := rfl

noncomputable def env (η : FirstOrder.Env B (stack n) []) : Val (B.Carrier ()) n :=
  fun i => η.boundVal (slot i)

theorem env_push (η : FirstOrder.Env B (stack n) []) (x : B.Carrier ()) :
    env B (n := n+1) (η.pushBound x) = push x (env B η) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem eval_trTerm (η : FirstOrder.Env B (stack n) []) (t : Term F n) :
    (trTerm t).eval η = t.eval (read B) (env B η) := by
  induction t with
  | var i => rfl
  | app f t ih =>
    simp only [trTerm, FirstOrder.Term.eval, FirstOrder.Arguments.eval, Term.eval, ih]
    rfl

theorem satisfies_tr (p : Formula F n) (η : FirstOrder.Env B (stack n) []) :
    (tr p).satisfies η ↔ p.holds (read B) (env B η) := by
  induction p with
  | all p ih =>
    apply forall_congr'
    intro x
    exact (ih (η.pushBound x)).trans (by rw [env_push])
  | ex p ih =>
    apply exists_congr
    intro x
    exact (ih (η.pushBound x)).trans (by rw [env_push])
  | _ => simp only [tr, FirstOrder.Formula.satisfies, FirstOrder.Arguments.eval,
      eval_trTerm, Formula.holds, *] <;> rfl

theorem models_iff_read (T : Theory F) :
    FirstOrder.Theory.Models B (theory T) ↔ (read B).models T := by
  constructor
  · intro h
    refine ⟨B.nonempty (), ?_⟩
    intro p hp τ
    have he : env B (n := 0) FirstOrder.Env.empty = τ := funext fun i => Fin.elim0 i
    rw [← he]
    exact (satisfies_tr B p FirstOrder.Env.empty).mp (h _ ⟨p, hp, rfl⟩)
  · rintro ⟨_, h⟩ _ ⟨p, hp, rfl⟩
    exact (satisfies_tr B p FirstOrder.Env.empty).mpr (h _ hp _)

def Con (T : Theory F) : Prop :=
  FirstOrder.Derives.Consistent (theory T) (free := []) []

theorem soundness {T : Theory F} {A : Structure F M} (hm : A.models T) : Con T := by
  have y : FirstOrder.Theory.Models (present A hm.1) (theory T) :=
    (models_iff_read _ _).mpr hm
  intro d
  have h := FirstOrder.Derives.sound d y FirstOrder.Env.empty (by intro p hp; cases hp)
  exact h

abbrev Coding := FirstOrder.Completeness.Henkin.NatCoding

def unitCode : Coding Unit := ⟨fun _ => 0, fun _ _ _ => rfl⟩
def boolCode : Coding Bool := ⟨fun b => if b then 1 else 0, by
  intro a b
  cases a <;> cases b <;> simp⟩

def symbols (c : Coding F) : SymbolCoding (sig F) := ⟨unitCode, c, unitCode⟩

theorem completeness (c : Coding F) {T : Theory F} (h : Con T) :
    ∃ (D : Type) (A : Structure F D), A.models T := by
  letI : DecidableEq (sig F).SortSymbol := inferInstanceAs (DecidableEq Unit)
  obtain ⟨B, hB⟩ := (FirstOrder.Completeness.consistent_iff_exists_model
    (T := theory T) (schedule (symbols c))).mp h
  exact ⟨B.Carrier (), read B, (models_iff_read B T).mp hB⟩

theorem con_iff (c : Coding F) (T : Theory F) :
    Con T ↔ ∃ (D : Type) (A : Structure F D), A.models T := by
  exact ⟨completeness c, fun ⟨_, _, h⟩ => soundness h⟩

theorem model_implies_consistent {A : SetStructure M} (h : ModelOfZFJ A) : Con ZFJ :=
  soundness ((models_iff A).mpr h)

#print axioms satisfies_tr
#print axioms models_iff_read
#print axioms soundness
#print axioms completeness
#print axioms con_iff
#print axioms model_implies_consistent
end RJ.Y
