import YBridge
/- 显式提取 YesMetaZFC Hilbert 树所用的有限原始句子，避免把不同图的见证混用。 -/
set_option autoImplicit false
namespace RJ
namespace Y
open YesMetaZFC.Logic
variable {F : Type} {T : Theory F}

theorem finite_support {Γ : FirstOrder.SortContext (sig F)}
    {p : FirstOrder.OpenFormula (sig F) Γ}
    (d : FirstOrder.HilbertDerivation (theory T) Γ p) :
    ∃ L : List (Sentence F), (∀ s ∈ L, T s) ∧
      ∀ U : Theory F, (∀ s ∈ L, U s) → FirstOrder.Provable (theory U) p := by
  induction d with
  | logical_axiom h => exact ⟨[],by simp,fun _ _ => ⟨.logical_axiom h⟩⟩
  | theory_axiom h =>
    obtain ⟨s,hs,he⟩ := h
    exact ⟨[s],by simpa using hs,fun _ hu => ⟨.theory_axiom ⟨s,hu s (by simp),he⟩⟩⟩
  | modus_ponens d e ih jh =>
    obtain ⟨L,hl,h⟩ := ih
    obtain ⟨R,hr,k⟩ := jh
    refine ⟨L ++ R,?_,?_⟩
    · intro s hs
      exact (List.mem_append.mp hs).elim (hl s) (hr s)
    · intro U hu
      obtain ⟨u⟩ := h U (fun s hs => hu s (List.mem_append.mpr (.inl hs)))
      obtain ⟨v⟩ := k U (fun s hs => hu s (List.mem_append.mpr (.inr hs)))
      exact ⟨.modus_ponens u v⟩
  | forall_generalization d ih =>
    obtain ⟨L,hl,h⟩ := ih
    refine ⟨L,hl,?_⟩
    intro U hu
    obtain ⟨u⟩ := h U hu
    exact ⟨.forall_generalization u⟩
  | free_strengthening d ih =>
    obtain ⟨L,hl,h⟩ := ih
    refine ⟨L,hl,?_⟩
    intro U hu
    obtain ⟨u⟩ := h U hu
    exact ⟨.free_strengthening u⟩
  | free_substitution σ d ih =>
    obtain ⟨L,hl,h⟩ := ih
    refine ⟨L,hl,?_⟩
    intro U hu
    obtain ⟨u⟩ := h U hu
    exact ⟨.free_substitution σ u⟩

theorem con_of_finite
    (fin : ∀ L : List (Sentence F), (∀ s ∈ L, T s) → Con (fun s => s ∈ L)) :
    Con T := by
  rintro ⟨d⟩
  obtain ⟨L,hl,h⟩ := finite_support d
  exact fin L hl (h (fun s => s ∈ L) (fun _ hs => hs))

theorem compact (code : Coding F)
    (fin : ∀ L : List (Sentence F), (∀ s ∈ L, T s) →
      ∃ (M : Type) (A : Structure F M), A.models (fun s => s ∈ L)) :
    ∃ (M : Type) (A : Structure F M), A.models T := by
  apply completeness code
  apply con_of_finite
  intro L hL
  obtain ⟨M,A,m⟩ := fin L hL
  exact soundness m

theorem con_mono {U : Theory F} (c : Con T) (sub : ∀ s, U s → T s) : Con U := by
  apply FirstOrder.Derives.Consistent.theory_mono c
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨s,sub s hs,rfl⟩

def emptyCode : Coding Empty := ⟨Empty.elim, fun i => nomatch i⟩
def finCode (n : Nat) : Coding (Fin n) := ⟨Fin.val, fun _ _ h => Fin.ext h⟩

#print axioms finite_support
#print axioms con_of_finite
#print axioms compact
#print axioms con_mono
end Y

namespace Diagram
variable {n : Nat} {M : Type}

def conjList : List (Formula Empty n) → Formula Empty n
  | [] => .imp .bot .bot
  | p :: ps => .conj p (conjList ps)

def existential : {n : Nat} → Formula Empty n → Sentence Empty
  | 0, p => p
  | _+1, p => existential (.ex p)

def finiteTheory (P : Formula Empty n → Prop) : Theory Empty :=
  fun s => ∃ L : List (Formula Empty n), (∀ p ∈ L, P p) ∧ existential (conjList L) = s

theorem holds_conjList (A : Structure Empty M) (L : List (Formula Empty n)) (ρ : Val M n) :
    (conjList L).holds A ρ ↔ ∀ p ∈ L, p.holds A ρ := by
  induction L with
  | nil => simp [conjList, Formula.holds]
  | cons p ps ih => simp [conjList, Formula.holds, ih]

theorem holds_existential (A : Structure Empty M) (p : Formula Empty n) (τ : Val M 0) :
    (existential p).holds A τ ↔ ∃ ρ, p.holds A ρ := by
  induction n with
  | zero =>
    constructor
    · exact fun h => ⟨τ,h⟩
    · rintro ⟨σ,h⟩
      have e : σ = τ := funext fun i => Fin.elim0 i
      subst σ
      exact h
  | succ n ih =>
    rw [existential, ih]
    constructor
    · rintro ⟨σ,x,h⟩
      exact ⟨push x σ,h⟩
    · rintro ⟨ρ,h⟩
      have eq : push (ρ 0) (ρ ∘ Fin.succ) = ρ := by
        funext i
        cases i using Fin.cases <;> rfl
      exact ⟨ρ ∘ Fin.succ, ρ 0, eq.symm ▸ h⟩

/- 小签名没有常元。用同一输入 x 上的 n 个一元值表示同一个参数元组。 -/
def name (p : Formula Empty n) : Sentence (Fin n) :=
  .all (p.subst Empty.elim (fun i => .app i Q.v0))

def named (P : Formula Empty n → Prop) : Theory (Fin n) :=
  fun s => ∃ p, P p ∧ name p = s

theorem holds_name (A : Structure (Fin n) M) (p : Formula Empty n) (τ : Val M 0) :
    (name p).holds A τ ↔ ∀ x : M, p.holds (pureStruct A.mem) (fun i => A.op i x) := by
  simp only [name, Formula.holds, Formula.holds_subst, Q.reduct_empty]
  rfl

theorem lift_list {P : Formula Empty n → Prop} (L : List (Sentence (Fin n)))
    (hl : ∀ s ∈ L, named P s) :
    ∃ L' : List (Formula Empty n), (∀ p ∈ L', P p) ∧
      ∀ s ∈ L, ∃ p ∈ L', name p = s := by
  induction L with
  | nil => exact ⟨[], by simp⟩
  | cons s L ih =>
    obtain ⟨p,hp,he⟩ := hl s (by simp)
    obtain ⟨ps,hps,k⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    refine ⟨p :: ps,?_,?_⟩
    · simpa using And.intro hp hps
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact ⟨p,by simp,he⟩
      · obtain ⟨q,hq,hq'⟩ := k t h
        exact ⟨q,List.mem_cons_of_mem _ hq,hq'⟩

theorem realize {P : Formula Empty n → Prop} (h : Y.Con (finiteTheory P)) :
    ∃ (D : Type) (r : Rel D) (ρ : Val D n), Nonempty D ∧ ∀ p, P p → p.holds (pureStruct r) ρ := by
  obtain ⟨U,A,ne,hm⟩ := Y.completeness Y.emptyCode h
  have eq : A = pureStruct A.mem := by
    have e : A.op = Empty.elim := funext fun i => nomatch i
    exact congrArg (Structure.mk A.mem) e
  have fin : ∀ L : List (Sentence (Fin n)), (∀ s ∈ L, named P s) →
      ∃ (D : Type) (B : Structure (Fin n) D), B.models (fun s => s ∈ L) := by
    intro L hl
    obtain ⟨ps,hps,k⟩ := lift_list L hl
    have t := hm _ ⟨ps,hps,rfl⟩ Fin.elim0
    obtain ⟨ρ,hρ⟩ := (holds_existential A _ Fin.elim0).mp t
    let B : Structure (Fin n) U := ⟨A.mem,fun i _ => ρ i⟩
    refine ⟨U,B,ne,?_⟩
    intro s hs τ
    obtain ⟨q,hq,rfl⟩ := k s hs
    apply (holds_name B q τ).mpr
    intro x
    change q.holds (pureStruct A.mem) ρ
    rw [← eq]
    exact (holds_conjList A ps ρ).mp hρ q hq
  obtain ⟨D,B,non,truth⟩ := Y.compact (Y.finCode n) fin
  obtain ⟨x⟩ := non
  exact ⟨D,B.mem,fun i => B.op i x,⟨x⟩,fun p hp =>
    (holds_name B p Fin.elim0).mp (truth _ ⟨p,hp,rfl⟩ Fin.elim0) x⟩

#print axioms holds_existential
#print axioms realize
end Diagram
end RJ
