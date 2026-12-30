import StandardRankSchema
/- 有限支撑的标准公式保持引理。
   只处理一个有限列表和一张共享图，不声称已得到完整来源理论。 -/
set_option autoImplicit false
namespace RJ
open Formula
open RJ.Reflection
variable {M : Type} {r : Rel M} {ρ : Val M 5}
variable {f : Inside r (ρ 1) → Inside r (ρ 1)}
  {h : Inside r (ρ 3) → Inside r (ρ 3)}

abbrev PureTestFormula := Σ n, Formula Empty n

def liftPure {n : Nat} (p : Formula Empty n) : Formula Unit n :=
  p.subst Empty.elim Term.var

def conjSentences : List (Sentence Unit) → Sentence Unit
  | [] => .imp .bot .bot
  | p :: ps => .conj p (conjSentences ps)

def finiteElemSentence (L : List PureTestFormula) : Sentence Unit :=
  conjSentences (L.map (fun u => Q.elem () u.2))

theorem holds_liftPure (A : Structure Unit M) {n : Nat}
    (p : Formula Empty n) (ρ : Val M n) :
    (liftPure p).holds A ρ ↔ p.holds (pureStruct A.mem) ρ := by
  simp only [liftPure,Formula.holds_subst,Q.reduct_empty]
  rfl

theorem holds_conjSentences (A : Structure Unit M) (L : List (Sentence Unit))
    (τ : Val M 0) :
    (conjSentences L).holds A τ ↔ ∀ p ∈ L, p.holds A τ := by
  induction L with
  | nil => simp [conjSentences, Formula.holds]
  | cons p ps ih => simp [conjSentences, Formula.holds, ih]

theorem finite_elementary_of_pair
    (L : List PureTestFormula)
    (pd : PairData r (finiteElemSentence L) ρ)
    (ch : Checks r ρ (L.map (fun u => ⟨u.1, liftPure u.2⟩)))
    (cf : Represents r (ρ 1) (ρ 4) f)
    (ce : Represents r (ρ 3) (ρ 4) h)
    (de : Sub r (ρ 1) (ρ 3)) :
    ∀ u ∈ L, ∀ η : Val (Inside r (ρ 1)) u.1,
      u.2.holds (pureStruct (insideRel r (ρ 1))) (f ∘ η) ↔
        u.2.holds (pureStruct (insideRel r (ρ 1))) η := by
  have high_sigma :
      (finiteElemSentence L).holds (func r (ρ 3) h) Fin.elim0 := by
    apply (ce.over_iff (finiteElemSentence L) (x 3) (x 4) ρ rfl rfl Fin.elim0).mp
    exact pd.law
  have high_each : ∀ u ∈ L, ∀ η : Val (Inside r (ρ 3)) u.1,
      u.2.holds (pureStruct (insideRel r (ρ 3))) (h ∘ η) ↔
        u.2.holds (pureStruct (insideRel r (ρ 3))) η := by
    intro u hu η
    have high_sigma' :
        (conjSentences (L.map (fun v => Q.elem () v.2))).holds
          (func r (ρ 3) h) Fin.elim0 := high_sigma
    have all_sent := (holds_conjSentences (func r (ρ 3) h)
      (L.map (fun v => Q.elem () v.2)) Fin.elim0).mp high_sigma'
    have one : (Q.elem () u.2).holds (func r (ρ 3) h) Fin.elim0 := by
      exact all_sent _ (List.mem_map.mpr ⟨u,hu,rfl⟩)
    exact (Q.holds_elem (func r (ρ 3) h) () u.2 Fin.elim0).mp one η
  have commute (η : Inside r (ρ 1)) :
      inclusion de (f η) = h (inclusion de η) := by
    apply Subtype.ext
    have en : Entry r (ρ 4) η.val (f η).val :=
      (cf η (f η)).mpr rfl
    have eqv := (ce (inclusion de η) (inclusion de (f η))).mp en
    exact congrArg Subtype.val eqv.symm
  intro u hu η
  have agree := (holds_agreeOn cf ce de (liftPure u.2)
      (x 1) (x 3) (x 4) ρ rfl rfl rfl).mp
    (ch ⟨u.1,liftPure u.2⟩ (List.mem_map.mpr ⟨u,hu,rfl⟩))
  let ηE : Val (Inside r (ρ 3)) u.1 := inclusion de ∘ η
  have comm_map : inclusion de ∘ (f ∘ η) = h ∘ ηE := by
    funext i
    exact commute (η i)
  have step_f := (agree (f ∘ η))
  have step_id := agree η
  rw [holds_liftPure, holds_liftPure] at step_f step_id
  calc
    u.2.holds (pureStruct (insideRel r (ρ 1))) (f ∘ η) ↔
        (liftPure u.2).holds (func r (ρ 1) f) (f ∘ η) :=
      (holds_liftPure (func r (ρ 1) f) u.2 (f ∘ η)).symm
    _ ↔ (liftPure u.2).holds (func r (ρ 3) h) (inclusion de ∘ (f ∘ η)) :=
      (agree (f ∘ η)).symm
    _ ↔ (liftPure u.2).holds (func r (ρ 3) h) (h ∘ ηE) := by rw [comm_map]
    _ ↔ (liftPure u.2).holds (func r (ρ 3) h) ηE := by
      rw [holds_liftPure, holds_liftPure]
      exact high_each u hu ηE
    _ ↔ u.2.holds (pureStruct (insideRel r (ρ 3))) ηE :=
      holds_liftPure (func r (ρ 3) h) u.2 ηE
    _ ↔ u.2.holds (pureStruct (insideRel r (ρ 1))) η := by
      simpa [func,ηE] using step_id

#print axioms holds_liftPure
#print axioms holds_conjSentences
#print axioms finite_elementary_of_pair
#check finite_elementary_of_pair
end RJ
