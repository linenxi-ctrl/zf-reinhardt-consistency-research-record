import ReflectFormula
import TraceEquivalence
/- 纯成员语言的有限反射原理。集合图 G 在两个极限秩段上解释同一个 U。
   高层只须满足组合句 σ。扩展语言替代由初等末端扩张推出。 -/
set_option autoImplicit false
namespace RJ.Reflection
open RJ.Q Formula
variable {M : Type} {r : Rel M} {ρ : Val M 5} {σ : Sentence Unit}
abbrev x (i : Fin 5) : Term Empty 5 := .var i

inductive Test (σ : Sentence Unit) : Formula Empty 5 → Prop where
  | lower : Test σ (conj (rankAt (x 0) (x 1)) (lim (x 0)))
  | upper : Test σ (conj (rankAt (x 2) (x 3)) (lim (x 2)))
  | nested : Test σ (mem (x 1) (x 3))
  | inf : Test σ (ex (conj (mem v0 (x 1).up) (inductiveSet v0)))
  | lowGraph : Test σ (graphFn (x 1) (x 4))
  | highGraph : Test σ (graphFn (x 3) (x 4))
  | law : Test σ (over σ (x 3) (x 4))
  | same {n} (p : Formula Unit n) : Test σ (agreeOn (x 1) (x 3) (x 4) p)

abbrev source (T : Theory Empty) (σ : Sentence Unit) := Diagram.overBase T (Test σ)

theorem interpret (base : (pureStruct r).models Zermelo)
    (a : ∀ p, Test σ p → p.holds (pureStruct r) ρ) :
    ∃ f, Represents r (ρ 1) (ρ 4) f ∧ (func r (ρ 1) f).models (UF.Extra σ) := by
  have c := (holds_core _ _).mp (base.2 _ .core Fin.elim0)
  have sep : Separation (pureStruct r) :=
    fun p => (holds_sep _ p Fin.elim0).mp (base.2 _ (.sep p) Fin.elim0)
  have lo : RankAt r (ρ 0) (ρ 1) ∧ LimitHeight r (ρ 0) := by
    have v := a _ .lower
    simp only [holds,holds_rankAt,holds_lim] at v
    exact v
  have hi : RankAt r (ρ 2) (ρ 3) ∧ LimitHeight r (ρ 2) := by
    have v := a _ .upper
    simp only [holds,holds_rankAt,holds_lim] at v
    exact v
  obtain ⟨⟨t,tow⟩,lim'⟩ := lo
  have w := tow.wide lim'
  have de : r (ρ 1) (ρ 3) := a _ .nested
  have sub : Sub r (ρ 1) (ρ 3) := hi.1.trans _ de
  have inf : ∃ b, r b (ρ 1) ∧ InductiveSet r b := by
    have v := a _ .inf
    simp only [holds,holds_inductiveSet,Term.eval_up] at v
    exact v
  have l : GraphFn r (ρ 1) (ρ 4) := (holds_graphFn _ _ _ _).mp (a _ .lowGraph)
  have u : GraphFn r (ρ 3) (ρ 4) := (holds_graphFn _ _ _ _).mp (a _ .highGraph)
  obtain ⟨f,cf⟩ := l.function
  obtain ⟨g,cg⟩ := u.function
  have ext : Extension (func r (ρ 1) f) (func r (ρ 3) g) (inclusion sub) := by
    constructor
    · intro n p
      exact (holds_agreeOn cf cg sub p (x 1) (x 3) (x 4) ρ rfl rfl rfl).mp (a _ (.same p))
    · intro z y hy
      exact ⟨⟨y.val,w.trans _ z.property _ hy⟩,hy,Subtype.ext rfl⟩
    · exact ⟨⟨ρ 1,de⟩,fun x => x.property⟩
  have sl : Separation (func r (ρ 1) f) := CodeOn.separation cf.code (fun _ h => h) sep w.trans w.subsets
  have law := (cg.over_iff σ (x 3) (x 4) ρ rfl rfl (inclusion sub ∘ Fin.elim0)).mp (a _ .law)
  exact ⟨f,cf,(UF.models_extra _ _).mpr
    ⟨⟨w.core c inf,sl,ext.replacement sl⟩,(ext.agree σ Fin.elim0).mp law⟩⟩

theorem forward (c : Y.Con (source Zermelo σ)) : Y.Con (UF.Extra σ) := by
  obtain ⟨_,_,_,base,a⟩ := Diagram.overBase_realize c
  obtain ⟨_,_,h⟩ := interpret base a
  exact Y.soundness h

abbrev traceLaw : Sentence Unit :=
  conj UF.Q.systemSentence (conj UF.Q.unboundedOrder UF.Q.traces)

abbrev S_ref (T : Theory Empty) := source T traceLaw

theorem to_model (c : Y.Con (S_ref Zermelo)) :
    ∃ (M : Type) (r : Rel M) (D : M) (j : Inside r D → Inside r D),
      (pureStruct r).models Zermelo ∧ ModelOfZFJ (func r D j) := by
  obtain ⟨M,r,ρ,base,a⟩ := Diagram.overBase_realize c
  obtain ⟨_,_,h⟩ := interpret base a
  obtain ⟨j,_,_,m⟩ := UF.trace_to_target h
  exact ⟨M,r,ρ 1,j,base,m⟩

theorem relative (c : Y.Con (S_ref Zermelo)) : Y.Con ZFJ :=
  UF.trace_equiconsistent.mp (forward c)

theorem relative_ZF (c : Y.Con (S_ref ZF)) : Y.Con ZFJ :=
  relative (Y.con_mono c (fun _ h => h.imp (fun t => .base t) id))

#print axioms interpret
#print axioms forward
#print axioms to_model
#print axioms relative
#print axioms relative_ZF
#check to_model
#check relative_ZF
end RJ.Reflection
