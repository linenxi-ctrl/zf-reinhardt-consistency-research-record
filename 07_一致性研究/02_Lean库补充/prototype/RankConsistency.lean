import RankModel
import NestedConsistency
/- 纯集合来源 SΩ。用全公式测试，不把集合模型的一致性写成假设。 -/
set_option autoImplicit false
namespace RJ
namespace Rank
open Formula
variable {M : Type} {r : Rel M} {ρ : Val M 4}
abbrev x (i : Fin 4) : Term Empty 4 := .var i

inductive Test : Formula Empty 4 → Prop where
  | level : Test (Q.tower (x 2) (x 0) (x 1))
  | limit : Test (Q.lim (x 0))
  | infinity : Test (ex (conj (mem Q.v0 (x 1).up) (Q.inductiveSet Q.v0)))
  | bound : Test (Q.noCofinal (x 1) (x 0))
  | graph : Test (Q.graphFn (x 1) (x 3))
  | crit : Test (Q.over (Q.crit ()) (x 1) (x 3))
  | elem {n} (p : Formula Empty n) : Test (Q.over (Q.elem () p) (x 1) (x 3))

abbrev source (T : Theory Empty) := Diagram.overBase T Test

theorem interpret (base : (pureStruct r).models Zermelo)
    (tests : ∀ p, Test p → p.holds (pureStruct r) ρ) :
    ∃ g, RankSegmentZFJ r (ρ 0) (ρ 1) (ρ 2) (ρ 3) g := by
  have co := (Q.holds_core _ Fin.elim0).mp (base.2 _ .core Fin.elim0)
  have sep : Separation (pureStruct r) :=
    fun p => (Q.holds_sep _ p Fin.elim0).mp (base.2 _ (.sep p) Fin.elim0)
  have s : Tower r (ρ 2) (ρ 0) (ρ 1) :=
    (Q.holds_tower _ _ _ _ _).mp (tests _ .level)
  have l : LimitHeight r (ρ 0) := (Q.holds_lim _ _ _).mp (tests _ .limit)
  have i : ∃ w, r w (ρ 1) ∧ InductiveSet r w := by
    have v := tests _ .infinity
    simp only [holds, Q.holds_inductiveSet,Term.eval_up] at v
    exact v
  have b : NoCofinal r (ρ 1) (ρ 0) := (Q.holds_noCofinal _ _ _ _).mp (tests _ .bound)
  have fn : GraphFn r (ρ 1) (ρ 3) := (Q.holds_graphFn _ _ _ _).mp (tests _ .graph)
  obtain ⟨g,hg⟩ := fn.function
  have eg : Elementary (insideRel r (ρ 1)) g := by
    intro n p
    have t := (hg.over_iff (Q.elem () p) (x 1) (x 3) ρ rfl rfl Fin.elim0).mp (tests _ (.elem p))
    exact (Q.holds_elem _ _ _ _).mp t
  have cp := (hg.over_iff (Q.crit ()) (x 1) (x 3) ρ rfl rfl Fin.elim0).mp (tests _ .crit)
  exact ⟨g,s.rank_model l co sep i b hg eg ((Q.holds_crit _ _ _).mp cp)⟩

theorem from_consistency (c : Y.Con (source Zermelo)) :
    ∃ (M : Type) (r : Rel M) (δ D t G : M) (g : Inside r D → Inside r D),
      (pureStruct r).models Zermelo ∧ NoCofinal r D δ ∧ RankSegmentZFJ r δ D t G g := by
  obtain ⟨M,r,ρ,base,tests⟩ := Diagram.overBase_realize c
  obtain ⟨g,t⟩ := interpret base tests
  exact ⟨M,r,ρ 0,ρ 1,ρ 2,ρ 3,g,base,(Q.holds_noCofinal _ _ _ _).mp (tests _ .bound),t⟩

theorem relative : Y.Con (source Zermelo) → Y.Con ZFJ := by
  intro c
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,m⟩ := from_consistency c
  exact Y.model_implies_consistent m

theorem relative_ZF : Y.Con (source ZF) → Y.Con ZFJ :=
  fun c => relative (Y.con_mono c (fun _ h => h.imp (fun t => .base t) id))

#print axioms interpret
#print axioms from_consistency
#print axioms relative
#print axioms relative_ZF
#check from_consistency
#check relative_ZF
end Rank
end RJ
