import CollapseTotal
import FullTrace
/- 内部 Mostowski 坍缩。样本外延性由正规细测度的二元见证闭包给出。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {H D g u x k m : M}

def Extensional (r : Rel M) (H : M) :=
  ∀ x, r x H → ∀ y, r y H → (∀ v, r v H → (r v x ↔ r v y)) → x = y

namespace Q
open Formula
def collision : Formula Empty 3 :=
  ex (conj (mem v0 v2) (conj (imp (eq v1 v0) bot)
    (ex (conj (entry v4 v2 v0) (entry v4 v1 v0)))))
def differs : Formula Empty 3 := imp (iff (mem v0 v1) (mem v0 v2)) bot

theorem holds_collision (r : Rel M) (x H g : M) :
    collision.holds (pureStruct r) (push x (push H (push g Fin.elim0))) ↔
      ∃ y, r y H ∧ x ≠ y ∧ ∃ a, Entry r g x a ∧ Entry r g y a := by
  simp only [collision,holds,holds_entry]
  rfl
theorem holds_differs (r : Rel M) (v x y : M) :
    differs.holds (pureStruct r) (push v (push x (push y Fin.elim0))) ↔
      ¬ (r v x ↔ r v y) := Iff.rfl
end Q

theorem CollapseMap.pred (p : CollapseMap r D H g) (hu : r u H)
    (hx : Entry r g u x) : PredImage r H g u x := by
  obtain ⟨v,_,hv,e⟩ := p.2 u hu
  exact (p.1 u hu v x hv hx) ▸ e

theorem CollapseMap.injective (p : CollapseMap r D H g) (z : ZFBase r)
    (ext : Extensional r H) : InjectiveOn r g H := by
  obtain ⟨b,hb⟩ := z.sep Q.collision (push H (push g Fin.elim0)) H
  have spec (x : M) : r x b ↔ r x H ∧
      ∃ y, r y H ∧ x ≠ y ∧ ∃ a, Entry r g x a ∧ Entry r g y a :=
    (hb x).trans (and_congr_right fun _ => Q.holds_collision r x H g)
  intro x hx y hy a xa ya
  apply Classical.byContradiction
  intro ne
  obtain ⟨u,ub,least⟩ := z.core.foundation b
    ⟨x,(spec x).mpr ⟨hx,y,hy,ne,a,xa,ya⟩⟩
  obtain ⟨uh,v,vh,uv,t,ut,vt⟩ := (spec u).mp ub
  have uniq (w : M) (wh : r w H) (wu : r w u) (l : M) (lh : r l H)
      (d : M) (wd : Entry r g w d) (ld : Entry r g l d) : w = l :=
    Classical.byContradiction (fun n => least w ((spec w).mpr ⟨wh,l,lh,n,d,wd,ld⟩) wu)
  apply uv
  apply ext u uh v vh
  intro w wh
  obtain ⟨d,_,wd,_⟩ := p.2 w wh
  constructor
  · intro wu
    have dt := (p.pred uh ut d).mpr ⟨w,wh,wu,wd⟩
    obtain ⟨l,lh,lv,ld⟩ := (p.pred vh vt d).mp dt
    exact (uniq w wh wu l lh d wd ld).symm ▸ lv
  · intro wv
    have dt := (p.pred vh vt d).mpr ⟨w,wh,wv,wd⟩
    obtain ⟨l,lh,lu,ld⟩ := (p.pred uh ut d).mp dt
    exact (uniq l lh lu w wh d ld wd) ▸ lu

theorem internal_collapse (z : ZFBase r) (rank : RankAt r k D)
    (sub : Sub r H D) (ext : Extensional r H) :
    ∃ W g, Sub r W D ∧ Collapse r W H g := by
  obtain ⟨g,map⟩ := build_collapse_map z rank sub
  have small (u v : M) (hu : r u H) (uv : Entry r g u v) : r v D := by
    obtain ⟨x,hx,ux,_⟩ := map.2 u hu
    exact (map.1 u hu x v ux uv) ▸ hx
  obtain ⟨W,sw,ran⟩ := range_by_separation z.sep g H D small
  refine ⟨W,g,sw,map.1,?_,map.injective z ext,ran⟩
  intro u hu
  obtain ⟨x,_,hx,pr⟩ := map.2 u hu
  exact ⟨x,hx,pr⟩

theorem Measure.extensional (q : Measure r D m) (z : ZFBase r)
    (tr : Trans r D) : Large r m (Extensional r) := by
  have big := q.witnesses z.expansion Q.differs (E := D) (fun _ h => h)
  refine (big.and q q.univ).mono ?_
  rintro H ⟨w,sub⟩ x xh y yh same
  refine z.core.ext x y ?_
  intro v
  apply Classical.byContradiction
  intro diff
  have vd : r v D := by
    rcases Classical.em (r v x) with vx | nx
    · exact tr x (sub x xh) v vx
    · have vy : r v y := Classical.byContradiction
        (fun ny => diff ⟨fun e => (nx e).elim,fun e => (ny e).elim⟩)
      exact tr y (sub y yh) v vy
  have pair : InSet r H (push x (push y Fin.elim0)) :=
    in_push.mpr ⟨xh,in_push.mpr ⟨yh,fun i => Fin.elim0 i⟩⟩
  obtain ⟨a,ah,_,ne⟩ := w _ pair ⟨v,vd,(Q.holds_differs _ _ _ _).mpr diff⟩
  exact (Q.holds_differs _ _ _ _).mp ne (same a ah)

#print axioms CollapseMap.injective
#print axioms internal_collapse
#print axioms Measure.extensional
#check internal_collapse
end RJ.UF

