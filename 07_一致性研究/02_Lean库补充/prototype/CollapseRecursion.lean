import SetRank
import CollapseGraph
/- 内部按原集合的秩分层记录坍缩值。递归表每一层是 D×D 上的精确图，
   它只读入严格较低层的图，不调用外部良基递归。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {H D t w i k x y : M}

def Previous (r : Rel M) (t i x y : M) :=
  ∃ j, r j i ∧ ∃ f, Entry r t j f ∧ Entry r f x y
def PredValue (r : Rel M) (H t i x v : M) :=
  ∃ u, r u H ∧ r u x ∧ Previous r t i u v
def AtStage (r : Rel M) (H t i x y : M) :=
  r x H ∧ RankOf r x i ∧ AtMost r y i ∧ ∀ v, r v y ↔ PredValue r H t i x v
def StageGraph (r : Rel M) (H D t i w : M) :=
  ∀ p, r p w ↔ ∃ x y, r x D ∧ r y D ∧ KPair r p x y ∧ AtStage r H t i x y

namespace Q
open Formula
variable {F : Type} {n : Nat}
def previous (t i x y : Term F n) :=
  ex (conj (mem v0 i.up)
    (ex (conj (entry t.up.up v1 v0) (entry v0 x.up.up y.up.up))))
def predValue (H t i x v : Term F n) :=
  ex (conj (mem v0 H.up) (conj (mem v0 x.up) (previous t.up i.up v0 v.up)))
def atStage (H t i x y : Term F n) :=
  conj (mem x H) (conj (rankOf x i) (conj (atMost y i)
    (all (iff (mem v0 y.up) (predValue H.up t.up i.up x.up v0)))))
def stageGraph (H D t i w : Term F n) :=
  all (iff (mem v0 w.up) (ex (ex (conj (mem v1 D.up.up.up)
    (conj (mem v0 D.up.up.up)
      (conj (kpair v2 v1 v0) (atStage H.up.up.up t.up.up.up i.up.up.up v1 v0)))))))

variable (A : Structure F M) (ρ : Val M n)
@[simp] theorem holds_previous (t i x y : Term F n) :
    (previous t i x y).holds A ρ ↔
      Previous A.mem (t.eval A ρ) (i.eval A ρ) (x.eval A ρ) (y.eval A ρ) := by
  simp only [previous,holds,holds_entry,Term.eval_up]
  rfl
@[simp] theorem holds_predValue (H t i x v : Term F n) :
    (predValue H t i x v).holds A ρ ↔ PredValue A.mem (H.eval A ρ)
      (t.eval A ρ) (i.eval A ρ) (x.eval A ρ) (v.eval A ρ) := by
  simp only [predValue,holds,holds_previous,Term.eval_up]
  rfl
@[simp] theorem holds_atStage (H t i x y : Term F n) :
    (atStage H t i x y).holds A ρ ↔ AtStage A.mem (H.eval A ρ)
      (t.eval A ρ) (i.eval A ρ) (x.eval A ρ) (y.eval A ρ) := by
  simp only [atStage,holds,holds_rankOf,holds_atMost,holds_predValue,Term.eval_up]
  rfl
@[simp] theorem holds_stageGraph (H D t i w : Term F n) :
    (stageGraph H D t i w).holds A ρ ↔ StageGraph A.mem (H.eval A ρ)
      (D.eval A ρ) (t.eval A ρ) (i.eval A ρ) (w.eval A ρ) := by
  simp only [stageGraph,holds,holds_atStage,holds_kpair,Term.eval_up]
  rfl
end Q

theorem StageGraph.entry (s : StageGraph r H D t i w) (c : Core r) (x y : M) :
    Entry r w x y ↔ r x D ∧ r y D ∧ AtStage r H t i x y := by
  constructor
  · rintro ⟨p,hp,hxy⟩
    obtain ⟨a,b,ha,hb,hab,h⟩ := (s p).mp hp
    obtain ⟨rfl,rfl⟩ := hxy.decode hab
    exact ⟨ha,hb,h⟩
  · rintro ⟨hx,hy,h⟩
    obtain ⟨p,hp⟩ := c.kpair x y
    exact ⟨p,(s p).mpr ⟨x,y,hx,hy,hp,h⟩,hp⟩

theorem AtStage.agree {u : M} (a : AgreeOn r i t u) (H x y : M) :
    AtStage r H t i x y ↔ AtStage r H u i x y := by
  unfold AtStage PredValue Previous
  refine and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun v => iff_congr Iff.rfl ?_
  exact exists_congr fun b => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun j => and_congr_right fun hj => exists_congr fun f =>
      and_congr (a j hj f) Iff.rfl

theorem stage_exists (z : ZFBase r) (H D t i : M) :
    ∃ w, StageGraph r H D t i w := by
  let p : Formula Empty 5 := Q.atStage v2 v3 v4 v1 v0
  let ρ := push H (push t (push i Fin.elim0))
  have spec (x y : M) : p.holds (pureStruct r) (push y (push x ρ)) ↔
      AtStage r H t i x y := Q.holds_atStage _ _ _ _ _ _ _
  obtain ⟨B,hB⟩ := z.core.graph_bound D D
  obtain ⟨w,hw⟩ := z.sep (recordGraph p) (push D (push D ρ)) B
  refine ⟨w,?_⟩
  intro v
  refine (hw v).trans ((and_congr_right fun _ =>
    holds_recordGraph (pureStruct r) p ρ D D v).trans ?_)
  constructor
  · rintro ⟨_,x,y,hx,hy,h,e⟩
    exact ⟨x,y,hx,hy,h,(spec x y).mp e⟩
  · rintro ⟨x,y,hx,hy,h,e⟩
    exact ⟨hB _ _ _ hx hy h,x,y,hx,hy,h,(spec x y).mpr e⟩

theorem stage_rule (z : ZFBase r) (H D k : M) : RecursiveRule r k (StageGraph r H D) := by
  constructor
  · intro i _ t u a w
    unfold StageGraph
    exact forall_congr' fun _ => iff_congr Iff.rfl (exists_congr fun x =>
      exists_congr fun y => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => AtStage.agree a H x y)
  · exact fun _ _ _ b d h k => z.core.ext _ _ (fun p => (h p).trans (k p).symm)
  · exact fun i _ t _ => stage_exists z H D t i

theorem build_stages (z : ZFBase r) (o : Ord r k) (H D : M) :
    ∃ t, Walk r (StageGraph r H D) k t := by
  obtain ⟨t,h,_⟩ := (stage_rule z H D k).build z.core z.sep z.rep o
    (Q.stageGraph v3 v4 v2 v1 v0) (push H (push D Fin.elim0))
    (fun _ _ _ => Q.holds_stageGraph _ _ _ _ _ _ _)
  exact ⟨t,h⟩

#print axioms Q.holds_stageGraph
#print axioms StageGraph.entry
#print axioms AtStage.agree
#print axioms stage_rule
#print axioms build_stages
end RJ.UF

