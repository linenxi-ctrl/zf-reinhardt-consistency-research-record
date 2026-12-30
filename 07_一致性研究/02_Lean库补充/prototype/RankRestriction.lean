import RankClosure
/- 原来的 δ 层递归表未必是 Vδ 的元素。只在 κ∪Vκ 的二次幂集上截取实际所需的图。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {δ D κ B t : M}

namespace Q
open Formula
/- 参数原表 t 和截止 κ。栈顶 p 是候选图条目。 -/
def initialGraph : Formula Empty 3 :=
  conj (mem v0 v1) (ex (conj (mem v0 v3) (ex (kpair v2 v1 v0))))

theorem holds_initialGraph (r : Rel M) (p t κ : M) :
    initialGraph.holds (pureStruct r) (push p (push t (push κ Fin.elim0))) ↔
      r p t ∧ ∃ β, r β κ ∧ ∃ v, KPair r p β v := by
  simp only [initialGraph,holds,holds_kpair]
  rfl
end Q

theorem Wide.graph_bound (w : Wide r D) (c : Core r) (hk : r κ D) (hb : r B D) :
    ∃ U, r U D ∧ ∀ p x y, r x κ → r y B → KPair r p x y → r p U := by
  obtain ⟨p,hp⟩ := c.pair κ B
  have mp := w.pair κ B p hk hb hp
  obtain ⟨b,hu⟩ := c.union p
  have mb := w.union p b mp hu
  obtain ⟨P,hP⟩ := c.power b
  have mP := w.power b P mb hP
  obtain ⟨U,hU⟩ := c.power P
  refine ⟨U,w.power P U mP hU,?_⟩
  intro z x y hx hy pair
  have xl := (hu x).mpr ⟨κ,(hp κ).mpr (.inl rfl),hx⟩
  have yl := (hu y).mpr ⟨B,(hp B).mpr (.inr rfl),hy⟩
  exact pair.bounded xl yl hP hU

theorem Tower.restrict_graph (s : Tower r t κ B) (w : Wide r D)
    (c : Core r) (sep : Separation (pureStruct r)) (hk : r κ D) (hb : r B D) :
    ∃ u, r u D ∧ ∀ β, r β κ → ∀ v, Entry r u β v ↔ Entry r t β v := by
  obtain ⟨U,hu,bound⟩ := w.graph_bound c hk hb
  obtain ⟨u,cut⟩ := sep Q.initialGraph (push t (push κ Fin.elim0)) U
  have spec (p : M) : r p u ↔ r p U ∧ r p t ∧ ∃ β, r β κ ∧ ∃ v, KPair r p β v :=
    (cut p).trans (and_congr_right fun _ => Q.holds_initialGraph r p t κ)
  refine ⟨u,w.subsets U hu u (fun p hp => ((spec p).mp hp).1),?_⟩
  intro β hβ v
  constructor
  · rintro ⟨p,hp,k⟩
    exact ⟨p,((spec p).mp hp).2.1,k⟩
  · rintro ⟨p,hp,k⟩
    have hv := s.level_mem hβ (show Entry r t β v from ⟨p,hp,k⟩)
    exact ⟨p,(spec p).mpr ⟨bound p β v hβ hv k,hp,β,hβ,v,k⟩,k⟩

theorem Tower.down (s : Tower r t κ B) (w : Wide r D) (c : Core r)
    (sep : Separation (pureStruct r)) (hk : r κ D) (hb : r B D) :
    ∃ u, Tower (insideRel r D) u ⟨κ,hk⟩ ⟨B,hb⟩ := by
  obtain ⟨u,mu,eq⟩ := s.restrict_graph w c sep hk hb
  let u' : Inside r D := ⟨u,mu⟩
  have entry (α : Inside r D) (hα : r α.val κ) (V : Inside r D) :
      Entry (insideRel r D) u' α V ↔ Entry r t α.val V.val :=
    (Entry.absolute w.trans).trans (eq α.val hα V.val)
  have lev (a b : Inside r D) (sm : Sub r a.val κ) (l : Level r t a.val b.val) :
      Level (insideRel r D) u' a b := by
    intro x
    refine (l x.val).trans ?_
    constructor
    · rintro ⟨β,hβ,V,hv,sub⟩
      have bk := sm β hβ
      let i : Inside r D := ⟨β,w.trans κ hk β bk⟩
      let v : Inside r D := ⟨V,w.trans B hb V (s.level_mem bk hv)⟩
      exact ⟨i,hβ,v,(entry i bk v).mpr hv,Sub.down sub⟩
    · rintro ⟨i,hi,v,hv,sub⟩
      exact ⟨i.val,hi,v.val,(entry i (sm _ hi) v).mp hv,(Sub.absolute w.trans).mp sub⟩
  refine ⟨u',Ord.down s.1,⟨?_,?_⟩,lev _ _ (fun _ hx => hx) s.2.2⟩
  · intro i hi x y hx hy
    exact Subtype.ext (s.2.1.1 i.val hi x.val y.val
      ((entry i hi x).mp hx) ((entry i hi y).mp hy))
  · intro i hi
    obtain ⟨V,hv,l⟩ := s.2.1.2 i.val hi
    let v : Inside r D := ⟨V,w.trans B hb V (s.level_mem hi hv)⟩
    exact ⟨v,(entry i hi v).mpr hv,lev i v (s.1.1 i.val hi) l⟩

#print axioms Wide.graph_bound
#print axioms Tower.restrict_graph
#print axioms Tower.down
end RJ
