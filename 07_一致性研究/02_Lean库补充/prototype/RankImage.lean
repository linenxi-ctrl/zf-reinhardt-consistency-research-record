import BoundedRank
/- 有界二元关系成图，最小覆盖层的图与无共尾映射给出的全图像闭包。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {F : Type} {r : Rel M} {δ D t : M}
namespace Q
open Formula
def recordGraph {n : Nat} (p : Formula F (n+2)) : Formula F (n+3) :=
  ex (ex (conj (mem v1 v3) (conj (mem v0 v4)
    (conj (kpair v2 v1 v0) (p.subst id (push v0 (push v1 (pars n 5))))))))

theorem holds_recordGraph {n : Nat} (A : Structure F M) (p : Formula F (n+2))
    (ρ : Val M n) (a b z : M) :
    (recordGraph p).holds A (push z (push a (push b ρ))) ↔
      ∃ x y, A.mem x a ∧ A.mem y b ∧ KPair A.mem z x y ∧
        p.holds A (push y (push x ρ)) := by
  simp only [recordGraph,holds,holds_kpair,holds_plug,val_push]
  rfl

/- α、x、g、t、δ。 -/
def rankOutput : Formula Empty 5 :=
  ex (conj (entry (.var 3) (.var 2) (.var 0))
    (firstLevel (.var 4) (.var 5) (.var 0) (.var 1)))

theorem holds_rankOutput (r : Rel M) (α x g t δ : M) :
    rankOutput.holds (pureStruct r) (push α (push x (push g (push t (push δ Fin.elim0))))) ↔
      ∃ y, Entry r g x y ∧ FirstLevel r t δ y α := by
  simp only [rankOutput,holds,holds_entry,holds_firstLevel]
  rfl
end Q

theorem Core.graph_bound (c : Core r) (a b : M) :
    ∃ U, ∀ z x y, r x a → r y b → KPair r z x y → r z U := by
  obtain ⟨p,hp⟩ := c.pair a b
  obtain ⟨u,hu⟩ := c.union p
  obtain ⟨P,hP⟩ := c.power u
  obtain ⟨U,hU⟩ := c.power P
  refine ⟨U,?_⟩
  intro z x y hx hy pair
  have xl := (hu x).mpr ⟨a,(hp a).mpr (.inl rfl),hx⟩
  have yl := (hu y).mpr ⟨b,(hp b).mpr (.inr rfl),hy⟩
  exact pair.bounded xl yl hP hU

theorem record_by_separation {A : Structure F M} {n : Nat}
    (c : Core A.mem) (sep : Separation A) (p : Formula F (n+2)) (ρ : Val M n)
    (a b : M) :
    ∃ g, ∀ x y, Entry A.mem g x y ↔ A.mem x a ∧ A.mem y b ∧ p.holds A (push y (push x ρ)) := by
  obtain ⟨U,bound⟩ := c.graph_bound a b
  obtain ⟨g,hg⟩ := sep (Q.recordGraph p) (push a (push b ρ)) U
  refine ⟨g,?_⟩
  intro x y
  constructor
  · rintro ⟨z,hz,hxy⟩
    obtain ⟨u,v,hu,hv,huv,hp⟩ := (Q.holds_recordGraph A p ρ a b z).mp (((hg z).mp hz).2)
    obtain ⟨rfl,rfl⟩ := hxy.decode huv
    exact ⟨hu,hv,hp⟩
  · rintro ⟨hx,hy,hp⟩
    obtain ⟨z,hz⟩ := c.kpair x y
    exact ⟨z,(hg z).mpr ⟨bound z x y hx hy hz,
      (Q.holds_recordGraph A p ρ a b z).mpr ⟨x,y,hx,hy,hz,hp⟩⟩,hz⟩

theorem Tower.rank_graph (s : Tower r t δ D) (lim : LimitHeight r δ)
    (c : Core r) (sep : Separation (pureStruct r)) {a b g : M} (sm : Sub r b D)
    (tot : ∀ x, r x a → ∃ y, Entry r g x y) (single : SingleOn r g a)
    (ran : RangeOn r g a b) :
    ∃ q, ToHeight r a q δ ∧
      ∀ x, r x a → ∀ y, Entry r g x y → ∃ α, Entry r q x α ∧ FirstLevel r t δ y α := by
  obtain ⟨q,hq⟩ := record_by_separation c sep Q.rankOutput
    (push g (push t (push δ Fin.elim0))) a δ
  have rel (x α : M) : Entry r q x α ↔
      r x a ∧ r α δ ∧ ∃ y, Entry r g x y ∧ FirstLevel r t δ y α :=
    (hq x α).trans (and_congr_right fun _ => and_congr_right fun _ =>
      Q.holds_rankOutput r α x g t δ)
  have hit : ∀ x, r x a → ∀ y, Entry r g x y → ∃ α, Entry r q x α ∧ FirstLevel r t δ y α := by
    intro x hx y hy
    obtain ⟨α,hα⟩ := s.firstLevel lim c sep (sm y ((ran y).mpr ⟨x,hx,hy⟩))
    exact ⟨α,(rel x α).mpr ⟨hx,hα.1,y,hy,hα⟩,hα⟩
  refine ⟨q,⟨?_,?_⟩,hit⟩
  · intro x hx α β e f
    obtain ⟨_,_,y,hy,ly⟩ := (rel x α).mp e
    obtain ⟨_,_,z,hz,lz⟩ := (rel x β).mp f
    have eq := single x hx y z hy hz
    subst z
    exact ly.unique lz s.1 c sep
  · intro x hx
    obtain ⟨y,hy⟩ := tot x hx
    obtain ⟨α,hα,lr⟩ := hit x hx y hy
    exact ⟨α,hα,lr.1⟩

theorem Tower.image_closed (s : Tower r t δ D) (lim : LimitHeight r δ)
    (c : Core r) (sep : Separation (pureStruct r)) (bound : NoCofinal r D δ) :
    ImageClosed r D := by
  intro a b g ha sm tot single ran
  obtain ⟨q,hq,hit⟩ := s.rank_graph lim c sep sm tot single ran
  obtain ⟨β,hβ,upper⟩ := bound a ha q hq
  obtain ⟨V,hv,l⟩ := s.2.1.2 β hβ
  apply (s.2.2 b).mpr
  refine ⟨β,hβ,V,hv,?_⟩
  intro y hy
  obtain ⟨x,hx,hxy⟩ := (ran y).mp hy
  obtain ⟨α,hα,_,⟨W,hw,yw⟩,_⟩ := hit x hx y hxy
  have lt := upper x hx α hα
  have wv := (s.lower hβ hv).level_mem lt hw
  exact (s.lower hβ hv).trans W wv y yw

#print axioms record_by_separation
#print axioms Tower.rank_graph
#print axioms Tower.image_closed
#check Tower.image_closed
end RJ
