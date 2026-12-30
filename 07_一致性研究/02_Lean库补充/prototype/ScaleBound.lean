import ReflectScale
/- 将 x 的输出秩映到第一个严格超过它的序列下标。
   最小下标可定义，不从一族非空集合任取代表。 -/
set_option autoImplicit false
namespace RJ.Long
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {k t d a g : M}

def Small (r : Rel M) (a k : M) := ∀ g, ToHeight r a g k → BoundedOn r a g k
def Above (r : Rel M) (k g t x b : M) :=
  r b k ∧ ∃ y u, Entry r g x y ∧ Entry r t b u ∧ r y u
def above : Formula Empty 5 :=
  conj (mem v0 v2) (ex (ex (conj (entry v5 v3 v1) (conj (entry v6 v2 v0) (mem v1 v0)))))

theorem holds_above (r : Rel M) (k g t x b : M) :
    above.holds (pureStruct r) (push b (push x (push k (push g (push t Fin.elim0))))) ↔
      Above r k g t x b := by
  simp only [above,holds,holds_entry]
  rfl

theorem holds_first (r : Rel M) (k g t x b : M) :
    (leastOrd above).holds (pureStruct r) (push b (push x (push k (push g (push t Fin.elim0))))) ↔
      LeastOrd r (Above r k g t x) b := by
  rw [holds_leastOrd]
  simp only [LeastOrd,holds_above]

theorem Scale.indices (s : Scale r k t d) (z : ZFBase r) (ok : Ord r k)
    (f : ToHeight r a g d) :
    ∃ h, ToHeight r a h k ∧ ∀ x b, Entry r h x b → Above r k g t x b := by
  let ρ := push k (push g (push t Fin.elim0))
  let R := fun x b => LeastOrd r (Above r k g t x) b
  have fn : Functional r a R := by
    intro x hx
    obtain ⟨y,ey,yd⟩ := f.2 x hx
    obtain ⟨b,u,bk,eu,yu⟩ := s.cof y yd
    obtain ⟨c,hc⟩ := z.expansion.leastOrd above (push x ρ)
      ⟨b,ok.member bk,(holds_above _ _ _ _ _ _).mpr ⟨bk,y,u,ey,eu,yu⟩⟩
    have v : R x c := (holds_first _ _ _ _ _ _).mp ((holds_leastOrd _ _ _ _).mpr hc)
    exact ⟨c,v,fun _ h => LeastOrd.unique h v z⟩
  obtain ⟨h,e⟩ := collect_function z.core z.sep z.rep (leastOrd above) ρ
    (holds_first r k g t) a fn
  refine ⟨h,⟨?_,?_⟩,fun x b ent => ((e x b).mp ent).2.2.1⟩
  · intro x _ b c hb hc
    exact LeastOrd.unique ((e x b).mp hb).2 ((e x c).mp hc).2 z
  · intro x hx
    obtain ⟨b,hb,_⟩ := fn _ hx
    exact ⟨b,(e _ _).mpr ⟨hx,hb⟩,hb.2.1.1⟩

theorem Scale.small (s : Scale r k t d) (z : ZFBase r) (ok : Ord r k)
    (od : Ord r d) (ha : Small r a k) : Small r a d := by
  intro g f
  obtain ⟨h,fh,step⟩ := s.indices z ok f
  obtain ⟨b,bk,bd⟩ := ha h fh
  obtain ⟨v,bv,vd⟩ := s.map.2 _ bk
  refine ⟨v,vd,?_⟩
  intro x hx y hy
  obtain ⟨i,hi,_⟩ := fh.2 x hx
  obtain ⟨_,w,u,hw,iu,wu⟩ := step x i hi
  have uv := s.strict i b bk (bd x hx i hi) u v iu bv
  exact (f.1 x hx w y hw hy) ▸ (od.member vd).1 _ uv w wu

theorem Scale.cannot_cover_index (s : Scale r k t d) (z : ZFBase r) :
    ¬ Small r k d := by
  intro h
  obtain ⟨b,hb,bd⟩ := h _ s.map
  obtain ⟨a,x,ha,e,bx⟩ := s.cof b hb
  exact z.core.no_pair_cycle bx (bd a ha _ e)

#print axioms holds_above
#print axioms holds_first
#print axioms Scale.indices
#print axioms Scale.small
#print axioms Scale.cannot_cover_index
#check Scale.small
#check Scale.cannot_cover_index
end RJ.Long

