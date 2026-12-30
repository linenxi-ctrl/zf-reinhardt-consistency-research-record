import LongSteps
/- 反射高度 δ 有一条在模型内严格递增、长度为 k 的共尾序列。
   下一个高度收集前一高度内所有参数的见证。 -/
set_option autoImplicit false
namespace RJ.Long
open Reflection RJ.Q RJ.UF
universe u
variable {M : Type u} {r : Rel M} {i t k d B : M} {L : List Request}

structure Scale (r : Rel M) (k t d : M) : Prop where
  map : ToHeight r k t d
  strict : ∀ a b, r b k → r a b → ∀ x y, Entry r t a x → Entry r t b y → r x y
  cof : ∀ y, r y d → ∃ a x, r a k ∧ Entry r t a x ∧ r y x

theorem Chain.limit (w : Chain r L i k t) (z : ZFBase r) (lim' : LimitHeight r k)
    (ne : ∃ a, r a k) (ran : RangeOn r t k B) (un : UnionSet r d B) :
    r i d ∧ Ord r d ∧ LimitHeight r d ∧ Scale r k t d ∧
    ∃ D, RankAt r d D ∧ Covers (Pure.dummy r) L D D := by
  have ord (x : M) (hx : r x B) : Ord r x := by
    obtain ⟨a,ha,e⟩ := (ran x).mp hx
    exact (w.spec ha e).1
  have step (x : M) (hx : r x B) :
      ∃ y u, r y B ∧ r x u ∧ Higher (Pure.dummy r) L u y := by
    obtain ⟨a,ha,ax⟩ := (ran x).mp hx
    obtain ⟨b,hb,ab,_⟩ := lim' a a ha ha
    obtain ⟨y,by',_,⟨u,⟨_,g⟩,high⟩,_⟩ := w.2 _ hb
    exact ⟨y,u,(ran _).mpr ⟨b,hb,by'⟩,g _ ab _ ax,high⟩
  have sub : Sub r B d := by
    intro x hx
    obtain ⟨y,u,hy,xu,uy,_⟩ := step x hx
    exact (un _).mpr ⟨y,hy,(ord _ hy).1 _ uy _ xu⟩
  obtain ⟨a,ha⟩ := ne
  obtain ⟨x,ax,ox,⟨u,⟨iu,_⟩,ux,_⟩,_⟩ := w.2 a ha
  have xb := (ran x).mpr ⟨a,ha,ax⟩
  have od := Ord.union ord un
  refine ⟨(un i).mpr ⟨x,xb,ox.1 _ ux _ iu⟩,od,union_limit z un ord sub,
    ⟨⟨w.1,?_⟩,fun _ _ hb lt _ _ => w.increase hb lt,?_⟩,?_⟩
  · intro j hj
    obtain ⟨v,ev,_⟩ := w.2 _ hj
    exact ⟨v,ev,sub _ ((ran v).mpr ⟨j,hj,ev⟩)⟩
  · intro v hv
    obtain ⟨b,hb,vb⟩ := (un _).mp hv
    obtain ⟨j,hj,jb⟩ := (ran _).mp hb
    exact ⟨j,b,hj,jb,vb⟩
  · obtain ⟨D,hD⟩ := z.hierarchy od
    refine ⟨D,hD,?_⟩
    intro p hp τ ht ex
    obtain ⟨m,V,mb,s,st⟩ := tuple_level z ord xb un hD τ ht
    obtain ⟨y,v,yb,mv,_,W,U,vW,yU,cov⟩ := step m mb
    exact (cov.mono (yU.mono hD z (.inr (sub _ yb)))) p hp τ
      (st.mono (s.mono vW z (.inr mv))) ex

theorem levy_scale (z : ZFBase r) (ok : Ord r k) (l : LimitHeight r k)
    (ne : ∃ a, r a k) (L : List Pure.Test) (x : M) :
    ∃ d D t, RankAt r d D ∧ LimitHeight r d ∧ r x D ∧ Scale r k t d ∧
    ∀ u ∈ L, ∀ ρ : Val (Inside r D) u.1,
      u.2.holds (pureStruct (insideRel r D)) ρ ↔ u.2.holds (pureStruct r) (Subtype.val ∘ ρ) := by
  obtain ⟨a,V,v,xv⟩ := z.ranked x
  let f : Pure.Test → TestFormula := fun u => ⟨u.1,Pure.raise u.2⟩
  let R := needs (L.map f)
  obtain ⟨t,w⟩ := make_chain z R v.ord ok
  obtain ⟨B,b⟩ := w.range z
  obtain ⟨d,u⟩ := z.core.union B
  obtain ⟨ad,_,ld,s,D,hD,c⟩ := w.limit z l ne b u
  have st := stable (c.of_sub (by simp [R,needs]))
  refine ⟨d,D,t,hD,ld,v.mono hD z (.inr ad) _ xv,s,?_⟩
  intro p hp ρ
  have hl : f p ∈ L.map f := List.mem_map.mpr ⟨p,hp,rfl⟩
  have tr := truth st (f p).2
    (c.tail.of_sub (fun a ha => List.mem_flatMap.mpr ⟨f p,hl,ha⟩)) ρ
  exact ((Pure.holds_raise _ _ _).symm.trans tr).trans (Pure.holds_raise _ _ _)

#print axioms Chain.limit
#print axioms levy_scale
#check levy_scale
end RJ.Long

