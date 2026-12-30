import SepCritical
/- 任意集合层上取限制图只用扩展分离。最小反例法的其余量词均为纯语言。 -/
set_option autoImplicit false
namespace RJ.SepFix
open RJ.Q Formula Sat
universe u
variable {M : Type u} {A : SetStructure M} {k b a u D G : M}

theorem Data.graph (d : Data A) (z : ZFBase A.mem) (D : M) :
    ∃ G, RestrictionGraph A.mem A.j D G :=
  record_by_separation z.core d.sep (eq (.app () v1) v0) Fin.elim0 D D

theorem Data.family (d : Data A) (z : ZFBase A.mem) (U : M) :
    ∃ F, FixedSubsets A.mem A.j U F := by
  obtain ⟨P,hp⟩ := z.core.power U
  obtain ⟨F,hf⟩ := d.sep (eq (.app () v0) v0) Fin.elim0 P
  exact ⟨F,fun a => (hf a).trans (and_congr (hp a) Iff.rfl)⟩

theorem Data.internal (d : Data A) (z : ZFBase A.mem)
    (h : RestrictionGraph A.mem A.j D G) (fd : A.j D = D) : InternalElem A.mem D G := by
  have el : Elementary A.mem A.j := d.elem
  obtain ⟨U,w,du,fu⟩ := fixed_wide z d.elem fd
  obtain ⟨F,f⟩ := d.family z U
  obtain ⟨L,l⟩ := d.graph z U
  refine ⟨U,F,F,L,f.family d.elem z fu fd w du,⟨D,D,du,du,(l _ _).mpr ⟨du,du,fd⟩⟩,?_,?_⟩
  · intro s t hs ht st x y hx hy xy v u hv hu
    refine (l _ _).mpr ⟨w.stacks du s hs x hx v hv,w.stacks du t ht y hy u hu,?_⟩
    have im := (el.map_kpair _ _ _).mpr hv
    rw [((h _ _).mp xy).2.2,((l _ _).mp st).2.2] at im
    exact KPair.unique z.core im hu
  · intro s t _ _ st a ha
    have im := el.embedding.map_mem s a
    rw [((l _ _).mp st).2.2,((f _).mp ha).2] at im
    exact im

theorem Data.self_at (d : Data A) (z : ZFBase A.mem)
    (cp : CriticalPoint A.mem A.j k) (s : RankAt A.mem u D)
    (ku : A.mem k u) (fu : A.j u = u) : ∃ G, SelfGraph A.mem D G k := by
  have el : Elementary A.mem A.j := d.elem
  have fd := el.fixed_rank z s fu
  obtain ⟨G,h⟩ := d.graph z D
  obtain ⟨t,tow⟩ := s
  have sm := tow.ordinal_subset z.core z.sep k ku
  have im := (el.embedding.map_mem _ _).mpr sm
  rw [fd] at im
  refine ⟨G,h.graph d.elem fd,⟨sm,cp.ordinal,?_,A.j k,im,(h _ _).mpr ⟨sm,im,rfl⟩,cp.higher⟩,
    d.internal z h fd⟩
  intro x hx
  have xd := tow.ordinal_subset z.core z.sep x (tow.1.1 k ku x hx)
  exact (h _ _).mpr ⟨xd,xd,cp.fixedBelow _ hx⟩

theorem Data.no_miss (d : Data A) (z : ZFBase A.mem)
    (cp : CriticalPoint A.mem A.j k) (f : FirstFixed A.mem A.j k b) :
    ∀ a, ¬ MissBound A.mem b a := by
  intro x hx
  have el : Elementary A.mem A.j := d.elem
  obtain ⟨a,ma⟩ := z.expansion.leastOrd Q.missBound (push b Fin.elim0)
    ⟨x,f.ord.member hx.1,(Q.holds_missBound _ _ _).mpr hx⟩
  have fb := (fixed_nil A.j).cons f.fixed
  have fa := el.fixed_least z _ _ fb ma
  obtain ⟨ab,v,ov,hv⟩ := (Q.holds_missBound _ _ _).mp ma.2.1
  have ak := f.gap a ab fa
  obtain ⟨u,mu⟩ := z.expansion.leastOrd Q.missHeight (push a (push b Fin.elim0))
    ⟨v,ov,(Q.holds_missHeight _ _ _ _).mpr hv⟩
  have fu := el.fixed_least z _ _ (fb.cons fa) mu
  obtain ⟨le,V,s,fail⟩ := (Q.holds_missHeight _ _ _ _).mp mu.2.1
  have ku : A.mem k u := by
    rcases le with e | bu
    · exact e ▸ f.above
    · exact mu.1.1 _ bu _ f.above
  obtain ⟨G,g⟩ := d.self_at z cp s ku fu
  exact fail ⟨k,G,ak,f.above,g⟩

theorem Data.berkeley (d : Data A) (z : ZFBase A.mem) (cp : CriticalPoint A.mem A.j k)
    (f : FirstFixed A.mem A.j k b) : RankBerkeley A.mem b := by
  refine ⟨d.fixed_ordinal_card z cp f,?_⟩
  intro a u ab ou le D s
  exact Classical.byContradiction fun no =>
    d.no_miss z cp f a ⟨ab,u,ou,le,D,s,no⟩

theorem reduct {B : Theory Empty} (base : ∀ p, ZF p → B p)
    (m : A.models (Fragment B)) : (pureStruct A.mem).models (plusRB B) := by
  obtain ⟨q,d⟩ := (models_fragment _ _).mp m
  have z : ZFBase A.mem := ZFBase.iff_models.mpr ⟨q.1,fun p hp => q.2 _ (base _ hp)⟩
  obtain ⟨k,b,cp,f⟩ := d.first z
  exact (models_plus _ _).mpr ⟨q,b,d.berkeley z cp f⟩

theorem relative_iff {B : Theory Empty} (base : ∀ p, ZF p → B p) :
    Y.Con (plusRB B) ↔ Y.Con (Fragment B) := by
  refine ⟨forward base,?_⟩
  intro c
  obtain ⟨_,_,m⟩ := Y.completeness Y.unitCode c
  exact Y.soundness (reduct base m)

theorem single_iff_fixed : Y.Con S_RB ↔ Y.Con T_fixed :=
  relative_iff (B := ZF) (fun _ h => h)

#print axioms Data.graph
#print axioms Data.family
#print axioms Data.internal
#print axioms Data.self_at
#print axioms Data.no_miss
#print axioms Data.berkeley
#print axioms reduct
#print axioms relative_iff
#print axioms single_iff_fixed
#check relative_iff
#check single_iff_fixed
#check exact_gap
end RJ.SepFix

