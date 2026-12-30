import GuardedReplacement
/- 一个 rank Berkeley 在自身下方给出共尾多不可达基数。
   在任意有限批无参数定义的低域之上只需要选择一个 k。 -/
set_option autoImplicit false
namespace RJ.Long
open RJ.Q Formula SepFix
universe u
variable {M : Type u} {r : Rel M} {a b i k : M} {P : List Test}

theorem below_inaccessible (z : ZFBase r) (rb : RankBerkeley r b) (ab : r a b) :
    ∃ k, r a k ∧ r k b ∧ RankInaccessible r k := by
  obtain ⟨w,wb,ind⟩ := rb.1.2
  obtain ⟨u,ub,au,wu⟩ := rb.limit z a w ab wb
  obtain ⟨D,t,h⟩ := z.hierarchy rb.ord
  obtain ⟨k,G,uk,kb,g⟩ := rb.2 u b ub rb.ord (.inl rfl) D ⟨t,h⟩
  have ok := rb.ord.member kb
  have wk := ok.1 _ uk _ wu
  obtain ⟨V,kv,_⟩ := h.2.1.2 _ kb
  have v := h.lower kb kv
  have stage : Stage r b D t k V :=
    ⟨h,rb.limit z,kb,g.2.1.1,kv,w,v.ordinal_subset z.core z.sep _ wk,ind⟩
  obtain ⟨f,code,e,_,fix,up⟩ := g.decode z.core
  obtain ⟨lim',n⟩ := stage.critical_bound z.core z.sep code e fix up
  have cl : ClosedHeight r k :=
    ⟨ok,lim',fun _ q => (RankAt.unique (show RankAt r k V from ⟨t,v⟩) q z) ▸ n⟩
  exact ⟨k,ok.1 _ uk _ au,kb,cl.inaccessible z wk ind⟩

def Bounds (r : Rel M) (b a : M) (P : List Test) :=
  ∀ p ∈ P, ∀ i, r i b → LeastOrd r (At r p) i → r i a

theorem finite_bound (z : ZFBase r) (rb : RankBerkeley r b) (P : List Test) :
    ∃ a, r a b ∧ Bounds r b a P := by
  induction P with
  | nil =>
    obtain ⟨w,wb,_⟩ := rb.1.2
    exact ⟨w,wb,by simp [Bounds]⟩
  | cons p P ih =>
    obtain ⟨x,hx,u⟩ := ih
    rcases Classical.em (∃ i, r i b ∧ LeastOrd r (At r p) i) with ⟨i,hi,e⟩ | no
    · obtain ⟨a,ha,xa,ia⟩ := rb.limit z x i hx hi
      refine ⟨a,ha,?_⟩
      intro q hq j hj s
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (e.unique s z) ▸ ia
      · exact (rb.ord.member ha).1 x xa _ (u _ hq _ hj s)
    · refine ⟨x,hx,?_⟩
      intro q hq j hj s
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (no ⟨j,hj,s⟩).elim
      · exact u _ hq _ hj s

theorem choose_index (z : ZFBase r) (hb : FirstRB r b) (P : List Test) :
    ∃ k V, r k b ∧ RankInaccessible r k ∧ RankAt r k V ∧
      ∀ p ∈ P, ∀ x, Allowed r p x → r x V := by
  obtain ⟨a,ab,c⟩ := finite_bound z hb.2.1 P
  obtain ⟨k,ak,kb,ik⟩ := below_inaccessible z hb.2.1 ab
  obtain ⟨V,v⟩ := z.hierarchy ik.1.1.1
  refine ⟨k,V,kb,ik,v,?_⟩
  rintro p hp x ⟨d,hd,i,hi,u,W,w,hx⟩
  have e := LeastOrd.unique hd hb z
  subst d
  exact w.mono v z (.inr (v.ord.1 _ ak _ (c _ hp _ hi u))) _ hx

#print axioms below_inaccessible
#print axioms finite_bound
#print axioms choose_index
#check choose_index
end RJ.Long

