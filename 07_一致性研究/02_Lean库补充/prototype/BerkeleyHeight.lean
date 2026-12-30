import RankBerkeley
/- 第一个 rank Berkeley 用于在任意更高闭包点提供低图。
   第二个 rank Berkeley 在自身高度产生这样的闭包点，不要求选出图的序列。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {b d κ D H : M}

def ClosedHeight (r : Rel M) (κ : M) :=
  Ord r κ ∧ LimitHeight r κ ∧ ∀ B, RankAt r κ B → NoCofinal r B κ

theorem SelfGraph.decode (s : SelfGraph r D H κ) (c : Core r) :
    ∃ f, Represents r D H f ∧ Elementary (insideRel r D) f ∧
      Ord (insideRel r D) ⟨κ,s.2.1.1⟩ ∧
      FixesBelow (insideRel r D) f ⟨κ,s.2.1.1⟩ ∧
      insideRel r D ⟨κ,s.2.1.1⟩ (f ⟨κ,s.2.1.1⟩) := by
  obtain ⟨f,code⟩ := s.1.function
  refine ⟨f,code,s.2.2.elementary c code,Ord.down s.2.1.2.1,?_,?_⟩
  · exact fun x hx => (code x x).mp (s.2.1.2.2.1 _ hx)
  · obtain ⟨y,hy,ky,up⟩ := s.2.1.2.2.2
    rw [(code ⟨κ,s.2.1.1⟩ ⟨y,hy⟩).mp ky]
    exact up

theorem RankBerkeley.ord (rb : RankBerkeley r b) : Ord r b := rb.1.1.1

theorem RankBerkeley.limit (rb : RankBerkeley r d) (z : ZFBase r) : LimitHeight r d := by
  obtain ⟨V,hv⟩ := z.hierarchy rb.ord
  have step (a : M) (ha : r a d) : ∃ k, r k d ∧ r a k := by
    obtain ⟨k,_,ak,kd,_⟩ := rb.2 a d ha rb.ord (.inl rfl) V hv
    exact ⟨k,kd,ak⟩
  intro a b ha hb
  rcases ordinal_compare z.core z.sep (rb.ord.member ha) (rb.ord.member hb) with e | lt | gt
  · obtain ⟨k,hk,t⟩ := step a ha
    exact ⟨k,hk,t,e ▸ t⟩
  · obtain ⟨k,hk,t⟩ := step b hb
    exact ⟨k,hk,rb.ord.2 k hk b t a lt,t⟩
  · obtain ⟨k,hk,t⟩ := step a ha
    exact ⟨k,hk,t,rb.ord.2 k hk a t b gt⟩

theorem RankBerkeley.infinite_above (rb : RankBerkeley r b) (z : ZFBase r)
    {B : M} (lt : r b κ) (rank : RankAt r κ B) :
    ∃ w, r w B ∧ InductiveSet r w := by
  obtain ⟨w,wb,i⟩ := rb.1.2
  obtain ⟨_,s⟩ := rank
  exact ⟨w,s.ordinal_subset z.core z.sep _ (s.1.1 b lt w wb),i⟩

theorem RankBerkeley.closed_above (rd : RankBerkeley r d) (z : ZFBase r)
    (rb : RankBerkeley r b) (bd : r b d) :
    ∃ k, r b k ∧ r k d ∧ ClosedHeight r k := by
  obtain ⟨V,t,top⟩ := z.hierarchy rd.ord
  obtain ⟨k,H,bk,kd,graph⟩ := rd.2 b d bd rd.ord (.inl rfl) V ⟨t,top⟩
  obtain ⟨B,layer,_⟩ := top.2.1.2 k kd
  have rank : RankAt r k B := ⟨t,top.lower kd layer⟩
  have stage : Stage r d V t k B :=
    ⟨top,rd.limit z,kd,graph.2.1.1,layer,rb.infinite_above z bk rank⟩
  obtain ⟨h,hc,eh,_,fix,up⟩ := graph.decode z.core
  obtain ⟨lim,bound⟩ := stage.critical_bound z.core z.sep hc eh fix up
  exact ⟨k,bk,kd,rd.ord.member kd,lim,fun _ other => (rank.unique other z) ▸ bound⟩

theorem RankBerkeley.lowGraph (rb : RankBerkeley r b) (lt : r b κ)
    (o : Ord r κ) {B : M} (rank : RankAt r κ B) :
    ∃ p G, r p b ∧ SelfGraph r B G p := by
  obtain ⟨w,wb,_⟩ := rb.1.2
  obtain ⟨p,G,_,pb,sg⟩ := rb.2 w κ wb o (.inr lt) B rank
  exact ⟨p,G,pb,sg⟩

theorem RankBerkeley.interpret (rb : RankBerkeley r b) (z : ZFBase r)
    (lt : r b κ) (closed : ClosedHeight r κ) :
    ∃ B t G, ∃ (g : Inside r B → Inside r B) (p : Inside r B),
      RankSegmentZFJ r κ B t G g ∧ r p.val b ∧ CriticalPoint (insideRel r B) g p := by
  obtain ⟨B,t,s⟩ := z.hierarchy closed.1
  have rank : RankAt r κ B := ⟨t,s⟩
  obtain ⟨p,G,pb,sg⟩ := rb.lowGraph lt closed.1 rank
  obtain ⟨g,gc,eg,ord,fix,up⟩ := sg.decode z.core
  let k : Inside r B := ⟨p,sg.2.1.1⟩
  have inf := rb.infinite_above z lt rank
  have m := s.rank_model closed.2.1 z.core z.sep inf (closed.2.2 B rank) gc eg
    ⟨k,ord,fix,up⟩
  exact ⟨B,t,G,g,k,m,pb,critical_of_witness m.2.2.2.core eg ord fix up⟩

#print axioms SelfGraph.decode
#print axioms RankBerkeley.limit
#print axioms RankBerkeley.closed_above
#print axioms RankBerkeley.lowGraph
#print axioms RankBerkeley.interpret
#check RankBerkeley.interpret
end RJ
