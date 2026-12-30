import CollapseRecursion
/- 坍缩的总性和唯一性。每个 x 只在自己的唯一秩处记录，每个输出的秩不升。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {H D t k i x y w v u g : M}

def CollapseMap (r : Rel M) (D H g : M) :=
  SingleOn r g H ∧ ∀ u, r u H → ∃ x, r x D ∧ Entry r g u x ∧ PredImage r H g u x

theorem previous_at (p : Previous r t k x y) (z : ZFBase r)
    (s : Walk r (StageGraph r H D) k t) :
    r x D ∧ r y D ∧ ∃ i, r i k ∧ AtStage r H t i x y := by
  obtain ⟨i,hi,f,hf,e⟩ := p
  obtain ⟨b,hb,h⟩ := s.2 i hi
  have eq := s.1 i hi f b hf hb
  subst b
  obtain ⟨hx,hy,a⟩ := (h.entry z.core x y).mp e
  exact ⟨hx,hy,i,hi,a⟩

theorem previous_single (z : ZFBase r) (s : Walk r (StageGraph r H D) k t)
    (p : Previous r t k x y) (q : Previous r t k x w) : y = w := by
  obtain ⟨_,_,i,_,_,hi,_,a⟩ := previous_at p z s
  obtain ⟨_,_,j,_,_,hj,_,b⟩ := previous_at q z s
  have e := hi.unique hj z
  subst j
  exact z.core.ext _ _ (fun v => (a v).trans (b v).symm)

theorem previous_pred (z : ZFBase r) (s : Walk r (StageGraph r H D) k t)
    (o : Ord r k) (ik : r i k) (xi : RankOf r x i) (v : M) :
    PredValue r H t i x v ↔ ∃ u, r u H ∧ r u x ∧ Previous r t k u v := by
  constructor
  · rintro ⟨a,ha,ax,j,hj,f,hf,h⟩
    exact ⟨a,ha,ax,j,o.1 i ik j hj,f,hf,h⟩
  · rintro ⟨a,ha,ax,j,hj,f,hf,h⟩
    obtain ⟨w,hw,graph⟩ := s.2 j hj
    have eq := s.1 j hj f w hf hw
    subst w
    have ja := ((graph.entry z.core _ _).mp h).2.2.2.1
    exact ⟨a,ha,ax,j,ja.lower xi z ax,f,hf,h⟩

theorem pred_bound (z : ZFBase r) (s : Walk r (StageGraph r H D) k t)
    (rank : RankAt r k D) (ik : r i k) {W : M} (wi : RankAt r i W)
    (a : PredValue r H t i x v) : r v W := by
  obtain ⟨b,_,_,j,hj,f,hf,bv⟩ := a
  have jk := rank.ord.1 i ik j hj
  obtain ⟨w,hw,graph⟩ := s.2 j jk
  have eq := s.1 j jk f w hf hw
  subst w
  have vj := ((graph.entry z.core _ _).mp bv).2.2.2.2.1
  exact (wi.mem_iff z _).mpr ⟨j,hj,vj⟩

theorem previous_total (z : ZFBase r) (s : Walk r (StageGraph r H D) k t)
    (rank : RankAt r k D) (sub : Sub r H D) (hx : r x H) :
    ∃ y, Previous r t k x y ∧ ∀ v, r v y ↔ ∃ u, r u H ∧ r u x ∧ Previous r t k u v := by
  obtain ⟨i,xi⟩ := z.rankOf x
  have ik := (xi.mem_iff z rank).mp (sub _ hx)
  obtain ⟨W,wi⟩ := z.hierarchy xi.ord
  obtain ⟨y,hy⟩ := z.sep (Q.predValue v1 v2 v3 v4 v0)
    (push H (push t (push i (push x Fin.elim0)))) W
  have pred (v : M) : r v y ↔ PredValue r H t i x v := by
    refine (hy v).trans ((and_congr_right fun _ =>
      Q.holds_predValue _ _ _ _ _ _ _).trans ?_)
    exact ⟨And.right,fun a => ⟨pred_bound z s rank ik wi a,a⟩⟩
  have sy : Sub r y W := fun v hv => ((hy v).mp hv).1
  have yd := wi.above_sub rank z ik sy
  obtain ⟨f,hf,hg⟩ := s.2 i ik
  have atI : AtStage r H t i x y := ⟨hx,xi,⟨W,wi,sy⟩,pred⟩
  exact ⟨y,⟨i,ik,f,hf,(hg.entry z.core _ _).mpr ⟨sub _ hx,yd,atI⟩⟩,
    fun v => (pred v).trans (previous_pred z s rank.ord ik xi v)⟩

theorem build_collapse_map (z : ZFBase r) (rank : RankAt r k D) (sub : Sub r H D) :
    ∃ g, CollapseMap r D H g := by
  obtain ⟨t,w⟩ := build_stages z rank.ord H D
  obtain ⟨g,hg⟩ := record_by_separation z.core z.sep (Q.previous v2 v3 v1 v0)
    (push t (push k Fin.elim0)) D D
  have eq (x y : M) : Entry r g x y ↔ Previous r t k x y := by
    refine (hg x y).trans ?_
    have sp : (Q.previous v2 v3 v1 v0).holds (pureStruct r)
        (push y (push x (push t (push k Fin.elim0)))) ↔ Previous r t k x y :=
      Q.holds_previous _ _ _ _ _ _
    exact ⟨fun h => sp.mp h.2.2,fun a =>
      ⟨(previous_at a z w).1,(previous_at a z w).2.1,sp.mpr a⟩⟩
  refine ⟨g,?_,?_⟩
  · exact fun x _ y v hy hv => previous_single z w ((eq x y).mp hy) ((eq x v).mp hv)
  · intro x hx
    obtain ⟨y,xy,p⟩ := previous_total z w rank sub hx
    refine ⟨y,(previous_at xy z w).2.1,(eq x y).mpr xy,?_⟩
    intro v
    exact (p v).trans (exists_congr fun u => and_congr_right fun _ =>
      and_congr_right fun _ => (eq u v).symm)

#print axioms previous_single
#print axioms previous_pred
#print axioms pred_bound
#print axioms previous_total
#print axioms build_collapse_map
#check build_collapse_map
end RJ.UF

