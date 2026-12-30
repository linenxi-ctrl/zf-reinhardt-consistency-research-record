import SepBerkeley
import OrdinalTags
/- 沿指定的模型内序数长度递归取见证高度。每一步先严格压过所有前值，
   然后覆盖该界内所有有限元组的纯反射请求。 -/
set_option autoImplicit false
namespace RJ.Long
open RJ.Q Formula Inner Reflection
universe u
variable {M : Type u} {r : Rel M} {i t k γ y : M} {L : List Request}

def High (r : Rel M) (L : List Request) (i t γ y : M) :=
  ∃ u, TagAfter r i t γ u ∧ Higher (Pure.dummy r) L u y

def Rise (r : Rel M) (L : List Request) (i t γ y : M) :=
  LeastOrd r (High r L i t γ) y

def high (L : List Request) : Formula Empty 4 :=
  ex (conj (tagAfter.subst id (push v0 (push v2 (push v3 (push v4 Fin.elim0)))))
    ((Pure.drop (higher L)).subst id (push v1 (push v0 Fin.elim0))))

theorem holds_high (r : Rel M) (L : List Request) (i t γ y : M) :
    (high L).holds (pureStruct r) (push y (push γ (push t (push i Fin.elim0)))) ↔
      High r L i t γ y := by
  simp only [high,holds,holds_plug,val_push,val_nil]
  refine exists_congr fun u => and_congr (holds_tagAfter _ _ _ _ _) ?_
  exact (Pure.holds_drop _ _ _).trans (holds_higher _ _)

theorem holds_rise (r : Rel M) (L : List Request) (i t γ y : M) :
    (leastOrd (high L)).holds (pureStruct r) (push y (push γ (push t (push i Fin.elim0)))) ↔
      Rise r L i t γ y := by
  rw [holds_leastOrd]
  simp only [LeastOrd,holds_high]
  rfl

theorem rise_rule (z : ZFBase r) (L : List Request) (oi : Ord r i) (k : M) :
    RecursiveRule r k (Rise r L i) := by
  constructor
  · intro γ _ t u a y
    have agree : High r L i t γ = High r L i u γ := by
      funext y
      apply propext
      refine exists_congr fun v => and_congr_left fun _ => and_congr_right fun _ => ?_
      exact forall_congr' (fun δ => forall_congr' fun h =>
        forall_congr' fun x => imp_congr_left (a δ h x))
    unfold Rise
    rw [agree]
  · exact fun _ _ _ _ _ a b => LeastOrd.unique a b z
  · intro γ _ t w
    obtain ⟨b,ob,ib,g⟩ := walk_bound z w (fun _ _ _ s => s.1) oi
    obtain ⟨y,oy,e⟩ := higher_exists (Pure.expansion z) L ob
    obtain ⟨v,h⟩ := z.expansion.leastOrd (high L) (push γ (push t (push i Fin.elim0)))
      ⟨y,oy,(holds_high _ _ _ _ _ _).mpr ⟨b,⟨ib,g⟩,e⟩⟩
    exact ⟨v,(holds_rise _ _ _ _ _ _).mp ((holds_leastOrd _ _ _ _).mpr h)⟩

abbrev Chain (r : Rel M) (L : List Request) (i k t : M) := Walk r (Rise r L i) k t

theorem make_chain (z : ZFBase r) (L : List Request) (oi : Ord r i) (ok : Ord r k) :
    ∃ t, Chain r L i k t := by
  obtain ⟨t,w,_⟩ := (rise_rule z L oi k).build z.core z.sep z.rep ok
    (leastOrd (high L)) (push i Fin.elim0) (holds_rise r L i)
  exact ⟨t,w⟩

theorem Chain.spec (w : Chain r L i k t) (hγ : r γ k) (e : Entry r t γ y) :
    Rise r L i t γ y := by
  obtain ⟨x,ex,s⟩ := w.2 _ hγ
  exact (w.1 _ hγ _ _ ex e) ▸ s

theorem Chain.increase (w : Chain r L i k t) {δ x : M}
    (hγ : r γ k) (lt : r δ γ) (ex : Entry r t δ x) (ey : Entry r t γ y) : r x y := by
  obtain ⟨oy,⟨u,⟨_,g⟩,uy,_⟩,_⟩ := w.spec hγ ey
  exact oy.1 _ uy _ (g _ lt _ ex)

theorem Chain.range (w : Chain r L i k t) (z : ZFBase r) : ∃ B, RangeOn r t k B := by
  obtain ⟨B,hB⟩ := z.rep (entry v2 v1 v0) (push t Fin.elim0) k (by
    intro γ hg
    obtain ⟨x,hx,_⟩ := w.2 _ hg
    exact ⟨x,(holds_entry _ _ _ _ _).mpr hx,fun y hy =>
      w.1 γ hg _ _ ((holds_entry _ _ _ _ _).mp hy) hx⟩)
  exact ⟨B,fun x => (hB x).trans (exists_congr fun γ =>
    and_congr_right fun _ => holds_entry _ _ _ _ _)⟩

#print axioms holds_high
#print axioms holds_rise
#print axioms rise_rule
#print axioms make_chain
#print axioms Chain.spec
#print axioms Chain.increase
#print axioms Chain.range
#check make_chain
end RJ.Long

