import UltraSource
/- 在内模型中对两序数 i,k 给出 k 个互异且不落在 i 内的序数标记。
   用内部递归逐次取严格上界。 -/
set_option autoImplicit false
namespace RJ.Inner
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {i k t : M} {H : M → Prop}

def TagAfter (r : Rel M) (i t γ y : M) :=
  r i y ∧ ∀ δ, r δ γ → ∀ x, Entry r t δ x → r x y
def TagStep (r : Rel M) (i t γ y : M) :=
  LeastOrd r (TagAfter r i t γ) y

def tagAfter : Formula Empty 4 :=
  conj (mem v3 v0) (all (imp (mem v0 v2) (all (imp (entry (.var 4) v1 v0) (mem v0 v2)))))

theorem holds_tagAfter (r : Rel M) (i t γ y : M) :
    tagAfter.holds (pureStruct r) (push y (push γ (push t (push i Fin.elim0)))) ↔
      TagAfter r i t γ y := by
  simp only [tagAfter,holds,holds_entry]
  rfl

theorem holds_tagStep (r : Rel M) (i t γ y : M) :
    (leastOrd tagAfter).holds (pureStruct r) (push y (push γ (push t (push i Fin.elim0)))) ↔
      TagStep r i t γ y := by
  rw [holds_leastOrd]
  simp only [LeastOrd,holds_tagAfter]
  rfl

theorem upper_pair (z : ZFBase r) {i j : M} (oi : Ord r i) (oj : Ord r j) :
    ∃ b, Ord r b ∧ r i b ∧ Sub r j b := by
  rcases ordinal_compare z.core z.sep oi oj with eq | lt | gt
  · subst j
    obtain ⟨s,u⟩ := z.core.successor i
    exact ⟨s,oi.succ_properties u,(u i).mpr (.inr rfl),fun x hx => (u x).mpr (.inl hx)⟩
  · exact ⟨j,oj,lt,fun _ h => h⟩
  · obtain ⟨s,u⟩ := z.core.successor i
    exact ⟨s,oi.succ_properties u,(u i).mpr (.inr rfl),
      fun x hx => (u x).mpr (.inl (oi.1 j gt x hx))⟩

theorem walk_bound (z : ZFBase r) {P : M → M → M → Prop}
    (w : Walk r P k t) (o : ∀ x, r x k → ∀ y, P t x y → Ord r y) (oi : Ord r i) :
    ∃ b, Ord r b ∧ r i b ∧ ∀ δ, r δ k → ∀ y, Entry r t δ y → r y b := by
  let p : Formula Empty 3 := entry v2 v1 v0
  have spec (x y : M) : p.holds (pureStruct r) (push y (push x (push t Fin.elim0))) ↔
      Entry r t x y := holds_entry _ _ _ _ _
  have zb : ZFExpansion (pureStruct r) := ⟨z.core,z.sep,z.rep⟩
  obtain ⟨j,oj,b⟩ := zb.collectOrd p (push t Fin.elim0) k (by
    intro x hx
    obtain ⟨y,e,a⟩ := w.2 x hx
    exact ⟨y,o x hx y a,(spec _ _).mpr e⟩)
  obtain ⟨u,ou,iu,s⟩ := upper_pair z oi oj
  refine ⟨u,ou,iu,?_⟩
  intro x hx y e
  obtain ⟨a,ha,ea⟩ := b x hx
  exact (w.1 x hx a y ((spec _ _).mp ea) e) ▸ s _ ha

theorem tag_rule (z : ZFBase r) (oi : Ord r i) (k : M) : RecursiveRule r k (TagStep r i) := by
  constructor
  · intro γ _ t u a y
    have agree : TagAfter r i t γ = TagAfter r i u γ := by
      funext y
      apply propext
      refine and_congr_right (fun _ => ?_)
      exact forall_congr' (fun δ => forall_congr' fun h =>
        forall_congr' fun x => imp_congr_left (a δ h x))
    unfold TagStep
    rw [agree]
  · exact fun _ _ _ _ _ a b => LeastOrd.unique a b z
  · intro γ _ t w
    obtain ⟨b,ob,ib,g⟩ := walk_bound z w (fun _ _ _ s => s.1) oi
    have zb : ZFExpansion (pureStruct r) := ⟨z.core,z.sep,z.rep⟩
    obtain ⟨y,h⟩ := zb.leastOrd tagAfter (push γ (push t (push i Fin.elim0)))
      ⟨b,ob,(holds_tagAfter _ _ _ _ _).mpr ⟨ib,g⟩⟩
    exact ⟨y,(holds_tagStep _ _ _ _ _).mp ((holds_leastOrd _ _ _ _).mpr h)⟩

structure Tags (r : Rel M) (i k L t : M) : Prop where
  ord : Ord r L
  sub : Sub r i L
  single : SingleOn r t k
  total : ∀ γ, r γ k → ∃ a, Entry r t γ a ∧ r a L ∧ ¬ r a i
  inj : ∀ γ, r γ k → ∀ δ, r δ k → ∀ a, Entry r t γ a → Entry r t δ a → γ = δ

theorem make_tags (z : ZFBase r) (oi : Ord r i) (ok : Ord r k) : ∃ L t, Tags r i k L t := by
  obtain ⟨t,w,_⟩ := (tag_rule z oi k).build z.core z.sep z.rep ok
    (leastOrd tagAfter) (push i Fin.elim0) (holds_tagStep r i)
  obtain ⟨L,ol,il,b⟩ := walk_bound z w (fun _ _ _ s => s.1) oi
  refine ⟨L,t,ol,ol.1 _ il,w.1,?_,?_⟩
  · intro γ hg
    obtain ⟨a,e,h⟩ := w.2 γ hg
    exact ⟨a,e,b γ hg a e,fun ai => z.core.irrefl a (h.1.1 i h.2.1.1 a ai)⟩
  · intro γ hg δ hd a e f
    have inc (u v : M) (hv : r v k) (lt : r u v) (x : Entry r t u a)
        (y : Entry r t v a) : False := by
      obtain ⟨b,eb,hb⟩ := w.2 v hv
      have eq := w.1 v hv b a eb y
      exact z.core.irrefl a (eq ▸ hb.2.1.2 u lt a x)
    rcases ordinal_compare z.core z.sep (ok.member hg) (ok.member hd) with eq | lt | gt
    · exact eq
    · exact (inc _ _ hd lt e f).elim
    · exact (inc _ _ hg gt f e).elim

#print axioms holds_tagAfter
#print axioms holds_tagStep
#print axioms upper_pair
#print axioms walk_bound
#print axioms tag_rule
#print axioms make_tags
#check make_tags
end RJ.Inner

