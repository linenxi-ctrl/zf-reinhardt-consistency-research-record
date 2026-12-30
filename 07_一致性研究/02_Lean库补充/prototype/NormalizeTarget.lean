import MinimalHeight
/- 内部最小化，不对非标准来源模型的序数作外部良基递减。
   获得规范目标模型后，rank Berkeley 唯一，恰为全部不可达的上确界。 -/
set_option autoImplicit false
namespace RJ
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {A : SetStructure M} {b k : M}

def NoGraphHeight (r : Rel M) := ∀ k, ¬ AdmitsGraph r k
def Q.noGraphHeight : Sentence Unit :=
  (all (imp (admitsGraph v0) bot)).subst Empty.elim Term.var

theorem Q.holds_noGraphHeight (A : SetStructure M) (τ : Val M 0) :
    noGraphHeight.holds A τ ↔ NoGraphHeight A.mem := by
  rw [noGraphHeight,holds_subst,reduct_empty]
  simp only [holds,holds_admitsGraph]
  rfl

def T_min : Theory Unit := fun p => ZFJ p ∨ p = noGraphHeight
theorem models_min (A : SetStructure M) :
    A.models T_min ↔ ModelOfZFJ A ∧ NoGraphHeight A.mem := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨(models_iff _).mp ⟨a,fun p hp => h p (.inl hp)⟩,
      (holds_noGraphHeight _ _).mp (h _ (.inr rfl) Fin.elim0)⟩
  · rintro ⟨m,n⟩
    obtain ⟨a,h⟩ := (models_iff A).mpr m
    refine ⟨a,?_⟩
    rintro p (hp | rfl) τ
    · exact h _ hp τ
    · exact (holds_noGraphHeight _ _).mpr n

theorem ModelOfZFJ.normalize (m : ModelOfZFJ A) :
    A.models T_min ∨
      ∃ k B t G, ∃ g : Inside A.mem B → Inside A.mem B,
        AdmitsGraph A.mem k ∧ RankSegmentZFJ A.mem k B t G g ∧ (func A.mem B g).models T_min := by
  rcases Classical.em (∃ d, AdmitsGraph A.mem d) with h | h
  · obtain ⟨k,B,t,G,g,a,b,n⟩ := least_graph_model m.expansion.base h
    exact .inr ⟨k,B,t,G,g,a,b,(models_min _).mpr ⟨b.2.2.2,n⟩⟩
  · exact .inl ((models_min _).mpr ⟨m,fun k hk => h ⟨k,hk⟩⟩)

theorem NoGraphHeight.below (n : NoGraphHeight r) (z : ZFBase r)
    (rb : RankBerkeley r b) (ik : RankInaccessible r k) : ¬ r b k :=
  fun bk => n k (rb.admits z bk ik)

theorem NoGraphHeight.not_two (n : NoGraphHeight r) (z : ZFBase r) : ¬TwoRB r := by
  intro two
  obtain ⟨b,k,bk,rb,ik⟩ := (RBInaccessible.iff_closed z).mpr (two.closed z)
  exact n.below z rb ik bk

theorem NoGraphHeight.unique (n : NoGraphHeight r) (z : ZFBase r)
    (rb : RankBerkeley r b) (rd : RankBerkeley r k) : k = b := by
  rcases ordinal_compare z.core z.sep rd.ord rb.ord with eq | kb | bk
  · exact eq
  · exact (n.not_two z ⟨k,b,kb,rd,rb⟩).elim
  · exact (n.not_two z ⟨b,k,bk,rb,rd⟩).elim

structure LastLimit (r : Rel M) (b : M) : Prop where
  berkeley : RankBerkeley r b
  unique : ∀ a, RankBerkeley r a → a = b
  singular : ¬OrdRegular r b
  limit : InaccessibleLimit r b
  upper : ∀ a, RankInaccessible r a → r a b

theorem FirstFixed.last_limit (b0 : FirstFixed A.mem A.j k b)
    (cp : CriticalPoint A.mem A.j k) (m : ModelOfZFJ A) (n : NoGraphHeight A.mem) :
    LastLimit A.mem b := by
  have z := m.expansion
  have e : Elementary A.mem A.j := m.elementary
  have rb := b0.berkeley cp e z
  have sing := b0.singular cp z e
  refine ⟨rb,fun _ => n.unique z.base rb,sing,b0.limit_inaccessible cp z e,?_⟩
  intro a ia
  rcases ordinal_compare z.core z.base.sep ia.1.1.1 b0.ord with eq | lt | gt
  · subst a
    exact (sing ia.2.1).elim
  · exact lt
  · exact (n.below z.base rb ia gt).elim

theorem min_last_limit (t : A.models T_min) :
    ∃ k b, CriticalPoint A.mem A.j k ∧ FirstFixed A.mem A.j k b ∧ LastLimit A.mem b := by
  obtain ⟨m,n⟩ := (models_min _).mp t
  obtain ⟨k,b,cp,f,_⟩ := m.rank_berkeley
  exact ⟨k,b,cp,f,f.last_limit cp m n⟩

theorem Berkeley.normalize : Y.Con ZFJ → Y.Con T_min := by
  intro c
  obtain ⟨_,_,h⟩ := Y.completeness Y.unitCode c
  rcases ((models_iff _).mp h).normalize with t | ⟨_,_,_,_,_,_,_,t⟩ <;>
    exact Y.soundness t

theorem Berkeley.min_iff : Y.Con T_min ↔ Y.Con ZFJ := by
  refine ⟨?_,normalize⟩
  intro c
  obtain ⟨_,_,h⟩ := Y.completeness Y.unitCode c
  exact Y.model_implies_consistent ((models_min _).mp h).1

#print axioms Q.holds_noGraphHeight
#print axioms models_min
#print axioms ModelOfZFJ.normalize
#print axioms NoGraphHeight.below
#print axioms NoGraphHeight.not_two
#print axioms NoGraphHeight.unique
#print axioms FirstFixed.last_limit
#print axioms min_last_limit
#print axioms Berkeley.normalize
#print axioms Berkeley.min_iff
#check ModelOfZFJ.normalize
#check min_last_limit
#check Berkeley.min_iff
end RJ

