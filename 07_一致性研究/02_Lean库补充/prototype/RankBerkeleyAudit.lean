import SingleRBObstacle
import StandardRankBridge
import LowDomain
/-!
  单个 rank Berkeley 的边界审计。

  这里把当前编码真正能消费的局部图字段集中暴露出来，并把
  “在同一临界点上再次把该点当作新高度调用同一个基数”形式化为
  一个不可能的配置。最后给出加上显式 ClosedHeight 后的目标模型接口。
  这些定理都只使用已有字段，不把局部图提升成全域自嵌入。
-/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {b a δ D κ G : M}

theorem RankBerkeley.local_standard_witness
    (rb : RankBerkeley r b) (c : Core r)
    (ab : r a b) (od : Ord r δ) (le : b = δ ∨ r b δ)
    (rank : RankAt r δ D) :
    ∃ κ G, ∃ g : Inside r D → Inside r D, r a κ ∧ r κ b ∧
      SelfGraph r D G κ ∧ Represents r D G g ∧
      Elementary (insideRel r D) g ∧
      CriticalWitness (insideRel r D) g := by
  obtain ⟨κ,G,ak,kb,sg⟩ := rb.2 a δ ab od le D rank
  obtain ⟨g,cod,eg,ord,fix,up⟩ := sg.decode c
  let k : Inside r D := ⟨κ,sg.2.1.1⟩
  have kw : CriticalWitness (insideRel r D) g := ⟨k,ord,fix,up⟩
  exact ⟨κ,G,g,ak,kb,sg,cod,eg,kw⟩

theorem RankBerkeley.lower_inaccessibles
    (rb : RankBerkeley r b) (z : ZFBase r) :
    ∀ a, r a b → ∃ κ, r a κ ∧ r κ b ∧ RankInaccessible r κ := by
  intro a ab
  exact RJ.Long.below_inaccessible z rb ab

/-- 下方不可达高度的共尾性可直接写成项目已有的 InaccessibleLimit 接口。 -/
theorem RankBerkeley.inaccessible_limit
    (rb : RankBerkeley r b) (z : ZFBase r) :
    InaccessibleLimit r b := by
  intro a ab
  exact rb.lower_inaccessibles z a ab
theorem RankBerkeley.direct_reuse_impossible
    (h : RBInstance r b a κ D G δ) (c : Core r) :
    ¬ ∃ a' B H q, RBInstance r b a' δ B H q := by
  rintro ⟨a',B,H,q,h'⟩
  exact RBInstance.no_second_at_crit h c h'

/-- 显式给出高于 b 的不可达高度时，已足以消费该高度上的局部图模型。 -/
theorem RankBerkeley.model_of_upper_inaccessible
    (rb : RankBerkeley r b) (z : ZFBase r)
    (upper : ∃ δ, r b δ ∧ RankInaccessible r δ) :
    ∃ δ D t G, ∃ (g : Inside r D → Inside r D),
      r b δ ∧ RankInaccessible r δ ∧ AdmitsGraph r δ ∧
        RankSegmentZFJ r δ D t G g := by
  obtain ⟨δ,bd,ik⟩ := upper
  have ag : AdmitsGraph r δ := rb.admits z bd ik
  obtain ⟨D,t,G,g,m⟩ := ag.model z
  exact ⟨δ,D,t,G,g,bd,ik,ag,m⟩
theorem RankBerkeley.model_of_upper_closed
    (rb : RankBerkeley r b) (z : ZFBase r)
    (upper : ∃ δ, r b δ ∧ ClosedHeight r δ) :
    ∃ δ D t G, ∃ (g : Inside r D → Inside r D) (p : Inside r D),
      r b δ ∧ RankSegmentZFJ r δ D t G g ∧ r p.val b ∧
        CriticalPoint (insideRel r D) g p := by
  obtain ⟨δ,bd,closed⟩ := upper
  obtain ⟨D,t,G,g,p,m,pb,cp⟩ := rb.interpret z bd closed
  exact ⟨δ,D,t,G,g,p,bd,m,pb,cp⟩

#print axioms RankBerkeley.local_standard_witness
#print axioms RankBerkeley.lower_inaccessibles
#print axioms RankBerkeley.inaccessible_limit
#print axioms RankBerkeley.direct_reuse_impossible
#print axioms RankBerkeley.model_of_upper_inaccessible
#print axioms RankBerkeley.model_of_upper_closed
#check RankBerkeley.local_standard_witness
#check RankBerkeley.lower_inaccessibles
#check RankBerkeley.inaccessible_limit
#check RankBerkeley.direct_reuse_impossible
#check RankBerkeley.model_of_upper_inaccessible
#check RankBerkeley.model_of_upper_closed
end RJ







