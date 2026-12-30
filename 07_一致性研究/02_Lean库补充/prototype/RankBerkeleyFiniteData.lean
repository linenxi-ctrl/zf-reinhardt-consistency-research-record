import StandardRankFiniteModel
import BerkeleyHeight
/-
  将已有的编码 rank Berkeley 秩段解释显式接到逐有限支撑接口。
  这里消费的是 RankBerkeley.interpret 产生的同一个秩段模型，
  因而没有把有限数据误写成独立的自然来源定理。
-/
set_option autoImplicit false
namespace RJ.Reflection
open RJ.Q Formula
variable {M : Type} {r : Rel M} {b κ : M}

theorem rank_berkeley_finite_data
    (rb : RankBerkeley r b) (z : ZFBase r)
    (lt : r b κ) (closed : ClosedHeight r κ) :
    ∀ L : List (Sentence Unit), (∀ s ∈ L, ZFJ s) →
      ∃ (D : M) (f : Inside r D → Inside r D),
        FiniteTargetData L r D f := by
  intro L hL
  obtain ⟨D,t,G,g,p,segment,pb,cp⟩ := rb.interpret z lt closed
  let m : ModelOfZFJ (func r D g) := segment.2.2.2
  refine ⟨D,g,?_⟩
  refine ⟨m.nonempty, ?_, ?_, ?_, ?_⟩
  · exact ⟨m.core,m.separation,m.replacement⟩
  · intro n p hp ρ
    exact m.elementary p ρ
  · intro hm
    exact m.moved
  · intro hc
    exact (critical_iff m.core m.elementary).mpr m.critical

/- 从编码的 rank Berkeley + ClosedHeight 一致性直接产生逐有限支撑数据。
   这仍然不涉及文献标准句子到项目编码的逐模型翻译。 -/
theorem rbClosed_finite_provider
    (h : Y.Con S_RBClosed) :
    ∀ L : List (Sentence Unit), (∀ s ∈ L, ZFJ s) →
      ∃ (M : Type) (r : Rel M) (D : M) (f : Inside r D → Inside r D),
        FiniteTargetData L r D f := by
  obtain ⟨M,r,z,t⟩ := Y.model_of_extend h
  obtain ⟨b,κ,bκ,rb,closed⟩ := (Q.holds_rbClosed _ _).mp t
  intro L hL
  obtain ⟨D,f,data⟩ := rank_berkeley_finite_data rb z bκ closed L hL
  exact ⟨M,r,D,f,data⟩

theorem rbClosed_relative_via_finite_data :
    Y.Con S_RBClosed → Y.Con ZFJ := by
  intro h
  exact target_consistent_of_finite_data (rbClosed_finite_provider h)

#print axioms rank_berkeley_finite_data
#print axioms rbClosed_finite_provider
#print axioms rbClosed_relative_via_finite_data
#check rank_berkeley_finite_data
#check rbClosed_finite_provider
#check rbClosed_relative_via_finite_data
end RJ.Reflection
