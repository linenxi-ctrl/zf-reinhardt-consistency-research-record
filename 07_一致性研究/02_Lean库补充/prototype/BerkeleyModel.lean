import BerkeleyConsistency
/- 直接暴露同一 j 字段的目标模型，方便消费者审计。 -/
set_option autoImplicit false
namespace RJ
universe u

theorem Berkeley.two_model (h : Y.Con S_twoRB) :
    ∃ (M : Type) (A : SetStructure M), ModelOfZFJ A := by
  obtain ⟨M,r,b,d,k,B,t,G,g,p,model,rb,rd,bk,kd,hk,m,pb,cp⟩ := Berkeley.two_to_model h
  exact ⟨Inside r B, func r B g, m.2.2.2⟩

#print axioms Berkeley.two_model
#check Berkeley.two_model
end RJ
