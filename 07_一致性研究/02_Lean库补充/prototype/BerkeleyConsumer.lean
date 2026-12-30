import BerkeleyConsistency
/- 消费者检查：来源和目标均为闭句理论，桥接命题可直接引用。 -/
set_option autoImplicit false
namespace RJ
example : Sentence Empty := by
  exact Q.twoRB
example : S_twoRB Q.twoRB := by
  exact Or.inr rfl
example : Y.Con S_twoRB → Y.Con ZFJ := Berkeley.two_relative
#check Berkeley.two_to_model
#print axioms Berkeley.two_relative
end RJ
