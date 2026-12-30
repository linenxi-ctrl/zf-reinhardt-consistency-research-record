import ScaleNoCofinalObstacle
import RankRegular
/- 不可达闭包高度下，尺度索引不能落入任何该高度的秩段。
   这是域分离障碍的直接应用，不是新的模型构造。 -/
set_option autoImplicit false
namespace RJ.Long
universe u
variable {M : Type u} {r : Rel M} {k t δ D : M}

theorem Scale.noCofinal_separates_rank
    (s : Scale r k t δ) (z : ZFBase r)
    (hδ : RankInaccessible r δ) (rank : RankAt r δ D) :
    ¬ r k D := by
  apply s.noCofinal_separates_index z
  exact (hδ.closed z).2.2 D rank

#print axioms Scale.noCofinal_separates_rank
#check Scale.noCofinal_separates_rank
end RJ.Long
