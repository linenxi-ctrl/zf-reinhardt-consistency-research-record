import ScaleBound
/- 反射尺度与低段 NoCofinal 的明确冲突。
   该障碍防止把同一尺度的索引直接放入要求无共尾的目标域。 -/
set_option autoImplicit false
namespace RJ.Long
universe u
variable {M : Type u} {r : Rel M} {k t δ D : M}

theorem Scale.noCofinal_obstacle
    (s : Scale r k t δ) (z : ZFBase r) (mem : r k D) :
    ¬ NoCofinal r D δ := by
  intro bound
  apply s.cannot_cover_index z
  intro g hg
  exact bound k mem g hg

theorem Scale.noCofinal_separates_index
    (s : Scale r k t δ) (z : ZFBase r) (bound : NoCofinal r D δ) :
    ¬ r k D := by
  intro mem
  exact (s.noCofinal_obstacle z mem) bound

#print axioms Scale.noCofinal_obstacle
#print axioms Scale.noCofinal_separates_index
#check Scale.noCofinal_obstacle
#check Scale.noCofinal_separates_index
end RJ.Long
