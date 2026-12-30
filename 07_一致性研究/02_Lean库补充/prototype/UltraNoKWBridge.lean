import UltraSource
import UltraNoKWObstacle
/-
  把 Subsets 这一最小全域覆盖条件显式接到 Weak 模型。
  该文件不证明超滤子闭包能够产生 Subsets，只隔离去掉 KW 后的
  最早可用模型解释接口。
-/
set_option autoImplicit false
namespace RJ.Inner
open RJ.Q Formula
universe u
variable {M : Type u} {A : SetStructure M}

theorem Weak.exhaust_of_subsets
    (h : Weak A) (s : Subsets A.mem (Hull A)) : ∀ x, Hull A x := by
  exact double_exhaust_of_subsets h.double h.down h.zf.base
    (IntoElem.base h.elem h.zf.base) s

theorem Weak.model_of_subsets
    (h : Weak A) (s : Subsets A.mem (Hull A)) : ModelOfZFJ A := by
  have full : ∀ x, Hull A x := h.exhaust_of_subsets s
  have e : Elementary A.mem A.j := (elementary_iff h.lands full).mp h.elem
  obtain ⟨k,c⟩ := (critical_iff h.zf.core e).mp h.crit
  exact ⟨⟨k⟩,h.zf.core,h.zf.sep,h.zf.rep,e,⟨k,c.moved⟩,⟨k,c⟩⟩

theorem S_ultra_to_target_of_subsets
    (m : A.models S_ultra) (s : Subsets A.mem (Hull A)) : ModelOfZFJ A := by
  have weak : A.models S_weak := bundle_weak (ultra_bundle m)
  exact (models_weak _).mp weak |>.model_of_subsets s

#print axioms Weak.exhaust_of_subsets
#print axioms Weak.model_of_subsets
#print axioms S_ultra_to_target_of_subsets
#check Weak.exhaust_of_subsets
#check Weak.model_of_subsets
#check S_ultra_to_target_of_subsets
end RJ.Inner
