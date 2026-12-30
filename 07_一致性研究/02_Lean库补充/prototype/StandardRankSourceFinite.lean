import StandardRankFinite
import ReflectPair
/- 将反射来源的同一张图与有限测试列表接入标准公式级初等性。
   该模块只证明有限列表保持，不把来源句子升级成完整 ZF(j) 模型。 -/
set_option autoImplicit false
namespace RJ.Reflection
open RJ.Q Formula
variable {M : Type} {A : SetStructure M}

 theorem finite_standard_elementary
    (z : ZFExpansion A) (L : List PureTestFormula)
    (hs : (finiteElemSentence L).holds A Fin.elim0) (a : M) :
    ∃ (ρ : Val M 5) (f : Inside A.mem (ρ 1) → Inside A.mem (ρ 1))
      (h : Inside A.mem (ρ 3) → Inside A.mem (ρ 3)),
      A.mem a (ρ 1) ∧
      Represents A.mem (ρ 1) (ρ 4) f ∧
      Represents A.mem (ρ 3) (ρ 4) h ∧
      ∀ u ∈ L, ∀ η : Val (Inside A.mem (ρ 1)) u.1,
        u.2.holds (pureStruct (insideRel A.mem (ρ 1))) (f ∘ η) ↔
          u.2.holds (pureStruct (insideRel A.mem (ρ 1))) η := by
  let L' : List TestFormula :=
    L.map (fun u : PureTestFormula => (⟨u.1, liftPure u.2⟩ : TestFormula))
  obtain ⟨ρ,ad,pd,ch⟩ :=
    realize_pair z hs L' a
  obtain ⟨f,cf⟩ := pd.low.function
  obtain ⟨h,ce⟩ := pd.high.function
  have de : Sub A.mem (ρ 1) (ρ 3) := pd.upper.1.trans _ pd.nested
  refine ⟨ρ,f,h,ad,cf,ce,?_⟩
  intro u hu η
  apply finite_elementary_of_pair (L := L)
    (ρ := ρ) (f := f) (h := h)
    ?_ ?_ cf ce de u hu η
  · exact pd
  · exact ch

#print axioms finite_standard_elementary
#check finite_standard_elementary
end RJ.Reflection


