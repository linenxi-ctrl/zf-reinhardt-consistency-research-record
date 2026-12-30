import RankBerkeley
import RankModel
import ReflectPair
/- 直接使用标准公式级的局部初等性，不要求 SelfGraph 的内部公式码见证。
   该模块把标准 rank Berkeley 图到秩段目标模型的数学步骤单独隔离出来。
   来源理论到这一语义接口的句法对齐仍是独立任务。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {δ D t G κ : M}

def StandardSelfGraph (r : Rel M) (D G κ : M) : Prop :=
  ∃ g : Inside r D → Inside r D,
    Represents r D G g ∧
    Elementary (insideRel r D) g ∧
    GraphCritical r D G κ

theorem SelfGraph.to_standardSelfGraph (s : SelfGraph r D G κ) (c : Core r) :
    StandardSelfGraph r D G κ := by
  obtain ⟨g,cod,eg,_,_,_⟩ := s.decode c
  exact ⟨g,cod,eg,s.2.1⟩

theorem StandardSelfGraph.critical_witness (s : StandardSelfGraph r D G κ)
    :
    ∃ g : Inside r D → Inside r D,
      Represents r D G g ∧ Elementary (insideRel r D) g ∧
      CriticalWitness (insideRel r D) g := by
  obtain ⟨g,cod,eg,gc⟩ := s
  let k : Inside r D := ⟨κ,gc.1⟩
  have ord : Ord (insideRel r D) k := Ord.down gc.2.1
  have fix : FixesBelow (insideRel r D) g k := by
    intro x hx
    exact (cod x x).mp (gc.2.2.1 x.val hx)
  have up : insideRel r D k (g k) := by
    obtain ⟨y,hy,ey,ky⟩ := gc.2.2.2
    have eq : g k = ⟨y,hy⟩ := (cod k ⟨y,hy⟩).mp ey
    change r k.val (g k).val
    rw [eq]
    exact ky
  exact ⟨g,cod,eg,⟨k,ord,fix,up⟩⟩

theorem Tower.standard_model (s : Tower r t δ D) (lim : LimitHeight r δ)
    (c : Core r) (sep : Separation (pureStruct r))
    (inf : ∃ z, r z D ∧ InductiveSet r z) (bound : NoCofinal r D δ)
    (sg : StandardSelfGraph r D G κ) :
    ∃ g : Inside r D → Inside r D,
      Represents r D G g ∧ Elementary (insideRel r D) g ∧
      ModelOfZFJ (func r D g) := by
  obtain ⟨g,cod,eg,cp⟩ := StandardSelfGraph.critical_witness sg
  have m := s.rank_model lim c sep inf bound cod eg cp
  exact ⟨g,cod,eg,m.2.2.2⟩

theorem Tower.standard_model_of_selfGraph (s : Tower r t δ D) (lim : LimitHeight r δ)
    (c : Core r) (sep : Separation (pureStruct r))
    (inf : ∃ z, r z D ∧ InductiveSet r z) (bound : NoCofinal r D δ)
    (sg : SelfGraph r D G κ) :
    ∃ g : Inside r D → Inside r D,
      Represents r D G g ∧ Elementary (insideRel r D) g ∧
      ModelOfZFJ (func r D g) := by
  exact s.standard_model lim c sep inf bound (sg.to_standardSelfGraph c)

#print axioms StandardSelfGraph.critical_witness
#print axioms SelfGraph.to_standardSelfGraph
#print axioms Tower.standard_model
#print axioms Tower.standard_model_of_selfGraph
#check StandardSelfGraph
#check Tower.standard_model
end RJ
