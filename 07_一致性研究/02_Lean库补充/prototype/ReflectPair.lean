import ReflectForward
import ReflectTruth
/- 从一次扩展语言的 ZF 模型对任意标准有限测试表构造一对嵌套反射秩段。
   两次反射用同一个操作，只在较高层取一次集合图。 -/
set_option autoImplicit false
namespace RJ.Reflection
open RJ.Q Formula
variable {M : Type} {r : Rel M} {A : SetStructure M} {ρ : Val M 5}
  {D E G : M} {σ : Sentence Unit}

theorem is_graph {g : Inside r D → Inside r D} (h : Represents r D G g) :
    GraphFn r D G := by
  intro x hx
  let u : Inside r D := ⟨x,hx⟩
  exact ⟨(g u).val,(g u).property,(h u (g u)).mpr rfl,fun y hy e =>
    congrArg Subtype.val ((h u ⟨y,hy⟩).mp e).symm⟩

theorem common_graph (z : ZFExpansion A) (sd : Stable A D) (se : Stable A E)
    (de : Sub A.mem D E) :
    ∃ G, Represents A.mem D G ((A.slice D sd).j) ∧
      Represents A.mem E G ((A.slice E se).j) := by
  obtain ⟨g,hg⟩ := record_by_separation z.core z.sep (eq (.app () v1) v0) Fin.elim0 E E
  have code (B : M) (s : Stable A B) (sub : Sub A.mem B E) :
      Represents A.mem B g ((A.slice B s).j) := by
    intro x y
    exact (hg _ _).trans ⟨fun h => Subtype.ext h.2.2, fun e =>
      ⟨sub _ x.property,sub _ y.property,congrArg Subtype.val e⟩⟩
  exact ⟨g,code _ sd de,code _ se (fun _ h => h)⟩

theorem slice_eq (s : Stable A D) :
    func A.mem D (A.slice D s).j = A.slice D s := by
  unfold func Structure.slice
  congr

structure PairData (r : Rel M) (σ : Sentence Unit) (ρ : Val M 5) : Prop where
  lower : RankAt r (ρ 0) (ρ 1) ∧ LimitHeight r (ρ 0)
  upper : RankAt r (ρ 2) (ρ 3) ∧ LimitHeight r (ρ 2)
  nested : r (ρ 1) (ρ 3)
  inf : ∃ w, r w (ρ 1) ∧ InductiveSet r w
  low : GraphFn r (ρ 1) (ρ 4)
  high : GraphFn r (ρ 3) (ρ 4)
  law : (over σ (x 3) (x 4)).holds (pureStruct r) ρ

def Checks (r : Rel M) (ρ : Val M 5) (L : List TestFormula) :=
  ∀ u ∈ L, (agreeOn (x 1) (x 3) (x 4) u.2).holds (pureStruct r) ρ

theorem realize_pair (z : ZFExpansion A) (hs : σ.holds A Fin.elim0)
    (L : List TestFormula) (a : M) :
    ∃ ρ : Val M 5, A.mem a (ρ 1) ∧ PairData A.mem σ ρ ∧ Checks A.mem ρ L := by
  obtain ⟨w,iw⟩ := z.core.infinity
  obtain ⟨p,hp⟩ := z.core.pair w a
  let J : List TestFormula := ⟨0,σ⟩ :: L
  obtain ⟨i,D,d,li,pd,sd,rd⟩ := levy z J p
  obtain ⟨j,E,b,lj,de,se,re⟩ := levy z J D
  have sub := b.trans D de
  obtain ⟨G,cd,ce⟩ := common_graph z sd se sub
  let η : Val M 5 := push i (push D (push j (push E (push G Fin.elim0))))
  have law : (over σ (x 3) (x 4)).holds (pureStruct A.mem) η := by
    apply (ce.over_iff σ (x 3) (x 4) η rfl rfl Fin.elim0).mpr
    rw [slice_eq]
    apply (re.correct ⟨0,σ⟩ (by simp [J]) Fin.elim0).mpr
    have eq : (Subtype.val : Inside A.mem E → M) ∘ Fin.elim0 = (Fin.elim0 : Val M 0) :=
      funext fun i => Fin.elim0 i
    rw [eq]
    exact hs
  refine ⟨η,d.trans p pd a ((hp a).mpr (.inr rfl)),
    ⟨⟨d,li⟩,⟨b,lj⟩,de,⟨w,d.trans p pd w ((hp w).mpr (.inl rfl)),iw⟩,
      is_graph cd,is_graph ce,law⟩,?_⟩
  intro u hu
  apply (holds_agreeOn cd ce sub u.2 (x 1) (x 3) (x 4) η rfl rfl rfl).mpr
  intro τ
  rw [slice_eq,slice_eq]
  have hj : u ∈ J := List.mem_cons_of_mem _ hu
  exact (re.correct u hj (inclusion sub ∘ τ)).trans (rd.correct u hj τ).symm

#print axioms common_graph
#print axioms slice_eq
#print axioms realize_pair
#check realize_pair
end RJ.Reflection
