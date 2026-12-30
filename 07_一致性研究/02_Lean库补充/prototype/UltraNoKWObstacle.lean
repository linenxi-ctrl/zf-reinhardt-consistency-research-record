import DualWagner
import ExactSequences
/- 超滤子闭包与 KW 的最小逻辑分离。
   这里不声称该有限关系是 ZF 模型。它只证明 Double 的形状本身
   不足以推出 DualKW，因而去掉 KW 必须新增任意集合的覆盖假设。 -/
set_option autoImplicit false
namespace RJ.Inner
open RJ
universe u
variable {M : Type u} {r : Rel M} {H : M → Prop}

def tinyRel : Rel (Fin 2) := fun x y => x = 0 ∧ y = 1

theorem tiny_double : Double tinyRel (fun _ => True) := by
  intro i oi A hA
  trivial

theorem tiny_seqClosed : SeqClosed tinyRel (fun _ => True) := by
  intro k ok t ft hvals
  trivial

theorem tiny_allFilters : AllFilters tinyRel (fun _ => True) := by
  intro i oi U hu
  trivial

theorem tiny_bundles : Bundles tinyRel (fun _ => True) := by
  intro i oi k ok t ft hvals
  trivial

theorem tiny_not_dualKW : ¬ DualKW tinyRel := by
  intro h
  have hmem : tinyRel (0 : Fin 2) 1 := by simp [tinyRel]
  obtain ⟨i, P, g, oi, hP, ho⟩ := h (1 : Fin 2) ⟨0, hmem⟩
  have hrange := ho.2.1 (0 : Fin 2)
  have hex : ∃ x, tinyRel x P ∧ Entry tinyRel g x 0 := (hrange.mp hmem)
  obtain ⟨x, hx, ⟨p, hpg, hkp⟩⟩ := hex
  have hpg' : p = 0 ∧ g = 1 := by simpa [tinyRel] using hpg
  obtain ⟨hp0, hg1⟩ := hpg'
  obtain ⟨s, d, hs, hd, hp⟩ := hkp
  have hsp : tinyRel s p := (hp s).mpr (.inl rfl)
  simp [tinyRel, hp0] at hsp

theorem double_does_not_imply_dualKW :
    ¬ (∀ (M : Type) (r : Rel M) (H : M → Prop),
      Double r H → DualKW r) := by
  intro h
  exact tiny_not_dualKW (h (Fin 2) tinyRel (fun _ => True) tiny_double)

theorem ultra_closures_do_not_imply_dualKW :
    ¬ (∀ (M : Type) (r : Rel M) (H : M → Prop),
      (Double r H ∧ SeqClosed r H ∧ AllFilters r H ∧ Bundles r H) →
        DualKW r) := by
  intro h
  apply tiny_not_dualKW
  exact h (Fin 2) tinyRel (fun _ => True)
    ⟨tiny_double, tiny_seqClosed, tiny_allFilters, tiny_bundles⟩

theorem double_exhaust_of_subsets
    (h : Double r H) (d : Down r H) (z : ZFBase r)
    (m : ZFBase (relation r H)) (s : Subsets r H) : ∀ x, H x := by
  exact d.exhaust s h.all_ord z m

#print axioms tiny_double
#print axioms tiny_seqClosed
#print axioms tiny_allFilters
#print axioms tiny_bundles
#print axioms tiny_not_dualKW
#print axioms double_does_not_imply_dualKW
#print axioms ultra_closures_do_not_imply_dualKW
#print axioms double_exhaust_of_subsets
#check tiny_not_dualKW
#check double_does_not_imply_dualKW
#check ultra_closures_do_not_imply_dualKW
#check double_exhaust_of_subsets
end RJ.Inner
