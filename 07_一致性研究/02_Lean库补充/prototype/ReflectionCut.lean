import RankModel
import TupleCollection
import JCompact
/- 含函数语言下，低层是高层的初等末端子结构且被一个高层集合覆盖时，
   高层集合为低层所有见证提供共同界。将存在界反射回来得收集和替代。 -/
set_option autoImplicit false
namespace RJ.Reflection
open RJ.Q Formula
universe u
variable {M N : Type u} {A : SetStructure M} {B : SetStructure N}
  {e : M → N} {n : Nat}

structure Extension (A : SetStructure M) (B : SetStructure N) (e : M → N) : Prop where
  agree : ∀ {m} (p : Formula Unit m) (ρ : Val M m),
    p.holds B (e ∘ ρ) ↔ p.holds A ρ
  initial : ∀ a x, B.mem x (e a) → ∃ y, A.mem y a ∧ e y = x
  bounded : ∃ C, ∀ x, B.mem (e x) C

def bound (p : Formula Unit (n+2)) : Formula Unit (n+1) :=
  ex (all (imp (mem v0 v2) (ex (conj (mem v0 v2)
    (p.subst id (push v0 (push v1 (pars n 4))))))))

theorem holds_bound (p : Formula Unit (n+2)) (ρ : Val M n) (a : M) :
    (bound p).holds A (push a ρ) ↔
    ∃ b, ∀ x, A.mem x a → ∃ y, A.mem y b ∧ p.holds A (push y (push x ρ)) := by
  simp only [bound,holds,holds_plug,val_push]
  rfl

theorem Extension.collect (h : Extension A B e) (p : Formula Unit (n+2))
    (ρ : Val M n) (a : M)
    (tot : ∀ x, A.mem x a → ∃ y, p.holds A (push y (push x ρ))) :
    ∃ b, ∀ x, A.mem x a → ∃ y, A.mem y b ∧ p.holds A (push y (push x ρ)) := by
  apply (holds_bound p ρ a).mp
  apply (h.agree _ _).mp
  rw [push_map, holds_bound]
  obtain ⟨C,cover⟩ := h.bounded
  refine ⟨C,?_⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := h.initial a x hx
  obtain ⟨y,hy⟩ := tot z hz
  have im := (h.agree p _).mpr hy
  rw [push_map,push_map] at im
  exact ⟨e y,cover y,im⟩

def rangePred (p : Formula Unit (n+2)) : Formula Unit (n+2) :=
  ex (conj (mem v0 v2) (p.subst id (push v1 (push v0 (pars n 3)))))

theorem holds_rangePred (p : Formula Unit (n+2)) (ρ : Val M n) (a y : M) :
    (rangePred p).holds A (push y (push a ρ)) ↔
      ∃ x, A.mem x a ∧ p.holds A (push y (push x ρ)) := by
  simp only [rangePred,holds,holds_plug,val_push]
  rfl

theorem Extension.replacement (h : Extension A B e) (s : Separation A) :
    Replacement A := by
  intro n p ρ a fn
  obtain ⟨b,c⟩ := h.collect p ρ a (by
    intro x hx
    obtain ⟨y,hy,_⟩ := fn x hx
    exact ⟨y,hy⟩)
  obtain ⟨d,hd⟩ := s (rangePred p) (push a ρ) b
  refine ⟨d,?_⟩
  intro y
  simp only [hd,holds_rangePred]
  refine and_iff_right_of_imp ?_
  rintro ⟨x,hx,hy⟩
  obtain ⟨z,hz,uz⟩ := fn x hx
  obtain ⟨v,hv,pv⟩ := c x hx
  exact ((uz v pv).trans (uz y hy).symm) ▸ hv

#print axioms holds_bound
#print axioms Extension.collect
#print axioms Extension.replacement
#check Extension.replacement
end RJ.Reflection
