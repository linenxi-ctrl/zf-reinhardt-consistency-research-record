import OrdinalFacts
/- 独立于高嵌入的无共尾函数路线。先用基础和分离得到唯一最小覆盖层。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {δ D t x α β : M}

def Lives (r : Rel M) (t x α : M) := ∃ V, Entry r t α V ∧ r x V
def FirstLevel (r : Rel M) (t δ x α : M) :=
  r α δ ∧ Lives r t x α ∧ ∀ β, r β α → ¬ Lives r t x β

def ToHeight (r : Rel M) (a g δ : M) :=
  SingleOn r g a ∧ (∀ x, r x a → ∃ α, Entry r g x α ∧ r α δ)
def BoundedOn (r : Rel M) (a g δ : M) :=
  ∃ β, r β δ ∧ ∀ x, r x a → ∀ α, Entry r g x α → r α β
def NoCofinal (r : Rel M) (D δ : M) :=
  ∀ a, r a D → ∀ g, ToHeight r a g δ → BoundedOn r a g δ
def ImageClosed (r : Rel M) (D : M) :=
  ∀ a b g, r a D → Sub r b D → (∀ x, r x a → ∃ y, Entry r g x y) →
    SingleOn r g a → RangeOn r g a b → r b D

namespace Q
open Formula
variable {F : Type} {n : Nat}
def lives (t x α : Term F n) : Formula F n :=
  ex (conj (entry t.up α.up v0) (mem x.up v0))
def firstLevel (t δ x α : Term F n) : Formula F n :=
  conj (mem α δ) (conj (lives t x α)
    (all (imp (mem v0 α.up) (imp (lives t.up x.up v0) bot))))
def toHeight (a g δ : Term F n) : Formula F n :=
  conj (singleOn g a)
    (all (imp (mem v0 a.up) (ex (conj (entry g.up.up v1 v0) (mem v0 δ.up.up)))))
def boundedOn (a g δ : Term F n) : Formula F n :=
  ex (conj (mem v0 δ.up)
    (all (imp (mem v0 a.up.up)
      (all (imp (entry g.up.up.up v1 v0) (mem v0 v2))))))
def noCofinal (d δ : Term F n) : Formula F n :=
  all (imp (mem v0 d.up)
    (all (imp (toHeight v1 v0 δ.up.up) (boundedOn v1 v0 δ.up.up))))

variable (A : Structure F M) (ρ : Val M n)
@[simp] theorem holds_lives (t x α : Term F n) :
    (lives t x α).holds A ρ ↔ Lives A.mem (t.eval A ρ) (x.eval A ρ) (α.eval A ρ) := by
  simp only [lives, holds, holds_entry, Term.eval_up]
  rfl
@[simp] theorem holds_firstLevel (t δ x α : Term F n) :
    (firstLevel t δ x α).holds A ρ ↔
      FirstLevel A.mem (t.eval A ρ) (δ.eval A ρ) (x.eval A ρ) (α.eval A ρ) := by
  simp only [firstLevel, holds, holds_lives, Term.eval_up]
  rfl
@[simp] theorem holds_toHeight (a g δ : Term F n) :
    (toHeight a g δ).holds A ρ ↔
      ToHeight A.mem (a.eval A ρ) (g.eval A ρ) (δ.eval A ρ) := by
  simp only [toHeight, holds, holds_singleOn, holds_entry, Term.eval_up]
  rfl
@[simp] theorem holds_boundedOn (a g δ : Term F n) :
    (boundedOn a g δ).holds A ρ ↔
      BoundedOn A.mem (a.eval A ρ) (g.eval A ρ) (δ.eval A ρ) := by
  simp only [boundedOn, holds, holds_entry, Term.eval_up]
  rfl
@[simp] theorem holds_noCofinal (d δ : Term F n) :
    (noCofinal d δ).holds A ρ ↔ NoCofinal A.mem (d.eval A ρ) (δ.eval A ρ) := by
  simp only [noCofinal, holds, holds_toHeight, holds_boundedOn, Term.eval_up]
  rfl
end Q

theorem Ord.member {a : M} (o : Ord r δ) (ha : r a δ) : Ord r a :=
  ⟨o.2 a ha,fun z hz => o.2 z (o.1 a ha z hz)⟩

theorem Tower.lives (s : Tower r t δ D) (lim : LimitHeight r δ)
    (hx : r x D) : ∃ α, r α δ ∧ Lives r t x α := by
  obtain ⟨β,hβ,V,hv,sx⟩ := (s.2.2 x).mp hx
  obtain ⟨a,ha,ba,_⟩ := lim β β hβ hβ
  obtain ⟨W,hw,l⟩ := s.2.1.2 a ha
  exact ⟨a,ha,W,hw,(l x).mpr ⟨β,ba,V,hv,sx⟩⟩

theorem Tower.firstLevel (s : Tower r t δ D) (lim : LimitHeight r δ)
    (c : Core r) (sep : Separation (pureStruct r)) (hx : r x D) :
    ∃ α, FirstLevel r t δ x α := by
  obtain ⟨β,hβ,hxβ⟩ := s.lives lim hx
  obtain ⟨a,ha⟩ := sep (Q.lives Q.v1 Q.v2 Q.v0) (push t (push x Fin.elim0)) δ
  have mem (i : M) : r i a ↔ r i δ ∧ Lives r t x i :=
    (ha i).trans (and_congr_right fun _ =>
      Q.holds_lives (pureStruct r) (push i (push t (push x Fin.elim0))) Q.v1 Q.v2 Q.v0)
  obtain ⟨i,hi,least⟩ := c.foundation a ⟨β,(mem β).mpr ⟨hβ,hxβ⟩⟩
  obtain ⟨iδ,xv⟩ := (mem i).mp hi
  exact ⟨i,iδ,xv,fun j ji h => least j ((mem j).mpr ⟨s.1.1 i iδ j ji,h⟩) ji⟩

theorem FirstLevel.unique (f : FirstLevel r t δ x α) (g : FirstLevel r t δ x β)
    (o : Ord r δ) (c : Core r) (sep : Separation (pureStruct r)) : α = β := by
  rcases ordinal_compare c sep (o.member f.1) (o.member g.1) with e | lt | gt
  · exact e
  · exact (g.2.2 α lt f.2.1).elim
  · exact (f.2.2 β gt g.2.1).elim

theorem Tower.noCofinal_iff (s : Tower r t δ D) :
    NoCofinal r D δ ↔
      ∀ ξ, r ξ δ → ∀ V, Entry r t ξ V → ∀ a, Sub r a V →
        ∀ g, ToHeight r a g δ → BoundedOn r a g δ := by
  constructor
  · intro h ξ hξ V hv a sm
    exact h a ((s.2.2 a).mpr ⟨ξ,hξ,V,hv,sm⟩)
  · intro h a ha
    obtain ⟨ξ,hξ,V,hv,sm⟩ := (s.2.2 a).mp ha
    exact h ξ hξ V hv a sm

#print axioms Tower.firstLevel
#print axioms FirstLevel.unique
#print axioms Q.holds_noCofinal
#print axioms Tower.noCofinal_iff
end RJ
