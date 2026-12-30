import BerkeleyConsistency
/- 按来源内部序数递归。用于由正则性排除小集合的共尾映射，也允许在含 j 的目标中收集轨道。
   递推条件只读取先前的图条目，不读取图的额外部分。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {F : Type} {n : Nat} {A : Structure F M}
  {r : Rel M} {P : M → M → M → Prop} {k i t u : M}

def AgreeOn (r : Rel M) (i t u : M) :=
  ∀ j, r j i → ∀ w, Entry r t j w ↔ Entry r u j w
def Walk (r : Rel M) (P : M → M → M → Prop) (i t : M) :=
  SingleOn r t i ∧ ∀ j, r j i → ∃ y, Entry r t j y ∧ P t j y
def RecValue (r : Rel M) (P : M → M → M → Prop) (i y : M) :=
  ∃ t, Walk r P i t ∧ P t i y

structure RecursiveRule (r : Rel M) (k : M) (P : M → M → M → Prop) : Prop where
  congr : ∀ i, r i k → ∀ t u, AgreeOn r i t u → ∀ y, P t i y ↔ P u i y
  uniq : ∀ i, r i k → ∀ t y z, P t i y → P t i z → y = z
  total : ∀ i, r i k → ∀ t, Walk r P i t → ∃ y, P t i y

namespace Q
open Formula
def recValue (p : Formula F (n+3)) : Formula F (n+2) :=
  ex (conj (conj (singleOn v0 v2)
        (all (imp (mem v0 v3) (ex (conj (entry v2 v1 v0)
          (p.subst id (push v0 (push v1 (push v2 (pars n 5))))))))))
      (p.subst id (push v1 (push v2 (push v0 (pars n 3))))))

theorem holds_recValue (p : Formula F (n+3)) (ρ : Val M n)
    (spec : ∀ t i y, p.holds A (push y (push i (push t ρ))) ↔ P t i y)
    (i y : M) :
    (recValue p).holds A (push y (push i ρ)) ↔ RecValue A.mem P i y := by
  simp only [recValue,holds,holds_singleOn,holds_entry,holds_plug,val_push]
  change (∃ t, (SingleOn A.mem t i ∧ ∀ j, A.mem j i →
    ∃ w, Entry A.mem t j w ∧ p.holds A (push w (push j (push t ρ)))) ∧
      p.holds A (push y (push i (push t ρ)))) ↔ _
  simp only [spec]
  rfl
end Q

theorem Walk.lower (h : Walk r P i t) {j : M} (sub : Sub r j i) : Walk r P j t :=
  ⟨fun x hx => h.1 x (sub x hx),fun x hx => h.2 x (sub x hx)⟩

theorem Walk.agree (c : Core A.mem) (sep : Separation A)
    (rule : RecursiveRule A.mem k P) (hi : A.mem i k) (o : Ord A.mem k)
    (a : Walk A.mem P i t) (b : Walk A.mem P i u) : AgreeOn A.mem i t u := by
  let q : Formula F 3 := .all (.iff (Q.entry Q.v2 Q.v1 Q.v0) (Q.entry Q.v3 Q.v1 Q.v0))
  unfold AgreeOn
  refine internal_induction c sep (o.2 i hi) q (push t (push u Fin.elim0)) ?_ ?_
  · intro j
    simp only [q,Formula.holds,Q.holds_entry]
    rfl
  · intro j hj ih w
    obtain ⟨y,hy,py⟩ := a.2 j hj
    obtain ⟨z,hz,pz⟩ := b.2 j hj
    have jk := o.1 i hi j hj
    have eq := rule.uniq j jk t y z py ((rule.congr j jk t u ih z).mpr pz)
    subst z
    exact ⟨fun h => (a.1 j hj y w hy h) ▸ hz, fun h => (b.1 j hj y w hz h) ▸ hy⟩

theorem RecursiveRule.unique (rule : RecursiveRule A.mem k P) (c : Core A.mem)
    (sep : Separation A) (o : Ord A.mem k) (hi : A.mem i k) {x y : M}
    (a : RecValue A.mem P i x) (b : RecValue A.mem P i y) : x = y := by
  obtain ⟨t,ht,hx⟩ := a
  obtain ⟨u,hu,hy⟩ := b
  exact rule.uniq i hi t x y hx ((rule.congr i hi t u
    (Walk.agree c sep rule hi o ht hu) y).mpr hy)

theorem collect_function (c : Core A.mem) (sep : Separation A) (rep : Replacement A)
    {R : Rel M} (p : Formula F (n+2)) (ρ : Val M n)
    (spec : ∀ x y, p.holds A (push y (push x ρ)) ↔ R x y)
    (a : M) (fn : Functional A.mem a R) :
    ∃ t, ∀ x y, Entry A.mem t x y ↔ A.mem x a ∧ R x y := by
  obtain ⟨b,hb⟩ := rep p ρ a (by
    intro x hx
    obtain ⟨y,hy,uniq⟩ := fn x hx
    exact ⟨y,(spec x y).mpr hy,fun w hw => uniq w ((spec x w).mp hw)⟩)
  obtain ⟨t,ht⟩ := record_by_separation c sep p ρ a b
  refine ⟨t,?_⟩
  intro x y
  exact (ht x y).trans ⟨fun ⟨hx,_,q⟩ => ⟨hx,(spec x y).mp q⟩,fun ⟨hx,h⟩ =>
    ⟨hx,(hb y).mpr ⟨x,hx,(spec x y).mpr h⟩,(spec x y).mpr h⟩⟩

#print axioms Q.holds_recValue
#print axioms Walk.agree
#print axioms RecursiveRule.unique
#print axioms collect_function
end RJ
