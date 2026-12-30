import NormalValue
/- 由所有合格层的唯一常值定义同一个总函数，排除恒等。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {U j : M → M} {D E x y : M}

def Gives (r : Rel M) (U : M → M) (x y : M) :=
  ∃ D, r x D ∧ Good r D (U D) ∧ LocalValue r D (U D) x y

def Reconstruct (r : Rel M) (U j : M → M) :=
  ∀ D, Good r D (U D) → ∀ x, r x D → LocalValue r D (U D) x (j x)

namespace Q
open Formula
/- 栈顶放输出，第二位放输入。 -/
def gives : Formula Unit 2 :=
  ex (conj (mem v2 v0) (conj (good v0 (.app () v0))
    (large (.app () v0) (liftValue v1 v0 v3 v2))))

theorem holds_gives (A : SetStructure M) (x y : M) :
    gives.holds A (push y (push x Fin.elim0)) ↔ Gives A.mem A.j x y := by
  simp only [gives,holds,holds_good,holds_large,holds_liftValue]
  rfl
end Q

theorem Coherent.value (c : Coherent r U) (z : ZFBase r) (x : M) :
    ∃ y, Gives r U x y := by
  obtain ⟨D,hx,g⟩ := c.cofinal x
  obtain ⟨y,hy⟩ := g.value z (c.measure D) hx
  exact ⟨y,D,hx,g,hy⟩

theorem Gives.unique {v : M} (p : Gives r U x y) (q : Gives r U x v)
    (c : Coherent r U) (z : ZFBase r) : y = v := by
  obtain ⟨D,hx,g,h⟩ := p
  obtain ⟨E,_,k,l⟩ := q
  obtain ⟨F,b,df,ef⟩ := c.common z D E
  obtain ⟨u,w⟩ := b.value z (c.measure F) (df x hx)
  exact (h.project w z (c.measure F) (c.project D F df) g.trans).trans
    (l.project w z (c.measure F) (c.project E F ef) k.trans).symm

theorem Coherent.function (c : Coherent r U) (z : ZFBase r) :
    ∃ j, Reconstruct r U j := by
  let J := fun x => Classical.choose (c.value z x)
  refine ⟨J,?_⟩
  intro D g x hx
  obtain ⟨y,h⟩ := g.value z (c.measure D) hx
  have hy : Gives r U x y := ⟨D,hx,g,h⟩
  have e : y = J x := hy.unique (Classical.choose_spec (c.value z x)) c z
  exact e ▸ h

theorem Reconstruct.graph (h : Reconstruct r U j) (c : Coherent r U) (z : ZFBase r)
    (x y : M) : Gives r U x y ↔ j x = y := by
  obtain ⟨D,hx,g⟩ := c.cofinal x
  have hj : Gives r U x (j x) := ⟨D,hx,g,h D g x hx⟩
  exact ⟨fun p => hj.unique p c z,fun e => e ▸ hj⟩

theorem Reconstruct.closed (h : Reconstruct r U j) (c : Coherent r U)
    (g : Good r D (U D)) (hx : r x D) : r (j x) D :=
  (h D g x hx).member (c.measure D)

theorem Reconstruct.moved (h : Reconstruct r U j) (c : Coherent r U) (z : ZFBase r) :
    ∃ x, j x ≠ x := by
  apply Classical.byContradiction
  intro no
  obtain ⟨X,p⟩ := c.properLevel
  obtain ⟨D,xd,g⟩ := c.cofinal X
  have sub := g.trans X xd
  have big := g.principal_of_fixed z (c.measure D) (by
    intro x hx
    have eq : j x = x := Classical.byContradiction (fun ne => no ⟨x,ne⟩)
    have val := h D g x hx
    rw [eq] at val
    exact val)
  obtain ⟨K,rfl,H,meet,ne⟩ := big.compatible (c.measure D) (p.pull (c.project X D sub))
  exact ne (z.core.ext H X (fun x => (meet x).trans ⟨And.right,fun hx => ⟨sub x hx,hx⟩⟩))

#print axioms Q.holds_gives
#print axioms Coherent.value
#print axioms Gives.unique
#print axioms Coherent.function
#print axioms Reconstruct.graph
#print axioms Reconstruct.moved
end RJ.UF

