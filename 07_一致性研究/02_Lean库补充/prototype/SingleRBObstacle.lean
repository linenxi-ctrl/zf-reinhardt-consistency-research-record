import BerkeleyHeight
/- 区分一个 RB 的量词所给的图和同一秩域上任意给定的图。
   当高图角色确实由同一个基数 b 的量词实例担任，临界点必须严格低于 b。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {a b κ D G p : M}

def RBInstance (r : Rel M) (b a κ D G p : M) :=
  r a b ∧ Ord r κ ∧ (b = κ ∨ r b κ) ∧ RankAt r κ D ∧
    r a p ∧ r p b ∧ SelfGraph r D G p

theorem RankBerkeley.instance_at (rb : RankBerkeley r b)
    (ha : r a b) (o : Ord r κ) (le : b = κ ∨ r b κ) (rank : RankAt r κ D) :
    ∃ p G, RBInstance r b a κ D G p := by
  obtain ⟨p,G,hp,pb,sg⟩ := rb.2 a κ ha o le D rank
  exact ⟨p,G,ha,o,le,rank,hp,pb,sg⟩

theorem RBInstance.no_second_at_crit (h : RBInstance r b a κ D G p) (c : Core r)
    {a' B H q : M} : ¬ RBInstance r b a' p B H q := by
  intro k
  have pb := h.2.2.2.2.2.1
  rcases k.2.2.1 with eq | bp
  · exact c.irrefl p (eq ▸ pb)
  · exact c.irrefl p (k.2.1.1 b bp p pb)

theorem RankBerkeley.with_upper_closure (rb : RankBerkeley r b)
    (z : ZFBase r) (lt : r b κ) (closed : ClosedHeight r κ) :
    ∃ (B : M) (g : Inside r B → Inside r B), ModelOfZFJ (func r B g) := by
  obtain ⟨B,_,_,g,_,h,_,_⟩ := rb.interpret z lt closed
  exact ⟨B,g,h.2.2.2⟩

#print axioms RankBerkeley.instance_at
#print axioms RBInstance.no_second_at_crit
#print axioms RankBerkeley.with_upper_closure
end RJ
