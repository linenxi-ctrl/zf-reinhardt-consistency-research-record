import FixedImage
import Relativize
/- 外层只调用分离。图的输出可遍历 B，未给出属于 B 的输出界。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {F : Type} {n : Nat} {B : M} {A : Structure F M} {h : M → M}
namespace Q
open Formula

abbrev v4 : Term F (n+5) := .var ⟨4, by omega⟩
def relSep (p : Formula F (n+1)) : Formula F (n+2) :=
  p.relativize v1 (push v0 (pars n 2))

/- 栈为 p₀、a、B、参数。内层栈为 y、x、p₀、a、B、参数。 -/
def graph (p : Formula F (n+2)) : Formula F (n+3) :=
  ex (ex (conj (mem v1 v3) (conj (mem v0 v4) (conj (kpair v2 v1 v0)
    (p.relativize v4 (push v0 (push v1 (pars n 5))))))))

def rangePred : Formula F 3 := ex (conj (mem v0 v2) (entry v3 v0 v1))

theorem holds_rangePred (A : Structure F M) (g a y : M) :
    rangePred.holds A (push y (push a (push g Fin.elim0))) ↔
      ∃ x, A.mem x a ∧ Entry A.mem g x y := by
  simp only [rangePred, holds, holds_entry]
  rfl

theorem holds_graph (A : Structure F M) (s : Stable A B) (tr : Trans A.mem B)
    (p : Formula F (n+2)) (ρ : Val (Inside A.mem B) n) (a : Inside A.mem B) (z : M) :
    (graph p).holds A (push z (push a.val (push B (Subtype.val ∘ ρ)))) ↔
      ∃ x y : Inside A.mem B, A.mem x.val a.val ∧ KPair A.mem z x.val y.val ∧
        p.holds (A.slice B s) (push y (push x ρ)) := by
  have rel (x y : Inside A.mem B) :=
    Formula.holds_relativize A s p v4 (push v0 (push v1 (pars n 5)))
      (push y.val (push x.val (push z (push a.val (push B (Subtype.val ∘ ρ))))))
      (push y (push x ρ)) rfl (by
        intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => cases i using Fin.cases <;> rfl)
  simp only [graph, holds, holds_kpair]
  constructor
  · rintro ⟨x,y,hx,hy,hz,hp⟩
    let u : Inside A.mem B := ⟨x,tr a.val a.property x hx⟩
    let v : Inside A.mem B := ⟨y,hy⟩
    exact ⟨u,v,hx,hz,(rel u v).mp hp⟩
  · rintro ⟨x,y,hx,hz,hp⟩
    exact ⟨x.val,y.val,hx,y.property,hz,(rel x y).mpr hp⟩
end Q

theorem Cut.separation (K : Cut A.mem h B) (c : Core A.mem)
    (eh : Elementary A.mem h) (sep : Separation A) (s : Stable A B) :
    Separation (A.slice B s) := by
  intro n p ρ a
  obtain ⟨b,hb⟩ := sep (Q.relSep p) (push B (Subtype.val ∘ ρ)) a.val
  have sm : Sub A.mem b a.val := fun x hx => ((hb x).mp hx).1
  refine ⟨⟨b,K.closed_subsets c eh a.property sm⟩, ?_⟩
  intro x
  have rel := Formula.holds_relativize A s p Q.v1 (push Q.v0 (Q.pars n 2))
    (push x.val (push B (Subtype.val ∘ ρ))) (push x ρ) rfl (by
      intro i
      cases i using Fin.cases <;> rfl)
  exact (hb x.val).trans (and_congr_right fun _ => rel)

theorem graph_by_separation (c : Core A.mem) (sep : Separation A) (s : Stable A B)
    (tr : Trans A.mem B) (p : Formula F (n+2)) (ρ : Val (Inside A.mem B) n)
    (a : Inside A.mem B) :
    ∃ g, ∀ x y, Entry A.mem g x y ↔
      ∃ u v : Inside A.mem B, x = u.val ∧ y = v.val ∧ A.mem u.val a.val ∧
        p.holds (A.slice B s) (push v (push u ρ)) := by
  obtain ⟨P,hP⟩ := c.power B
  obtain ⟨PP,hPP⟩ := c.power P
  obtain ⟨g,hg⟩ := sep (Q.graph p) (push a.val (push B (Subtype.val ∘ ρ))) PP
  refine ⟨g, ?_⟩
  intro x y
  constructor
  · rintro ⟨z,hz,hxy⟩
    obtain ⟨u,v,hu,huv,hp⟩ :=
      (Q.holds_graph A s tr p ρ a z).mp (((hg z).mp hz).2)
    exact ⟨u,v,(hxy.decode huv).1,(hxy.decode huv).2,hu,hp⟩
  · rintro ⟨u,v,rfl,rfl,hu,hp⟩
    obtain ⟨z,hz⟩ := c.kpair u.val v.val
    exact ⟨z,(hg z).mpr ⟨hz.bounded u.property v.property hP hPP,
      (Q.holds_graph A s tr p ρ a z).mpr ⟨u,v,hu,hz,hp⟩⟩,hz⟩

theorem range_by_separation (sep : Separation A) (g a B : M)
    (sm : ∀ x y, A.mem x a → Entry A.mem g x y → A.mem y B) :
    ∃ b, Sub A.mem b B ∧ RangeOn A.mem g a b := by
  obtain ⟨b,hb⟩ := sep Q.rangePred (push a (push g Fin.elim0)) B
  refine ⟨b,fun y hy => ((hb y).mp hy).1, ?_⟩
  intro y
  simp only [hb, Q.holds_rangePred]
  exact ⟨And.right,fun ⟨x,hx,hxy⟩ => ⟨sm x y hx hxy, x, hx, hxy⟩⟩

theorem Cut.replacement (K : Cut A.mem h B) (c : Core A.mem)
    (eh : Elementary A.mem h) (sep : Separation A) (s : Stable A B) :
    Replacement (A.slice B s) := by
  intro n p ρ a funp
  obtain ⟨g,hg⟩ := graph_by_separation c sep s K.trans p ρ a
  have total : ∀ x, A.mem x a.val → ∃ y, Entry A.mem g x y := by
    intro x hx
    let u : Inside A.mem B := ⟨x, K.trans a.val a.property x hx⟩
    obtain ⟨v,hv,_⟩ := funp u hx
    exact ⟨v.val, (hg x v.val).mpr ⟨u,v,rfl,rfl,hx,hv⟩⟩
  have single : SingleOn A.mem g a.val := by
    intro x _ y z hy hz
    obtain ⟨u,v,rfl,rfl,hu,hp⟩ := (hg x y).mp hy
    obtain ⟨u',w,he,rfl,_,hq⟩ := (hg u.val z).mp hz
    have eq : u = u' := Subtype.ext he
    subst u'
    obtain ⟨t,_,unique⟩ := funp u hu
    exact congrArg Subtype.val ((unique v hp).trans (unique w hq).symm)
  have small : ∀ x y, A.mem x a.val → Entry A.mem g x y → A.mem y B := by
    intro x y _ hy
    obtain ⟨_,v,_,rfl,_,_⟩ := (hg x y).mp hy
    exact v.property
  obtain ⟨b,sb,ran⟩ := range_by_separation sep g a.val B small
  have hb := K.range_mem c eh a.property sb total single ran
  refine ⟨⟨b,hb⟩,?_⟩
  intro y
  refine (ran y.val).trans ?_
  constructor
  · rintro ⟨x,_,hy⟩
    obtain ⟨u,v,_,he,hu,hp⟩ := (hg x y.val).mp hy
    have eq : y = v := Subtype.ext he
    subst v
    exact ⟨u,hu,hp⟩
  · rintro ⟨x,hx,hp⟩
    exact ⟨x.val,hx,(hg x.val y.val).mpr ⟨x,y,rfl,rfl,hx,hp⟩⟩

#print axioms Q.holds_graph
#print axioms Cut.separation
#print axioms graph_by_separation
#print axioms range_by_separation
#print axioms Cut.replacement
end RJ
