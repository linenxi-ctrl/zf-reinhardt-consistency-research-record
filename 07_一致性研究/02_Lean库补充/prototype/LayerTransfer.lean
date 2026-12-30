import RankSample
/- 若 H 的序数截面将 b 以下的次序送到 i，则坍缩在该段恰好覆盖 V_i。
   反向包含的关键是任意内部子集可以截出。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {D H k W g b i X Y y : M}

def ExactLayer (r : Rel M) (H g b i : M) :=
  ∀ V T, RankAt r b V → RankAt r i T →
    ∀ y, r y T ↔ ∃ x, r x H ∧ r x V ∧ Entry r g x y

def AboveMatch (r : Rel M) (H g b i : M) :=
  ∀ a, r a H → r a b → ∃ j, r j i ∧ ExactLayer r H g a j

def BelowMatch (r : Rel M) (H g b i : M) :=
  ∀ j, r j i → ∃ a, r a H ∧ r a b ∧ ExactLayer r H g a j

namespace Q
open Formula
variable {F : Type} {n : Nat}
def preimage (g y u : Term F n) :=
  ex (conj (entry g.up u.up v0) (mem v0 y.up))

def exactLayer (H g b i : Term F n) :=
  all (all (imp (rankAt b.up.up v1) (imp (rankAt i.up.up v0)
    (all (iff (mem v0 v1) (ex (conj (mem v0 H.up.up.up.up)
      (conj (mem v0 v3) (entry g.up.up.up.up v0 v1)))))))))

variable (A : Structure F M) (ρ : Val M n)

@[simp] theorem holds_preimage (g y u : Term F n) :
    (preimage g y u).holds A ρ ↔ ∃ v, Entry A.mem (g.eval A ρ) (u.eval A ρ) v ∧
      A.mem v (y.eval A ρ) := by
  simp only [preimage,holds,holds_entry,Term.eval_up]
  rfl

@[simp] theorem holds_exactLayer (H g b i : Term F n) :
    (exactLayer H g b i).holds A ρ ↔
      ExactLayer A.mem (H.eval A ρ) (g.eval A ρ) (b.eval A ρ) (i.eval A ρ) := by
  simp only [exactLayer,holds,holds_entry,holds_rankAt,Term.eval_up]
  rfl
end Q

theorem Collapse.lift_subset (c : Collapse r W H g) (z : ZFBase r)
    (trace : Trace r X H)
    (cover : ∀ v, r v y → ∃ u, r u H ∧ r u X ∧ Entry r g u v) :
    ∃ x, r x H ∧ Sub r x X ∧ Entry r g x y := by
  obtain ⟨a,ha⟩ := z.sep (.conj (.mem v0 v1) (Q.preimage v2 v3 v0))
    (push X (push g (push y Fin.elim0))) H
  have spec (u : M) : r u a ↔ r u H ∧ r u X ∧ ∃ v, Entry r g u v ∧ r v y := by
    refine (ha u).trans ?_
    simp only [Formula.holds,Q.holds_preimage]
    rfl
  obtain ⟨x,xh,sx,ax⟩ := trace a (fun u h => ((spec u).mp h).1)
    (fun u h => ((spec u).mp h).2.1)
  obtain ⟨d,xd,pred⟩ := c.total x xh
  have eq : d = y := by
    apply z.core.ext
    intro v
    rw [pred v]
    constructor
    · rintro ⟨u,uh,ux,uv⟩
      obtain ⟨w,uw,wy⟩ := ((spec u).mp ((ax u).mpr ⟨ux,uh⟩)).2.2
      exact (c.single u uh w v uw uv) ▸ wy
    · intro vy
      obtain ⟨u,uh,us,uv⟩ := cover v vy
      have ua := (spec u).mpr ⟨uh,us,v,uv,vy⟩
      exact ⟨u,uh,((ax u).mp ua).1,uv⟩
  exact ⟨x,xh,sx,eq ▸ xd⟩

theorem Sample.layer (s : Sample r k D H) (c : Collapse r W H g) (z : ZFBase r)
    (bk : Sub r b k) (forward : AboveMatch r H g b i) (back : BelowMatch r H g b i) :
    ExactLayer r H g b i := by
  intro V T bv it y
  constructor
  · intro yt
    obtain ⟨j,ji,Y,hY,sy⟩ := (it.mem_iff z y).mp yt
    obtain ⟨a,ah,ab,ih⟩ := back j ji
    obtain ⟨X,hX⟩ := z.hierarchy (bv.ord.member ab)
    have trace := s.trace X (s.levels a ah (bk a ab) X hX)
    have cover (v : M) (vy : r v y) := (ih X Y hX hY v).mp (sy v vy)
    obtain ⟨x,xh,sx,xy⟩ := c.lift_subset z trace cover
    exact ⟨x,xh,hX.above_sub bv z ab sx,xy⟩
  · rintro ⟨x,xh,xv,xy⟩
    obtain ⟨a,ra⟩ := z.rankOf x
    have ab := (ra.mem_iff z bv).mp xv
    obtain ⟨j,ji,ih⟩ := forward a (s.ranks x xh a ra) ab
    obtain ⟨X,hX⟩ := z.hierarchy ra.ord
    obtain ⟨Y,hY⟩ := z.hierarchy (it.ord.member ji)
    apply hY.above_sub it z ji
    intro v vy
    obtain ⟨u,uh,ux,uv⟩ := (c.pred xh xy v).mp vy
    exact (ih X Y hX hY v).mpr ⟨u,uh,ra.sub z hX u ux,uv⟩

#print axioms Q.holds_exactLayer
#print axioms Collapse.lift_subset
#print axioms Sample.layer
#check Sample.layer
end RJ.UF

