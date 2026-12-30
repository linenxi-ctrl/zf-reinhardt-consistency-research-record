import RankRegular
/- 一个 rank Berkeley 及其上方一个不可达基数。明确采用正则不可数加各较低秩段无满射的定义。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M}

def RBInaccessible (r : Rel M) :=
  ∃ b k, r b k ∧ RankBerkeley r b ∧ RankInaccessible r k

namespace Q
open Formula
variable {n : Nat}
def regular (k : Term Empty n) : Formula Empty n :=
  all (imp (mem v0 k.up)
    (all (imp (toHeight v1 v0 k.up.up) (boundedOn v1 v0 k.up.up))))

def noRankSurjection (k : Term Empty n) : Formula Empty n :=
  all (imp (mem v0 k.up) (all (imp (rankAt v1 v0)
    (all (imp (onto v0 v1 k.up.up.up) bot)))) )

def inaccessible (k : Term Empty n) : Formula Empty n :=
  conj (uncountableCard k) (conj (regular k) (noRankSurjection k))

@[simp] theorem holds_regular (r : Rel M) (ρ : Val M n) (k : Term Empty n) :
    (regular k).holds (pureStruct r) ρ ↔ OrdRegular r (k.eval (pureStruct r) ρ) := by
  simp only [regular,holds,holds_toHeight,holds_boundedOn,Term.eval_up]
  rfl

@[simp] theorem holds_noRankSurjection (r : Rel M) (ρ : Val M n) (k : Term Empty n) :
    (noRankSurjection k).holds (pureStruct r) ρ ↔ NoRankSurjection r (k.eval (pureStruct r) ρ) := by
  simp only [noRankSurjection,holds,holds_rankAt,holds_onto,Term.eval_up]
  rfl

@[simp] theorem holds_inaccessible (r : Rel M) (ρ : Val M n) (k : Term Empty n) :
    (inaccessible k).holds (pureStruct r) ρ ↔ RankInaccessible r (k.eval (pureStruct r) ρ) := by
  simp only [inaccessible,holds,holds_uncountableCard,holds_regular,holds_noRankSurjection]
  rfl

def rbInaccessible : Sentence Empty :=
  ex (ex (conj (mem v1 v0) (conj (rankBerkeley v1) (inaccessible v0))))

theorem holds_rbInaccessible (r : Rel M) (τ : Val M 0) :
    rbInaccessible.holds (pureStruct r) τ ↔ RBInaccessible r := by
  simp only [rbInaccessible,holds,holds_rankBerkeley,holds_inaccessible]
  rfl
end Q

abbrev S_RBI : Theory Empty := extendZF Q.rbInaccessible

theorem RBInaccessible.iff_closed (z : ZFBase r) : RBInaccessible r ↔ RBClosed r := by
  constructor
  · rintro ⟨b,k,bk,rb,ik⟩
    exact ⟨b,k,bk,rb,ik.closed z⟩
  · rintro ⟨b,k,bk,rb,hk⟩
    obtain ⟨w,wb,ind⟩ := rb.1.2
    exact ⟨b,k,bk,rb,hk.inaccessible z (hk.1.1 b bk w wb) ind⟩

theorem RBInaccessible.iff_models :
    (pureStruct r).models S_RBI ↔ (pureStruct r).models S_RBClosed := by
  rw [extendZF_iff,extendZF_iff,Q.holds_rbInaccessible,Q.holds_rbClosed]
  exact and_congr_right fun z => iff_closed z

namespace Berkeley

theorem two_to_inaccessible : Y.Con S_twoRB → Y.Con S_RBI := by
  intro c
  obtain ⟨_,r,z,q⟩ := Y.model_of_extend c
  have v := ((Q.holds_twoRB r _).mp q).closed z
  exact Y.extend_con z ((Q.holds_rbInaccessible _ _).mpr ((RBInaccessible.iff_closed z).mpr v))

theorem inaccessible_model (h : Y.Con S_RBI) :
    ∃ (M : Type) (r : Rel M) (b k B t G : M)
      (g : Inside r B → Inside r B) (p : Inside r B),
      (pureStruct r).models S_RBI ∧ RankBerkeley r b ∧ RankInaccessible r k ∧
      r b k ∧ RankSegmentZFJ r k B t G g ∧ r p.val b ∧ CriticalPoint (insideRel r B) g p := by
  obtain ⟨M,r,z,q⟩ := Y.model_of_extend h
  obtain ⟨b,k,bk,rb,ik⟩ := (Q.holds_rbInaccessible r _).mp q
  obtain ⟨B,t,G,g,p,m,pb,cp⟩ := rb.interpret z bk (ik.closed z)
  exact ⟨M,r,b,k,B,t,G,g,p,extendZF_iff.mpr ⟨z,q⟩,rb,ik,bk,m,pb,cp⟩

theorem inaccessible_relative : Y.Con S_RBI → Y.Con ZFJ := by
  intro h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,m,_,_⟩ := inaccessible_model h
  exact Y.model_implies_consistent m.2.2.2

#print axioms Q.holds_rbInaccessible
#print axioms RBInaccessible.iff_closed
#print axioms RBInaccessible.iff_models
#print axioms two_to_inaccessible
#print axioms inaccessible_model
#print axioms inaccessible_relative
#check inaccessible_model
#check inaccessible_relative
end Berkeley
end RJ
