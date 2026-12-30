import BerkeleyHeight
/- 自然来源的一阶相对一致性。两个 rank Berkeley 基数，或在其一上方有封闭高度。
   证明只取来源模型，不要求它从外部看良基。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M}

def RBClosed (r : Rel M) := ∃ b k, r b k ∧ RankBerkeley r b ∧ ClosedHeight r k

namespace Q
open Formula
def closedHeight {n : Nat} (k : Term Empty n) : Formula Empty n :=
  conj (ord k) (conj (lim k) (all (imp (rankAt k.up v0) (noCofinal v0 k.up))))

theorem holds_closedHeight {n : Nat} (r : Rel M) (ρ : Val M n) (k : Term Empty n) :
    (closedHeight k).holds (pureStruct r) ρ ↔ ClosedHeight r (k.eval (pureStruct r) ρ) := by
  simp only [closedHeight,holds,holds_ord,holds_lim,holds_rankAt,holds_noCofinal,Term.eval_up]
  rfl

def rbClosed : Sentence Empty :=
  ex (ex (conj (mem v1 v0) (conj (rankBerkeley v1) (closedHeight v0))))

theorem holds_rbClosed (r : Rel M) (τ : Val M 0) :
    rbClosed.holds (pureStruct r) τ ↔ RBClosed r := by
  simp only [rbClosed,holds,holds_rankBerkeley,holds_closedHeight]
  rfl
end Q

abbrev S_RBClosed : Theory Empty := extendZF Q.rbClosed

theorem TwoRB.closed (h : TwoRB r) (z : ZFBase r) : RBClosed r := by
  obtain ⟨b,d,bd,rb,rd⟩ := h
  obtain ⟨k,bk,_,hk⟩ := rd.closed_above z rb bd
  exact ⟨b,k,bk,rb,hk⟩

theorem Y.model_of_extend {q : Sentence Empty} (h : Y.Con (extendZF q)) :
    ∃ (X : Type) (m : Rel X), ZFBase m ∧ q.holds (pureStruct m) Fin.elim0 := by
  obtain ⟨X,A,m⟩ := Y.completeness Y.emptyCode h
  have e : A = pureStruct A.mem := congrArg (Structure.mk A.mem)
    (show A.op = Empty.elim from funext fun i => nomatch i)
  exact ⟨X,A.mem,extendZF_iff.mp (e ▸ m)⟩

theorem Y.extend_con {q : Sentence Empty} (z : ZFBase r)
    (h : q.holds (pureStruct r) Fin.elim0) : Y.Con (extendZF q) :=
  Y.soundness (extendZF_iff.mpr ⟨z,h⟩)

namespace Berkeley

theorem two_to_closed : Y.Con S_twoRB → Y.Con S_RBClosed := by
  intro h
  obtain ⟨M,r,z,t⟩ := Y.model_of_extend h
  exact Y.extend_con z ((Q.holds_rbClosed _ _).mpr (((Q.holds_twoRB _ _).mp t).closed z))

theorem two_to_model (h : Y.Con S_twoRB) :
    ∃ (M : Type) (r : Rel M) (b d k B t G : M)
      (g : Inside r B → Inside r B) (p : Inside r B),
      (pureStruct r).models S_twoRB ∧
      RankBerkeley r b ∧ RankBerkeley r d ∧ r b k ∧ r k d ∧ ClosedHeight r k ∧
      RankSegmentZFJ r k B t G g ∧ r p.val b ∧ CriticalPoint (insideRel r B) g p := by
  obtain ⟨M,r,z,two⟩ := Y.model_of_extend h
  obtain ⟨b,d,bd,rb,rd⟩ := (Q.holds_twoRB _ _).mp two
  obtain ⟨k,bk,kd,hk⟩ := rd.closed_above z rb bd
  obtain ⟨B,t,G,g,p,m,pb,cp⟩ := rb.interpret z bk hk
  exact ⟨M,r,b,d,k,B,t,G,g,p,extendZF_iff.mpr ⟨z,two⟩,rb,rd,bk,kd,hk,m,pb,cp⟩

theorem closed_relative : Y.Con S_RBClosed → Y.Con ZFJ := by
  intro h
  obtain ⟨M,r,z,t⟩ := Y.model_of_extend h
  obtain ⟨b,k,bk,rb,hk⟩ := (Q.holds_rbClosed _ _).mp t
  obtain ⟨_,_,_,_,_,m,_,_⟩ := rb.interpret z bk hk
  exact Y.model_implies_consistent m.2.2.2

theorem two_relative : Y.Con S_twoRB → Y.Con ZFJ :=
  fun h => closed_relative (two_to_closed h)

#print axioms Q.holds_closedHeight
#print axioms Q.holds_rbClosed
#print axioms TwoRB.closed
#print axioms Y.model_of_extend
#print axioms Y.extend_con
#print axioms two_to_closed
#print axioms two_to_model
#print axioms closed_relative
#print axioms two_relative
#check two_to_model
#check two_relative
#check closed_relative
end Berkeley
end RJ
