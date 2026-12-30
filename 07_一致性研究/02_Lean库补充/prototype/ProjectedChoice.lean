import OrdinalSource
/- 在固定的高支撑 D 上用样本坍缩求值，统一原集合关系。
   对像种子仅取一个见证。获得的是更大支撑上的偏函数。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {A : SetStructure M} {U : M → M}
  {D g a X R s t m : M}

def Reader (r : Rel M) (D a g : M) :=
  ∀ K y, Entry r g K y ↔ Sub r K D ∧ r y D ∧ Lift r D K y a

namespace Q
open Formula
variable {F : Type} {n : Nat}
def reader (D a g : Term F n) :=
  all (all (iff (entry g.up.up v1 v0) (conj (sub v1 D.up.up)
    (conj (mem v0 D.up.up) (liftValue D.up.up v1 v0 a.up.up)))))

@[simp] theorem holds_reader (B : Structure F M) (ρ : Val M n) (D a g : Term F n) :
    (reader D a g).holds B ρ ↔ Reader B.mem (D.eval B ρ) (a.eval B ρ) (g.eval B ρ) := by
  simp only [reader,holds,holds_entry,holds_sub,holds_liftValue,Term.eval_up]
  rfl
end Q

theorem reader_exists (z : ZFBase r) (D a : M) :
    ∃ P g, Power r P D ∧ SingleOn r g P ∧ Reader r D a g := by
  obtain ⟨P,hP⟩ := z.core.power D
  obtain ⟨g,hg⟩ := record_by_separation z.core z.sep
    (Q.liftValue v2 v1 v0 v3) (push D (push a Fin.elim0)) P D
  have rd : Reader r D a g := by
    intro K y
    exact (hg K y).trans (and_congr (hP K) (and_congr_right fun _ =>
      Q.holds_liftValue _ _ _ _ _ _))
  exact ⟨P,g,hP,fun K _ y v h k =>
    ((rd K y).mp h).2.2.injective ((rd K v).mp k).2.2 z,rd⟩

theorem Reader.hits (rd : Reader A.mem D a g) (z : ZFExpansion A)
    (el : Elementary A.mem A.j) (hs : Seed A.mem A.j D s)
    (tr : Trans A.mem D) (fixed : A.j D = D) (ha : A.mem a D) :
    Entry A.mem (A.j g) s a := by
  have e := el (Q.reader v0 v1 v2) (push D (push a (push g Fin.elim0)))
  rw [Q.holds_reader,Q.holds_reader] at e
  have im : Reader A.mem (A.j D) (A.j a) (A.j g) := e.mpr rd
  obtain ⟨f,cf,eq⟩ := hs.collapse z el tr
  have js := (hs _).mpr ⟨a,ha,rfl⟩
  have sub := hs.sub el
  rw [fixed] at im sub
  exact (im s a).mpr ⟨sub,ha,js,f,cf,(eq _ _).mpr ⟨js,ha,rfl⟩⟩

theorem Derivation.ordLayers (u : Derivation A.mem A.j U) (t : ModelOfZFJ A) :
    OrdLayers A.mem U := by
  intro i oi
  obtain ⟨k,ok,ik,fix⟩ := t.expansion.fixed_ordinal_above t.elementary oi
  obtain ⟨s,hs,m⟩ := u k
  obtain ⟨g,hg,_⟩ := hs.collapse t.expansion t.elementary ok.1
  have cp : IsCopy A.mem (A.j k) s := by
    rw [fix]
    exact ⟨g,hg⟩
  have e := m.event hs t.expansion.base t.elementary (Q.isCopy v1 v0) (push k Fin.elim0)
  exact ⟨k,ok,ik,(e.mpr ((Q.holds_isCopy _ _ _ _).mpr cp)).mono
    fun _ h => (Q.holds_isCopy _ _ _ _).mp h⟩

theorem Derivation.selection (u : Derivation A.mem A.j U) (t : ModelOfZFJ A) :
    Selection A.mem U := by
  intro X R h
  have z := t.expansion
  obtain ⟨s,hs,m⟩ := u X
  let p : Formula Empty 2 := .ex (entry v2 v1 v0)
  have spec (H B : M) : p.holds (pureStruct A.mem) (push H (push B Fin.elim0)) ↔
      ∃ y, Entry A.mem B H y := by
    simp only [p,Formula.holds,holds_entry]
    rfl
  have event := m.event hs z.base t.elementary p (push R Fin.elim0)
  have eq : A.j ∘ push R Fin.elim0 = push (A.j R) Fin.elim0 := by
    rw [push_map]
    exact congrArg (push _) (funext fun i => Fin.elim0 i)
  rw [eq] at event
  obtain ⟨a,ha⟩ := (spec _ _).mp (event.mp (h.mono (fun H v => (spec H R).mpr v)))
  obtain ⟨b,hb⟩ := z.core.pair X a
  obtain ⟨i,D,rank,bd,fix⟩ := z.fixed_rank_cover t.elementary b
  have xd := rank.trans b bd X ((hb X).mpr (.inl rfl))
  have ad := rank.trans b bd a ((hb a).mpr (.inr rfl))
  have sub := rank.trans X xd
  obtain ⟨P,g,hP,sg,rd⟩ := reader_exists z.base D a
  obtain ⟨v,hv,n⟩ := u D
  have hit : Selected A.mem (A.j X) (A.j R) (A.j g) v :=
    ⟨s,a,hs.meet hv t.elementary sub,rd.hits z t.elementary hv rank.trans fix ad,ha⟩
  have e := n.event hv z.base t.elementary (Q.selected v1 v2 v3 v0)
    (push X (push R (push g Fin.elim0)))
  exact ⟨D,P,g,sub,hP,sg,(e.mpr ((Q.holds_selected _ _ _ _ _ _).mpr hit)).mono
    (fun _ q => (Q.holds_selected _ _ _ _ _ _).mp q)⟩

theorem Derivation.ord_model (u : Derivation A.mem A.j U) (t : ModelOfZFJ A) :
    (expand A.mem U).models S_ord :=
  (models_ord _).mpr ⟨(u.defines t.expansion).expansion t.expansion,
    (u.coherent t).system,u.ordLayers t,u.selection t⟩

theorem to_ord (h : Y.Con ZFJ) : Y.Con S_ord := by
  obtain ⟨_,B,m⟩ := Y.completeness Y.unitCode h
  have t := (models_iff B).mp m
  obtain ⟨_,u⟩ := derivation_exists t.expansion
  exact Y.soundness (u.ord_model t)

#print axioms reader_exists
#print axioms Reader.hits
#print axioms Derivation.ordLayers
#print axioms Derivation.selection
#print axioms Derivation.ord_model
#print axioms to_ord
#check to_ord
end RJ.UF

