import DerivedSeed
/- 对单个可定义事件，导出测度取值一当且仅当像事件包含种子。
   转移对象是纯成员公式。种子和 U 不出现在被转移的语言中。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {j : M → M} {n : Nat} {X s d : M}

namespace Q
open Formula
def subsetEvent (p : Formula Empty (n+1)) : Formula Empty (n+1) :=
  all (imp (mem v0 v1) (p.subst id (push v0 (pars n 2))))
def exactEvent (p : Formula Empty (n+1)) : Formula Empty (n+2) :=
  all (iff (mem v0 v1)
    (conj (sub v0 v2) (p.subst id (push v0 (pars n 3)))))

theorem holds_subsetEvent (r : Rel M) (p : Formula Empty (n+1)) (ρ : Val M n) (B : M) :
    (subsetEvent p).holds (pureStruct r) (push B ρ) ↔
      ∀ H, r H B → p.holds (pureStruct r) (push H ρ) := by
  simp only [subsetEvent,holds,holds_plug,val_push]
  rfl

theorem holds_exactEvent (r : Rel M) (p : Formula Empty (n+1)) (ρ : Val M n) (X B : M) :
    (exactEvent p).holds (pureStruct r) (push B (push X ρ)) ↔
      ∀ H, r H B ↔ Sub r H X ∧ p.holds (pureStruct r) (push H ρ) := by
  simp only [exactEvent,holds,holds_sub,holds_plug,val_push]
  rfl
end Q

theorem AtSeed.event (d0 : AtSeed r j X s d) (hs : Seed r j X s)
    (z : ZFBase r) (el : Elementary r j) (p : Formula Empty (n+1)) (ρ : Val M n) :
    Large r d (fun H => p.holds (pureStruct r) (push H ρ)) ↔
      p.holds (pureStruct r) (push s (j ∘ ρ)) := by
  constructor
  · rintro ⟨B,hB,b⟩
    have e := el (Q.subsetEvent p) (push B ρ)
    rw [push_map,Q.holds_subsetEvent,Q.holds_subsetEvent] at e
    exact e.mpr b s ((d0 B).mp hB).2
  · intro hit
    obtain ⟨P,hP⟩ := z.core.power X
    obtain ⟨B,hB⟩ := z.sep p ρ P
    have spec (H : M) : r H B ↔ Sub r H X ∧ p.holds (pureStruct r) (push H ρ) :=
      (hB H).trans (and_congr_left fun _ => hP H)
    have e := el (Q.exactEvent p) (push B (push X ρ))
    rw [push_map,push_map,Q.holds_exactEvent,Q.holds_exactEvent] at e
    have inB := (e.mpr spec s).mpr ⟨hs.sub el,hit⟩
    exact ⟨B,(d0 B).mpr ⟨fun H h => ((spec H).mp h).1,inB⟩,
      fun H h => ((spec H).mp h).2⟩

theorem AtSeed.normal (d0 : AtSeed r j X s d) (hs : Seed r j X s)
    (z : ZFBase r) (el : Elementary r j) : Diagonal r d X := by
  intro g all
  let p : Formula Empty 2 := .all (.imp (.mem v0 v1) (entry v2 v0 v1))
  have spec (H G : M) :
      p.holds (pureStruct r) (push H (push G Fin.elim0)) ↔
        ∀ x, r x H → Entry r G x H := by
    simp only [p,Formula.holds,holds_entry]
    rfl
  have hit (y : M) (hy : r y s) : Entry r (j g) y s := by
    obtain ⟨x,hx,rfl⟩ := (hs y).mp hy
    let q : Formula Empty 3 := entry v2 v1 v0
    have big : Large r d (fun H => q.holds (pureStruct r) (push H (push x (push g Fin.elim0)))) :=
      (all x hx).mono (fun _ h => (holds_entry _ _ _ _ _).mpr h)
    have h := (d0.event hs z el q (push x (push g Fin.elim0))).mp big
    exact (holds_entry _ _ _ _ _).mp h
  have im : j ∘ push g Fin.elim0 = push (j g) Fin.elim0 := by
    rw [push_map]
    exact congrArg (push (j g)) (funext fun i => Fin.elim0 i)
  have e := d0.event hs z el p (push g Fin.elim0)
  rw [im] at e
  exact (e.mpr ((spec s (j g)).mpr hit)).mono fun H h => (spec H g).mp h

theorem Derived.measure (h : Derived r j X d) (z : ZFBase r) (el : Elementary r j) :
    Measure r X d := by
  obtain ⟨s,hs,d0⟩ := h
  refine ⟨fun B hb => ((d0 B).mp hb).1,?_,?_,?_,?_,?_,d0.normal hs z el⟩
  · intro B hb
    apply Classical.byContradiction
    intro no
    have em : EmptySet r B := fun x hx => no ⟨x,hx⟩
    exact (el.map_empty B).mpr em s ((d0 B).mp hb).2
  · rintro B sup ⟨C,hc,le⟩
    exact (d0 B).mpr ⟨sup,(el.map_sub C B).mpr le s ((d0 C).mp hc).2⟩
  · intro B C hb hc
    exact (d0.event hs z el (.conj (.mem v0 v1) (.mem v0 v2))
      (push B (push C Fin.elim0))).mpr ⟨((d0 B).mp hb).2,((d0 C).mp hc).2⟩
  · intro B
    rcases Classical.em (r s (j B)) with hit | miss
    · exact .inl ((d0.event hs z el (.mem v0 v1) (push B Fin.elim0)).mpr hit)
    · exact .inr ((d0.event hs z el (.imp (.mem v0 v1) .bot) (push B Fin.elim0)).mpr miss)
  · intro x hx
    exact (d0.event hs z el (.mem v1 v0) (push x Fin.elim0)).mpr
      ((hs (j x)).mpr ⟨x,hx,rfl⟩)

#print axioms Q.holds_exactEvent
#print axioms AtSeed.event
#print axioms AtSeed.normal
#print axioms Derived.measure
end RJ.UF

