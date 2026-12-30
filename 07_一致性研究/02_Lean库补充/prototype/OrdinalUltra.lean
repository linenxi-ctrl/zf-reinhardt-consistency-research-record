import HullAlignment
import SeedMeasure
import MeasureFormulas
/- 底集是 i 本身，不要求细性或正规性。种子 γ 是 j(i) 的任意成员。
   事件转移到传递目标类中。 -/
set_option autoImplicit false
namespace RJ.Inner
open RJ.Q Formula UF
universe u
variable {M : Type u} {A : SetStructure M} {H : M → Prop} {r : Rel M}
  {n : Nat} {F : Type} {i γ U : M}

structure BasicUltra (r : Rel M) (i U : M) : Prop where
  typed : ∀ B, r B U → Sub r B i
  proper : ∀ B, r B U → ∃ a, r a B
  upper : ∀ B, Sub r B i → Large r U (fun a => r a B) → r B U
  inter : ∀ B C, r B U → r C U → Large r U (fun a => r a B ∧ r a C)
  ultra : ∀ B, Large r U (fun a => r a B) ∨ Large r U (fun a => ¬ r a B)

def basicUltra (i U : Term F n) : Formula F n :=
  conj (all (imp (mem v0 U.up) (sub v0 i.up)))
  (conj (all (imp (mem v0 U.up) (ex (mem v0 v1))))
  (conj (all (imp (sub v0 i.up) (imp (UF.Q.large U.up (mem v0 v1)) (mem v0 U.up))))
  (conj (all (all (imp (mem v1 U.up.up) (imp (mem v0 U.up.up)
    (UF.Q.large U.up.up (conj (mem v0 v2) (mem v0 v1)))))))
    (all (disj (UF.Q.large U.up (mem v0 v1)) (UF.Q.large U.up (imp (mem v0 v1) bot)))))))

@[simp] theorem holds_basicUltra (B : Structure F M) (ρ : Val M n) (a b : Term F n) :
    (basicUltra a b).holds B ρ ↔ BasicUltra B.mem (a.eval B ρ) (b.eval B ρ) := by
  simp only [basicUltra,holds,holds_sub,UF.Q.holds_large,Term.eval_up]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a,b,c,d,e⟩
  · intro h
    exact ⟨h.typed,h.proper,h.upper,h.inter,h.ultra⟩

def Slice (A : SetStructure M) (i γ U : M) :=
  ∀ B, A.mem B U ↔ Sub A.mem B i ∧ A.mem γ (A.j B)

def slice (i γ U : Term Unit n) : Formula Unit n :=
  all (iff (mem v0 U.up) (conj (sub v0 i.up) (mem γ.up (.app () v0))))

@[simp] theorem holds_slice (ρ : Val M n) (i γ U : Term Unit n) :
    (slice i γ U).holds A ρ ↔ Slice A (i.eval A ρ) (γ.eval A ρ) (U.eval A ρ) := by
  simp only [slice,holds,holds_sub,Term.eval_up]
  rfl

theorem slice_exists (z : ZFExpansion A) (i γ : M) : ∃ U, Slice A i γ U ∧ ∀ t, Slice A i γ t → t = U := by
  obtain ⟨P,p⟩ := z.core.power i
  obtain ⟨u,h⟩ := z.sep (mem v1 (.app () v0)) (push γ Fin.elim0) P
  have e : Slice A i γ u := fun B => (h B).trans (and_congr_left fun _ => p B)
  exact ⟨u,e,fun t ht => z.core.ext _ _ (fun B => (ht B).trans (e B).symm)⟩

def traceEvent (p : Formula Empty (n+1)) : Formula Empty (n+2) :=
  all (iff (mem v0 v1) (conj (mem v0 v2) (p.subst id (push v0 (pars n 3)))))

theorem holds_traceEvent (r : Rel M) (p : Formula Empty (n+1)) (ρ : Val M n) (i B : M) :
    (traceEvent p).holds (pureStruct r) (push B (push i ρ)) ↔
      ∀ a, r a B ↔ r a i ∧ p.holds (pureStruct r) (push a ρ) := by
  simp only [traceEvent,holds,holds_plug,val_push]
  rfl

theorem Slice.event (s : Slice A i γ U) (h : ClassMap A H) (z : ZFBase A.mem)
    (hit : A.mem γ (A.j i)) (p : Formula Empty (n+1)) (ρ : Val M n) :
    Large A.mem U (fun a => p.holds (pureStruct A.mem) (push a ρ)) ↔
    p.holds (pureH A.mem H) (push ⟨γ,h.down _ (h.lands i) _ hit⟩ (h.image ∘ ρ)) := by
  let g : Dom H := ⟨γ,h.down _ (h.lands i) _ hit⟩
  have tr {k : Nat} (q : Formula Empty k) (v : Val M k) :
      q.holds (pureStruct (relation A.mem H)) (h.image ∘ v) ↔ q.holds (pureStruct A.mem) v :=
    h.elem q v
  constructor
  · rintro ⟨B,hB,b⟩
    have e := tr (UF.Q.subsetEvent p) (push B ρ)
    rw [push_map,UF.Q.holds_subsetEvent,UF.Q.holds_subsetEvent] at e
    exact e.mpr b g ((s B).mp hB).2
  · intro yes
    obtain ⟨B,b⟩ := z.sep p ρ i
    have e := tr (traceEvent p) (push B (push i ρ))
    rw [push_map,push_map,holds_traceEvent,holds_traceEvent] at e
    exact ⟨B,(s B).mpr ⟨fun a ha => ((b a).mp ha).1,(e.mpr b g).mpr ⟨hit,yes⟩⟩,
      fun a ha => ((b a).mp ha).2⟩

theorem ClassMap.sub (h : ClassMap A H) (x y : M) :
    Sub A.mem (A.j x) (A.j y) ↔ Sub A.mem x y := by
  have t := h.elem (RJ.Q.sub v0 v1) (push x (push y Fin.elim0))
  rw [holds_sub,holds_sub] at t
  exact (h.down.sub (x := h.image x) (y := h.image y)).symm.trans t

theorem Slice.ultra (s : Slice A i γ U) (h : ClassMap A H) (z : ZFBase A.mem)
    (hit : A.mem γ (A.j i)) : BasicUltra A.mem i U := by
  refine ⟨fun B hb => ((s B).mp hb).1,?_,?_,?_,?_⟩
  · intro B hb
    have t := h.elem (ex (mem v0 v1)) (push B Fin.elim0)
    exact t.mp ⟨⟨γ,h.down _ (h.lands i) _ hit⟩,((s B).mp hb).2⟩
  · rintro B sb ⟨C,hc,le⟩
    exact (s B).mpr ⟨sb,(h.sub C B).mpr le _ ((s C).mp hc).2⟩
  · intro B C hb hc
    exact (s.event h z hit (conj (mem v0 v1) (mem v0 v2)) (push B (push C Fin.elim0))).mpr
      ⟨((s B).mp hb).2,((s C).mp hc).2⟩
  · intro B
    rcases Classical.em (A.mem γ (A.j B)) with yes | no
    · exact .inl ((s.event h z hit (mem v0 v1) (push B Fin.elim0)).mpr yes)
    · exact .inr ((s.event h z hit (imp (mem v0 v1) bot) (push B Fin.elim0)).mpr no)

#print axioms holds_basicUltra
#print axioms holds_slice
#print axioms slice_exists
#print axioms Slice.event
#print axioms ClassMap.sub
#print axioms Slice.ultra
#check Slice.ultra
end RJ.Inner

