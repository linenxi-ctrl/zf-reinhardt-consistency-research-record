import SeedRecovery
/- 给定任意种子 s=j“X。在足够高的合格层中，几乎所有坍缩都把 s 送到 H ∩ X。
   使用两个逐点对角交，避免假定模型对外部函数闭合。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {U j : M → M} {X s T H q : M}

def Sends (r : Rel M) (T X s H : M) :=
  ∀ x, r x H → r x X → ∃ y, r y s ∧ Lift r T H x y

def Reflects (r : Rel M) (T X s H : M) :=
  ∀ y, r y H → r y s → ∃ x, r x H ∧ r x X ∧ Lift r T H x y

namespace Q
open Formula
def sendsAt : Formula Empty 5 :=
  imp (mem v1 v2) (ex (conj (mem v0 v4) (liftValue v5 v1 v2 v0)))
def reflectsAt : Formula Empty 5 :=
  imp (mem v1 v3) (ex (conj (mem v0 v1) (conj (mem v0 v3) (liftValue v5 v1 v0 v2))))

theorem holds_sendsAt (r : Rel M) (H x X s T : M) :
    sendsAt.holds (pureStruct r) (push H (push x (push X (push s (push T Fin.elim0))))) ↔
      (r x X → ∃ y, r y s ∧ Lift r T H x y) := by
  simp only [sendsAt,holds,holds_liftValue]
  rfl
theorem holds_reflectsAt (r : Rel M) (H y X s T : M) :
    reflectsAt.holds (pureStruct r) (push H (push y (push X (push s (push T Fin.elim0))))) ↔
      (r y s → ∃ x, r x H ∧ r x X ∧ Lift r T H x y) := by
  simp only [reflectsAt,holds,holds_liftValue]
  rfl
end Q

theorem Reconstruct.sends (h : Reconstruct r U j) (c : Coherent r U) (z : ZFBase r)
    (g : Good r T (U T)) (hs : Seed r j X s) : Large r (U T) (Sends r T X s) := by
  unfold Sends
  refine (c.measure T).diag z.expansion Q.sendsAt (push X (push s (push T Fin.elim0)))
    (fun _ _ => Q.holds_sendsAt _ _ _ _ _ _) ?_
  intro x hx
  exact (h T g x hx).mono (fun _ l xx => ⟨j x,(hs _).mpr ⟨x,xx,rfl⟩,l⟩)

theorem Reconstruct.reflects (h : Reconstruct r U j) (c : Coherent r U) (z : ZFBase r)
    (g : Good r T (U T)) (hs : Seed r j X s) (sub : Sub r X T) :
    Large r (U T) (Reflects r T X s) := by
  unfold Reflects
  refine (c.measure T).diag z.expansion Q.reflectsAt (push X (push s (push T Fin.elim0)))
    (fun _ _ => Q.holds_reflectsAt _ _ _ _ _ _) ?_
  intro y _
  rcases Classical.em (r y s) with yes | no
  · obtain ⟨x,hx,rfl⟩ := (hs y).mp yes
    have xt := sub x hx
    exact (((c.measure T).fine x xt).and (c.measure T) (h T g x xt)).mono
      (fun H a _ => ⟨x,a.1,hx,a.2⟩)
  · exact (c.measure T).always (fun _ _ ys => (no ys).elim)

theorem Lift.seed_meet (l : Lift r T H q s) (z : ZFBase r)
    (a : Sends r T X s H) (b : Reflects r T X s H) : Meet r q H X := by
  intro x
  constructor
  · intro xq
    obtain ⟨sh,f,iso,sq⟩ := l
    obtain ⟨y,yh,ys,yx⟩ := (iso.pred sh sq x).mp xq
    obtain ⟨v,vh,vx,e⟩ := b y yh ys
    have ly : Lift r T H x y := ⟨yh,f,iso,yx⟩
    exact (e.injective ly z) ▸ (show r v H ∧ r v X from ⟨vh,vx⟩)
  · rintro ⟨xh,xx⟩
    obtain ⟨y,ys,e⟩ := a x xh xx
    exact (e.mem_iff l z).mp ys

theorem Reconstruct.seed_section (h : Reconstruct r U j) (c : Coherent r U) (z : ZFBase r)
    (g : Good r T (U T)) (hs : Seed r j X s) (sub : Sub r X T) (st : r s T) :
    Large r (U T) (fun H => ∃ q, Meet r q H X ∧ Lift r T H q s) := by
  have big := (((h.sends c z g hs).and (c.measure T) (h.reflects c z g hs sub)).and
    (c.measure T) g.2).and (c.measure T) ((c.measure T).fine s st)
  refine big.mono ?_
  rintro H ⟨⟨⟨a,b⟩,iso⟩,sh⟩
  obtain ⟨q,_,l⟩ := iso.lower sh
  exact ⟨q,l.seed_meet z a b,l⟩

#print axioms Reconstruct.sends
#print axioms Reconstruct.reflects
#print axioms Lift.seed_meet
#print axioms Reconstruct.seed_section
end RJ.UF

