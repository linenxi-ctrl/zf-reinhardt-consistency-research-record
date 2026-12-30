import SampleTrace
/- 在更高支撑上选出缺失截面，再用正规性取固定代表，推出矛盾。
   没有从样本向外部任意子集提升。 -/
set_option autoImplicit false
namespace RJ.UF
open RJ.Q
universe u
variable {M : Type u} {r : Rel M} {U : M → M} {D X Y P g K B H a : M}

theorem missing_graph (z : ZFBase r) (D X : M) :
    ∃ R, ∀ H a, Entry r R H a ↔ Sub r H D ∧ Missing r X H a := by
  obtain ⟨P,hP⟩ := z.core.power D
  obtain ⟨S,hS⟩ := z.core.power X
  obtain ⟨R,hR⟩ := record_by_separation z.core z.sep (Q.missing v2 v1 v0)
    (push X Fin.elim0) P S
  refine ⟨R,?_⟩
  intro H a
  refine (hR H a).trans (and_congr (hP H) ?_)
  have spec : (Q.missing v2 v1 v0).holds (pureStruct r)
      (push a (push H (push X Fin.elim0))) ↔ Missing r X H a := Q.holds_missing _ _ _ _ _
  exact ⟨fun h => spec.mp h.2,fun h => ⟨(hS a).mpr h.2.1,spec.mpr h⟩⟩

theorem Missing.impossible (bad : Missing r X H a)
    (meet : Meet r H K D) (small : Sub r B X) (bk : r B K) (bd : r B D)
    (single : SingleOn r g P) (kp : r K P) (ga : Entry r g K a)
    (eq : ∀ x, r x K → r x X → (r x B ↔ Reads r g x K)) : False := by
  apply bad.2.2
  refine ⟨B,(meet B).mpr ⟨bk,bd⟩,small,?_⟩
  intro x
  constructor
  · intro xa
    have xh := bad.1 x xa
    have xk := ((meet x).mp xh).1
    exact ⟨(eq x xk (bad.2.1 x xa)).mpr ⟨a,ga,xa⟩,xh⟩
  · rintro ⟨xb,xh⟩
    have xk := ((meet x).mp xh).1
    obtain ⟨v,gv,xv⟩ := (eq x xk (small x xb)).mp xb
    exact (single K kp v a gv ga) ▸ xv

theorem System.trace (c : System r U) (sel : Selection r U) (z : ZFBase r)
    (cl : SubsetClosed r D) (hx : r X D) : Large r (U D) (Trace r X) := by
  have q := c.measure D
  have split : Large r (U D) (Trace r X) ∨ Large r (U D) (fun H => ¬ Trace r X H) :=
    q.split z.expansion (Q.trace v1 v0) (push X Fin.elim0) (fun _ => Q.holds_trace _ _ _ _)
  rcases split with yes | no
  · exact yes
  obtain ⟨R,spec⟩ := missing_graph z D X
  have exists_bad : Large r (U D) (fun H => ∃ a, Entry r R H a) := by
    refine (no.and q q.univ).mono ?_
    rintro H ⟨nt,sub⟩
    apply Classical.byContradiction
    intro none
    apply nt
    intro a ah ax
    exact Classical.byContradiction (fun neg =>
      none ⟨a,(spec H a).mpr ⟨sub,ah,ax,neg⟩⟩)
  obtain ⟨Y,P,g,dy,hP,single,selected⟩ := sel D R exists_bad
  have v := c.measure Y
  obtain ⟨B,bx,eq⟩ := v.fixed_trace z X g
  have bd := cl X hx B bx
  obtain ⟨K,⟨⟨⟨H,a,meet,ga,ha⟩,s⟩,bk⟩,sk⟩ :=
    (((selected.and v eq).and v (v.fine B (dy _ bd))).and v v.univ).exists_mem v
  have bad := ((spec H a).mp ha).2
  exact (bad.impossible meet bx bk bd single ((hP K).mpr sk) ga s).elim

theorem System.full_trace (c : System r U) (sel : Selection r U) (z : ZFBase r)
    (cl : SubsetClosed r D) :
    Large r (U D) (fun H => ∀ X, r X H → Trace r X H) :=
  (c.measure D).diag z.expansion (Q.trace v1 v0) Fin.elim0
    (fun _ _ => Q.holds_trace _ _ _ _) (fun _ hx => c.trace sel z cl hx)

#print axioms missing_graph
#print axioms Missing.impossible
#print axioms System.trace
#print axioms System.full_trace
#check System.full_trace
end RJ.UF

