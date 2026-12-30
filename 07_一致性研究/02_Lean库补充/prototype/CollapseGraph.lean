import FixedRanks
/- H 不要求传递。图在 H 上给出传递坍缩，双射性与递归方程分列。
   相对向下封闭的截面与原图有相同前驱，用内部基础而非外部良基性比较它们。 -/
set_option autoImplicit false
namespace RJ.UF
universe u
variable {M : Type u} {r : Rel M} {H K D E g f u v x y : M}

def PredImage (r : Rel M) (H g u x : M) :=
  ∀ a, r a x ↔ ∃ b, r b H ∧ r b u ∧ Entry r g b a

def InjectiveOn (r : Rel M) (g H : M) :=
  ∀ u, r u H → ∀ v, r v H → ∀ x, Entry r g u x → Entry r g v x → u = v

structure Collapse (r : Rel M) (D H g : M) : Prop where
  single : SingleOn r g H
  total : ∀ u, r u H → ∃ x, Entry r g u x ∧ PredImage r H g u x
  inj : InjectiveOn r g H
  onto : RangeOn r g H D

def IsCopy (r : Rel M) (D H : M) := ∃ g, Collapse r D H g
def Lift (r : Rel M) (D H x u : M) :=
  r u H ∧ ∃ g, Collapse r D H g ∧ Entry r g u x

def Section (r : Rel M) (H K : M) :=
  Sub r H K ∧ ∀ u, r u H → ∀ v, r v K → r v u → r v H

def Meet (r : Rel M) (H K D : M) := ∀ x, r x H ↔ r x K ∧ r x D

theorem Meet.section (h : Meet r H K D) (tr : Trans r D) : Section r H K :=
  ⟨fun u hu => ((h u).mp hu).1,fun u hu v hv vu =>
    (h v).mpr ⟨hv,tr u ((h u).mp hu).2 v vu⟩⟩

theorem Meet.unique {L : M} (h : Meet r H K D) (l : Meet r L K D) (c : Core r) : H = L :=
  c.ext _ _ (fun x => (h x).trans (l x).symm)

theorem meet_exists (z : ZFBase r) (K D : M) : ∃ H, Meet r H K D :=
  z.sep (.mem Q.v0 Q.v1) (push D Fin.elim0) K

theorem Collapse.pred (h : Collapse r D H g) (hu : r u H) (hx : Entry r g u x) :
    PredImage r H g u x := by
  obtain ⟨a,ha,pa⟩ := h.total u hu
  exact (h.single u hu a x ha hx) ▸ pa

theorem Collapse.mem_iff (h : Collapse r D H g) (hu : r u H) (hv : r v H)
    (hx : Entry r g u x) (hy : Entry r g v y) : r u v ↔ r x y := by
  rw [h.pred hv hy x]
  constructor
  · exact fun e => ⟨u,hu,e,hx⟩
  · rintro ⟨a,ha,av,ax⟩
    exact (h.inj a ha u hu x ax hx) ▸ av

namespace Q
open RJ.Q Formula
variable {F : Type} {n : Nat}
def disagree : Formula Empty 3 :=
  ex (ex (conj (entry v3 v2 v1) (conj (entry v4 v2 v0) (imp (eq v1 v0) bot))))

theorem holds_disagree (r : Rel M) (u g f : M) :
    disagree.holds (pureStruct r) (push u (push g (push f Fin.elim0))) ↔
      ∃ x y, Entry r g u x ∧ Entry r f u y ∧ x ≠ y := by
  simp only [disagree,holds,holds_entry]
  rfl

def meet (H K D : Term F n) :=
  all (iff (mem v0 H.up) (conj (mem v0 K.up) (mem v0 D.up)))

@[simp] theorem holds_meet (A : Structure F M) (ρ : Val M n) (H K D : Term F n) :
    (meet H K D).holds A ρ ↔ Meet A.mem (H.eval A ρ) (K.eval A ρ) (D.eval A ρ) := by
  simp only [meet,holds,Term.eval_up]
  rfl
end Q

theorem Collapse.agree (h : Collapse r D H g) (k : Collapse r E K f) (z : ZFBase r)
    (sub : Section r H K) (hu : r u H) (hx : Entry r g u x) (hy : Entry r f u y) :
    x = y := by
  obtain ⟨b,hb⟩ := z.sep Q.disagree (push g (push f Fin.elim0)) H
  have eq (v : M) : r v b ↔ r v H ∧ ∃ a d, Entry r g v a ∧ Entry r f v d ∧ a ≠ d :=
    (hb v).trans (and_congr_right fun _ => Q.holds_disagree r v g f)
  apply Classical.byContradiction
  intro no
  obtain ⟨v,hv,least⟩ := z.core.foundation b ⟨u,(eq u).mpr ⟨hu,x,y,hx,hy,no⟩⟩
  obtain ⟨vh,a,d,va,vd,ne⟩ := (eq v).mp hv
  have same (p : M) (ph : r p H) (pv : r p v) (s t : M)
      (ps : Entry r g p s) (pt : Entry r f p t) : s = t :=
    Classical.byContradiction (fun bad => least p ((eq p).mpr ⟨ph,s,t,ps,pt,bad⟩) pv)
  apply ne
  apply z.core.ext
  intro t
  rw [h.pred vh va t,k.pred (sub.1 v vh) vd t]
  constructor
  · rintro ⟨p,ph,pv,pt⟩
    obtain ⟨s,ps,_⟩ := k.total p (sub.1 p ph)
    exact ⟨p,sub.1 p ph,pv,(same p ph pv t s pt ps).symm ▸ ps⟩
  · rintro ⟨p,pk,pv,pt⟩
    have ph := sub.2 v vh p pk pv
    obtain ⟨s,ps,_⟩ := h.total p ph
    exact ⟨p,ph,pv,(same p ph pv s t ps pt) ▸ ps⟩

theorem IsCopy.lift (h : IsCopy r D H) (hx : r x D) : ∃ u, Lift r D H x u := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨u,hu,ux⟩ := (hg.onto x).mp hx
  exact ⟨u,hu,g,hg,ux⟩

theorem IsCopy.lower (h : IsCopy r D H) (hu : r u H) : ∃ x, r x D ∧ Lift r D H x u := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨x,hx,_⟩ := hg.total u hu
  exact ⟨x,(hg.onto x).mpr ⟨u,hu,hx⟩,hu,g,hg,hx⟩

theorem Lift.common (h : Lift r D H x u) (k : Collapse r E K f)
    (z : ZFBase r) (s : Section r H K) : Entry r f u x := by
  obtain ⟨hu,g,hg,hx⟩ := h
  obtain ⟨a,ha,_⟩ := k.total u (s.1 u hu)
  exact (hg.agree k z s hu hx ha).symm ▸ ha

theorem Lift.eq_on (h : Lift r D H x u) (l : Lift r E K x v)
    (z : ZFBase r) (s : Section r H K) : u = v := by
  obtain ⟨hv,f,k,vx⟩ := l
  exact k.inj u (s.1 u h.1) v hv x (h.common k z s) vx

theorem Lift.unique (h : Lift r D H x u) (l : Lift r D H x v) (z : ZFBase r) : u = v :=
  h.eq_on l z ⟨fun _ hx => hx,fun _ _ _ hv _ => hv⟩

theorem Lift.injective (h : Lift r D H x u) (l : Lift r D H y u) (z : ZFBase r) : x = y := by
  obtain ⟨hu,g,k,uy⟩ := l
  exact k.single u hu x y (h.common k z ⟨fun _ hx => hx,fun _ _ _ hv _ => hv⟩) uy

theorem Lift.mem_iff (h : Lift r D H x u) (l : Lift r D H y v) (z : ZFBase r) :
    r u v ↔ r x y := by
  obtain ⟨hv,g,k,vy⟩ := l
  exact k.mem_iff h.1 hv (h.common k z ⟨fun _ hx => hx,fun _ _ _ hv _ => hv⟩) vy

#print axioms Meet.section
#print axioms Collapse.mem_iff
#print axioms Collapse.agree
#print axioms Lift.eq_on
#print axioms Lift.unique
#print axioms Lift.injective
#print axioms Lift.mem_iff
end RJ.UF

