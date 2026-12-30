import InternalOmega
/- 在任意来源结构内构造 ω 上的迭代图及其值域。递推关系可用类函数符号。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {F : Type} {A : Structure F M} {P : Rel M}
  {w t a i u v : M}

def OrbitStep (r : Rel M) (a : M) (P : Rel M) (t i y : M) :=
  (EmptySet r i ∧ y = a) ∨
  (SingleOn r t i ∧ ∃ u, r u i ∧ Succ r i u ∧ ∃ x, Entry r t u x ∧ P x y)

structure Orbit (r : Rel M) (w a : M) (P : Rel M) (t : M) : Prop where
  single : SingleOn r t w
  total : ∀ i, r i w → ∃ y, Entry r t i y
  zero : ∀ i, EmptySet r i → Entry r t i a
  next : ∀ i, r i w → ∀ j, Succ r j i → ∀ x y, Entry r t i x → Entry r t j y → P x y

namespace Q
open Formula
@[simp] theorem val_nil {n : Nat} (A : Structure F M) (ρ : Val M n) :
    values A ρ (Fin.elim0 : Fin 0 → Term F n) = Fin.elim0 :=
  funext fun i => Fin.elim0 i

def prior : Formula F 1 := disj (empty v0) (ex (conj (mem v0 v1) (succ v1 v0)))
def orbitStep (p : Formula F 2) : Formula F 4 :=
  disj (conj (empty v1) (eq v0 v3))
    (conj (singleOn v2 v1) (ex (conj (mem v0 v2) (conj (succ v2 v0)
      (ex (conj (entry v4 v1 v0) (p.subst id (push v2 (push v0 Fin.elim0)))))))))

theorem holds_prior (A : Structure F M) (i : M) :
    prior.holds A (push i Fin.elim0) ↔ EmptySet A.mem i ∨ ∃ u, A.mem u i ∧ Succ A.mem i u := by
  simp only [prior,holds,holds_empty,holds_succ]
  rfl

theorem holds_orbitStep (p : Formula F 2)
    (spec : ∀ x y, p.holds A (push y (push x Fin.elim0)) ↔ P x y) (a t i y : M) :
    (orbitStep p).holds A (push y (push i (push t (push a Fin.elim0)))) ↔
    OrbitStep A.mem a P t i y := by
  simp only [orbitStep,holds,holds_empty,holds_singleOn,holds_succ,holds_entry,holds_plug,val_push,val_nil]
  change ((EmptySet A.mem i ∧ y = a) ∨ SingleOn A.mem t i ∧ ∃ u, A.mem u i ∧ Succ A.mem i u ∧ ∃ x, Entry A.mem t u x ∧ p.holds A (push y (push x Fin.elim0))) ↔ _
  simp only [spec]
  rfl
end Q

theorem Omega.prior (o : Omega r w) (z : ZFBase r) (hi : r i w) :
    EmptySet r i ∨ ∃ u, r u i ∧ Succ r i u := by
  refine o.induct z.expansion Q.prior Fin.elim0 (Q.holds_prior _) (fun _ e => .inl e) ?_ _ hi
  intro x _ _ y su
  exact .inr ⟨x,(su x).mpr (.inr rfl),su⟩

theorem Core.no_pair_cycle (c : Core r) (hu : r u v) (hv : r v u) : False := by
  obtain ⟨p,h⟩ := c.pair u v
  have pu := (h u).mpr (.inl rfl)
  have pv := (h v).mpr (.inr rfl)
  obtain ⟨x,hx,minim⟩ := c.foundation p ⟨u,pu⟩
  rcases (h x).mp hx with rfl | rfl
  · exact minim v pv hv
  · exact minim u pu hu

theorem Succ.prev_unique (a : Succ r i u) (b : Succ r i v) (c : Core r) : u = v := by
  rcases (b u).mp ((a u).mpr (.inr rfl)) with hu | e
  · rcases (a v).mp ((b v).mpr (.inr rfl)) with hv | e
    · exact (c.no_pair_cycle hu hv).elim
    · exact e.symm
  · exact e

theorem orbit_rule (z : ZFBase r) (o : Omega r w) (a : M)
    (fn : ∀ x, ∃ y, P x y ∧ ∀ v, P x v → v = y) :
    RecursiveRule r w (OrbitStep r a P) := by
  constructor
  · intro i _ t u ag y
    have si : SingleOn r t i ↔ SingleOn r u i :=
      ⟨fun h j hj x v hx hv => h j hj x v ((ag j hj x).mpr hx) ((ag j hj v).mpr hv),
       fun h j hj x v hx hv => h j hj x v ((ag j hj x).mp hx) ((ag j hj v).mp hv)⟩
    exact or_congr Iff.rfl (and_congr si (exists_congr fun j =>
      and_congr_right fun hj => and_congr_right fun _ =>
        exists_congr fun x => and_congr (ag j hj x) Iff.rfl))
  · intro i _ t y v hy hv
    rcases hy with ⟨em,eq⟩ | ⟨si,j,hj,sj,x,hx,p⟩ <;>
      rcases hv with ⟨em',eq'⟩ | ⟨_,k,hk,sk,b,hb,q⟩
    · exact eq.trans eq'.symm
    · exact (em k hk).elim
    · exact (em' j hj).elim
    · have e := sj.prev_unique sk z.core
      subst k
      have f := si j hj x b hx hb
      subst b
      obtain ⟨_,_,uniq⟩ := fn x
      exact (uniq y p).trans (uniq v q).symm
  · intro i hi t prev
    rcases o.prior z hi with em | ⟨j,hj,sj⟩
    · exact ⟨a,.inl ⟨em,rfl⟩⟩
    · obtain ⟨x,hx,_⟩ := prev.2 j hj
      obtain ⟨y,hy,_⟩ := fn x
      exact ⟨y,.inr ⟨prev.1,j,hj,sj,x,hx,hy⟩⟩

theorem ZFExpansion.orbit (z : ZFExpansion A) (o : Omega A.mem w) (a : M)
    (p : Formula F 2) (spec : ∀ x y, p.holds A (push y (push x Fin.elim0)) ↔ P x y)
    (fn : ∀ x, ∃ y, P x y ∧ ∀ v, P x v → v = y) :
    ∃ t, Orbit A.mem w a P t := by
  obtain ⟨t,q,_⟩ := (orbit_rule z.base o a fn).build z.core z.sep z.rep (o.ordinal z.base)
    (Q.orbitStep p) (push a Fin.elim0) (Q.holds_orbitStep p spec a)
  refine ⟨t,q.1,fun i hi => ?_,?_,?_⟩
  · obtain ⟨y,hy,_⟩ := q.2 i hi
    exact ⟨y,hy⟩
  · intro i e
    obtain ⟨y,hy,h⟩ := q.2 i (o.1.zero z.core e)
    rcases h with ⟨_,rfl⟩ | ⟨_,j,hj,_⟩
    · exact hy
    · exact (e _ hj).elim
  · intro i hi j su x y hx hy
    have hj := o.1.next z.core hi su
    have ij := (su i).mpr (.inr rfl)
    obtain ⟨b,hb,s⟩ := q.2 j hj
    have eq := q.1 j hj b y hb hy
    subst b
    rcases s with ⟨em,_⟩ | ⟨_,k,_,sk,u,hu,p⟩
    · exact (em i ij).elim
    · have e := su.prev_unique sk z.core
      subst k
      exact (q.1 i hi u x hu hx) ▸ p

theorem Orbit.range (q : Orbit r w a P t) (z : ZFBase r) : ∃ b, RangeOn r t w b := by
  obtain ⟨b,hb⟩ := z.rep (Q.entry Q.v2 Q.v1 Q.v0) (push t Fin.elim0) w (by
    intro i hi
    obtain ⟨y,hy⟩ := q.total i hi
    exact ⟨y,(Q.holds_entry _ _ _ _ _).mpr hy,
      fun v hv => q.single i hi v y ((Q.holds_entry _ _ _ _ _).mp hv) hy⟩)
  refine ⟨b,?_⟩
  intro x
  exact (hb x).trans (exists_congr fun i => and_congr_right fun _ => Q.holds_entry _ _ _ _ _)

#print axioms Omega.prior
#print axioms Succ.prev_unique
#print axioms orbit_rule
#print axioms ZFExpansion.orbit
#print axioms Orbit.range
end RJ

