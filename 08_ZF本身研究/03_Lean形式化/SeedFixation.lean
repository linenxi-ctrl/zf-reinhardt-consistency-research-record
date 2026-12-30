import BerkeleyHeight
import OrdinalUltra

/-!
  同标签图对导出超滤子的固定判据，第 3 节。

  用项目的成员结构与 Slice 解释种子。内部序数只用含函数分离进行有界
  递归，不假设论域在外部良基，也不假设该秩段满足含函数的替代。
-/
set_option autoImplicit false
namespace RJ.Fork
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {f w : M → M} {k i a d z U : M}

abbrev Sep (r : Rel M) (f : M → M) := Separation (expand r f)

theorem forget (s : Sep r f) : Separation (pureStruct r) := by
  intro n p ρ a
  obtain ⟨b,hb⟩ := s (p.subst Empty.elim Term.var) ρ a
  refine ⟨b,fun x => (hb x).trans (and_congr_right fun _ => ?_)⟩
  have t := p.holds_subst (expand r f) Empty.elim Term.var (push x ρ)
  rw [Q.reduct_empty] at t
  exact t

theorem moves_up (c : Core r) (s : Sep r f) (el : Elementary r f) (o : Ord r k) :
    ∀ x, r x k → x = f x ∨ r x (f x) := by
  let q : Formula Unit 1 := disj (eq v0 (.app () v0)) (mem v0 (.app () v0))
  refine internal_induction (A := expand r f) c s o.1 q Fin.elim0 (fun _ => Iff.rfl) ?_
  intro x hx ih
  rcases ordinal_compare c (forget s) (o.member hx) ((el.map_ord x).mpr (o.member hx))
    with h | h | h
  · exact .inl h
  · exact .inr h
  · have a1 := (el.embedding.map_mem _ _).mpr h
    rcases ih _ h with he | lt
    · rw [← he] at a1
      exact (c.irrefl (f x) a1).elim
    · exact (c.irrefl (f x) (((el.map_ord x).mpr (o.member hx)).1 _ a1 _ lt)).elim

def Part (r : Rel M) (d a i : M) := ∀ y, r y d ↔ r y i ∧ r y a

def Good (r : Rel M) (f : M → M) (a i : M) :=
  ∀ y, r y i → ∀ b, Part r b a y → (r y a ↔ ¬ r y (f b))

namespace Syntax
variable {n : Nat} {F : Type}
def part (d a i : Term F n) : Formula F n :=
  all (iff (mem v0 d.up) (conj (mem v0 i.up) (mem v0 a.up)))

def good (a i : Term Unit n) : Formula Unit n :=
  all (imp (mem v0 i.up) (all (imp (part v0 a.up.up v1)
    (iff (mem v1 a.up.up) (imp (mem v1 (.app () v0)) bot)))))

def yes (i : Term Unit n) : Formula Unit n :=
  ex (conj (part v0 v0 i.up) (conj (good v0 i.up) (imp (mem i.up (.app () v0)) bot)))

@[simp] theorem holds_part (A : Structure F M) (ρ : Val M n) (b t j : Term F n) :
    (part b t j).holds A ρ ↔ Part A.mem (b.eval A ρ) (t.eval A ρ) (j.eval A ρ) := by
  simp only [part,holds,Term.eval_up]
  rfl

@[simp] theorem holds_good (A : SetStructure M) (ρ : Val M n) (b j : Term Unit n) :
    (good b j).holds A ρ ↔ Good A.mem A.j (b.eval A ρ) (j.eval A ρ) := by
  simp only [good,holds,holds_part,Term.eval_up]
  rfl

theorem holds_yes (r : Rel M) (f : M → M) (x : M) :
    (yes v0).holds (expand r f) (push x Fin.elim0) ↔
      ∃ b, Part r b b x ∧ Good r f b x ∧ ¬ r x (f b) := by
  simp only [yes,holds,holds_part,holds_good,Term.eval_up]
  rfl
end Syntax

theorem get_part (s : Sep r f) (a i : M) : ∃ d, Part r d a i :=
  s (mem v0 v1) (push a Fin.elim0) i

theorem Part.transfer (p : Part r d a i) (el : Elementary r f) :
    Part r (f d) (f a) (f i) := by
  have t := el (Syntax.part v0 v1 v2) (push d (push a (push i Fin.elim0)))
  rw [Syntax.holds_part,Syntax.holds_part] at t
  exact t.mpr p

theorem Good.unique {b : M} (c : Core r) (s : Sep r f) (tr : Trans r i)
    (ha : Good r f a i) (hb : Good r f b i) :
    ∀ x, r x i → (r x a ↔ r x b) := by
  let p : Formula Unit 3 := iff (mem v0 v1) (mem v0 v2)
  refine internal_induction (A := expand r f) c s tr p (push a (push b Fin.elim0))
    (fun _ => Iff.rfl) ?_
  intro x hx ih
  obtain ⟨v,hv⟩ := get_part s a x
  have hv' : Part r v b x := fun y =>
    (hv y).trans (and_congr_right fun hy => ih y hy)
  exact (ha x hx v hv).trans (hb x hx v hv').symm

/-- 仅凭分离和基础，在内部序数 k 上收集递推的全部正位。 -/
theorem diagonal_good (c : Core r) (s : Sep r f) (o : Ord r k) :
    ∃ a, Sub r a k ∧ Good r f a k := by
  obtain ⟨a,h⟩ := s (Syntax.yes v0) Fin.elim0 k
  have spec (x : M) : r x a ↔ r x k ∧
      ∃ b, Part r b b x ∧ Good r f b x ∧ ¬ r x (f b) :=
    (h x).trans (and_congr_right fun _ => Syntax.holds_yes r f x)
  refine ⟨a,fun x hx => ((spec x).mp hx).1,?_⟩
  let p : Formula Unit 2 := all (imp (Syntax.part v0 v2 v1)
    (iff (mem v1 v2) (imp (mem v1 (.app () v0)) bot)))
  unfold Good
  refine internal_induction (A := expand r f) c s o.1 p (push a Fin.elim0) ?_ ?_
  · intro x
    simp only [p,holds,Syntax.holds_part]
    rfl
  · intro x hx ih b hb
    have bg : Good r f b x := by
      intro y hy d hd
      have hd' : Part r d a y := fun z =>
        (hd z).trans (and_congr_right fun hz =>
          (hb z).trans (and_iff_right (o.2 x hx y hy z hz)))
      exact ((hb y).trans (and_iff_right hy)).trans (ih y hy d hd')
    have bb : Part r b b x := fun y =>
      ⟨fun h1 => ⟨((hb y).mp h1).1,h1⟩,fun h1 => h1.2⟩
    constructor
    · intro h1
      obtain ⟨_,d,pd,gd,nd⟩ := (spec x).mp h1
      have bd : b = d := c.ext b d (fun y => (bb y).trans
        ((and_congr_right fun hy => Good.unique c s (o.2 x hx) bg gd y hy).trans (pd y).symm))
      exact bd.symm ▸ nd
    · intro n
      exact (spec x).mpr ⟨hx,b,bb,bg,n⟩

/-- 在每个移动点处对角集合与其像互补。 -/
theorem diagonal (c : Core r) (s : Sep r f) (el : Elementary r f) (o : Ord r k) :
    ∃ a, Sub r a k ∧ ∀ x, r x k → f x ≠ x → (r x a ↔ ¬ r x (f a)) := by
  obtain ⟨b,t,h⟩ := diagonal_good c s o
  refine ⟨b,t,?_⟩
  intro x hx ne
  have up := (moves_up c s el o x hx).resolve_left (Ne.symm ne)
  obtain ⟨d,p⟩ := get_part s b x
  exact (h x hx d p).trans (not_congr (((p.transfer el) x).trans (and_iff_right up)))

#print axioms moves_up
#print axioms Good.unique
#print axioms diagonal_good
#print axioms diagonal
end RJ.Fork

namespace RJ.Fork
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {f w v l : M → M} {k z U B G F : M}

structure Acts (r : Rel M) (k : M) (f : M → M) : Prop where
  el : Elementary r f
  sep : Sep r f
  fk : f k = k

def Code (r : Rel M) (k G : M) (w : M → M) :=
  ∀ X, Sub r X k → ∀ y, Entry r G X y ↔ w X = y

/-- 只用幂集上的集合限制图定义有界应用。 -/
def App (r : Rel M) (k : M) (f w v : M → M) :=
  ∃ G, Code r k G w ∧ Code r k (f G) v

abbrev Derived (r : Rel M) (k z U : M) (w : M → M) :=
  Inner.Slice (expand r w) k z U

def Fixed (r : Rel M) (k F : M) (f : M → M) :=
  ∀ x, r x F ↔ r x k ∧ f x = x

theorem Acts.maps (a : Acts r k f) (h : r z k) : r (f z) k := by
  have q := ((Elementary.embedding a.el).map_mem _ _).mpr h
  rwa [a.fk] at q

theorem Acts.subset (a : Acts r k f) (h : Sub r B k) : Sub r (f B) k := by
  have q := (Elementary.map_sub a.el _ _).mpr h
  rwa [a.fk] at q

theorem Acts.coded (a : Acts r k f) (c : Core r) : ∃ G, Code r k G f := by
  obtain ⟨P,p⟩ := c.power k
  obtain ⟨g,b⟩ := record_by_separation (A := expand r f) c a.sep
    (eq (.app () v1) v0) Fin.elim0 P P
  refine ⟨g,fun x sx y => (b x y).trans ?_⟩
  change (r x P ∧ r y P ∧ f x = y) ↔ f x = y
  exact ⟨fun h => h.2.2, fun e => ⟨(p x).mpr sx,e ▸ (p (f x)).mpr (a.subset sx),e⟩⟩

theorem Acts.fixed_set (a : Acts r k f) : ∃ F, Fixed r k F f :=
  a.sep (eq (.app () v0) v0) Fin.elim0 k

theorem Acts.derive (a : Acts r k w) (c : Core r) (z : M) :
    ∃ U, Derived r k z U w := by
  obtain ⟨P,p⟩ := c.power k
  obtain ⟨d,h⟩ := a.sep (mem v1 (.app () v0)) (push z Fin.elim0) P
  exact ⟨d,fun x => (h x).trans (and_congr_left fun _ => p x)⟩

theorem App.comm (app : App r k f w v) (a : Acts r k f) (h : Sub r B k) :
    v (f B) = f (w B) := by
  obtain ⟨G,t,q⟩ := app
  exact (q _ (a.subset h) _).mp ((Elementary.map_entry a.el _ _ _).mpr ((t _ h _).mpr rfl))

namespace Syntax
variable {n : Nat}
def seed (k z U G : Term Empty n) : Formula Empty n :=
  all (iff (mem v0 U.up) (conj (sub v0 k.up)
    (ex (conj (entry G.up.up v1 v0) (mem z.up.up v0)))))

def fix (k F G : Term Empty n) : Formula Empty n :=
  all (iff (mem v0 F.up) (conj (mem v0 k.up) (entry G.up v0 v0)))

def matchAt (k F X Y : Term Empty n) : Formula Empty n :=
  all (imp (mem v0 k.up) (iff (mem v0 F.up) (iff (mem v0 X.up) (mem v0 Y.up))))

theorem holds_seed (r : Rel M) (ρ : Val M n) (i x d g : Term Empty n) :
    (seed i x d g).holds (pureStruct r) ρ ↔
    ∀ B, r B (d.eval (pureStruct r) ρ) ↔ Sub r B (i.eval (pureStruct r) ρ) ∧
      ∃ y, Entry r (g.eval (pureStruct r) ρ) B y ∧ r (x.eval (pureStruct r) ρ) y := by
  simp only [seed,holds,holds_entry,holds_sub,Term.eval_up]
  rfl

theorem holds_fix (r : Rel M) (ρ : Val M n) (i d g : Term Empty n) :
    (fix i d g).holds (pureStruct r) ρ ↔
    ∀ x, r x (d.eval (pureStruct r) ρ) ↔ r x (i.eval (pureStruct r) ρ) ∧
      Entry r (g.eval (pureStruct r) ρ) x x := by
  simp only [fix,holds,holds_entry,Term.eval_up]
  rfl

theorem holds_matchAt (r : Rel M) (ρ : Val M n) (i d x y : Term Empty n) :
    (matchAt i d x y).holds (pureStruct r) ρ ↔
    ∀ a, r a (i.eval (pureStruct r) ρ) →
      (r a (d.eval (pureStruct r) ρ) ↔
        (r a (x.eval (pureStruct r) ρ) ↔ r a (y.eval (pureStruct r) ρ))) := by
  simp only [matchAt,holds,Term.eval_up]
  rfl
end Syntax

theorem Code.slice_iff (t : Code r k G w) :
    Derived r k z U w ↔
    ∀ B, r B U ↔ Sub r B k ∧ ∃ y, Entry r G B y ∧ r z y := by
  change (∀ B, r B U ↔ Sub r B k ∧ r z (w B)) ↔ _
  refine forall_congr' fun x => iff_congr Iff.rfl (and_congr_right fun sub => ?_)
  constructor
  · exact fun h => ⟨w x,(t x sub _).mpr rfl,h⟩
  · rintro ⟨y,b,e⟩
    exact ((t x sub y).mp b).symm ▸ e

theorem App.slice (app : App r k f w v) (a : Acts r k f) (h : Derived r k z U w) :
    Derived r k (f z) (f U) v := by
  obtain ⟨g,x,y⟩ := app
  have t := a.el (Syntax.seed v0 v1 v2 v3) (push k (push z (push U (push g Fin.elim0))))
  rw [Syntax.holds_seed,Syntax.holds_seed] at t
  have p : ∀ B, r B (f U) ↔ Sub r B (f k) ∧ ∃ h, Entry r (f g) B h ∧ r (f z) h :=
    t.mpr (x.slice_iff.mp h)
  rw [a.fk] at p
  exact y.slice_iff.mpr p

theorem App.fixed_set (app : App r k v f l) (o : Ord r k) (a : Acts r k v)
    (h : Fixed r k F f) : Fixed r k (v F) l := by
  obtain ⟨g,x,y⟩ := app
  have t := a.el (Syntax.fix v0 v1 v2) (push k (push F (push g Fin.elim0)))
  rw [Syntax.holds_fix,Syntax.holds_fix] at t
  have p : ∀ i, r i (v F) ↔ r i (v k) ∧ Entry r (v g) i i :=
    t.mpr (show ∀ i, r i F ↔ r i k ∧ Entry r g i i from
      fun i => (h i).trans (and_congr_right fun hi => (x i (o.1 i hi) i).symm))
  rw [a.fk] at p
  exact fun i => (p i).trans (and_congr_right fun hi => y i (o.1 i hi) i)

#print axioms Acts.coded
#print axioms Acts.derive
#print axioms App.comm
#print axioms App.slice
#print axioms App.fixed_set
end RJ.Fork

namespace RJ.Fork
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {f w v l : M → M} {k z U F : M}

/-- 在一个种子上检验对角集合与其像是否同真。 -/
theorem fixed_member (c : Core r) (o : Ord r k) (a : Acts r k f) (b : Acts r k w)
    (hz : r z k) (s : Derived r k z U w) (h : Fixed r k F f) (e : f U = U) :
    r F U := by
  obtain ⟨X,sx,hx⟩ := diagonal c a.sep a.el o
  have comp : ∀ i, r i k → (r i F ↔ (r i X ↔ r i (f X))) := by
    intro i hi
    rw [h,and_iff_right hi]
    constructor
    · intro t
      have s1 := (Elementary.embedding a.el).map_mem i X
      rw [t] at s1
      exact s1.symm
    · intro t
      apply Classical.byContradiction
      intro n
      have d := hx i hi n
      have no : ¬ r i X := fun h1 => d.mp h1 (t.mp h1)
      exact no (d.mpr (fun q => no (t.mpr q)))
  have t := b.el (Syntax.matchAt v0 v1 v2 v3)
    (push k (push F (push X (push (f X) Fin.elim0))))
  rw [Syntax.holds_matchAt,Syntax.holds_matchAt] at t
  have tr : ∀ i, r i (w k) → (r i (w F) ↔ (r i (w X) ↔ r i (w (f X)))) :=
    t.mpr comp
  rw [b.fk] at tr
  have test (Y : M) (sy : Sub r Y k) : r Y U ↔ r z (w Y) :=
    (s Y).trans (and_iff_right sy)
  have same := (Elementary.embedding a.el).map_mem X U
  rw [e] at same
  exact (test F (fun i hi => ((h i).mp hi).1)).mpr ((tr z hz).mpr
    ((test X sx).symm.trans (same.symm.trans (test (f X) (a.subset sx)))))

/-- 两次集合图应用足以在一个序数上检验整枚导出超滤子是否不动。 -/
theorem seed_fixed_iff (c : Core r) (o : Ord r k)
    (a : Acts r k f) (b : Acts r k w) (d : Acts r k v) (p : Acts r k l)
    (app : App r k f w v) (app' : App r k v f l)
    (hz : r z k) (s : Derived r k z U w) :
    f U = U ↔ l (f z) = f z := by
  have t := app.slice a s
  constructor
  · intro eq
    obtain ⟨F,h⟩ := a.fixed_set
    have hf := fixed_member c o a b hz s h eq
    have hf' : r F (f U) := by rwa [eq]
    have mem : r (f z) (v F) := ((t F).mp hf').2
    exact (((app'.fixed_set o d h) (f z)).mp mem).2
  · intro fix
    apply c.ext
    intro X
    refine (t X).trans (Iff.trans ?_ (s X).symm)
    refine and_congr_right fun sx => ?_
    have m := (Elementary.embedding p.el).map_mem (f z) (v X)
    rw [fix,app'.comm d sx,app.comm a sx] at m
    exact m.symm.trans ((Elementary.embedding a.el).map_mem _ _)

/-- 不预先给出超滤子。由同一张源图构造唯一的集合，再作固定检验。 -/
theorem seed_decision (c : Core r) (o : Ord r k)
    (a : Acts r k f) (b : Acts r k w) (d : Acts r k v) (p : Acts r k l)
    (app : App r k f w v) (app' : App r k v f l) (hz : r z k) :
    ∃ U, Derived r k z U w ∧ (∀ W, Derived r k z W w → W = U) ∧
      (f U = U ↔ l (f z) = f z) := by
  obtain ⟨Y,s⟩ := b.derive c z
  exact ⟨Y,s,fun W h => c.ext W Y (fun x => (h x).trans (s x).symm),
    seed_fixed_iff c o a b d p app app' hz s⟩

#print axioms fixed_member
#print axioms seed_fixed_iff
#print axioms seed_decision
#check seed_decision
end RJ.Fork
