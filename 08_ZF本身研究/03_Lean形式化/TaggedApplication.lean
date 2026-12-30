import SeedReadback

/-!
  在同一个成员结构上使用局部初等图族。标签指在低段 X 上逐点相等。
  明示的数学输入为有界应用图、低段上的覆盖和同标签的序数唯一性。
  结论是固定整枚超滤子的判断可随两个标签同时转移。
-/
set_option autoImplicit false
namespace RJ.Fork
universe u v
variable {M : Type u} {I : Type v} {r : Rel M} {k X P B G H U V z : M}
  {f g w t l l' : M → M}

def Agree (r : Rel M) (X : M) (f g : M → M) := ∀ x, r x X → f x = g x

/-- 精确截段图，不允许在编码中夹带非有序对。 -/
def Segment (r : Rel M) (B G : M) (w : M → M) :=
  ∀ p, r p G ↔ ∃ x, r x B ∧ KPair r p x (w x)

def LocalApp (r : Rel M) (X : M) (f w l : M → M) :=
  ∀ B, r B X → ∃ G, r G X ∧ Segment r B G w ∧
    ∀ x, r x (f B) → ∀ y, Entry r (f G) x y ↔ l x = y

def Covers (r : Rel M) (X : M) (f : M → M) :=
  ∀ x, r x X → ∃ B, r B X ∧ r x (f B)

theorem Segment.unique (c : Core r) (tr : Trans r X) (hb : r B X)
    (p : Segment r B G w) (q : Segment r B H t) (same : Agree r X w t) : G = H := by
  refine c.ext G H (fun a => (p a).trans (Iff.trans ?_ (q a).symm))
  refine exists_congr fun x => and_congr_right fun hx => ?_
  rw [same x (tr B hb x hx)]

theorem LocalApp.agree (c : Core r) (tr : Trans r X) (cover : Covers r X f)
    (a : LocalApp r X f w l) (b : LocalApp r X g t l')
    (h : Agree r X f g) (s : Agree r X w t) : Agree r X l l' := by
  intro x hx
  obtain ⟨B,hb,hit⟩ := cover x hx
  obtain ⟨A,ha,ag,ua⟩ := a B hb
  obtain ⟨C,_,cg,uc⟩ := b B hb
  have eq := Segment.unique c tr hb ag cg s
  subst C
  have hit' : r x (g B) := by rwa [← h B hb]
  have e := (ua x hit (l x)).mpr rfl
  rw [h A ha] at e
  exact ((uc x hit' (l x)).mp e).symm

theorem App.lower (p : Power r P k) (o : Ord r k)
    (ap : App r P f w l) : App r k f w l := by
  obtain ⟨d,x,y⟩ := ap
  have up (a : M) (s : Sub r a k) : Sub r a P :=
    fun b hb => (p b).mpr (o.1 b (s b hb))
  exact ⟨d,fun a s => x a (up a s),fun a s => y a (up a s)⟩

structure Family (r : Rel M) (k X P : M) (I : Type v) where
  act : I → M → M
  ap : I → I → I
  core : Core r
  ord : Ord r k
  low : Trans r X
  power : Power r P k
  elem : ∀ i, Acts r k (act i)
  cofinal : ∀ i, Covers r X (act i)
  small : ∀ i j, LocalApp r X (act i) (act j) (act (ap i j))
  bounded : ∀ i j, App r P (act i) (act j) (act (ap i j))
  /-- 由最小较大像推出的前提。本模块不把此前提当作无条件定理。 -/
  ord_agree : ∀ i j, Agree r X (act i) (act j) → Agree r k (act i) (act j)

namespace Family
variable (A : Family r k X P I) {i j u t : I}

def Same (a b : I) := Agree r X (A.act a) (A.act b)
def probe (a b : I) := A.ap (A.ap a b) a

theorem app_same (h : A.Same i j) (s : A.Same u t) :
    A.Same (A.ap i u) (A.ap j t) :=
  LocalApp.agree A.core A.low (A.cofinal i) (A.small i u) (A.small j t) h s

theorem test (i u : I) (hz : r z k) (s : Derived r k z U (A.act u)) :
    A.act i U = U ↔ A.act (A.probe i u) (A.act i z) = A.act i z :=
  seed_fixed_iff A.core A.ord (A.elem i) (A.elem u) (A.elem (A.ap i u)) (A.elem (A.probe i u))
    ((A.bounded i u).lower A.power A.ord)
    ((A.bounded (A.ap i u) i).lower A.power A.ord) hz s

/-- 两个输入可以独立替换。结论没有断言两枚超滤子相等。 -/
theorem replace_both (hf : A.Same i j) (hw : A.Same u t) (hz : r z k)
    (s : Derived r k z U (A.act u)) (s' : Derived r k z V (A.act t)) :
    A.act i U = U ↔ A.act j V = V := by
  have l : A.Same (A.probe i u) (A.probe j t) := A.app_same (A.app_same hf hw) hf
  have v' := A.ord_agree i j hf z hz
  have q := A.ord_agree _ _ l _ ((A.elem i).maps hz)
  rw [A.test i u hz s,A.test j t hz s',q,v']

def Common (U : M) := ∀ i F, Fixed r k F (A.act i) → r F U

/-- 保持全族的高侧图和相同低标签的应用图都固定同一枚导出超滤子。 -/
theorem common_transfer {S : M} (same : A.Same i j)
    (support : ∀ d, r d S → A.Common d) (hs : r U S) (stable : A.act i S = S)
    (hz : r z k) (s : Derived r k z U (A.act u)) :
    A.act i U = U ∧ A.act j U = U := by
  have hin := (Elementary.embedding (A.elem i).el).map_mem U S
  rw [stable] at hin
  obtain ⟨F,hF⟩ := (A.elem i).fixed_set
  have hi := (fixed_iff_member A.core A.ord (A.elem i) (A.elem u) hz s hF).mpr
    (support _ (hin.mpr hs) i F hF)
  have refl : A.Same u u := fun _ _ => rfl
  exact ⟨hi,(A.replace_both same refl hz s s).mp hi⟩

#print axioms Segment.unique
#print axioms LocalApp.agree
#print axioms App.lower
#print axioms app_same
#print axioms test
#print axioms replace_both
#print axioms common_transfer
#check replace_both
#check common_transfer
end Family
end RJ.Fork

namespace RJ.Fork.Family
universe u v
variable {M : Type u} {I : Type v} {r : Rel M} {k X P U F S z : M}
  (A : Family r k X P I) {u : I}

/-- 下标使用外部自然数。没有把它等同于任意模型的内部自然数。 -/
def tail (a : I) : Nat → I
  | 0 => a
  | n+1 => A.ap a (tail a n)

def orbit (a : I) (d : M) : Nat → M
  | 0 => d
  | n+1 => A.act a (orbit a d n)

theorem orbit_coherent (a : I) (h : Coherent r k U) (n : Nat) :
    Coherent r k (A.orbit a U n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.move (A.elem a)

theorem orbit_ne (a : I) (ne : A.act a U ≠ U) (n : Nat) :
    A.orbit a U (n+1) ≠ A.orbit a U n := by
  induction n with
  | zero => exact ne
  | succ n ih => exact fun e => ih ((Elementary.embedding (A.elem a).el).injective e)

theorem orbit_sub (a : I) (h : Coherent r k U) (n : Nat) :
    Sub r (A.orbit a U n) P :=
  fun B hB => (A.power B).mpr ((A.orbit_coherent a h n).1 B hB)

theorem tail_fixed_set (a : I) (hf : Fixed r k F (A.act a)) (i : Nat) :
    Fixed r k (A.orbit a F i) (A.act (A.tail a i)) := by
  induction i with
  | zero => exact hf
  | succ i ih =>
    exact ((A.bounded a (A.tail a i)).lower A.power A.ord).fixed_set A.ord (A.elem a) ih

theorem fixed_subset (a : I) (hf : Fixed r k F (A.act a)) (i : Nat) :
    Sub r F (A.orbit a F i) := by
  induction i with
  | zero => exact fun _ h => h
  | succ i ih =>
    intro x hx
    have m := ((Elementary.embedding (A.elem a).el).map_mem x _).mpr (ih x hx)
    rw [((hf x).mp hx).2] at m
    exact m

/-- 整列前移无须低种子。 -/
theorem tail_shift (a : I) (h : Coherent r k U) {i n : Nat} (le : i ≤ n) :
    A.act (A.tail a i) (A.orbit a U n) = A.orbit a U (n+1) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    cases n with
    | zero => exact (Nat.not_succ_le_zero _ le).elim
    | succ n =>
      have aP := (A.elem a).power A.core A.power
      exact ((A.bounded a (A.tail a i)).comm aP (A.orbit_sub a h n)).trans
        (congrArg (A.act a) (ih (Nat.le_of_succ_le_succ le)))

/-- 精确的测度成员边界。可用于以 k 自身为种子的无界超滤子。
    假设只涉及 U 的相容性、支持首张图的不动点集和被首张图移动。 -/
theorem membership_cut (a : I) (h : Coherent r k U) (ne : A.act a U ≠ U)
    (hf : Fixed r k F (A.act a)) (large : r F U) (i n : Nat) :
    r (A.orbit a F i) (A.orbit a U n) ↔ n ≤ i := by
  induction n generalizing i with
  | zero =>
    have fi := A.tail_fixed_set a hf i
    have mono := A.fixed_subset a hf i
    have eq : Compatible r F F (A.orbit a F i) :=
      fun x hx => ⟨mono x,fun _ => hx⟩
    have hi := (h.2 _ _ _ large (h.1 _ large) (fun x hx => ((fi x).mp hx).1) eq).mp large
    exact ⟨fun _ => Nat.zero_le _,fun _ => hi⟩
  | succ n ih =>
    cases i with
    | zero =>
      constructor
      · intro m
        have e := (A.orbit_coherent a h n).fixed_of_image A.core (A.elem a) hf m
        exact (A.orbit_ne a ne n e).elim
      · intro le
        exact (Nat.not_succ_le_zero _ le).elim
    | succ i =>
      exact ((Elementary.embedding (A.elem a).el).map_mem _ _).trans
        ((ih i).trans Nat.succ_le_succ_iff.symm)

/-- 有界来源的额外前半段固定性。上侧图只作逐个存在消去。 -/
theorem tail_keeps (a : I) (support : ∀ d, r d S → A.Common d)
    (hs : r U S) (lift : ∀ t, ∃ p, A.Same p (A.ap a t) ∧ A.act p S = S)
    (hz : r z k) (s : Derived r k z U (A.act u)) {n i : Nat} (lt : n < i) :
    A.act (A.tail a i) (A.orbit a U n) = A.orbit a U n := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => exact (Nat.lt_irrefl _ lt).elim
    | succ i =>
      obtain ⟨p,hp,e⟩ := lift (A.tail a i)
      exact (A.common_transfer hp support hs e hz s).2
  | succ n ih =>
    cases i with
    | zero => exact (Nat.not_lt_zero _ lt).elim
    | succ i =>
      have aP := (A.elem a).power A.core A.power
      have co := derived_coherent (A.elem u) s
      exact ((A.bounded a (A.tail a i)).comm aP (A.orbit_sub a co n)).trans
        (congrArg (A.act a) (ih (Nat.lt_of_succ_lt_succ lt)))

theorem triangular_action (a : I) (support : ∀ d, r d S → A.Common d)
    (hs : r U S) (lift : ∀ t, ∃ p, A.Same p (A.ap a t) ∧ A.act p S = S)
    (hz : r z k) (s : Derived r k z U (A.act u)) (i n : Nat) :
    A.act (A.tail a i) (A.orbit a U n) =
      if n < i then A.orbit a U n else A.orbit a U (n+1) := by
  split
  · exact A.tail_keeps a support hs lift hz s (by assumption)
  · exact A.tail_shift a (derived_coherent (A.elem u) s) (Nat.le_of_not_gt (by assumption))

#print axioms orbit_coherent
#print axioms orbit_ne
#print axioms orbit_sub
#print axioms tail_fixed_set
#print axioms fixed_subset
#print axioms tail_shift
#print axioms membership_cut
#print axioms tail_keeps
#print axioms triangular_action
#check membership_cut
#check triangular_action
end RJ.Fork.Family
