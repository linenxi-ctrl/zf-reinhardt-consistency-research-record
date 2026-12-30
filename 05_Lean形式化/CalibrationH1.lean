import Init
set_option autoImplicit false

/- 校准第二阶段。仅形式化纸面证明中的逻辑、配对及次序步骤。
   不假定集合存在模式，不把下列参数当成已构造的类嵌入或一阶模型。 -/
namespace CalibrationH1
universe u v

section Trace
variable {I : Type u} {X : Type v}

/-- 若轨道在某个下标处出现该固定下标，筛出的纤维有首项，就能反推矛盾。 -/
theorem noIndexLoop (j : X → X) (y label : I → X) (start : I)
    (earlier : I → I → Prop)
    (inj : ∀ {a b}, j a = j b → a = b)
    (fix : ∀ i, j (label i) = label i) (moves : j (y start) ≠ y start)
    (step : ∀ t, t = start ∨ ∃ s, earlier s t ∧ j (y s) = y t)
    (first : ∀ i, y i = label i →
       ∃ t, y t = label i ∧ ∀ s, earlier s t → y s ≠ label i) :
    ∀ i, y i ≠ label i := by
  intro i hi
  obtain ⟨t, ht, hm⟩ := first i hi
  rcases step t with h | ⟨s, hs, hst⟩
  · have e : y start = label i := (congrArg y h.symm).trans ht
    exact moves ((congrArg j e).trans ((fix i).trans e.symm))
  · exact hm s hs (inj (hst.trans (ht.trans (fix i).symm)))

/-- 第二个分量集合总在 L 中。这个等价式检查第一个分量集合的筛选。 -/
theorem prefixTag (mem : X → X → Prop) (pair : X → X → X)
    (law : ∀ x y z, mem z (pair x y) ↔ z = x ∨ z = y)
    (y : X → X) (dom cut : X → Prop) (noLoop : ∀ t, dom t → y t ≠ t)
    (i : X) (hi : dom i) :
    (∀ z, mem z (pair (pair i i) (pair i (y i))) →
       (∃ t, dom t ∧ z = pair t (y t)) ∨ (∃ t, cut t ∧ z = pair t t))
     ↔ cut i := by
  have both : ∀ a b, pair i i = pair a b → a = i ∧ b = i := by
    intro a b h
    have ha : mem a (pair i i) := h.symm ▸ (law a b a).mpr (Or.inl rfl)
    have hb : mem b (pair i i) := h.symm ▸ (law a b b).mpr (Or.inr rfl)
    exact ⟨((law i i a).mp ha).elim id id, ((law i i b).mp hb).elim id id⟩
  constructor
  · intro test
    rcases test (pair i i) ((law _ _ _).mpr (Or.inl rfl)) with
        ⟨t, ht, eq⟩ | ⟨t, ht, eq⟩
    · have p := both _ _ eq
      exact False.elim (noLoop t ht (p.2.trans p.1.symm))
    · exact (both _ _ eq).1 ▸ ht
  · intro hc z hz
    rcases (law _ _ _).mp hz with h | h
    · exact Or.inr ⟨i, hc, h⟩
    · exact Or.inl ⟨i, hi, h⟩

/-- 成员关系读法下，封闭且各点向上的集合与其点像具有同一个并。 -/
theorem unionPointImage (mem : X → X → Prop) (j : X → X) (D : X → Prop)
    (closed : ∀ v, D v → D (j v))
    (grow : ∀ v, D v → ∀ t, mem t v → mem t (j v)) (t : X) :
    (∃ v, D v ∧ mem t (j v)) ↔ ∃ v, D v ∧ mem t v := by
  constructor
  · rintro ⟨v, hv, h⟩
    exact ⟨j v, closed v hv, h⟩
  · rintro ⟨v, hv, h⟩
    exact ⟨v, hv, grow v hv t h⟩
end Trace

section Gap
variable {X : Type u}
structure Chain (lt : X → X → Prop) : Prop where
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  ir : ∀ a, ¬ lt a a
  split : ∀ a b, lt a b ∨ a = b ∨ lt b a

/-- 用严格序写“至多”，避免选用某种具体序数实现。 -/
def AtMost (lt : X → X → Prop) (a b : X) : Prop := ¬ lt b a

theorem imageGap {lt : X → X → Prop} (C : Chain lt) (j : X → X)
    (mono : ∀ {a b}, lt a b → lt (j a) (j b)) (m r : X)
    (cof : ∀ a, lt a m → ∃ b, lt a b ∧ lt b m ∧ j b = b)
    (jump : lt r (j m)) (t : X) : lt (j t) m ∨ lt r (j t) := by
  rcases C.split t m with h | h | h
  · obtain ⟨b, htb, hbm, hb⟩ := cof t h
    have e : lt (j t) b := hb ▸ mono htb
    exact Or.inl (C.trans e hbm)
  · exact Or.inr (h.symm ▸ jump)
  · exact Or.inr (C.trans jump (mono h))

def iter (j : X → X) (t : X) : Nat → X
  | 0 => t
  | n+1 => j (iter j t n)

def Orbit (j : X → X) (s : X → Prop) (a : X) : Prop :=
  ∃ t n, s t ∧ a = iter j t n

/-- 任意正步数都落在像中。 -/
theorem orbitGap {lt : X → X → Prop} (C : Chain lt) (j : X → X)
    (s : X → Prop) (m r a : X) (lo : lt m a) (hi : lt a r)
    (gap : ∀ t, lt (j t) m ∨ lt r (j t)) : Orbit j s a ↔ s a := by
  constructor
  · rintro ⟨t, n, ht, h⟩
    subst a
    cases n with
    | zero => exact ht
    | succ n =>
      rcases gap (iter j t n) with k | k
      · exact False.elim (C.ir m (C.trans lo k))
      · exact False.elim (C.ir r (C.trans k hi))
  · intro h
    exact ⟨a, 0, h, rfl⟩

/-- 生成规则包括任意一个确有上确界的子族，大小不受可数性限制。 -/
inductive Gen (lt : X → X → Prop) (j : X → X) (s : X → Prop) : X → Prop where
  | seed (a : X) (h : s a) : Gen lt j s a
  | apply (a : X) (h : Gen lt j s a) : Gen lt j s (j a)
  | lub (T : X → Prop) (a : X) (sub : ∀ b, T b → Gen lt j s b)
      (upper : ∀ b, T b → AtMost lt b a)
      (least : ∀ c, (∀ b, T b → AtMost lt b c) → AtMost lt a c) : Gen lt j s a

theorem sameBound {lt : X → X → Prop} (C : Chain lt) (j : X → X)
    (s : X → Prop) (m r c x : X) (mc : AtMost lt m c) (xr : AtMost lt x r)
    (gap : ∀ t, lt (j t) m ∨ lt r (j t)) :
    (∀ a, Gen lt j s a → lt a x → AtMost lt a c) ↔
    (∀ a, s a → lt a x → AtMost lt a c) := by
  constructor
  · intro h a ha
    exact h a (.seed a ha)
  · intro h a ha
    induction ha with
    | seed a ha => exact h a ha
    | apply a _ _ =>
      intro small large
      rcases gap a with left | right
      · exact mc (C.trans large left)
      · exact xr (C.trans right small)
    | lub T a _ upper least ih =>
      intro small
      apply least
      intro b hb
      apply ih b hb
      rcases C.split b a with k | k | k
      · exact C.trans k small
      · exact k.symm ▸ small
      · exact False.elim (upper b hb k)
end Gap

#print axioms noIndexLoop
#print axioms prefixTag
#print axioms unionPointImage
#print axioms imageGap
#print axioms orbitGap
#print axioms sameBound
end CalibrationH1
