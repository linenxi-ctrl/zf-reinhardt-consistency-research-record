import TaggedApplication

/-!
  高图无界种子的集合级端点障碍。

  这里使用 Nat 作为 k 的低侧对象，用 Sum Nat Unit 的右端点模拟 k 自身。
  这不是 Reinhardt 模型的替代品，而是对端点读回所需逻辑蕴含的严格反例。
  它只使用普通集合、函数像和外延，不引入对象理论公理。
-/
set_option autoImplicit false
namespace RJ.Endpoint

abbrev Base := Nat
abbrev Endpoint := Sum Nat Unit

abbrev Set (α : Type) := α → Prop

inductive endpointTop : Endpoint → Prop where
  | here : endpointTop (Sum.inr ())


def top : Endpoint := Sum.inr ()

def endpointShift : Endpoint → Endpoint
  | Sum.inl n => Sum.inl (Nat.succ n)
  | Sum.inr _ => top

def baseShift (X : Set Base) : Set Base :=
  fun n => ∃ m, X m ∧ n = Nat.succ m

def inducedBase (X : Set Base) : Set Base :=
  fun n => ∃ m, X m ∧ endpointShift (Sum.inl m) = Sum.inl n

def witness (X : Set Base) : Set Endpoint :=
  fun y => y = top ∧ X 0

def endpointSeed (w : Set Base → Set Endpoint) : Set (Set Base) :=
  fun X => w X top

def principal (n : Base) : Set (Set Base) :=
  fun X => X n

def seedImage (map : Set Base → Set Base) (S : Set (Set Base)) : Set (Set Base) :=
  fun X => ∃ Y, S Y ∧ map Y = X

def mismatch (S T : Set (Set Base)) : Set (Set Base) :=
  fun X => (S X ∧ ¬ T X) ∨ (T X ∧ ¬ S X)

def UpwardClosed (S : Set (Set Base)) : Prop :=
  ∀ X Y, S X → (∀ n, X n → Y n) → S Y

def zeroSingleton : Set Base := fun n => n = 0

def oneSingleton : Set Base := fun n => n = 1

def zeroOne : Set Base := fun n => n = 0 ∨ n = 1

theorem witness_seed_eq : endpointSeed witness = principal 0 := by
  funext X
  apply propext
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨rfl, h⟩

theorem endpointShift_fixed : endpointShift top = top := rfl

theorem endpointShift_induces_baseShift : inducedBase = baseShift := by
  funext X n
  apply propext
  constructor
  · rintro ⟨m, hm, hEq⟩
    have h' : Sum.inl (β := Unit) (Nat.succ m) = Sum.inl (β := Unit) n := by
      simpa [endpointShift] using hEq
    cases h'
    exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, hEq⟩
    refine ⟨m, hm, ?_⟩
    simp [endpointShift, hEq]

theorem baseShift_zeroSingleton : baseShift zeroSingleton = oneSingleton := by
  funext n
  apply propext
  constructor
  · rintro ⟨m, hm, rfl⟩
    subst m
    rfl
  · intro h
    have hn : n = 1 := h
    subst n
    refine ⟨0, ?_, ?_⟩
    · rfl
    · rfl

theorem zeroSingleton_principal : principal 0 zeroSingleton := rfl

theorem zeroSingleton_not_seedImage :
    ¬ seedImage baseShift (principal 0) zeroSingleton := by
  intro h
  obtain ⟨Y, hY, hEq⟩ := h
  have hzero : baseShift Y 0 := by
    rw [hEq]
    rfl
  obtain ⟨m, _, hm⟩ := hzero
  exact Nat.noConfusion hm

theorem endpoint_fixed_but_seed_moved :
    endpointShift top = top ∧
      seedImage baseShift (principal 0) ≠ principal 0 := by
  refine ⟨endpointShift_fixed, ?_⟩
  intro hEq
  have hz : seedImage baseShift (principal 0) zeroSingleton := by
    rw [hEq]
    exact zeroSingleton_principal
  exact zeroSingleton_not_seedImage hz

theorem endpoint_fixed_but_endpoint_seed_moved :
    endpointShift top = top ∧
      seedImage baseShift (endpointSeed witness) ≠ endpointSeed witness := by
  simpa [witness_seed_eq] using endpoint_fixed_but_seed_moved

theorem seedImage_id (S : Set (Set Base)) :
    seedImage (fun X => X) S = S := by
  funext X
  apply propext
  constructor
  · rintro ⟨Y, hY, hEq⟩
    simpa using hEq ▸ hY
  · intro hX
    exact ⟨X, hX, rfl⟩

theorem endpoint_fixed_and_seed_fixed :
    (id top = top) ∧ seedImage (fun X : Set Base => X) (principal 0) = principal 0 := by
  exact ⟨rfl, seedImage_id _⟩

theorem mismatch_nonempty_iff (S T : Set (Set Base)) :
    S ≠ T ↔ ∃ X, mismatch S T X := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    funext X
    apply propext
    have hiff : S X ↔ T X := by
      constructor
      · intro hs
        apply Classical.byContradiction
        intro ht
        exact no ⟨X, .inl ⟨hs, ht⟩⟩
      · intro ht
        apply Classical.byContradiction
        intro hs
        exact no ⟨X, .inr ⟨ht, hs⟩⟩
    exact hiff
  · rintro ⟨X, hX⟩ hEq
    rcases hX with hX | hX
    · have ht : T X := by rw [← hEq]; exact hX.1
      exact hX.2 ht
    · have hs : S X := by rw [hEq]; exact hX.1
      exact hX.2 hs

theorem endpoint_mismatch_witness :
    mismatch (principal 0) (seedImage baseShift (principal 0)) zeroSingleton := by
  exact .inl ⟨zeroSingleton_principal, zeroSingleton_not_seedImage⟩

theorem oneSingleton_in_seedImage :
    seedImage baseShift (principal 0) oneSingleton := by
  refine ⟨zeroSingleton, zeroSingleton_principal, ?_⟩
  exact baseShift_zeroSingleton

theorem zeroOne_not_seedImage :
    ¬ seedImage baseShift (principal 0) zeroOne := by
  intro h
  obtain ⟨Y, _, hEq⟩ := h
  have hzero : baseShift Y 0 := by
    rw [hEq]
    exact Or.inl rfl
  obtain ⟨m, _, hm⟩ := hzero
  exact Nat.noConfusion hm

theorem one_subset_zeroOne :
    ∀ n, oneSingleton n → zeroOne n := by
  intro n hn
  exact Or.inr hn

theorem endpoint_image_not_upward :
    ¬ UpwardClosed (seedImage baseShift (principal 0)) := by
  intro up
  have h := up oneSingleton zeroOne oneSingleton_in_seedImage one_subset_zeroOne
  exact zeroOne_not_seedImage h

/-- 集合级固定判据。它不涉及端点等式，只比较整枚种子和其像。 -/
theorem seedImage_eq_iff (map : Set Base → Set Base) (S : Set (Set Base)) :
    seedImage map S = S ↔
      ∀ X, (∃ Y, S Y ∧ map Y = X) ↔ S X := by
  constructor
  · intro h X
    change seedImage map S X ↔ S X
    rw [h]
  · intro h
    funext X
    apply propext
    exact h X

#print axioms witness_seed_eq
#print axioms endpointShift_fixed
#print axioms endpointShift_induces_baseShift
#print axioms endpoint_fixed_but_seed_moved
#print axioms endpoint_fixed_but_endpoint_seed_moved
#print axioms endpoint_fixed_and_seed_fixed
#print axioms mismatch_nonempty_iff
#print axioms endpoint_mismatch_witness
#print axioms endpoint_image_not_upward
#print axioms seedImage_eq_iff

end RJ.Endpoint

namespace RJ.Fork

universe u
variable {M : Type u} {A : SetStructure M}

/-!
  这是把 `Family` 尝试具体化到一个 Reinhardt 目标的最小实例。
  指标只有一个元素，作用和复合分别是 `A.j` 与常值的 Unit 复合。
  `small` 和 `bounded` 被显式列为额外输入，它们不是 `ModelOfZFJ` 自动给出的。
-/
def reinhardt_singleton_family
    (m : ModelOfZFJ A) (k X P : M) (o : Ord A.mem k) (fix : A.j k = k)
    (low : Trans A.mem X) (power : Power A.mem P k)
    (cofinal : Covers A.mem X A.j)
    (small : LocalApp A.mem X A.j A.j A.j)
    (bounded : App A.mem P A.j A.j A.j) :
    Family A.mem k X P Unit := by
  refine
    { act := fun _ => A.j
      ap := fun _ _ => ()
      core := m.core
      ord := o
      low := low
      power := power
      elem := ?_
      cofinal := ?_
      small := ?_
      bounded := ?_
      ord_agree := ?_ }
  · exact fun _ => ⟨m.elementary, m.separation, fix⟩
  · exact fun _ => cofinal
  · exact fun _ _ => small
  · exact fun _ _ => bounded
  · intro _ _ _ x _
    rfl

theorem reinhardt_singleton_test
    (m : ModelOfZFJ A) (k X P z U : M) (o : Ord A.mem k) (fix : A.j k = k)
    (low : Trans A.mem X) (power : Power A.mem P k)
    (cofinal : Covers A.mem X A.j)
    (small : LocalApp A.mem X A.j A.j A.j)
    (bounded : App A.mem P A.j A.j A.j)
    (hz : A.mem z k) (s : Derived A.mem k z U A.j) :
    A.j U = U ↔ A.j (A.j z) = A.j z := by
  let F := reinhardt_singleton_family m k X P o fix low power cofinal small bounded
  have sF : Derived A.mem k z U (F.act ()) := by
    change Derived A.mem k z U A.j
    exact s
  have h := F.test () () hz sF
  change A.j U = U ↔ A.j (A.j z) = A.j z at h
  exact h

theorem endpoint_seed_cannot_enter_bounded_test
    (m : ModelOfZFJ A) (k : M) : ¬ A.mem k k := m.core.irrefl k

#print axioms reinhardt_singleton_family
#print axioms reinhardt_singleton_test
#print axioms endpoint_seed_cannot_enter_bounded_test

end RJ.Fork
