/-
  方向三：正规理想、全局分离集合、HOD-Kunen 可和性门槛与核心障碍定理（N1–N4）的抽象形式化验证
  注意：本文件仅在纯 Lean 4 内核中验证抽象逻辑与代数推论，
  不形式化 ZF(j)、类初等嵌入 j、HOD 构造或集合论不一致性。
-/

namespace Direction3

/-- 抽象集合代数上的真理想：向下封闭、对二元并封闭，且不含全集。 -/
structure Ideal (α : Type) where
  mem : (α → Prop) → Prop
  downward : ∀ {A B : α → Prop}, (∀ x, A x → B x) → mem B → mem A
  union_closed : ∀ {A B : α → Prop}, mem A → mem B → mem (fun x => A x ∨ B x)
  proper : ¬ mem (fun _ => True)

/-- 理想意义下的正集：不属于理想。 -/
def Ideal.Positive {α : Type} (I : Ideal α) (S : α → Prop) : Prop :=
  ¬ I.mem S

/-- 判据 S1（抽象版）：若操作 J 保持理想 I（即 S ∈ I ↔ J(S) ∈ I），
    则不存在集合 S 同时满足 S 为正且 J(S) 落入理想 I。 -/
theorem criterion_S1_invariant_separator
    {α : Type} (I : Ideal α) (J : (α → Prop) → (α → Prop))
    (hInv : ∀ A, I.mem A ↔ I.mem (J A))
    (S : α → Prop)
    (hPos : I.Positive S)
    (hNeg : I.mem (J S)) : False := by
  exact hPos ((hInv S).mpr hNeg)

/-- 判据 S2（抽象版）：若投影/前推操作 Π 保持正性，
    则不存在集合 S 满足 S 为正且 Π(S) 落入理想 I。 -/
theorem criterion_S2_projection_separator
    {α : Type} (I : Ideal α) (Pi : (α → Prop) → (α → Prop))
    (hPres : ∀ A, I.Positive A → I.Positive (Pi A))
    (S : α → Prop)
    (hPos : I.Positive S)
    (hNeg : I.mem (Pi S)) : False := by
  exact hPres S hPos hNeg

/-- 抽象弱正规理想：在任意正集 S 上，任何退缩函数 f（满足 ∀ x ∈ S, f x < x）
    必存在某个上界 γ，使得 {x ∈ S | f x < γ} 为正。 -/
structure WeaklyNormalIdeal (α : Type) (lt : α → α → Prop) extends Ideal α where
  weak_normal :
    ∀ (S : α → Prop) (f : α → α),
      toIdeal.Positive S →
      (∀ x, S x → lt (f x) x) →
      ∃ γ : α, toIdeal.Positive (fun x => S x ∧ lt (f x) γ)

/-- 判据 S3（抽象版）：在弱正规理想中，若退缩函数 f 在正集 S 上的所有初段原像均在理想中，
    则直接推出矛盾。 -/
theorem criterion_S3_regressive_contradiction
    {α : Type} {lt : α → α → Prop}
    (I : WeaklyNormalIdeal α lt)
    (S : α → Prop) (f : α → α)
    (hPos : I.toIdeal.Positive S)
    (hReg : ∀ x, S x → lt (f x) x)
    (hAllSmall : ∀ γ : α, I.toIdeal.mem (fun x => S x ∧ lt (f x) γ)) : False := by
  rcases I.weak_normal S f hPos hReg with ⟨γ, hγPos⟩
  exact hγPos (hAllSmall γ)

/-- 判据 S4（抽象版）：跨模型正负错位归约。
    若 S 在 I_H 中为正而在 I_V 中为负，则不可能存在 I_V 到 I_H 的包含关系。 -/
theorem criterion_S4_cross_model_mismatch
    {α : Type} (I_H I_V : Ideal α)
    (S : α → Prop)
    (hPosH : I_H.Positive S)
    (hNegV : I_V.mem S)
    (hSub : ∀ A, I_V.mem A → I_H.mem A) : False := by
  exact hPosH (hSub S hNegV)

/-- 抽象 ω-Jónsson 函数结构：在集合家族 Large 上，
    对任意大集 C，F 在 C 的可数子集上的像覆盖整个域 α。 -/
structure OmegaJonsson (α : Type) (Large : (α → Prop) → Prop) where
  F : (Nat → α) → α
  surj : ∀ (C : α → Prop), Large C → ∀ y : α, ∃ s : Nat → α, (∀ n, C (s n)) ∧ F s = y

/-- 定理 K1（抽象版，HOD-Kunen 临界门槛）：
    设 j : α → α 不是满射（存在临界点 κ ∉ ran(j)），
    且存在 ω-Jónsson 函数 jF，使得 jF 在 ran(j) 中的可数序列上取值仍在 ran(j) 内。
    则任何满足 C ⊆ ran(j) 的集合 C 都不能是 Large 集。 -/
theorem theorem_K1_no_large_subset_in_range
    {α : Type} {Large : (α → Prop) → Prop}
    (j : α → α)
    (κ : α) (hCrit : ∀ x : α, j x ≠ κ)
    (jF : OmegaJonsson α Large)
    (hClosed : ∀ s : Nat → α, (∀ n, ∃ x, j x = s n) → ∃ y, j y = jF.F s)
    (C : α → Prop)
    (hSub : ∀ z, C z → ∃ x, j x = z)
    (hLarge : Large C) : False := by
  rcases jF.surj C hLarge κ with ⟨s, hsC, hsEq⟩
  have hsRan : ∀ n, ∃ x, j x = s n := fun n => hSub (s n) (hsC n)
  rcases hClosed s hsRan with ⟨y, hy⟩
  rw [hsEq] at hy
  exact hCrit y hy

/-- 定理 K3（抽象版，ω-可和性直接归约到 K1）：
    若可数族 A : Nat → (α → Prop) 的每一层都包含在 ran(j) 中，
    且其并 ⋃_n A n 是 Large 集，则直接矛盾。 -/
theorem theorem_K3_omega_summability_contradiction
    {α : Type} {Large : (α → Prop) → Prop}
    (j : α → α)
    (κ : α) (hCrit : ∀ x : α, j x ≠ κ)
    (jF : OmegaJonsson α Large)
    (hClosed : ∀ s : Nat → α, (∀ n, ∃ x, j x = s n) → ∃ y, j y = jF.F s)
    (A : Nat → α → Prop)
    (hEachSub : ∀ n z, A n z → ∃ x, j x = z)
    (hUnionLarge : Large (fun z => ∃ n, A n z)) : False := by
  apply theorem_K1_no_large_subset_in_range j κ hCrit jF hClosed (fun z => ∃ n, A n z)
  · intro z ⟨n, hnz⟩
    exact hEachSub n z hnz
  · exact hUnionLarge

/-- 定理 N1(1)（抽象版，全称包络被下包络闭点清空）：
    若对每个 ξ < α 均存在 p ∈ P 使 p(ξ) < α（不对称序），
    则不存在 ξ < α 使得对所有 p ∈ P 都有 α < p(ξ)。 -/
theorem theorem_N1_universal_envelope_empty
    {α P : Type} (lt : α → α → Prop)
    (hAsym : ∀ a b, lt a b → ¬ lt b a)
    (eval : P → α → α)
    (α0 : α)
    (hClosedMin : ∀ ξ, lt ξ α0 → ∃ p : P, lt (eval p ξ) α0) :
    ¬ ∃ ξ, lt ξ α0 ∧ ∀ p : P, lt α0 (eval p ξ) := by
  rintro ⟨ξ, hξ, hAll⟩
  rcases hClosedMin ξ hξ with ⟨p, hp⟩
  exact hAsym (eval p ξ) α0 hp (hAll p)

/-- 定理 N2（抽象版，V-侧弱正规理想对 S_c 的绝对排斥）：
    设 I_V 是包含所有有界集的弱正规理想。若函数 r 在 S 上退缩，
    且对每个上界 γ，初段原像 {x ∈ S | r x < γ} 均被某个界 b(γ) 界住，
    则 S 不可能在 I_V 中为正（在经典逻辑下即 S ∈ I_V）。 -/
theorem theorem_N2_V_weakly_normal_rejects_Sc
    {α : Type} {lt : α → α → Prop}
    (I_V : WeaklyNormalIdeal α lt)
    (hBoundedInIdeal : ∀ β : α, I_V.toIdeal.mem (fun x => lt x β))
    (S : α → Prop) (r : α → α) (b : α → α)
    (hReg : ∀ x, S x → lt (r x) x)
    (hPreimageBounded : ∀ γ x, S x → lt (r x) γ → lt x (b γ)) :
    ¬ I_V.toIdeal.Positive S := by
  intro hPos
  rcases I_V.weak_normal S r hPos hReg with ⟨γ, hγPos⟩
  have hSmall : I_V.toIdeal.mem (fun x => S x ∧ lt (r x) γ) := by
    apply I_V.toIdeal.downward (B := fun x => lt x (b γ))
    · intro x ⟨hxS, hxr⟩
      exact hPreimageBounded γ x hxS hxr
    · exact hBoundedInIdeal (b γ)
  exact hγPos hSmall

/-- 定理 N4（抽象版，尾列固定性对 HOD 大集覆盖 ran(Q_i) 的统一排斥）：
    对任意 Large 集 C，只要存在尾列图 Q_i 固定 F（使 F 在 ran(Q_i) 可数序列上封闭）
    且具有临界点 κ_i ∉ ran(Q_i)，则 C 必然不包含于 ran(Q_i)。 -/
theorem theorem_N4_tail_fixity_blocks_range_cover
    {α : Type} {Large : (α → Prop) → Prop}
    (Q : Nat → α → α)
    (κ : Nat → α)
    (hCrit : ∀ i x, Q i x ≠ κ i)
    (F : OmegaJonsson α Large)
    (C : α → Prop)
    (hLarge : Large C)
    (N : Nat)
    (hTailClosed : ∀ i, i ≥ N → ∀ s : Nat → α,
      (∀ n, ∃ x, Q i x = s n) → ∃ y, Q i y = F.F s) :
    ∀ i, i ≥ N → ¬ (∀ z, C z → ∃ x, Q i x = z) := by
  intro i hi hSub
  exact theorem_K1_no_large_subset_in_range (Q i) (κ i) (hCrit i) F (hTailClosed i hi) C hSub hLarge

#print axioms criterion_S1_invariant_separator
#print axioms criterion_S2_projection_separator
#print axioms criterion_S3_regressive_contradiction
#print axioms criterion_S4_cross_model_mismatch
#print axioms theorem_K1_no_large_subset_in_range
#print axioms theorem_K3_omega_summability_contradiction
#print axioms theorem_N1_universal_envelope_empty
#print axioms theorem_N2_V_weakly_normal_rejects_Sc
#print axioms theorem_N4_tail_fixity_blocks_range_cover

end Direction3
