import Transfer48

/- 只假定完整的纯初等性和集合限制图。内部超滤子由种子导出。 -/
set_option autoImplicit false
namespace Bk.SeedProof
noncomputable section
variable {V : Type} [ZF V] {j : V → V} {k b e U c : V}

def Critical (j : V → V) (k : V) : Prop :=
  Ord k ∧ k ∈ j k ∧ ∀ x, x ∈ k → j x = x
def Derived (j : V → V) (k b U : V) : Prop :=
  ∀ X : V, X ∈ U ↔ X ⊆ k ∧ b ∈ j X
def Diagram (j : V → V) (k e : V) : Prop := ∀ X : V, X ⊆ k → app e X = j X
def repeatSet (e k B U : V) := sep B (fun x => trace e k x = U)

theorem repeatSet_df {Γ : Ctx V} {g a d w : Γ.I → V} (dg : DT Γ g) (da : DT Γ a)
    (dd : DT Γ d) (dw : DT Γ w) :
    DT Γ (fun i => repeatSet (g i) (a i) (d i) (w i)) := by
  unfold repeatSet
  definable
theorem mem_repeat {B : V} : c ∈ repeatSet e k B U ↔ c ∈ B ∧ trace e k c = U := by
  unfold repeatSet
  apply mem_sep
  definable

theorem diagram_exists (J : Map j) (k : V) : ∃ e : V, Diagram j k e := by
  obtain ⟨e,h⟩ := J.restrictGraph (pow k)
  exact ⟨e,fun X hx => h X (mem_pow.mpr hx)⟩
theorem Diagram.derived (h : Diagram j k e) (x : V) : Derived j k x (trace e k x) := by
  intro X
  rw [mem_trace]
  exact and_congr_right fun hx => by rw [h X hx]
theorem derived_exists (J : Map j) (k b : V) : ∃ U : V, Derived j k b U := by
  obtain ⟨e,h⟩ := diagram_exists J k
  exact ⟨_,h.derived b⟩

theorem Derived.ultra (hu : Derived j k b U) (J : Map j) (hb : b ∈ j k) :
    Ultra k U := by
  refine ⟨fun X hx => mem_pow.mpr ((hu X).mp hx).1,
    (hu k).mpr ⟨fun _ hz => hz,hb⟩,?_,?_⟩
  · intro X Y hx hy
    have hs : cap X Y ⊆ k := fun _ h => hx _ (mem_cap.mp h).1
    have hcap : j (cap X Y) = cap (j X) (j Y) := J.term ((name X).cap (name Y))
    rw [hu, hu, hu,hcap,mem_cap]
    exact ⟨fun h => ⟨⟨hx,h.2.1⟩,⟨hy,h.2.2⟩⟩,fun h => ⟨hs,h.1.2,h.2.2⟩⟩
  · intro X hx
    have hs : diff k X ⊆ k := fun _ h => (mem_diff.mp h).1
    have hd : j (diff k X) = diff (j k) (j X) := J.term ((name k).diff (name X))
    rw [hu,hu,hd,mem_diff]
    exact ⟨fun h hn => h.2.2 hn.2,fun h => ⟨hs,hb,fun he => h ⟨hx,he⟩⟩⟩

theorem pow_fixed (J : Map j) {a : V} (ha : j a = a)
    (hf : ∀ x, x ∈ a → j x = x) : ∀ y, y ∈ pow a → j y = y := by
  intro y hy
  have hsub : y ⊆ a := mem_pow.mp hy
  have hsub' := (J.sub y a).mp hsub
  rw [ha] at hsub'
  apply ext
  intro x
  constructor
  · intro hx
    exact (J.mem x y).mpr (by rw [hf x (hsub' _ hx)]; exact hx)
  · intro hx
    have ht := (J.mem x y).mp hx
    rw [hf x (hsub _ hx)] at ht
    exact ht

theorem Critical.fixedLow (hk : Critical j k) (J : Map j) {i : V} (hi : i ∈ k) :
    j (pow (pow i)) = pow (pow i) ∧ ∀ x, x ∈ pow (pow i) → j x = x := by
  have h := hk.2.2 i hi
  have h1 : j (pow i) = pow i := by rw [J.pow,h]
  exact ⟨by rw [J.pow,h1],
    pow_fixed J h1 (pow_fixed J h (fun _ hx => hk.2.2 _ (hk.1.mem_trans hi hx)))⟩

theorem Derived.low (hu : Derived j k b U) (J : Map j) (hk : Critical j k) (hb : b ∈ j k) :
    AllLow k U := by
  intro i hi f hf
  obtain ⟨h1,h2⟩ := hk.fixedLow J hi
  have he := ((J.funGraph _ _ _).mp hf).app hb
  rw [h1] at he
  let E := app (j f) b
  refine ⟨E,he,(hu _).mpr ⟨fun _ ht => (mem_fiber.mp ht).1,?_⟩⟩
  have hfi : j (fiber k f E) = fiber (j k) (j f) (j E) :=
    J.term ((name k).fib (name f) (name E))
  rw [hfi, h2 _ he]
  exact mem_fiber.mpr ⟨hb,rfl⟩

theorem Derived.tails (hu : Derived j k b U) (J : Map j) (hk : Critical j k)
    (hb : b ∈ j k) (hkb : k ⊆ b) : AllTails k U := by
  intro i hi
  refine (hu _).mpr ⟨fun _ ht => (mem_tail.mp ht).1,?_⟩
  have ht : j (tail k i) = tail (j k) (j i) :=
    J.term ((name k).sep (r := fun (v : V → V) z => v i ∈ z) ((name i).old.mem Tr.last))
  rw [ht,hk.2.2 _ hi]
  exact mem_tail.mpr ⟨hb,hkb i hi⟩

theorem Derived.repeat (hu : Derived j k b U) (J : Map j) (hk : Critical j k)
    (hb : b ∈ j k) (h : Diagram j k e) : repeatSet e k (j k) U ∈ j U := by
  have U' : Ultra (j k) (j U) :=
    (J.formula ((name k).ultra (name U))).mp (hu.ultra J hb)
  have lo : AllLow (j k) (j U) :=
    (J.formula ((name k).low (name U))).mp (hu.low J hk hb)
  let F := graph (j k) (trace e k)
  have df : T₁ (trace e k) := by definable
  have hF : IsFun F (j k) (pow (pow k)) :=
    isFun_graph df (fun c _ => mem_pow.mpr (trace_sub e k c))
  obtain ⟨E,hE,hB⟩ := lo k hk.2.1 F hF
  have row : ∀ c, c ∈ fiber (j k) F E → trace e k c = E := by
    intro c hc
    obtain ⟨hc0,hc1⟩ := mem_fiber.mp hc
    exact (app_graph df hc0).symm.trans hc1
  have same : E = U := by
    apply ext
    intro X
    by_cases hx : X ⊆ k
    · have claim : X ∈ E ↔ j X ∈ j U := by
        constructor
        · intro he
          exact U'.mono hB (fun c hc => by
            have q : X ∈ trace e k c := (row c hc).symm ▸ he
            exact (((h.derived c) X).mp q).2) ((J.sub X k).mp hx)
        · intro hm
          obtain ⟨c,hc⟩ := exists_mem (show cap (fiber (j k) F E) (j X) ≠ ∅ from
            fun he => U'.not_empty (he ▸ U'.cap_mem hB hm))
          obtain ⟨hc1,hc2⟩ := mem_cap.mp hc
          rw [← row c hc1]
          exact ((h.derived c) X).mpr ⟨hx,hc2⟩
      exact claim.trans (J.mem X U).symm
    · exact iff_of_false (fun he => hx (mem_pow.mp ((mem_pow.mp hE) _ he)))
        (fun hx' => hx ((hu X).mp hx').1)
  exact U'.mono hB (fun c hc => mem_repeat.mpr
    ⟨(mem_fiber.mp hc).1,(row c hc).trans same⟩)
    (fun _ h0 => (mem_repeat.mp h0).1)

theorem Derived.good (hu : Derived j k b U) (J : Map j) (hk : Critical j k)
    (hb : b ∈ j k) (hkb : k ⊆ b) (h : Diagram j k e) :
    cap (repeatSet e k (j k) U) (tail (j k) b) ∈ j U := by
  have U' : Ultra (j k) (j U) :=
    (J.formula ((name k).ultra (name U))).mp (hu.ultra J hb)
  have ht : AllTails (j k) (j U) :=
    (J.formula ((name k).tails (name U))).mp (hu.tails J hk hb hkb)
  exact U'.cap_mem (hu.repeat J hk hb h) (ht b hb)

#print axioms Derived.repeat
#print axioms Derived.good
end
end Bk.SeedProof
