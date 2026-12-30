import Cof48

/- 指定层的命中表只给出整个值域，不给出按各纤维编号的取代表函数。 -/
set_option autoImplicit false
namespace Bk.SeedProof
noncomputable section
variable {V : Type} [ZF V] {j : V → V} {k b U P M r a χ Q X δ R : V}

def HitBelow (δ X P : V) : Prop :=
  ∀ a, a ∈ δ → ∀ F, IsFun F a (pow P) → (∀ z, z ∈ a → app F z ≠ ∅) →
    ∃ L, L ⊆ X ∧ ∃ T, IsFun T L P ∧
      ∀ z, z ∈ a → ∃ x, x ∈ L ∧ app T x ∈ app F z

def SmallRows (X k r : V) : Prop :=
  ∀ i, i ∈ k → ∀ L, L ⊆ X → ∀ g, IsFun g L (app r i) → StrictBound L (app r i) g

def ClosedPart (j : V → V) (δ R : V) : Prop :=
  Ord δ ∧ Ord R ∧ ∀ a, Regular a → a ∈ R → δ ⊆ a → j a = a

theorem hit_ranks {f : V} (hit : HitBelow δ X P) (ha : a ∈ δ)
    (hf : IsFun f a χ) (hq : Ranking k U P χ Q) :
    ∃ L, L ⊆ X ∧ ∃ T, IsFun T L P ∧
      ∀ z, z ∈ a → ∃ x, x ∈ L ∧ app Q (app T x) = app f z := by
  let A := fun z => fiber P Q (app f z)
  have d : T₁ A := by unfold A; definable
  have hA : IsFun (graph a A) a (pow P) :=
    isFun_graph d (fun z _ => mem_pow.mpr (fun _ hx => (mem_fiber.mp hx).1))
  have hn : ∀ z, z ∈ a → app (graph a A) z ≠ ∅ := by
    intro z hz
    rw [app_graph d hz]
    obtain ⟨g,hg,he⟩ := hq.2.1 _ (hf.app hz)
    exact neEmpty_of_mem (mem_fiber.mpr ⟨hg,he⟩)
  obtain ⟨L,hL,T,hT,hs⟩ := hit _ ha _ hA hn
  refine ⟨L,hL,T,hT,?_⟩
  intro z hz
  obtain ⟨x,hx,hm⟩ := hs _ hz
  rw [app_graph d hz] at hm
  exact ⟨x,hx,(mem_fiber.mp hm).2⟩

theorem hit_domination {L T : V} (s : Scale k r M) (hp : Rows k r M P)
    (sm : SmallRows X k r) (hL : L ⊆ X) (hT : IsFun T L P) :
    ∃ g, g ∈ P ∧ ∀ x, x ∈ L → ∀ i, i ∈ k → app (app T x) i ∈ app g i := by
  let t := fun i => least (bounds T L r i)
  have dt : T₁ t := by unfold t; definable
  have good : ∀ i, i ∈ k → t i ∈ bounds T L r i := by
    intro i hi
    let H := fun x => app (app T x) i
    have d : T₁ H := by unfold H; definable
    obtain ⟨u,hu,hle⟩ := sm i hi L hL _ (isFun_graph d
      (fun x hx => ((hp _).mp (hT.app hx)).2 i hi))
    have hmem : u ∈ bounds T L r i := by
      apply mem_bounds.mpr
      refine ⟨hu,?_⟩
      intro x hx
      have h := hle _ hx
      rw [app_graph d hx] at h
      exact h
    exact least_mem (s.1 i hi).1.1 (fun _ hx => (mem_bounds.mp hx).1)
      (neEmpty_of_mem hmem)
  have row := fun i hi => (mem_bounds.mp (good i hi)).1
  refine ⟨graph k t,(hp _).mpr ⟨isFun_graph dt
    (fun i hi => (s.1 _ hi).2 _ (row _ hi)),?_⟩,?_⟩
  · intro i hi
    rw [app_graph dt hi]
    exact row _ hi
  · intro x hx i hi
    rw [app_graph dt hi]
    exact (mem_bounds.mp (good _ hi)).2 _ hx

theorem excludes_low {f : V} (hu : Ultra k U) (s : Scale k r M) (hp : Rows k r M P)
    (hit : HitBelow δ X P) (sm : SmallRows X k r) (hq : Ranking k U P χ Q)
    (hf : Unbd a χ f) : a ∉ δ := by
  intro ha
  obtain ⟨L,hL,T,hT,hs⟩ := hit_ranks hit ha hf.1 hq
  obtain ⟨g,hg,hh⟩ := hit_domination s hp sm hL hT
  apply hf.2
  refine ⟨app Q g,hq.1.app hg,?_⟩
  intro z hz
  obtain ⟨x,hx,he⟩ := hs z hz
  rw [←he]
  apply (hq.2.2 _ (hT.app hx) _ hg).mpr
  exact hu.mono hu.2.1 (fun i hi => mem_less.mpr ⟨hi,hh x hx i hi⟩)
    (fun _ hi => (mem_less.mp hi).1)

theorem Jump.nonempty (h : Jump j χ) (J : Map j) : χ ≠ ∅ := by
  intro e
  obtain ⟨w,hw,_⟩ := h
  have h0 : j (∅ : V) = ∅ := J.term Tr.empty
  rw [e,h0] at hw
  exact not_mem_empty _ hw

theorem cofinal_floor (J : Map j) (hk : Critical j k) (hb : b ∈ j k) (hkb : k ⊆ b)
    (s : Scale k r M) (hp : Rows k r M P) (hu : Derived j k b U)
    (hit : HitBelow δ X P) (sm : SmallRows X k r) (hc : ClosedPart j δ R) :
    let y := height k U P
    Ord y ∧ y ⊆ app (j r) b ∧ Jump j y ∧
    ∃ t, Regular t ∧ R ⊆ t ∧ t ⊆ y ∧ j t ≠ t ∧ Minimal t y ∧ ∃ f, Unbd t y f := by
  obtain ⟨ho,hs,hq,hj,_⟩ := quotient_jump J hk hb hkb s hp hu
  obtain ⟨t,ht,hto,hm,f,hf⟩ := min_domain ho
  have hr := hm.regular hto ho (hj.nonempty J) (hj.limit J ho) hf
  have moves := hj.minMoves J ho hto hm hf
  have hlo := excludes_low (hu.ultra J hb) s hp hit sm hq hf
  have hδ : δ ⊆ t := by
    rcases hc.1.trichotomy hto with l|e|l
    · exact hto.mem_subset l
    · exact e ▸ (fun _ h => h)
    · exact False.elim (hlo l)
  refine ⟨ho,hs,hj,t,hr,?_,ht,moves,hm,f,hf⟩
  rcases hc.2.1.trichotomy hto with l|e|l
  · exact hto.mem_subset l
  · exact e ▸ (fun _ h => h)
  · exact False.elim (moves (hc.2.2 t hr l hδ))

theorem critical_height (J : Map j) (hk : Critical j k) (s : Scale k r M)
    (hp : Rows k r M P) (hu : Derived j k k U) (hit : HitBelow δ X P)
    (sm : SmallRows X k r) (hc : ClosedPart j δ (app (j r) k)) :
    height k U P = app (j r) k := by
  obtain ⟨_,hs,_,_,_,hl,ht,_⟩ := cofinal_floor J hk hk.2.1
    (fun _ h => h) s hp hu hit sm hc
  exact ext fun x => ⟨hs x,fun h => ht x (hl x h)⟩

#print axioms excludes_low
#print axioms cofinal_floor
#print axioms critical_height
end
end Bk.SeedProof
