import Bound48

/- 第 48 轮。在模型中构造一个统一严格上界，由此排除有固定共尾度的首降。 -/
set_option autoImplicit false
namespace Bk.SeedProof
noncomputable section
variable {V : Type} [ZF V] {j : V → V} {k b U P M r c G χ Q : V}

def Jump (j : V → V) (x : V) : Prop := ∃ w, w ∈ j x ∧ ∀ y, y ∈ x → j y ∈ w
def HasFixedCof (j : V → V) (x : V) : Prop :=
  ∃ a, Ord a ∧ j a = a ∧ ∃ f, Cof a x f

theorem Map.notDown (J : Map j) {a : V} (ha : Ord a) :
    ∀ x, x ∈ a → x ⊆ j x := by
  obtain ⟨e,h⟩ := J.restrictGraph a
  have ho : ∀ x, x ∈ a → Ord (j x) := fun x hx =>
    (J.formula (name x).ord).mp (ha.mem hx)
  have step : ∀ x, x ∈ a → x ⊆ Bk.app e x := by
    refine ha.induction (fun x => x ⊆ Bk.app e x) (by definable) ?_
    intro x hx ih y hy
    have hya := ha.mem_trans hx hy
    have hs := ih y hy
    rw [h _ hya] at hs
    rw [h _ hx]
    exact (ho x hx).subset_mem (ha.mem hya) ((J.mem y x).mp hy) hs
  intro x hx
  rw [← h x hx]
  exact step _ hx

theorem Jump.excludes_fixed (h : Jump j χ) (J : Map j) (ho : Ord χ) :
    ¬HasFixedCof j χ := by
  obtain ⟨w,hw,hub⟩ := h
  rintro ⟨a,ha,fixa,f,hf⟩
  have co : Cof (j a) (j χ) (j f) :=
    (J.formula ((name a).cof (name χ) (name f))).mp hf
  rw [fixa] at co
  obtain ⟨x,hx,hlt⟩ := co.2.2 w hw
  have hmem := (J.mem _ _).mp hx
  rw [fixa] at hmem
  have hcmp := ((ha.mem hx).subset_iff (ha.mem hmem)).mp (J.notDown ha x hx)
  have low : app (j f) (j x) ∈ w := by
    rw [← J.app]
    exact hub _ (hf.1.app hx)
  have jw : Ord (j χ) := (J.formula (name χ).ord).mp ho
  apply mem_asymm hlt
  rcases hcmp with hlt'|heq
  · exact (jw.mem hw).mem_trans low (co.2.1 x hx _ hmem hlt')
  · rw [heq]
    exact low

theorem jump_from_rank (J : Map j) (hk : Critical j k) (hb : b ∈ j k) (hkb : k ⊆ b)
    (s : Scale k r M) (hp : Rows k r M P) (hu : Derived j k b U)
    (ord : Ord χ) (hs : χ ⊆ app (j r) b) (hq : Ranking k U P χ Q) :
    Jump j χ := by
  obtain ⟨e,he⟩ := diagram_exists J k
  obtain ⟨G,hG⟩ := J.restrictGraph P
  have U' : Ultra (j k) (j U) :=
    (J.formula ((name k).ultra (name U))).mp (hu.ultra J hb)
  let I := cap (repeatSet e k (j k) U) (tail (j k) b)
  have hI : I ∈ j U := hu.good J hk hb hkb he
  let t := fun c => ifSet (c ∈ I) (least (bounds G P (j r) c)) (∅ : V)
  have dt : T₁ t := by unfold t; definable
  have large : ∀ c, c ∈ I → t c ∈ bounds G P (j r) c := by
    intro c hc
    obtain ⟨hrep,hgt⟩ := mem_cap.mp hc
    obtain ⟨hck,heq⟩ := mem_repeat.mp hrep
    have huc : Derived j k c U := heq ▸ he.derived c
    have hreg := ((s.image J).1 _ hck).1
    have sm : χ ∈ app (j r) c :=
      hreg.1.subset_mem ord ((s.image J).2 _ hb _ hck (mem_tail.mp hgt).2) hs
    unfold t
    rw [ifSet_pos hc]
    exact column_bounded J huc hck hp hreg hq sm hG
  have row : ∀ c, c ∈ j k → t c ∈ app (j r) c := by
    intro c hc
    by_cases hm : c ∈ I
    · exact (mem_bounds.mp (large c hm)).1
    · unfold t
      rw [ifSet_neg hm]
      exact ((s.image J).1 c hc).1.2.1
  let T := graph (j k) t
  have hT : T ∈ j P := by
    apply ((hp.image J) T).mpr
    exact ⟨isFun_graph dt (fun c hc => ((s.image J).1 _ hc).2 _ (row _ hc)),
      fun c hc => by unfold T; rw [app_graph dt hc]; exact row c hc⟩
  have rq := hq.image J
  refine ⟨app (j Q) T, rq.1.app hT,?_⟩
  intro y hy
  obtain ⟨f,hf,heq⟩ := hq.2.1 _ hy
  rw [← heq,J.app]
  apply (rq.2.2 (j f) ((J.mem _ _).mp hf) _ hT).mpr
  apply U'.mono hI _ (fun _ hz => (mem_less.mp hz).1)
  intro c hc
  have hc' := U'.sub_of_mem hI c hc
  have hh := (mem_bounds.mp (large _ hc)).2 _ hf
  rw [hG _ hf] at hh
  apply mem_less.mpr
  exact ⟨hc',by unfold T; rw [app_graph dt hc']; exact hh⟩

theorem quotient_jump (J : Map j) (hk : Critical j k) (hb : b ∈ j k) (hkb : k ⊆ b)
    (s : Scale k r M) (hp : Rows k r M P) (hu : Derived j k b U) :
    Ord (height k U P) ∧ height k U P ⊆ app (j r) b ∧
    Ranking k U P (height k U P) (ranks k U P) ∧
    Jump j (height k U P) ∧ ¬HasFixedCof j (height k U P) := by
  obtain ⟨ho,hs,hq⟩ := hu.quotient J hp hb ((s.image J).1 _ hb).1.1
  have jump := jump_from_rank J hk hb hkb s hp hu ho hs hq
  exact ⟨ho,hs,hq,jump,jump.excludes_fixed J ho⟩

theorem critical_equality (J : Map j) (hk : Critical j k) (s : Scale k r M)
    (hp : Rows k r M P) (hu : Derived j k k U)
    (prior : height k U P ∈ app (j r) k → HasFixedCof j (height k U P)) :
    height k U P = app (j r) k := by
  obtain ⟨ho,hs,_,_,no⟩ := quotient_jump J hk hk.2.1 (fun _ h => h) s hp hu
  exact ((ho.subset_iff ((s.image J).1 _ hk.2.1).1.1).mp hs).resolve_left
    (fun h => no (prior h))

/-- 接口可直接用于隶属语言的任意一阶 ZF 模型。不要求外部良基。 -/
theorem model_jump {W : Type} [Membership W W] (m : ModelsZF W) :
    letI := m.interface
    ∀ {p : W → W} {a v t bnd : W}, Map p → Critical p a →
      v ∈ p a → a ⊆ v → Scale a t bnd →
      ∃ D, Derived p a v D ∧
        Jump p (height a D (product a t bnd)) ∧
        ¬HasFixedCof p (height a D (product a t bnd)) := by
  letI := m.interface
  intro p a v t bnd jp ha hv hav hsc
  obtain ⟨D,hD⟩ := derived_exists jp a v
  obtain ⟨_,_,_,hjump,hcf⟩ := quotient_jump jp ha hv hav hsc (productRows a t bnd) hD
  exact ⟨D,hD,hjump,hcf⟩

#print axioms quotient_jump
#print axioms critical_equality
#print axioms model_jump
end
end Bk.SeedProof
