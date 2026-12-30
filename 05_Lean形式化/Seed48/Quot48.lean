import Repeat48

/- 在任意一阶模型中从种子处的取值建立真商秩。 -/
set_option autoImplicit false
namespace Bk.SeedProof
noncomputable section
variable {V : Type} [ZF V] {j : V → V} {k b U P M r c : V}

def rel (k U f g : V) : Prop := less k f g ∈ U
def ranks (k U P : V) := rank P (rel k U)
def height (k U P : V) := repl P (app (ranks k U P))

theorem rel_df {Γ : Ctx V} {a d f g : Γ.I → V} (da : DT Γ a) (dd : DT Γ d)
    (df : DT Γ f) (dg : DT Γ g) :
    DP Γ (fun i => rel (a i) (d i) (f i) (g i)) := by unfold rel; definable
theorem ranks_df {Γ : Ctx V} {a d p : Γ.I → V} (da : DT Γ a) (dd : DT Γ d)
    (dp : DT Γ p) :
    DT Γ (fun i => ranks (a i) (d i) (p i)) := by unfold ranks; definable
theorem height_df {Γ : Ctx V} {a d p : Γ.I → V} (da : DT Γ a) (dd : DT Γ d)
    (dp : DT Γ p) :
    DT Γ (fun i => height (a i) (d i) (p i)) := by unfold height; definable

theorem mem_height {z : V} :
    z ∈ height k U P ↔ ∃ f, f ∈ P ∧ z = app (ranks k U P) f := by
  unfold height
  apply mem_repl
  definable

theorem Derived.cmp (hu : Derived j k b U) (J : Map j) (hb : b ∈ j k)
    (f g : V) : rel k U f g ↔ app (j f) b ∈ app (j g) b := by
  have hlt : j (less k f g) = less (j k) (j f) (j g) :=
    J.term ((name k).lt (name f) (name g))
  unfold rel
  rw [hu,hlt,mem_less]
  exact ⟨fun h => h.2.2,
    fun h => ⟨fun _ hx => (mem_less.mp hx).1,hb,h⟩⟩

theorem Rows.image (hp : Rows k r M P) (J : Map j) :
    Rows (j k) (j r) (j M) (j P) :=
  (J.formula ((name k).rows (name r) (name M) (name P))).mp hp
theorem Rows.value (hp : Rows k r M P) (J : Map j) (hb : b ∈ j k)
    {f : V} (hf : f ∈ P) : app (j f) b ∈ app (j r) b :=
  (((hp.image J) _).mp ((J.mem _ _).mp hf)).2 _ hb

theorem Derived.quotient (hu : Derived j k b U) (J : Map j) (hp : Rows k r M P)
    (hb : b ∈ j k) (hr : Ord (app (j r) b)) :
    Ord (height k U P) ∧ height k U P ⊆ app (j r) b ∧
    Ranking k U P (height k U P) (ranks k U P) := by
  obtain ⟨G,hG⟩ := J.restrictGraph P
  let m := fun f => app (app G f) b
  have dm : T₁ m := by unfold m; definable
  have hc : ∀ f, f ∈ P → ∀ g, g ∈ P → (rel k U f g ↔ m f ∈ m g) := by
    intro f hf g hg
    unfold m
    rw [hG _ hf,hG _ hg]
    exact hu.cmp J hb f g
  have hi : ∀ f, f ∈ P → m f ∈ app (j r) b := by
    intro f hf
    unfold m
    rw [hG _ hf]
    exact hp.value J hb hf
  have ho := fun f hf => hr.mem (hi f hf)
  have hl := fun f hf g hg => (hc f hf g hg).mp
  have wf := WFOn.of_measure P (rel k U) m dm ho hl
  have dr : D₂ (rel k U) := by definable
  have hme : ∀ f, f ∈ P → app (ranks k U P) f ∈ height k U P :=
    fun f hf => mem_height.mpr ⟨f,hf,rfl⟩
  have hOrd : Ord (height k U P) := by
    constructor
    · intro z hz t ht
      obtain ⟨f,hf,rfl⟩ := mem_height.mp hz
      obtain ⟨g,hg,e⟩ := wf.rank_below dr hf ht
      exact mem_height.mpr ⟨g,hg,e.symm⟩
    · intro z hz
      obtain ⟨f,hf,rfl⟩ := mem_height.mp hz
      exact (wf.rankOrd dr hf).1
  refine ⟨hOrd,?_,isFun_rank dr hme,?_,?_⟩
  · intro z hz
    obtain ⟨f,hf,rfl⟩ := mem_height.mp hz
    exact hr.subset_mem (wf.rankOrd dr hf) (hi f hf) (wf.rank_le dr m dm ho hl hf)
  · intro z hz
    obtain ⟨f,hf,hz⟩ := mem_height.mp hz
    exact ⟨f,hf,hz.symm⟩
  · intro f hf g hg
    refine ⟨?_,fun lt => wf.rank_lt dr hf hg lt⟩
    intro lt
    apply (hc _ hf _ hg).mpr
    rcases (ho f hf).trichotomy (ho g hg) with l|u|l
    · exact l
    · have eq : app (ranks k U P) f = app (ranks k U P) g := by
        apply ext
        intro z
        unfold ranks
        rw [wf.rank_mem_iff dr hf,wf.rank_mem_iff dr hg]
        apply exists_congr
        intro v
        apply and_congr_right
        intro hv
        rw [hc v hv f hf,hc v hv g hg,u]
      exact False.elim (mem_not_self _ (eq ▸ lt : app (ranks k U P) g ∈ app (ranks k U P) g))
    · exact False.elim (mem_asymm lt (wf.rank_lt dr hg hf ((hc _ hg _ hf).mpr l)))

theorem Ranking.image {Q χ : V} (h : Ranking k U P χ Q) (J : Map j) :
    Ranking (j k) (j U) (j P) (j χ) (j Q) :=
  (J.formula ((name k).ranking (name U) (name P) (name χ) (name Q))).mp h

end
end Bk.SeedProof
