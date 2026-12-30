import Quot48
/- 逐行上界在模型内按唯一的最小序数形成。 -/
set_option autoImplicit false
namespace Bk.SeedProof
noncomputable section
variable {V : Type} [ZF V] {j : V → V} {k b U P M r c G χ Q : V}

def Regular (x : V) : Prop :=
  Ord x ∧ (∅ : V) ∈ x ∧ ∀ i : V, i ∈ x → ∀ f, IsFun f i x →
    ∃ z, z ∈ x ∧ ∀ t, t ∈ i → app f t ∈ z
def Scale (k r M : V) : Prop :=
  (∀ i, i ∈ k → Regular (app r i) ∧ app r i ⊆ M) ∧
  (∀ i, i ∈ k → ∀ l, l ∈ k → i ∈ l → app r i ∈ app r l)
def product (k r M : V) :=
  sep (funcs k M) (fun f => ∀ i, i ∈ k → app f i ∈ app r i)
theorem productRows (k r M : V) : Rows k r M (product k r M) := by
  intro f
  unfold product
  rw [mem_sep (by definable),mem_funcs]
theorem Tr.reg {I A : Type} {v : I → A → V} {x : I → V} (a : Tr v x) :
    Pr v (fun i => Regular (x i)) := by
  unfold Regular
  apply Pr.and a.ord
  apply Pr.and (Tr.empty.mem a)
  apply Pr.all
  apply Pr.imp (Tr.last.mem a.old)
  apply Pr.all
  apply Pr.imp (Tr.last.funGraph Tr.last.old a.old.old)
  apply Pr.ex
  apply Pr.and (Tr.last.mem a.old.old.old)
  apply Pr.all
  exact (Tr.last.mem Tr.last.old.old.old).imp
    ((Tr.last.old.old.app Tr.last).mem Tr.last.old)
theorem Tr.scale {I A : Type} {v : I → A → V} {x y z : I → V}
    (a : Tr v x) (d : Tr v y) (p : Tr v z) : Pr v (fun i => Scale (x i) (y i) (z i)) := by
  unfold Scale
  apply Pr.and
  · apply Pr.all
    apply Pr.imp (Tr.last.mem a.old)
    exact (d.old.app Tr.last).reg.and ((d.old.app Tr.last).sub p.old)
  · apply Pr.all
    apply Pr.imp (Tr.last.mem a.old)
    apply Pr.all
    apply Pr.imp (Tr.last.mem a.old.old)
    exact (Tr.last.old.mem Tr.last).imp
      ((d.old.old.app Tr.last.old).mem (d.old.old.app Tr.last))
theorem Scale.image (s : Scale k r M) (J : Map j) : Scale (j k) (j r) (j M) :=
  (J.formula ((name k).scale (name r) (name M))).mp s

def column (G P Q c x : V) :=
  desc (fun y => ∃ f, f ∈ P ∧ app Q f = x ∧ app (app G f) c = y)

theorem column_df {Γ : Ctx V} {g p q a x : Γ.I → V} (dg : DT Γ g) (dp : DT Γ p)
    (dq : DT Γ q) (da : DT Γ a) (dx : DT Γ x) :
    DT Γ (fun i => column (g i) (p i) (q i) (a i) (x i)) := by unfold column; definable

theorem column_eq (J : Map j) (hu : Derived j k c U) (hc : c ∈ j k)
    (hp : Rows k r M P) (hr : Ord (app (j r) c)) (hq : Ranking k U P χ Q)
    (hG : ∀ f, f ∈ P → app G f = j f) {f : V} (hf : f ∈ P) :
    column G P Q c (app Q f) = app (j f) c := by
  unfold column
  refine desc_eq ⟨f,hf,rfl,by rw [hG _ hf]⟩ ?_
  rintro y ⟨g,hg,eg,hy⟩
  rw [hG _ hg] at hy
  rw [←hy]
  rcases (hr.mem (hp.value J hc hg)).trichotomy (hr.mem (hp.value J hc hf)) with l|eq|l
  · have lt := (hq.2.2 _ hg _ hf).mpr ((hu.cmp J hc g f).mpr l)
    rw [eg] at lt
    exact False.elim (mem_not_self _ lt)
  · exact eq
  · have lt := (hq.2.2 _ hf _ hg).mpr ((hu.cmp J hc f g).mpr l)
    rw [eg] at lt
    exact False.elim (mem_not_self _ lt)

def bounds (G P r' c : V) :=
  sep (app r' c) (fun z => ∀ f, f ∈ P → app (app G f) c ∈ z)
def least (A : V) := desc (fun z => z ∈ A ∧ ∀ t, t ∈ A → z ⊆ t)

theorem bounds_df {Γ : Ctx V} {g p r' a : Γ.I → V} (dg : DT Γ g) (dp : DT Γ p)
    (dr : DT Γ r') (da : DT Γ a) :
    DT Γ (fun i => bounds (g i) (p i) (r' i) (a i)) := by unfold bounds; definable
theorem least_df {Γ : Ctx V} {u : Γ.I → V} (du : DT Γ u) :
    DT Γ (fun i => least (u i)) := by unfold least; definable
theorem mem_bounds {z r' : V} : z ∈ bounds G P r' c ↔
    z ∈ app r' c ∧ ∀ f, f ∈ P → app (app G f) c ∈ z := by
  unfold bounds
  apply mem_sep
  definable
theorem least_mem {A x : V} (ho : Ord x) (hs : A ⊆ x) (hne : A ≠ ∅) :
    least A ∈ A := by
  obtain ⟨y,hy,hmin⟩ := ho.minimal hs hne
  unfold least
  rw [desc_eq (x := y) ⟨hy,hmin⟩ (by
    intro z hz
    exact ext fun t => ⟨hz.2 _ hy t,hmin z hz.1 t⟩)]
  exact hy

theorem column_bounded (J : Map j) (hu : Derived j k c U) (hc : c ∈ j k)
    (hp : Rows k r M P) (hr : Regular (app (j r) c)) (hq : Ranking k U P χ Q)
    (hsmall : χ ∈ app (j r) c) (hG : ∀ f, f ∈ P → app G f = j f) :
    least (bounds G P (j r) c) ∈ bounds G P (j r) c := by
  have dc : T₁ (column G P Q c) := by definable
  have hv := fun f hf => column_eq J hu hc hp hr.1 hq hG (f := f) hf
  have hi : IsFun (graph χ (column G P Q c)) χ (app (j r) c) := by
    apply isFun_graph dc
    intro x hx
    obtain ⟨f,hf,hfx⟩ := hq.2.1 _ hx
    rw [←hfx,hv f hf]
    exact hp.value J hc hf
  obtain ⟨z,hz,hbound⟩ := hr.2.2 _ hsmall _ hi
  have he : z ∈ bounds G P (j r) c := by
    apply mem_bounds.mpr
    refine ⟨hz,?_⟩
    intro f hf
    have hl := hbound (app Q f) (hq.1.app hf)
    rw [app_graph dc (hq.1.app hf),hv _ hf] at hl
    rw [hG _ hf]
    exact hl
  exact least_mem hr.1 (fun _ hx => (mem_bounds.mp hx).1) (neEmpty_of_mem he)

end
end Bk.SeedProof
