import Seed48

/- 对有跳跃的序型，内部最小无界映射域是一个被移动的正则序数。 -/
set_option autoImplicit false
namespace Bk.SeedProof
noncomputable section
variable {V : Type} [ZF V] {j : V → V} {a b f χ k : V}

def StrictBound (a b f : V) : Prop := ∃ z, z ∈ b ∧ ∀ t, t ∈ a → app f t ∈ z
def Unbd (a b f : V) : Prop := IsFun f a b ∧ ¬StrictBound a b f
def Minimal (a b : V) : Prop := ∀ w, w ∈ a → ∀ g, IsFun g w b → StrictBound w b g
def Lim (x : V) : Prop := ∀ t, t ∈ x → succ t ∈ x
def prefixSet (f b t : V) := sep b (fun z => ∀ i, i ∈ t → app f i ∈ z)

theorem StrictBound_df {Γ : Ctx V} {x y z : Γ.I → V} (hx : DT Γ x) (hy : DT Γ y)
    (hz : DT Γ z) : DP Γ (fun i => StrictBound (x i) (y i) (z i)) := by
  unfold StrictBound; definable
theorem Unbd_df {Γ : Ctx V} {x y z : Γ.I → V} (hx : DT Γ x) (hy : DT Γ y)
    (hz : DT Γ z) : DP Γ (fun i => Unbd (x i) (y i) (z i)) := by
  unfold Unbd; definable
theorem prefixSet_df {Γ : Ctx V} {x y z : Γ.I → V} (hx : DT Γ x) (hy : DT Γ y)
    (hz : DT Γ z) : DT Γ (fun i => prefixSet (x i) (y i) (z i)) := by
  unfold prefixSet; definable
theorem mem_prefix {z : V} : z ∈ prefixSet f b a ↔
    z ∈ b ∧ ∀ i, i ∈ a → app f i ∈ z := by
  unfold prefixSet; apply mem_sep; definable

theorem Tr.strict {I A : Type} {v : I → A → V} {x y z : I → V}
    (hx : Tr v x) (hy : Tr v y) (hz : Tr v z) :
    Pr v (fun i => StrictBound (x i) (y i) (z i)) := by
  unfold StrictBound
  apply Pr.ex
  apply Pr.and (Tr.last.mem hy.old)
  apply Pr.all
  exact (Tr.last.mem hx.old.old).imp ((hz.old.old.app Tr.last).mem Tr.last.old)
theorem Tr.prefix {I A : Type} {v : I → A → V} {x y z : I → V}
    (hx : Tr v x) (hy : Tr v y) (hz : Tr v z) :
    Pr v (fun i => ∀ t, t ∈ x i → Bk.app (z i) t ∈ y i) := by
  apply Pr.all
  exact (Tr.last.mem hx.old).imp ((hz.old.app Tr.last).mem hy.old)
theorem Tr.succ {I A : Type} {v : I → A → V} {x : I → V}
    (hx : Tr v x) : Tr v (fun i => Bk.succ (x i)) :=
  Tr.unique (r := fun i z => ∀ t, t ∈ z ↔ t ∈ x i ∨ t = x i)
    (Pr.all (r := fun (i : I × V) t => t ∈ i.2 ↔ t ∈ x i.1 ∨ t = x i.1)
      ((Tr.last.mem Tr.last.old).iff
        ((Tr.last.mem hx.old.old).or (Tr.last.eq hx.old.old))))
    (fun _ _ => elem_iff fun _ => mem_succ)

theorem Jump.limit (h : Jump j χ) (J : Map j) (ho : Ord χ) : Lim χ := by
  obtain ⟨w,hw,hh⟩ := h
  intro x hx
  rcases mem_succ.mp ((ho.mem hx).succ_mem_of_mem ho hx) with ha|he
  · exact ha
  · have e : j (succ x) = succ (j x) := J.term (name x).succ
    rw [←he,e] at hw
    rcases mem_succ.mp hw with hl|hl
    · exact False.elim (mem_asymm hl (hh x hx))
    · exact False.elim (mem_not_self _ (hl ▸ hh x hx : j x ∈ j x))

theorem min_domain (ho : Ord χ) :
    ∃ a, a ⊆ χ ∧ Ord a ∧ Minimal a χ ∧ ∃ f, Unbd a χ f := by
  let S := sep (succ χ) (fun t => ∃ g, Unbd t χ g)
  have ds : D₁ (fun t => ∃ g, Unbd t χ g) := by definable
  have d : T₁ (fun x : V => x) := by definable
  have self : χ ∈ S := by
    refine (mem_sep ds).mpr ⟨self_mem_succ _,graph χ id,
      isFun_graph d (fun _ hx => hx),?_⟩
    rintro ⟨z,hz,g⟩
    have bad := g z hz
    rw [app_graph d hz] at bad
    exact mem_not_self _ bad
  have ss : S ⊆ succ χ := fun _ ht => ((mem_sep ds).mp ht).1
  obtain ⟨a,ha,hl⟩ := ho.succ.minimal ss (neEmpty_of_mem self)
  refine ⟨a, hl _ self, ho.succ.mem (ss _ ha),?_,((mem_sep ds).mp ha).2⟩
  intro w hw g hg
  apply Classical.byContradiction
  intro no
  have wm : w ∈ S := (mem_sep ds).mpr
    ⟨ho.succ.mem_trans (ss _ ha) hw, g,hg,no⟩
  exact mem_not_self _ (hl _ wm _ hw)

theorem Minimal.prefix (h : Minimal a b) (ha : Ord a) (hf : IsFun f a b) {t : V}
    (ht : t ∈ a) : StrictBound t b f := by
  have d : T₁ (app f) := by definable
  have hs := ha.mem_subset ht
  obtain ⟨z,hz,u⟩ := h _ ht _ (isFun_graph d (fun i hi => hf.app (hs i hi)))
  exact ⟨z,hz,fun i hi => by have hh := u i hi; rw [app_graph d hi] at hh; exact hh⟩

theorem Minimal.limit (h : Minimal a b) (ha : Ord a) (hb : Ord b)
    (lim : Lim b) (hf : Unbd a b f) : Lim a := by
  intro t ht
  rcases mem_succ.mp ((ha.mem ht).succ_mem_of_mem ha ht) with el|eq
  · exact el
  obtain ⟨w,hw,hp⟩ := h.prefix ha hf.1 ht
  have hv := hf.1.app ht
  have hbnd : ∃ u, u ∈ b ∧ w ⊆ u ∧ app f t ∈ u := by
    rcases (hb.mem hw).trichotomy (hb.mem hv) with l|l|l
    · exact ⟨succ (app f t),lim _ hv,fun _ hz =>
        mem_succ.mpr (.inl ((hb.mem hv).mem_trans l hz)),self_mem_succ _⟩
    · exact ⟨succ (app f t),lim _ hv,fun _ hz =>
        mem_succ.mpr (.inl (l ▸ hz)),self_mem_succ _⟩
    · exact ⟨w,hw,fun _ hx => hx,l⟩
  obtain ⟨u,hu,hwu,hfu⟩ := hbnd
  apply False.elim
  apply hf.2
  refine ⟨u,hu,?_⟩
  intro y hy
  rw [←eq] at hy
  rcases mem_succ.mp hy with e|e
  · exact hwu _ (hp _ e)
  · exact e.symm ▸ hfu

theorem Minimal.regular (h : Minimal a b) (ha : Ord a) (hb : Ord b)
    (hn : b ≠ ∅) (lim : Lim b) (hf : Unbd a b f) : Regular a := by
  have la := h.limit ha hb lim hf
  refine ⟨ha,?_,?_⟩
  · obtain ⟨w,hw⟩ := exists_mem hn
    apply Classical.byContradiction
    intro he
    apply hf.2
    refine ⟨w,hw,fun t ht => False.elim (he ?_)⟩
    rcases ord_empty.trichotomy (ha.mem ht) with l|l|l
    · exact ha.mem_trans ht l
    · exact l.symm ▸ ht
    · exact False.elim (not_mem_empty _ l)
  · intro w hw g hg
    let H := fun z => least (prefixSet f b (succ (app g z)))
    have dH : T₁ H := by unfold H; definable
    have hh : ∀ z, z ∈ w → H z ∈ prefixSet f b (succ (app g z)) := by
      intro z hz
      obtain ⟨y,hy,hy'⟩ := h.prefix ha hf.1 (la _ (hg.app hz))
      exact least_mem hb (fun _ hu => (mem_prefix.mp hu).1)
        (neEmpty_of_mem (mem_prefix.mpr ⟨hy,hy'⟩))
    obtain ⟨u,hu,hAll⟩ := h _ hw _
      (isFun_graph dH (fun z hz => (mem_prefix.mp (hh z hz)).1))
    apply Classical.byContradiction
    intro bad
    apply hf.2
    refine ⟨u,hu,?_⟩
    intro t ht
    have find : ∃ z, z ∈ w ∧ t ∈ succ (app g z) := by
      apply Classical.byContradiction
      intro no
      apply bad
      refine ⟨t,ht,?_⟩
      intro z hz
      rcases (ha.mem ht).trichotomy (ha.mem (hg.app hz)) with l|l|l
      · exact False.elim (no ⟨z,hz,mem_succ.mpr (.inl l)⟩)
      · exact False.elim (no ⟨z,hz,mem_succ.mpr (.inr l)⟩)
      · exact l
    obtain ⟨z,hz,hz'⟩ := find
    have hzu := hAll z hz
    rw [app_graph dH hz] at hzu
    exact (hb.mem hu).mem_trans hzu ((mem_prefix.mp (hh z hz)).2 _ hz')

theorem Jump.minMoves (h : Jump j χ) (J : Map j) (ho : Ord χ)
    (ha : Ord a) (hm : Minimal a χ) (hf : Unbd a χ f) : j a ≠ a := by
  have lim := hm.limit ha ho (h.limit J ho) hf
  obtain ⟨w,hw,hup⟩ := h
  intro e
  have im : ¬StrictBound (j a) (j χ) (j f) :=
    (J.formula ((name a).strict (name χ) (name f)).neg).mp hf.2
  apply im
  refine ⟨w,hw,?_⟩
  intro t ht
  rw [e] at ht
  have ht' := lim _ ht
  obtain ⟨u,hu,hu'⟩ := hm.prefix ha hf.1 ht'
  have bound : ∀ z, z ∈ j (succ t) → app (j f) z ∈ j u :=
    (J.formula ((name (succ t)).prefix (name u) (name f))).mp hu'
  have ht0 : t ∈ j (succ t) := J.notDown ha _ ht' _ (self_mem_succ t)
  have hw' : Ord (j χ) := (J.formula (name χ).ord).mp ho
  exact (hw'.mem hw).mem_trans (hup _ hu) (bound _ ht0)

end
end Bk.SeedProof
