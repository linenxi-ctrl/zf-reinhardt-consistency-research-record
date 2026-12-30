import Floor48

/- 精确列出外部指定层所需的结构，模型中的商与超滤子由证明构造。 -/
set_option autoImplicit false
namespace Bk.SeedProof
noncomputable section
variable {V : Type} [ZF V] {j : V → V} {k r M X δ : V}

def Enumerates (j : V → V) (k r δ : V) : Prop :=
  Ord δ ∧ j δ = δ ∧
  (∀ i, i ∈ k → j (app r i) = app r i) ∧
  ∀ a, Regular a → a ∈ app (j r) k → δ ∈ a → ∃ i, i ∈ k ∧ a = app r i

theorem Enumerates.closed (e : Enumerates j k r δ) (J : Map j) (hk : Critical j k)
    (s : Scale k r M) : ClosedPart j δ (app (j r) k) := by
  refine ⟨e.1,((s.image J).1 _ hk.2.1).1.1,?_⟩
  intro a ha ht hδ
  rcases (e.1.subset_iff ha.1).mp hδ with hm|he
  · obtain ⟨i,hi,h⟩ := e.2.2.2 a ha ht hm
    rw [h,e.2.2.1 i hi]
  · rw [←he,e.2.1]

def Layer (j : V → V) (k r M δ X : V) : Prop :=
  Scale k r M ∧ Enumerates j k r δ ∧ HitBelow δ X (product k r M) ∧ SmallRows X k r

def Descent (j : V → V) (k r M b : V) : Prop :=
  ∃ U, Derived j k b U ∧ height k U (product k r M) ∈ app (j r) b

theorem layer_floor (J : Map j) (hk : Critical j k) (l : Layer j k r M δ X)
    {b : V} (hb : b ∈ j k) (hkb : k ⊆ b) :
    ∃ U, Derived j k b U ∧
      let y := height k U (product k r M)
      Ord y ∧ y ⊆ app (j r) b ∧ Jump j y ∧
        ∃ t, Regular t ∧ app (j r) k ⊆ t ∧ t ⊆ y ∧ j t ≠ t ∧
          Minimal t y ∧ ∃ f, Unbd t y f := by
  obtain ⟨U,hu⟩ := derived_exists J k b
  exact ⟨U,hu,cofinal_floor J hk hb hkb l.1 (productRows k r M) hu
    l.2.2.1 l.2.2.2 (l.2.1.closed J hk l.1)⟩

theorem layer_equality (J : Map j) (hk : Critical j k) (l : Layer j k r M δ X)
    {U : V} (hu : Derived j k k U) :
    height k U (product k r M) = app (j r) k :=
  critical_height J hk l.1 (productRows k r M) hu l.2.2.1 l.2.2.2
    (l.2.1.closed J hk l.1)

theorem descent_above (J : Map j) (hk : Critical j k) (l : Layer j k r M δ X)
    {b : V} (hb : b ∈ j k) (hkb : k ⊆ b) (hd : Descent j k r M b) :
    k ∈ b := by
  have o : Ord (j k) := (J.formula (name k).ord).mp hk.1
  rcases (hk.1.subset_iff (o.mem hb)).mp hkb with lt|eq
  · exact lt
  · subst b
    obtain ⟨U,hu,hlt⟩ := hd
    rw [layer_equality J hk l hu] at hlt
    exact False.elim (mem_not_self _ hlt)

theorem model_floor {W : Type} [Membership W W] (m : ModelsZF W) :
    letI := m.interface
    ∀ {p : W → W} {a t u d v b : W}, Map p → Critical p a → Layer p a t u d v →
      b ∈ p a → a ⊆ b →
        (∀ D, Derived p a a D → height a D (product a t u) = app (p t) a) ∧
        (Descent p a t u b → a ∈ b) ∧
        ∃ U, Derived p a b U ∧
          let y := height a U (product a t u)
          Ord y ∧ y ⊆ app (p t) b ∧ Jump p y ∧
          ∃ z, Regular z ∧ app (p t) a ⊆ z ∧ z ⊆ y ∧ p z ≠ z ∧
            Minimal z y ∧ ∃ f, Unbd z y f := by
  letI := m.interface
  intro p a t u d v b jp ha l hb hab
  exact ⟨fun _ h => layer_equality jp ha l h,descent_above jp ha l hb hab,
    layer_floor jp ha l hb hab⟩

#print axioms layer_floor
#print axioms layer_equality
#print axioms descent_above
#print axioms model_floor
end
end Bk.SeedProof
