import CollapseFormulas
/- 只用模型内部的大集作为见证。对未必能在模型中编码的外部性质，不能直接使用超滤二分。 -/
set_option autoImplicit false
namespace RJ.UF
universe u
variable {M : Type u} {r : Rel M} {X Y D H m d : M}
  {P R : M → Prop} {A : SetStructure M}

def Large (r : Rel M) (m : M) (P : M → Prop) :=
  ∃ B, r B m ∧ ∀ H, r H B → P H
def Supported (r : Rel M) (X B : M) :=
  ∀ H, r H B → Sub r H X
def Diagonal (r : Rel M) (m X : M) :=
  ∀ g, (∀ x, r x X → Large r m (fun H => Entry r g x H)) →
    Large r m (fun H => ∀ x, r x H → Entry r g x H)

structure Measure (r : Rel M) (X m : M) : Prop where
  typed : ∀ B, r B m → Supported r X B
  proper : ∀ B, r B m → ∃ H, r H B
  upper : ∀ B, Supported r X B → Large r m (fun H => r H B) → r B m
  inter : ∀ B C, r B m → r C m → Large r m (fun H => r H B ∧ r H C)
  ultra : ∀ B, Large r m (fun H => r H B) ∨ Large r m (fun H => ¬ r H B)
  fine : ∀ x, r x X → Large r m (fun H => r x H)
  normal : Diagonal r m X

def Projects (r : Rel M) (X m d : M) :=
  ∀ B, r B m → Large r d (fun K => ∃ H, Meet r H K X ∧ r H B)

def Good (r : Rel M) (D m : M) :=
  (∃ i, RankAt r i D) ∧ Large r m (IsCopy r D)

structure Coherent (r : Rel M) (U : M → M) : Prop where
  measure : ∀ X, Measure r X (U X)
  project : ∀ X Y, Sub r X Y → Projects r X (U X) (U Y)
  properLevel : ∃ X, Large r (U X) (fun H => H ≠ X)
  cofinal : ∀ a, ∃ D, r a D ∧ Good r D (U D)

theorem Large.mono (h : Large r m P) (le : ∀ H, P H → R H) : Large r m R := by
  obtain ⟨B,hB,s⟩ := h
  exact ⟨B,hB,fun H hH => le H (s H hH)⟩

theorem Large.exists_mem (h : Large r m P) (u : Measure r X m) : ∃ H, P H := by
  obtain ⟨B,hB,s⟩ := h
  obtain ⟨H,hH⟩ := u.proper B hB
  exact ⟨H,s _ hH⟩

theorem Large.and (h : Large r m P) (u : Measure r X m) (q : Large r m R) :
    Large r m (fun H => P H ∧ R H) := by
  obtain ⟨B,hB,b⟩ := h
  obtain ⟨C,hC,c⟩ := q
  exact (u.inter B C hB hC).mono (fun H w => ⟨b H w.1,c H w.2⟩)

theorem Large.compatible (h : Large r m P) (u : Measure r X m) (q : Large r m R) :
    ∃ H, P H ∧ R H :=
  (h.and u q).exists_mem u

theorem Measure.univ (u : Measure r X m) : Large r m (fun H => Sub r H X) := by
  have aux {B : M} (h : r B m) : Large r m (fun H => Sub r H X) :=
    ⟨B,h,u.typed B h⟩
  rcases u.ultra X with ⟨_,h,_⟩ | ⟨_,h,_⟩ <;> exact aux h

theorem Measure.always (u : Measure r X m) (p : ∀ H, Sub r H X → P H) :
    Large r m P := u.univ.mono p

theorem Large.pull (h : Large r m P) (q : Projects r X m d) :
    Large r d (fun K => ∃ H, Meet r H K X ∧ P H) := by
  obtain ⟨B,hB,b⟩ := h
  refine (q B hB).mono ?_
  rintro K ⟨H,mh,hH⟩
  exact ⟨H,mh,b H hH⟩

theorem Good.trans (g : Good r D m) : Trans r D := by
  obtain ⟨_,t⟩ := g.1
  exact t.trans

variable {U : M → M}
theorem Coherent.above (c : Coherent r U) (z : ZFBase r) (X Y : M) :
    ∃ D, Good r D (U D) ∧ r X D ∧ r Y D := by
  obtain ⟨p,hp⟩ := z.core.pair X Y
  obtain ⟨D,hD,g⟩ := c.cofinal p
  exact ⟨D,g,g.trans p hD X ((hp X).mpr (.inl rfl)),g.trans p hD Y ((hp Y).mpr (.inr rfl))⟩

theorem Coherent.common (c : Coherent r U) (z : ZFBase r) (X Y : M) :
    ∃ D, Good r D (U D) ∧ Sub r X D ∧ Sub r Y D := by
  obtain ⟨D,g,hx,hy⟩ := c.above z X Y
  exact ⟨D,g,g.trans X hx,g.trans Y hy⟩

#print axioms Large.and
#print axioms Large.pull
#print axioms Measure.univ
#print axioms Coherent.common
end RJ.UF

