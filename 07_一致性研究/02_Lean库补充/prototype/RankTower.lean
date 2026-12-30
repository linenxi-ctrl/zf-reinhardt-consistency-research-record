import CutCore
/- 用累积层级递归表从高嵌入的临界点导出 Cut，无须给出任何共尾映射假设。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {κ B t : M} {h : M → M}

def Level (r : Rel M) (t α V : M) :=
  ∀ x, r x V ↔ ∃ β, r β α ∧ ∃ W, Entry r t β W ∧ Sub r x W

def Table (r : Rel M) (t κ : M) :=
  SingleOn r t κ ∧ ∀ α, r α κ → ∃ V, Entry r t α V ∧ Level r t α V

def Tower (r : Rel M) (t κ B : M) := Ord r κ ∧ Table r t κ ∧ Level r t κ B

def SubsetClosed (r : Rel M) (B : M) :=
  ∀ x, r x B → ∀ y, Sub r y x → r y B

theorem Level.subsets (s : Level r t κ B) : SubsetClosed r B := by
  intro x hx y sy
  obtain ⟨β,hβ,W,hw,sx⟩ := (s x).mp hx
  exact (s y).mpr ⟨β,hβ,W,hw,fun z hz => sx z (sy z hz)⟩

theorem Table.level (a : Table r t κ) {α V : M} (hα : r α κ)
    (hv : Entry r t α V) : Level r t α V := by
  obtain ⟨W,hw,ℓ⟩ := a.2 α hα
  exact (a.1 α hα W V hw hv) ▸ ℓ

theorem Tower.trans (s : Tower r t κ B) : Trans r B := by
  intro x hx y hy
  obtain ⟨α,hα,V,hv,sx⟩ := (s.2.2 x).mp hx
  obtain ⟨β,hβ,W,hw,sy⟩ := ((s.2.1.level hα hv) y).mp (sx y hy)
  exact (s.2.2 y).mpr ⟨β,s.1.1 α hα β hβ,W,hw,sy⟩

theorem Tower.level_mem (s : Tower r t κ B) {α V : M} (hα : r α κ)
    (hv : Entry r t α V) : r V B := (s.2.2 V).mpr ⟨α,hα,V,hv,fun _ hx => hx⟩

theorem subset_cut (tr : Trans r B) (fix : FixesBelow r h B)
    (eh : Elementary r h) (sub : SubsetClosed r (h B)) (up : r B (h B)) : Cut r h B := by
  refine ⟨tr,fix,?_⟩
  intro x sx fx
  apply (eh.embedding.map_mem x B).mp
  rw [fx]
  exact sub B up x sx

namespace Q
open Formula
variable {F : Type} {n : Nat}

def level (t α V : Term F n) : Formula F n :=
  all (iff (mem v0 V.up)
    (ex (conj (mem v0 α.up.up)
      (ex (conj (entry t.up.up.up v1 v0) (sub v2 v0))))))

def table (t κ : Term F n) : Formula F n :=
  conj (singleOn t κ)
    (all (imp (mem v0 κ.up)
      (ex (conj (entry t.up.up v1 v0) (level t.up.up v1 v0)))))

def tower (t κ B : Term F n) : Formula F n :=
  conj (ord κ) (conj (table t κ) (level t κ B))

def badLevel (f : F) (t α : Term F n) : Formula F n :=
  ex (conj (entry t.up α.up v0) (disj
    (imp (eq (.app f v0) v0) bot)
    (ex (conj (mem v0 v1) (imp (eq (.app f v0) v0) bot)))))

variable (A : Structure F M) (ρ : Val M n)
@[simp] theorem holds_level (t α V : Term F n) :
    (level t α V).holds A ρ ↔ Level A.mem (t.eval A ρ) (α.eval A ρ) (V.eval A ρ) := by
  simp only [level, holds, holds_entry, holds_sub, Term.eval_up]
  rfl

@[simp] theorem holds_table (t κ : Term F n) :
    (table t κ).holds A ρ ↔ Table A.mem (t.eval A ρ) (κ.eval A ρ) := by
  simp only [table, holds, holds_entry, holds_singleOn, holds_level, Term.eval_up]
  rfl

@[simp] theorem holds_tower (t κ B : Term F n) :
    (tower t κ B).holds A ρ ↔ Tower A.mem (t.eval A ρ) (κ.eval A ρ) (B.eval A ρ) := by
  simp only [tower, holds, holds_ord, holds_table, holds_level]
  rfl

theorem holds_bad (f : F) (t α : Term F n) :
    (badLevel f t α).holds A ρ ↔
      ∃ V, Entry A.mem (t.eval A ρ) (α.eval A ρ) V ∧
        (A.op f V ≠ V ∨ ∃ x, A.mem x V ∧ A.op f x ≠ x) := by
  simp only [badLevel, holds, holds_entry, Term.eval_up]
  rfl
end Q

theorem Elementary.map_tower (e : Elementary r h) (t κ B : M) :
    Tower r (h t) (h κ) (h B) ↔ Tower r t κ B := by
  have h' := e (Q.tower Q.v0 Q.v1 Q.v2) (push t (push κ (push B Fin.elim0)))
  rw [Q.holds_tower,Q.holds_tower] at h'
  exact h'

theorem Level.congr_on {α u V W : M} (c : Core r)
    (s : Level r t α V) (d : Level r u α W)
    (agree : ∀ β, r β α → ∀ v, Entry r t β v ↔ Entry r u β v) : V = W := by
  refine c.ext V W ?_
  intro x
  rw [s x,d x]
  constructor
  · rintro ⟨β,hβ,v,hv,q⟩
    exact ⟨β,hβ,v,(agree β hβ v).mp hv,q⟩
  · rintro ⟨β,hβ,v,hv,q⟩
    exact ⟨β,hβ,v,(agree β hβ v).mpr hv,q⟩

/- 无须假设对整个 h 的替代。只要能在 κ 上分离坏层，基础就可作内部归纳。 -/
def BadSet (r : Rel M) (h : M → M) (t κ : M) :=
  Separates r κ (fun α => ∃ V, Entry r t α V ∧
    (h V ≠ V ∨ ∃ x, r x V ∧ h x ≠ x))

theorem badSet_of_separation {F : Type} {A : Structure F M} (f : F) (s : Separation A)
    (t κ : M) : BadSet A.mem (A.op f) t κ := by
  obtain ⟨b,hb⟩ := s (Q.badLevel f Q.v1 Q.v0) (push t Fin.elim0) κ
  exact ⟨b, fun α => (hb α).trans (and_congr_right fun _ =>
    Q.holds_bad A (push α (push t Fin.elim0)) f Q.v1 Q.v0)⟩

theorem fixed_subset (c : Core r) (eh : Elementary r h) {x V : M} (fv : h V = V)
    (point : FixesBelow r h V) (sub : Sub r x V) : h x = x := by
  have sub' := (eh.map_sub x V).mpr sub
  rw [fv] at sub'
  refine c.ext _ _ ?_
  intro z
  constructor
  · intro hz
    apply (eh.embedding.map_mem z x).mp
    rw [point z (sub' z hz)]
    exact hz
  · intro hz
    have e := (eh.embedding.map_mem z x).mpr hz
    rw [point z (sub z hz)] at e
    exact e

theorem Tower.entry_agree (s : Tower r t κ B) (eh : Elementary r h)
    (fix : FixesBelow r h κ) {α V : M} (hα : r α κ) (hv : Entry r t α V)
    (fv : h V = V) (w : M) :
    Entry r t α w ↔ Entry r (h t) α w := by
  have im := (eh.map_entry t α V).mpr hv
  rw [fix α hα,fv] at im
  have ht := (eh.map_tower t κ B).mpr s
  have hα' := (eh.embedding.map_mem α κ).mpr hα
  rw [fix α hα] at hα'
  exact ⟨fun hw => (s.2.1.1 α hα V w hv hw) ▸ im,
    fun hw => (ht.2.1.1 α hα' V w im hw) ▸ hv⟩

theorem Tower.fixed_levels (s : Tower r t κ B) (c : Core r) (eh : Elementary r h)
    (fix : FixesBelow r h κ) (bad : BadSet r h t κ) :
    ∀ α, r α κ → ∀ V, Entry r t α V → h V = V ∧ FixesBelow r h V := by
  classical
  obtain ⟨b,hb⟩ := bad
  have no : ¬ ∃ α, r α b := by
    intro someBad
    obtain ⟨α,ha,minimal⟩ := c.foundation b someBad
    obtain ⟨hα,V,hv,err⟩ := (hb α).mp ha
    have good : ∀ β, r β α → ∀ W, Entry r t β W → h W = W ∧ FixesBelow r h W := by
      intro β hβ W hw
      have hβκ := s.1.1 α hα β hβ
      constructor
      · exact Classical.byContradiction fun badW =>
          minimal β ((hb β).mpr ⟨hβκ,W,hw,.inl badW⟩) hβ
      · intro x hx
        exact Classical.byContradiction fun badX =>
          minimal β ((hb β).mpr ⟨hβκ,W,hw,.inr ⟨x,hx,badX⟩⟩) hβ
    have im := (eh.map_tower t κ B).mpr s
    have ha' := (eh.embedding.map_mem α κ).mpr hα
    have hv' := (eh.map_entry t α V).mpr hv
    rw [fix α hα] at ha' hv'
    have level := s.2.1.level hα hv
    rcases err with moved | ⟨x,hx,moved⟩
    · apply moved
      symm
      refine Level.congr_on c level (im.2.1.level ha' hv') ?_
      intro β hβ
      have hβκ := s.1.1 α hα β hβ
      obtain ⟨W,hw,_⟩ := s.2.1.2 β hβκ
      exact s.entry_agree eh fix hβκ hw (good β hβ W hw).1
    · obtain ⟨β,hβ,W,hw,sx⟩ := (level x).mp hx
      obtain ⟨fw,pw⟩ := good β hβ W hw
      exact moved (fixed_subset c eh fw pw sx)
  intro α hα V hv
  constructor
  · exact Classical.byContradiction fun he => no ⟨α,(hb α).mpr ⟨hα,V,hv,.inl he⟩⟩
  · intro x hx
    exact Classical.byContradiction fun he =>
      no ⟨α,(hb α).mpr ⟨hα,V,hv,.inr ⟨x,hx,he⟩⟩⟩

theorem Tower.cut (s : Tower r t κ B) (c : Core r) (eh : Elementary r h)
    (fix : FixesBelow r h κ) (up : r κ (h κ)) (bad : BadSet r h t κ) :
    Cut r h B ∧ r B (h B) := by
  have good := s.fixed_levels c eh fix bad
  have im := (eh.map_tower t κ B).mpr s
  obtain ⟨W,hw,lev⟩ := im.2.1.2 κ up
  have e : B = W := by
    refine Level.congr_on c s.2.2 lev ?_
    intro α hα
    obtain ⟨V,hv,_⟩ := s.2.1.2 α hα
    exact s.entry_agree eh fix hα hv (good α hα V hv).1
  have mem : r B (h B) := e.symm ▸ im.level_mem up hw
  refine ⟨subset_cut s.trans ?_ eh im.2.2.subsets mem,mem⟩
  intro x hx
  obtain ⟨α,hα,V,hv,sx⟩ := (s.2.2 x).mp hx
  obtain ⟨fv,pv⟩ := good α hα V hv
  exact fixed_subset c eh fv pv sx

#print axioms Q.holds_tower
#print axioms subset_cut
#print axioms Tower.fixed_levels
#print axioms Tower.cut
#check Tower.cut
end RJ
