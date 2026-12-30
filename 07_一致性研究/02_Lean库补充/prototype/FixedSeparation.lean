import PureLevy
/- 中间理论。B 为任意纯集合理论，通常含 ZF。
   只给扩展语言的分离与固定上界，不写入含函数替代。 -/
set_option autoImplicit false
namespace RJ.SepFix
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {A : SetStructure M} {B : Theory Empty}

def HasBound (r : Rel M) (j : M → M) :=
  ∃ k, (Ord r k ∧ FixesBelow r j k ∧ r k (j k)) ∧
    ∃ b, Ord r b ∧ r k b ∧ j b = b

def hasBound : Sentence Unit :=
  ex (conj (critAt () v0)
    (ex (conj (ord v0) (conj (mem v1 v0) (eq (.app () v0) v0)))))

theorem holds_bound (A : SetStructure M) (τ : Val M 0) :
    hasBound.holds A τ ↔ HasBound A.mem A.j := by
  simp only [hasBound,holds,holds_critAt,holds_ord]
  rfl

inductive Fragment (B : Theory Empty) : Theory Unit where
  | base (p : Sentence Empty) : B p → Fragment B (Pure.raise p)
  | sep {n} (p : Formula Unit (n+1)) : Fragment B (sep p)
  | elem {n} (p : Formula Empty n) : Fragment B (elem () p)
  | bound : Fragment B hasBound

structure Data (A : SetStructure M) : Prop where
  sep : Separation A
  elem : Elementary A.mem A.j
  bound : HasBound A.mem A.j

theorem models_fragment (A : SetStructure M) (B : Theory Empty) :
    A.models (Fragment B) ↔ (pureStruct A.mem).models B ∧ Data A := by
  constructor
  · rintro ⟨ne,h⟩
    exact ⟨⟨ne,fun p hp τ => (Pure.holds_raise _ _ _).mp (h _ (.base p hp) τ)⟩,
      fun p => (holds_sep _ _ _).mp (h _ (.sep p) Fin.elim0),
      fun p => (holds_elem _ _ _ _).mp (h _ (.elem p) Fin.elim0),
      (holds_bound _ _).mp (h _ .bound Fin.elim0)⟩
  · rintro ⟨⟨ne,h⟩,d⟩
    refine ⟨ne,?_⟩
    intro p hp τ
    cases hp with
    | base p hp => exact (Pure.holds_raise _ _ _).mpr (h _ hp τ)
    | sep q => exact (holds_sep _ _ _).mpr (d.sep q)
    | elem q => exact (holds_elem _ _ _ _).mpr (d.elem q)
    | bound => exact (holds_bound _ _).mpr d.bound

abbrev T_fixed := Fragment ZF

theorem models_fixed (A : SetStructure M) :
    A.models T_fixed ↔ ZFBase A.mem ∧ Data A := by
  rw [T_fixed,models_fragment,ZFBase.iff_models]

theorem exact_gap (A : SetStructure M) :
    ModelOfZFJ A ↔ A.models T_fixed ∧ Replacement A := by
  rw [models_fixed]
  constructor
  · intro m
    obtain ⟨k,b,cp,f,_⟩ := m.rank_berkeley
    exact ⟨⟨m.expansion.base,m.separation,m.elementary,k,
      ⟨cp.ordinal,cp.fixedBelow,cp.higher⟩,b,f.ord,f.above,f.fixed⟩,m.replacement⟩
  · rintro ⟨⟨z,d⟩,rep⟩
    obtain ⟨k,⟨o,l,u⟩,_⟩ := d.bound
    have cp := critical_of_witness z.core d.elem o l u
    exact ⟨⟨k⟩,z.core,d.sep,rep,d.elem,⟨k,cp.moved⟩,⟨k,cp⟩⟩

def plusRB (B : Theory Empty) : Theory Empty := fun p => B p ∨ p = ex (rankBerkeley v0)

theorem models_plus (r : Rel M) (B : Theory Empty) :
    (pureStruct r).models (plusRB B) ↔ (pureStruct r).models B ∧ ∃ b, RankBerkeley r b := by
  constructor
  · rintro ⟨ne,h⟩
    obtain ⟨b,a⟩ := h _ (.inr rfl) Fin.elim0
    exact ⟨⟨ne,fun p hp => h _ (.inl hp)⟩,b,(holds_rankBerkeley _ _ _).mp a⟩
  · rintro ⟨⟨ne,h⟩,b,rb⟩
    refine ⟨ne,?_⟩
    rintro p (hp | rfl) τ
    · exact h _ hp τ
    · exact ⟨b,(holds_rankBerkeley _ _ _).mpr rb⟩

#print axioms holds_bound
#print axioms models_fragment
#print axioms models_fixed
#print axioms exact_gap
#print axioms models_plus
#check exact_gap
end RJ.SepFix

