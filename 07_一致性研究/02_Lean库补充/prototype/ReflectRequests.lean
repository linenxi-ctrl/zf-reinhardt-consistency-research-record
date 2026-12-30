import ReflectFormula
/- 每个公式只产生有限多个见证请求。列表的元数可不同，整个请求仍由一条公式表达。 -/
set_option autoImplicit false
namespace RJ.Reflection
open RJ.Q RJ.UF RJ.UF.Q Formula
universe u
variable {M : Type u} {A : SetStructure M} {m n : Nat} {D E H : M}

abbrev Request := Σ n, Formula Unit (n+1)
def Covers (A : SetStructure M) (L : List Request) (D E : M) :=
  ∀ u ∈ L, ∀ τ : Val M u.1, InSet A.mem D τ →
    (∃ y, u.2.holds A (push y τ)) → ∃ y, A.mem y E ∧ u.2.holds A (push y τ)

def oneCover (d b : Term Unit m) (u : Request) : Formula Unit m :=
  let p := u.2.subst id (liftSub (front Unit m u.1))
  allOver d u.1 (imp (ex p) (ex (conj (mem v0 (behind b u.1).up) p)))

def cover (d b : Term Unit m) : List Request → Formula Unit m
  | [] => imp bot bot
  | u :: L => conj (oneCover d b u) (cover d b L)

theorem holds_oneCover (d b : Term Unit m) (ρ : Val M m) (u : Request) :
    (oneCover d b u).holds A ρ ↔ ∀ τ : Val M u.1, InSet A.mem (d.eval A ρ) τ →
      (∃ y, u.2.holds A (push y τ)) →
        ∃ y, A.mem y (b.eval A ρ) ∧ u.2.holds A (push y τ) := by
  simp only [oneCover,holds_allOver,holds,holds_plug,values_lift,eval_front,Term.eval_up,eval_behind]
  rfl

theorem holds_cover (d b : Term Unit m) (ρ : Val M m) (L : List Request) :
    (cover d b L).holds A ρ ↔ Covers A L (d.eval A ρ) (b.eval A ρ) := by
  induction L with
  | nil => simp [cover,Covers,holds]
  | cons u L ih =>
    rw [cover,holds,holds_oneCover,ih]
    simp only [Covers,List.forall_mem_cons]

theorem Covers.mono {L : List Request} (h : Covers A L D E) (s : Sub A.mem E H) :
    Covers A L D H := by
  intro u hu τ ht ex
  obtain ⟨y,hy,py⟩ := h u hu τ ht ex
  exact ⟨y,s _ hy,py⟩

theorem cover_exists (z : ZFExpansion A) (D : M) (L : List Request) :
    ∃ E, Covers A L D E := by
  induction L with
  | nil => exact ⟨D,by simp [Covers]⟩
  | cons u L ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨C,hC⟩ := uniform_witness z u.2 D
    obtain ⟨p,hp⟩ := z.core.pair B C
    obtain ⟨E,hE⟩ := z.core.union p
    refine ⟨E,?_⟩
    intro v hv τ ht ex
    rcases List.mem_cons.mp hv with rfl | h
    · obtain ⟨y,hy,py⟩ := hC τ ht ex
      exact ⟨y,(hE y).mpr ⟨C,(hp _).mpr (.inr rfl),hy⟩,py⟩
    · obtain ⟨y,hy,py⟩ := hB v h τ ht ex
      exact ⟨y,(hE y).mpr ⟨B,(hp _).mpr (.inl rfl),hy⟩,py⟩

def closure : Request := ⟨1,eq v0 (.app () v1)⟩
def requests : {n : Nat} → Formula Unit n → List Request
  | _, .bot | _, .eq .. | _, .mem .. => []
  | _, .conj p q | _, .disj p q | _, .imp p q | _, .iff p q => requests p ++ requests q
  | n, .ex p => ⟨n,p⟩ :: requests p
  | n, .all p => ⟨n,imp p bot⟩ :: requests p

theorem stable (h : Covers A [closure] D D) : Stable A D := by
  intro f x hx
  cases f
  obtain ⟨y,hy,eq⟩ := h closure (by simp) (push x Fin.elim0)
    ((show InSet A.mem D Fin.elim0 from fun i => Fin.elim0 i).push hx)
    ⟨A.j x,rfl⟩
  change A.mem (A.j x) D
  exact (show y = A.j x from eq) ▸ hy

theorem Covers.of_sub {L K : List Request} (h : Covers A L D E)
    (s : ∀ u ∈ K, u ∈ L) : Covers A K D E :=
  fun u hu => h u (s u hu)

#print axioms holds_cover
#print axioms cover_exists
#print axioms stable
#print axioms Covers.of_sub
end RJ.Reflection
