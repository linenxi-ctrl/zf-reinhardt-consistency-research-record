import OrdinalUltra
/- 序列使用真正的集合函数图。除了总性、单值性，还排除与定义域无关的有序对及非有序对。 -/
set_option autoImplicit false
namespace RJ.Inner
open RJ.Q Formula
universe u
variable {M : Type u} {F : Type} {B : Structure F M} {r : Rel M}
  {H : M → Prop} {t a : M} {R : Rel M} {n : Nat}

def Clean (r : Rel M) (t a : M) :=
  ∀ p, r p t → ∃ x y, r x a ∧ KPair r p x y
def FnOn (r : Rel M) (t a : M) :=
  SingleOn r t a ∧ (∀ x, r x a → ∃ y, Entry r t x y) ∧ Clean r t a
def Exact (r : Rel M) (t a : M) (R : Rel M) :=
  Clean r t a ∧ ∀ x y, Entry r t x y ↔ r x a ∧ R x y
def SeqClosed (r : Rel M) (H : M → Prop) :=
  ∀ k, Ord r k → ∀ t, FnOn r t k → (∀ γ U, Entry r t γ U → H U) → H t
def AllFilters (r : Rel M) (H : M → Prop) :=
  ∀ i, Ord r i → ∀ U, BasicUltra r i U → H U
def Bundles (r : Rel M) (H : M → Prop) :=
  ∀ i, Ord r i → ∀ k, Ord r k → ∀ t, FnOn r t k →
    (∀ γ U, Entry r t γ U → BasicUltra r i U) → H t

theorem bundles_of_closed (s : SeqClosed r H) (u : AllFilters r H) : Bundles r H :=
  fun i oi k ok t f b => s k ok t f (fun γ U e => u i oi U (b γ U e))

theorem Exact.fn (d : Exact r t a R) (f : Functional r a R) : FnOn r t a := by
  refine ⟨?_,?_,d.1⟩
  · intro x hx y z hy hz
    obtain ⟨w,_,hw⟩ := f x hx
    exact (hw y ((d.2 x y).mp hy).2).trans (hw z ((d.2 x z).mp hz).2).symm
  · intro x hx
    obtain ⟨y,h,_⟩ := f x hx
    exact ⟨y,(d.2 x y).mpr ⟨hx,h⟩⟩

theorem Exact.unique (c : Core r) {s : M} (d : Exact r t a R) (e : Exact r s a R) :
    t = s := by
  have sub {t s : M} (d : Exact r t a R) (e : Exact r s a R) : Sub r t s := by
    intro p hp
    obtain ⟨x,y,_,k⟩ := d.1 p hp
    obtain ⟨q,hq,kq⟩ := (e.2 x y).mpr ((d.2 x y).mp ⟨p,hp,k⟩)
    exact (KPair.unique c kq k) ▸ hq
  exact c.ext _ _ (fun p => ⟨sub d e p,sub e d p⟩)

theorem collect_exact (c : Core B.mem) (sep : Separation B) (rep : Replacement B)
    (p : Formula F (n+2)) (ρ : Val M n)
    (spec : ∀ x y, p.holds B (push y (push x ρ)) ↔ R x y)
    (a : M) (fn : Functional B.mem a R) : ∃ t, Exact B.mem t a R := by
  obtain ⟨t,ht⟩ := collect_function c sep rep p ρ spec a fn
  let q : Formula F 2 := ex (ex (conj (mem v1 v3) (kpair v2 v1 v0)))
  obtain ⟨s,hs⟩ := sep q (push a Fin.elim0) t
  have clean (u : M) :
      B.mem u s ↔ B.mem u t ∧ ∃ x y, B.mem x a ∧ KPair B.mem u x y := by
    refine (hs u).trans ?_
    simp only [q,holds,holds_kpair]
    rfl
  refine ⟨s,fun u hu => ((clean u).mp hu).2,?_⟩
  intro x y
  constructor
  · rintro ⟨u,hu,k⟩
    exact (ht x y).mp ⟨u,((clean u).mp hu).1,k⟩
  · intro b
    obtain ⟨u,hu,k⟩ := (ht x y).mpr b
    exact ⟨u,(clean u).mpr ⟨hu,x,y,b.1,k⟩,k⟩

def fnOn (t a : Term F n) : Formula F n :=
  conj (singleOn t a) (conj
    (all (imp (mem v0 a.up) (ex (entry t.up.up v1 v0))))
    (all (imp (mem v0 t.up) (ex (ex (conj (mem v1 a.up.up.up) (kpair v2 v1 v0)))))))

@[simp] theorem holds_fnOn (D : Structure F M) (ρ : Val M n) (t a : Term F n) :
    (fnOn t a).holds D ρ ↔ FnOn D.mem (t.eval D ρ) (a.eval D ρ) := by
  simp only [fnOn,holds,holds_singleOn,holds_entry,holds_kpair,Term.eval_up]
  rfl

theorem Down.exact_up (d : Down r H) {a t : Dom H} {S : Rel (Dom H)}
    (e : Exact (relation r H) t a S)
    (agree : ∀ x y : Dom H, r x.val a.val → (S x y ↔ R x.val y.val))
    (land : ∀ x y, r x a.val → R x y → H y) :
    Exact r t.val a.val R := by
  constructor
  · intro p hp
    obtain ⟨x,y,hx,k⟩ := e.1 ⟨p,d _ t.property _ hp⟩ hp
    exact ⟨x.val,y.val,hx,d.kpair.mp k⟩
  · intro x y
    constructor
    · intro ent
      obtain ⟨hx,hy⟩ := d.entry_args t.property ent
      let u : Dom H := ⟨x,hx⟩
      let v : Dom H := ⟨y,hy⟩
      obtain ⟨hu,hs⟩ := (e.2 u v).mp (d.entry.mpr ent)
      exact ⟨hu,(agree u v hu).mp hs⟩
    · rintro ⟨hx,hy⟩
      let u : Dom H := ⟨x,d _ a.property _ hx⟩
      let v : Dom H := ⟨y,land _ _ hx hy⟩
      exact d.entry.mp ((e.2 u v).mpr ⟨hx,(agree u v hx).mpr hy⟩)

#print axioms bundles_of_closed
#print axioms Exact.fn
#print axioms Exact.unique
#print axioms collect_exact
#print axioms holds_fnOn
#print axioms Down.exact_up
#check collect_exact
end RJ.Inner

