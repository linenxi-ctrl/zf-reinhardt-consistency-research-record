import RankTower
/- 将一元函数的每次求值展开为集合图上的存在量词。J 的正式论域是 D。
   c 在 b 上编码函数，在 b 外解释成恒等；b=D 是通常的整域图。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {D b c : M} {n m : Nat}

def GraphFn (r : Rel M) (D c : M) :=
  ∀ x, r x D → ∃ y, r y D ∧ Entry r c x y ∧ ∀ z, r z D → Entry r c x z → z = y

def Represents (r : Rel M) (D c : M) (f : Inside r D → Inside r D) :=
  ∀ x y, Entry r c x.val y.val ↔ f x = y

theorem GraphFn.function (hf : GraphFn r D c) :
    ∃ f, Represents r D c f := by
  have ex : ∀ x : Inside r D, ∃ y : Inside r D, Entry r c x.val y.val ∧
      ∀ z : Inside r D, Entry r c x.val z.val → z = y := by
    intro x
    obtain ⟨y,hy,entry,single⟩ := hf x.val x.property
    exact ⟨⟨y,hy⟩,entry,fun z h => Subtype.ext (single z.val z.property h)⟩
  let f := fun x => Classical.choose (ex x)
  refine ⟨f,fun x y => ?_⟩
  have spec : Entry r c x.val (f x).val ∧ ∀ z : Inside r D,
      Entry r c x.val z.val → z = f x := Classical.choose_spec (ex x)
  exact ⟨fun h => (spec.2 _ h).symm,fun h => h ▸ spec.1⟩

def Step (r : Rel M) (b c x y : M) :=
  (r x b ∧ r y b ∧ Entry r c x y) ∨ (¬r x b ∧ x = y)
def CodeOn (r : Rel M) (D b c : M) (f : Inside r D → Inside r D) :=
  ∀ x y, Step r b c x.val y.val ↔ f x = y

theorem Represents.code {f : Inside r D → Inside r D} (h : Represents r D c f) :
    CodeOn r D D c f := by
  intro x y
  constructor
  · rintro (⟨_,_,e⟩ | ⟨e,_⟩)
    · exact (h x y).mp e
    · exact (e x.property).elim
  · exact fun e => .inl ⟨x.property,y.property,(h x y).mpr e⟩

def func (r : Rel M) (D : M) (f : Inside r D → Inside r D) : SetStructure (Inside r D) :=
  ⟨insideRel r D,fun _ => f⟩

namespace Q
open Formula
def graphFn (d c : Term Empty n) : Formula Empty n :=
  all (imp (mem v0 d.up)
    (ex (conj (mem v0 d.up.up) (conj (entry c.up.up v1 v0)
      (all (imp (mem v0 d.up.up.up) (imp (entry c.up.up.up v2 v0) (eq v0 v1))))))))

def step (b c x y : Term Empty n) : Formula Empty n :=
  disj (conj (mem x b) (conj (mem y b) (entry c x y)))
    (conj (imp (mem x b) bot) (eq x y))

@[simp] theorem holds_graphFn (r : Rel M) (ρ : Val M n) (d c : Term Empty n) :
    (graphFn d c).holds (pureStruct r) ρ ↔
      GraphFn r (d.eval (pureStruct r) ρ) (c.eval (pureStruct r) ρ) := by
  simp only [graphFn, holds, holds_entry, Term.eval_up]
  rfl

@[simp] theorem holds_step (r : Rel M) (ρ : Val M n) (b c x y : Term Empty n) :
    (step b c x y).holds (pureStruct r) ρ ↔
      Step r (b.eval (pureStruct r) ρ) (c.eval (pureStruct r) ρ)
        (x.eval (pureStruct r) ρ) (y.eval (pureStruct r) ρ) := by
  simp only [step, holds, holds_entry]
  rfl
end Q

open Q

def Term.via {n m : Nat} (d b c : Term Empty m) (ts : Fin n → Term Empty m)
    (y : Term Empty m) : Term Unit n → Formula Empty m
  | .var i => .eq (ts i) y
  | .app _ t => .ex (.conj (.mem v0 d.up) (.conj
      (via d.up b.up c.up (fun i => (ts i).up) v0 t)
      (step b.up c.up v0 y.up)))

def Formula.eraseOp {n m : Nat} (d b c : Term Empty m) (ts : Fin n → Term Empty m) :
    Formula Unit n → Formula Empty m
  | .bot => .bot
  | .eq t u => .ex (.conj (.mem v0 d.up) (.conj
      (Term.via d.up b.up c.up (fun i => (ts i).up) v0 t)
      (Term.via d.up b.up c.up (fun i => (ts i).up) v0 u)))
  | .mem t u => .ex (.ex (.conj (.mem v1 d.up.up) (.conj (.mem v0 d.up.up)
      (.conj (Term.via d.up.up b.up.up c.up.up (fun i => (ts i).up.up) v1 t)
      (.conj (Term.via d.up.up b.up.up c.up.up (fun i => (ts i).up.up) v0 u)
        (.mem v1 v0))))))
  | .conj p q => .conj (eraseOp d b c ts p) (eraseOp d b c ts q)
  | .disj p q => .disj (eraseOp d b c ts p) (eraseOp d b c ts q)
  | .imp p q => .imp (eraseOp d b c ts p) (eraseOp d b c ts q)
  | .iff p q => .iff (eraseOp d b c ts p) (eraseOp d b c ts q)
  | .all p => .all (.imp (.mem v0 d.up) (eraseOp d.up b.up c.up (liftSub ts) p))
  | .ex p => .ex (.conj (.mem v0 d.up) (eraseOp d.up b.up c.up (liftSub ts) p))

variable {f : Inside r D → Inside r D} (code : CodeOn r D b c f)
variable (sub : Sub r b D)
include code sub
theorem Term.via_spec (t : Term Unit n) (d u v : Term Empty m) (ts : Fin n → Term Empty m)
    (y : Term Empty m) (ρ : Val M m) (η : Val (Inside r D) n)
    (hd : d.eval (pureStruct r) ρ = D) (hb : u.eval (pureStruct r) ρ = b)
    (hc : v.eval (pureStruct r) ρ = c)
    (ha : ∀ i, (ts i).eval (pureStruct r) ρ = (η i).val) :
    (Term.via d u v ts y t).holds (pureStruct r) ρ ↔
      (t.eval (func r D f) η).val = y.eval (pureStruct r) ρ := by
  induction t generalizing m with
  | var i => rw [via, Formula.holds, ha]; rfl
  | app a t ih =>
    simp only [via, Formula.holds, holds_step, eval_up, hd, hb, hc]
    have aux (x : M) := ih d.up u.up v.up (fun i => (ts i).up) Q.v0 (push x ρ)
      ((eval_up d _ _ _).trans hd) ((eval_up u _ _ _).trans hb)
      ((eval_up v _ _ _).trans hc) (fun i => (eval_up _ _ _ _).trans (ha i))
    let w := t.eval (func r D f) η
    constructor
    · rintro ⟨x,_,ht,hs⟩
      have e : w.val = x := (aux x).mp ht
      have H : Step r b c x (y.eval (pureStruct r) ρ) := hs
      rw [← e] at H
      have sm : r (y.eval (pureStruct r) ρ) D := by
        rcases H with ⟨_,hy,_⟩ | ⟨_,hy⟩
        · exact sub _ hy
        · exact hy ▸ w.property
      exact congrArg Subtype.val ((code w ⟨_,sm⟩).mp H)
    · intro e
      refine ⟨w.val,w.property,(aux w.val).mpr rfl,?_⟩
      have ht := (code w (f w)).mpr rfl
      change (f w).val = _ at e
      rw [e] at ht
      exact ht
theorem Formula.erase_spec (p : Formula Unit n) (d u v : Term Empty m)
    (ts : Fin n → Term Empty m) (ρ : Val M m) (η : Val (Inside r D) n)
    (hd : d.eval (pureStruct r) ρ = D) (hb : u.eval (pureStruct r) ρ = b)
    (hc : v.eval (pureStruct r) ρ = c)
    (ha : ∀ i, (ts i).eval (pureStruct r) ρ = (η i).val) :
    (eraseOp d u v ts p).holds (pureStruct r) ρ ↔ p.holds (func r D f) η := by
  induction p generalizing m with
  | bot => rfl
  | eq t w =>
    have aux (t : Term Unit _) (x : M) :=
      Term.via_spec code sub t d.up u.up v.up (fun i => (ts i).up)
        v0 (push x ρ) η ((Term.eval_up _ _ _ _).trans hd)
        ((Term.eval_up _ _ _ _).trans hb) ((Term.eval_up _ _ _ _).trans hc)
        (fun i => (Term.eval_up _ _ _ _).trans (ha i))
    simp only [eraseOp,holds,Term.eval_up,hd]
    constructor
    · rintro ⟨x,_,et,ew⟩
      exact Subtype.ext (((aux t x).mp et).trans ((aux w x).mp ew).symm)
    · intro e
      let x := t.eval (func r D f) η
      exact ⟨x.val,x.property,(aux t x.val).mpr rfl,
        (aux w x.val).mpr (congrArg Subtype.val e.symm)⟩
  | mem t w =>
    have aux (t : Term Unit _) (x y : M) (z : Term Empty (_+2)) :=
      Term.via_spec code sub t d.up.up u.up.up v.up.up (fun i => (ts i).up.up)
        z (push y (push x ρ)) η (by simp only [Term.eval_up, hd])
        (by simp only [Term.eval_up, hb]) (by simp only [Term.eval_up, hc])
        (fun i => by simp only [Term.eval_up, ha])
    simp only [eraseOp,holds,Term.eval_up,hd]
    let a := t.eval (func r D f) η
    let z := w.eval (func r D f) η
    constructor
    · rintro ⟨x,y,_,_,et,ew,hxy⟩
      have ex : a.val = x := (aux t x y v1).mp et
      have ey : z.val = y := (aux w x y v0).mp ew
      change r a.val z.val
      rw [ex,ey]
      exact hxy
    · intro h
      exact ⟨a.val,z.val,a.property,z.property,(aux t a.val z.val v1).mpr rfl,
        (aux w a.val z.val v0).mpr rfl,h⟩
  | conj p q ih jh | disj p q ih jh | imp p q ih jh | iff p q ih jh =>
    rw [eraseOp, holds, ih d u v ts ρ η hd hb hc ha, jh d u v ts ρ η hd hb hc ha]
    rfl
  | all p ih =>
    have aux (x : Inside r D) :=
      ih d.up u.up v.up (liftSub ts) (push x.val ρ) (push x η)
        ((Term.eval_up _ _ _ _).trans hd) ((Term.eval_up _ _ _ _).trans hb)
        ((Term.eval_up _ _ _ _).trans hc) (agree_under (pureStruct r) ts ρ η ha x)
    simp only [eraseOp,holds,Term.eval_up,hd]
    exact ⟨fun h x => (aux x).mp (h x.val x.property),
      fun h x hx => (aux ⟨x,hx⟩).mpr (h _)⟩
  | ex p ih =>
    have aux (x : Inside r D) :=
      ih d.up u.up v.up (liftSub ts) (push x.val ρ) (push x η)
        ((Term.eval_up _ _ _ _).trans hd) ((Term.eval_up _ _ _ _).trans hb)
        ((Term.eval_up _ _ _ _).trans hc) (agree_under (pureStruct r) ts ρ η ha x)
    simp only [eraseOp,holds,Term.eval_up,hd]
    exact ⟨fun ⟨x,hx,hp⟩ => ⟨⟨x,hx⟩,(aux ⟨x,hx⟩).mp hp⟩,
      fun ⟨x,hx⟩ => ⟨x.val,x.property,(aux x).mpr hx⟩⟩

theorem CodeOn.separation (sep : Separation (pureStruct r)) (_tr : Trans r D)
    (cl : SubsetClosed r D) : Separation (func r D f) := by
  intro n p ρ a
  let η := push D (push b (push c (Subtype.val ∘ ρ)))
  let q := Formula.eraseOp v1 v2 v3 (push v0 (pars n 4)) p
  obtain ⟨z,hz⟩ := sep q η a.val
  have sm := cl a.val a.property z (fun x hx => ((hz x).mp hx).1)
  refine ⟨⟨z,sm⟩,?_⟩
  intro x
  have er := Formula.erase_spec code sub p v1 v2 v3 (push v0 (pars n 4))
    (push x.val η) (push x ρ) rfl rfl rfl (by
      intro i
      cases i using Fin.cases <;> rfl)
  exact (hz x.val).trans (and_congr_right fun _ => er)

omit code sub

def Q.over (p : Sentence Unit) (d c : Term Empty n) : Formula Empty n :=
  Formula.eraseOp d d c Fin.elim0 p

theorem Represents.over_iff {f : Inside r D → Inside r D} (g : Represents r D c f)
    (p : Sentence Unit) (d v : Term Empty n) (ρ : Val M n)
    (hd : d.eval (pureStruct r) ρ = D) (hc : v.eval (pureStruct r) ρ = c)
    (τ : Val (Inside r D) 0) :
    (Q.over p d v).holds (pureStruct r) ρ ↔ p.holds (func r D f) τ :=
  Formula.erase_spec g.code (fun _ ht => ht) p d d v Fin.elim0 ρ τ hd hd hc
    (fun i => Fin.elim0 i)
#print axioms Formula.erase_spec
#print axioms CodeOn.separation
#print axioms Represents.over_iff
#print axioms GraphFn.function
#print axioms Q.holds_step
#print axioms Term.via_spec
end RJ
