import Init
set_option autoImplicit false

/- Round 44. Predicate-valued subsets and partial function graphs.
   All set-theoretic inputs (reflection, cardinal bounds, elementarity
   and seed evaluation) are parameters, never Lean axioms. -/
namespace ShortSupportLift
universe u v w i k
variable {X : Type u} {Y : Type v} {Z : Type w}
variable {I : Type i} {K : Type k}

abbrev P (T : Type _) := T → Prop
def Included (A B : P X) : Prop := ∀ x, A x → B x
def Cap (A B : P X) : P X := fun x => A x ∧ B x

/- A partial map is a single-valued graph. No section is selected. -/
def Functional (F : I → X → Prop) : Prop :=
  ∀ t x y, F t x → F t y → x = y

def Outputs (F : I → X → Prop) : P X := fun x => ∃ t, F t x

def Combine (T : I → P X → Prop) (enum : P X → K → X → Prop) :
    I × K → X → Prop :=
  fun t x => ∃ A, T t.1 A ∧ enum A t.2 x

theorem combinedFunctional (T : I → P X → Prop) (enum : P X → K → X → Prop)
    (table : Functional T) (single : ∀ A, Functional (enum A)) :
    Functional (Combine T enum) := by
  intro t x y hx hy
  obtain ⟨A, ha, ax⟩ := hx
  obtain ⟨B, hb, by'⟩ := hy
  have eq := table t.1 A B ha hb
  subst B
  exact single A t.2 x y ax by'

theorem outputContains (T : I → P X → Prop) (enum : P X → K → X → Prop)
    (lists : ∀ t A, T t A → Included A (Outputs (enum A)))
    (t : I) (A : P X) (ht : T t A) :
    Included A (Outputs (Combine T enum)) := by
  intro x hx
  obtain ⟨b, hb⟩ := lists t A ht x hx
  exact ⟨(t,b), A, ht, hb⟩

def Mon (small : P (P X)) (p : P X → P Y) : Prop :=
  ∀ A B, small A → small B → Included A B → Included (p A) (p B)

def Cofinal (small : P (P X)) (next : P (P Y)) (p : P X → P Y) : Prop :=
  ∀ B, next B → ∃ A, small A ∧ Included B (p A)

def PointCover (short : P (P X)) (p : P X → P Y) : Prop :=
  ∀ y, ∃ A, short A ∧ p A y

/- The table index I need not be wellordered. "bound" is the size
   estimate on the outputs of a partial map on coded pairs. -/
structure Collection (I : Type i) (K : Type k)
    (short small : P (P X)) (next : P (P Y)) where
  enum : P X → K → X → Prop
  single : ∀ A, Functional (enum A)
  lists : ∀ A, short A → Included A (Outputs (enum A))
  widen : ∀ A, short A → small A
  bound : ∀ F : I × K → X → Prop, Functional F → small (Outputs F)
  hit : ∀ B, next B → ∀ rel : Y → P X → Prop,
    (∀ y, B y → ∃ A, rel y A) →
    ∃ T : I → P X → Prop, Functional T ∧
      (∀ t A, T t A → ∃ y, B y ∧ rel y A) ∧
      (∀ y, B y → ∃ t A, T t A ∧ rel y A)

theorem cofinalFromHits {short small : P (P X)} {next : P (P Y)}
    (pack : Collection I K short small next) (p : P X → P Y)
    (mono : Mon small p) (all : PointCover short p) :
    Cofinal small next p := by
  intro B hB
  obtain ⟨T, funT, valid, hit⟩ :=
    pack.hit B hB (fun y A => short A ∧ p A y) (fun y _ => all y)
  have isShort : ∀ t A, T t A → short A := by
    intro t A h
    obtain ⟨_, _, ha, _⟩ := valid t A h
    exact ha
  have size := pack.bound _ (combinedFunctional T pack.enum funT pack.single)
  refine ⟨_, size, ?_⟩
  intro y hy
  obtain ⟨t, A, ht, hs, ha⟩ := hit y hy
  have sub := outputContains T pack.enum
    (fun r C hr => pack.lists C (isShort r C hr)) t A ht
  exact mono _ _ (pack.widen A hs) size sub y ha

/- q = j(p) and img(B) = j(B) are different parameters. Evaluation
   agrees only on the indicated range. No equality at a general B. -/
theorem secondCover {small : P (P X)} {next : P (P Y)} {last : P (P Z)}
    {p : P X → P Y} {q img : P Y → P Z}
    (sized : ∀ A, small A → next (p A))
    (first : Cofinal small next p) (second : Cofinal next last q)
    (mono : Mon next q)
    (eval : ∀ A, small A → ∀ z, q (p A) z → img (p A) z) :
    Cofinal next last img := by
  intro D hd
  obtain ⟨B, hb, sub⟩ := second D hd
  obtain ⟨A, ha, inc⟩ := first B hb
  have hp := sized A ha
  exact ⟨p A, hp, fun z hz => eval A ha z (mono B (p A) hb hp inc z (sub z hz))⟩

theorem cutAtRegular {next : P (P Y)} {last : P (P Z)}
    {img : P Y → P Z} (s : Z) (R : P Y)
    (seed : last (fun z => z = s)) (below : img R s)
    (restrictSize : ∀ B, next B → next (Cap B R))
    (inter : ∀ B, img B s → img R s → img (Cap B R) s)
    (avoids : ∀ C, next C → Included C R → ¬ img C s) :
    ¬ Cofinal next last img := by
  intro covers
  obtain ⟨B, hb, sub⟩ := covers _ seed
  exact avoids (Cap B R) (restrictSize B hb) (fun _ h => h.2)
    (inter B (sub s rfl) below)

theorem noRegularBranch {short small : P (P X)} {next : P (P Y)} {last : P (P Z)}
    (pack : Collection I K short small next)
    (p : P X → P Y) (q img : P Y → P Z)
    (sized : ∀ A, small A → next (p A)) (mono : Mon small p)
    (transfer : Mon small p → Cofinal small next p → Mon next q ∧ Cofinal next last q)
    (eval : ∀ A, small A → ∀ z, q (p A) z → img (p A) z)
    (s : Z) (R : P Y) (seed : last (fun z => z = s)) (below : img R s)
    (restrictSize : ∀ B, next B → next (Cap B R))
    (inter : ∀ B, img B s → img R s → img (Cap B R) s)
    (avoids : ∀ C, next C → Included C R → ¬ img C s) :
    ¬ PointCover short p := by
  intro all
  have first := cofinalFromHits pack p mono all
  obtain ⟨monQ, second⟩ := transfer mono first
  exact cutAtRegular s R seed below restrictSize inter avoids
    (secondCover sized first second monQ eval)

/- The recovery argument is separate from the exclusion. -/
theorem readLabel (r : I → X) (inj : ∀ i k, r i = r k → i = k)
    (b c : I) (R : X) (read : R = r b) (atCrit : r c = R) : b = c :=
  inj b c (read.symm.trans atCrit.symm)

theorem pushAtSeed (W : P (P I)) (U : P (P K)) (a : I → K)
    (b c : X) (test : P K → X → Prop)
    (fromW : ∀ A, W (fun i => A (a i)) ↔ test A b)
    (fromU : ∀ A, U A ↔ test A c) (read : b = c) :
    ∀ A, W (fun i => A (a i)) ↔ U A := by
  subst b
  exact fun A => (fromW A).trans (fromU A).symm

theorem leftInverseOn (a : I → K) (g : K → I) (i l : I)
    (hi : g (a i) = i) (hl : g (a l) = l) (same : a i = a l) : i = l :=
  hi.symm.trans ((congrArg g same).trans hl)

def BackGraph (a : I → K) (S : P I) (d : I) (t : K) (i : I) : Prop :=
  (S i ∧ a i = t) ∨ ((¬ ∃ l, S l ∧ a l = t) ∧ i = d)

theorem inverseGraph (a : I → K) (S : P I) (d : I)
    (inj : ∀ i l, S i → S l → a i = a l → i = l)
    (casesAt : ∀ t, (∃ l, S l ∧ a l = t) ∨ ¬ ∃ l, S l ∧ a l = t) :
    (∀ i, S i → BackGraph a S d (a i) i) ∧
    (∀ t, ∃ i, BackGraph a S d t i ∧ ∀ l, BackGraph a S d t l → l = i) := by
  refine ⟨fun _ hi => Or.inl ⟨hi, rfl⟩, ?_⟩
  intro t
  rcases casesAt t with ⟨i, hi, eq⟩ | no
  · refine ⟨i, Or.inl ⟨hi, eq⟩, ?_⟩
    intro l hl
    rcases hl with ⟨h, e⟩ | ⟨bad, _⟩
    · exact inj l i h hi (e.trans eq.symm)
    · exact False.elim (bad ⟨i, hi, eq⟩)
  · refine ⟨d, Or.inr ⟨no, rfl⟩, ?_⟩
    intro l hl
    rcases hl with ⟨h, e⟩ | ⟨_, ed⟩
    · exact False.elim (no ⟨l, h, e⟩)
    · exact ed

theorem recoveryByValues (evS : (X → Y) → Y) (evK : (K → Y) → Y)
    (evU : (I → Y) → Y) (reads : (K → I) → Prop) (u : Y)
    (factor : ∀ f, ∃ q, evS f = evU q)
    (compose : ∀ g, reads g → ∀ q, evU q = evK (fun t => q (g t)))
    (base : ∀ h, ∃ f, evS f = evK h) (self : ∃ f, evS f = u)
    (trim : ∀ h, evK h = u → ∃ g, reads g) :
    (∃ g, reads g) ↔ ∀ y, (∃ f, evS f = y) ↔ ∃ h, evK h = y := by
  constructor
  · rintro ⟨g, hg⟩ y
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨q, hq⟩ := factor f
      exact ⟨_, ((hq.trans (compose g hg q)).symm)⟩
    · rintro ⟨h, rfl⟩
      exact base h
  · intro eq
    obtain ⟨h, hh⟩ := (eq u).mp self
    exact trim h hh

#print axioms combinedFunctional
#print axioms outputContains
#print axioms cofinalFromHits
#print axioms secondCover
#print axioms cutAtRegular
#print axioms noRegularBranch
#print axioms readLabel
#print axioms pushAtSeed
#print axioms leftInverseOn
#print axioms inverseGraph
#print axioms recoveryByValues
end ShortSupportLift
