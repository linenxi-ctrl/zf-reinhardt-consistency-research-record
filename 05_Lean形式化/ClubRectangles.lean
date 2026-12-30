import Init
set_option autoImplicit false

/- Round 38. Predicates are sets. The seed computation, club closure and
   existence of measures are inputs. No well-order of witnesses is assumed. -/
namespace ClubRectangles
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

abbrev Family (T : Type _) := (T → Prop) → Prop

structure Proper {T : Type _} (F : Family T) : Prop where
  top : F (fun _ => True)
  mono : ∀ {A B : T → Prop}, F A → (∀ a, A a → B a) → F B
  meet : ∀ {A B : T → Prop}, F A → F B → F (fun a => A a ∧ B a)
  point : ∀ {A : T → Prop}, F A → ∃ a, A a

def Box (D : Family X) (F : Family Y) (R : X → Y → Prop) : Prop :=
  ∃ A H, D A ∧ F H ∧ ∀ x y, A x → H y → R x y

def Swap (D : Family X) (W : Family Y) : Prop :=
  ∀ R : X → Y → Prop, D (fun x => W (R x)) ↔ W (fun y => D (fun x => R x y))

variable {D : Family X} {W : Family Y}

theorem boxColumns (d : Proper D) (unbd : Family Y) (R : X → Y → Prop) :
    Box D unbd R ↔ ∃ H, unbd H ∧ (∀ y, H y → D (fun x => R x y)) ∧
      D (fun x => ∀ y, H y → R x y) := by
  constructor
  · rintro ⟨A, H, ha, hh, sub⟩
    exact ⟨H, hh, fun y hy => d.mono ha (fun x hx => sub x y hx hy),
      d.mono ha (fun x hx y hy => sub x y hx hy)⟩
  · rintro ⟨H, hh, _, hd⟩
    exact ⟨_, H, hd, hh, fun _ y hx hy => hx y hy⟩

theorem boxImage (d : Proper D) (club unbd covered : Family Y) (R : X → Y → Prop)
    (seed : ∀ E, covered E ↔ D (fun x => ∀ y, E y → R x y))
    (large : ∀ E, club E → unbd E)
    (closed : ∀ A H, D A → unbd H → (∀ x y, A x → H y → R x y) →
      club (fun y => ∀ x, A x → R x y)) :
    (∃ E, club E ∧ covered E) ↔ Box D unbd R := by
  constructor
  · rintro ⟨E, hc, he⟩
    exact ⟨_, E, (seed E).mp he, large E hc, fun _ y hx hy => hx y hy⟩
  · rintro ⟨A, H, ha, hh, sub⟩
    refine ⟨_, closed A H ha hh sub, (seed _).mpr ?_⟩
    exact d.mono ha (fun x hx _ hy => hy x hx)

theorem boxMeasure (R : X → Y → Prop) (unbd : Family Y)
    (tails : ∀ H, W H → unbd H)
    (closed : ∀ A H, D A → unbd H → (∀ x y, A x → H y → R x y) →
      W (fun y => ∀ x, A x → R x y)) :
    Box D unbd R ↔ Box D W R := by
  constructor
  · rintro ⟨A, H, ha, hh, sub⟩
    exact ⟨A, _, ha, closed A H ha hh sub, fun x _ hx hy => hy x hx⟩
  · rintro ⟨A, H, ha, hh, sub⟩
    exact ⟨A, H, ha, tails H hh, sub⟩

theorem agreeOnLarge (w : Proper W) {A B S : Y → Prop} (hs : W S)
    (agree : ∀ y, S y → (A y ↔ B y)) : W A ↔ W B := by
  constructor
  · exact fun h => w.mono (w.meet hs h) (fun y hy => (agree y hy.1).mp hy.2)
  · exact fun h => w.mono (w.meet hs h) (fun y hy => (agree y hy.1).mpr hy.2)

theorem fixedSwap (w : Proper W) (j : Y → Y) (fixed : W (fun y => j y = y))
    (sectionAt : (X → Y → Prop) → Y → Prop)
    (rows : ∀ R, D (fun x => W (R x)) ↔ W (sectionAt R))
    (cols : ∀ R y, D (fun x => R x y) ↔ sectionAt R (j y)) :
    Swap D W := by
  intro R
  apply (rows R).trans
  apply agreeOnLarge w fixed
  intro y hy
  exact (congrArg (sectionAt R) hy.symm).to_iff.trans (cols R y).symm

def push (W : Family Y) (p : Y → Z) : Family Z :=
  fun A => W (fun y => A (p y))

theorem pushSwap (sw : Swap D W) (p : Y → Z) : Swap D (push W p) := by
  intro R
  exact sw (fun x y => R x (p y))

theorem noOppositeBox (d : Proper D) (w : Proper W) (R : X → Y → Prop)
    (rows : D (fun x => W (R x))) : ¬ Box D W (fun x y => ¬ R x y) := by
  rintro ⟨A, H, ha, hh, sub⟩
  obtain ⟨x, ax, wx⟩ := d.point (d.meet ha rows)
  obtain ⟨y, hy, hit⟩ := w.point (w.meet hh wx)
  exact sub x y ax hy hit

theorem separation (d : Proper D) (w : Proper W) (sw : Swap D W)
    (R : X → Y → Prop) (rows : ∀ x, W (R x)) (miss : ¬ Box D W R) :
    D (fun x => W (R x)) ∧ W (fun y => D (fun x => R x y)) ∧
    ¬ (Box D W R ∨ Box D W (fun x y => ¬ R x y)) := by
  have h : D (fun x => W (R x)) := d.mono d.top (fun x _ => rows x)
  exact ⟨h, (sw R).mp h, fun b => b.elim miss (noOppositeBox d w R h)⟩

theorem pullBackBox (d : Proper D) {E : Family Z} (p : Y → Z)
    (R : X → Z → Prop) (S : X → Y → Prop) (J : X → Prop) (hj : D J)
    (agree : ∀ x, J x → ∀ y, S x y → R x (p y)) (large : Family Y)
    (cofinal : ∀ H, large H → E (fun z => ∃ y, H y ∧ p y = z)) :
    Box D large S → Box D E R := by
  rintro ⟨A, H, ha, hh, sub⟩
  refine ⟨_, _, d.meet ha hj, cofinal H hh, ?_⟩
  rintro x _ hx ⟨y, hy, rfl⟩
  exact agree x hx.2 y (sub x y hx.1 hy)

#print axioms boxColumns
#print axioms boxImage
#print axioms boxMeasure
#print axioms agreeOnLarge
#print axioms fixedSwap
#print axioms pushSwap
#print axioms noOppositeBox
#print axioms separation
#print axioms pullBackBox
end ClubRectangles
