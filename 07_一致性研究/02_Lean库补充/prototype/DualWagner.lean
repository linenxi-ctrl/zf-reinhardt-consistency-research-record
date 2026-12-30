import ClassRank
/- 对偶 Kinna–Wagner 原则。只需非空集合由某序数的幂集满射覆盖。
   若内模型中一个集合有此覆盖，且外界的所有序数双幂集元素都在内模型，
   则该集合的每个外部子集也在内模型。 -/
set_option autoImplicit false
namespace RJ.Inner
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {H : M → Prop} {a b g X : Dom H}

def DualKW (r : Rel M) :=
  ∀ Y, (∃ y, r y Y) → ∃ i P g, Ord r i ∧ Power r P i ∧ Onto r g P Y

def Double (r : Rel M) (H : M → Prop) :=
  ∀ i, Ord r i → ∀ A, (∀ s, r s A → Sub r s i) → H A

def Covered (r : Rel M) (H : M → Prop) (X : M) :=
  ∀ s, Sub r s X → H s

def dualKW {F : Type} : Sentence F :=
  all (imp (ex (mem v0 v1)) (ex (ex (ex (conj (ord v2)
    (conj (power v1 v2) (onto v0 v1 v3)))))))

theorem holds_dualKW {F : Type} (B : Structure F M) (τ : Val M 0) :
    dualKW.holds B τ ↔ DualKW B.mem := by
  simp only [dualKW,holds,holds_ord,holds_power,holds_onto]
  rfl

theorem Double.all_ord (h : Double r H) : AllOrd r H :=
  fun i oi => h i oi i oi.1

theorem Double.cover (h : Double r H) (d : Down r H)
    (o : Ord (relation r H) a) (p : Power (relation r H) X a) : Covered r H X.val := by
  intro B sb
  exact h _ (d.ord.mp o) _ (fun s hs => d.power_sub p s (sb _ hs))

theorem Down.cover_image (d : Down r H) (z : ZFBase r) (m : ZFBase (relation r H))
    (h : Covered r H X.val) (onto' : Onto (relation r H) g X b) : Covered r H b.val := by
  intro T sub
  let q : Formula Empty 3 := ex (conj (mem v0 v2) (RJ.Q.entry v3 v1 v0))
  obtain ⟨P,hP⟩ := z.sep q (push T (push g.val Fin.elim0)) X.val
  have pre (v : M) : r v P ↔ r v X.val ∧ ∃ y, r y T ∧ Entry r g.val v y := by
    refine (hP v).trans ?_
    simp only [q,holds,holds_entry]
    rfl
  let I : Dom H := ⟨P,h P (fun v hv => ((pre v).mp hv).1)⟩
  let p : Formula Empty 3 := ex (conj (mem v0 v2) (RJ.Q.entry v3 v0 v1))
  obtain ⟨C,hC⟩ := m.sep p (push I (push g Fin.elim0)) b
  have image (y : Dom H) : r y.val C.val ↔
      r y.val b.val ∧ ∃ x : Dom H, r x.val P ∧ Entry (relation r H) g x y := by
    refine (hC y).trans ?_
    simp only [p,holds,holds_entry]
    rfl
  have eq : C.val = T := by
    apply d.ext z.core C T _ (fun y hy => d _ b.property _ (sub _ hy))
    intro y
    rw [image]
    constructor
    · rintro ⟨_,x,hx,e⟩
      obtain ⟨xx,v,hv,ev⟩ := (pre _).mp hx
      let u : Dom H := ⟨v,d _ b.property _ (sub _ hv)⟩
      have eq := onto'.1 x xx u y (d.entry.mpr ev) e
      exact (congrArg Subtype.val eq) ▸ hv
    · intro hy
      obtain ⟨x,hx,ex⟩ := (onto'.2.1 y).mp (sub _ hy)
      exact ⟨sub _ hy,x,(pre _).mpr ⟨hx,y.val,hy,d.entry.mp ex⟩,ex⟩
  exact eq ▸ C.property

theorem Double.subsets (h : Double r H) (d : Down r H) (z : ZFBase r)
    (m : ZFBase (relation r H)) (kw : DualKW (relation r H)) : Subsets r H := by
  intro Y hy
  let v : Dom H := ⟨Y,hy⟩
  rcases Classical.em (∃ y, r y Y) with ⟨y,yy⟩ | no
  · obtain ⟨i,P,f,o,p,u⟩ := kw v ⟨⟨y,d Y hy y yy⟩,yy⟩
    exact d.cover_image z m (h.cover d o p) u
  · intro B s
    have e : B = Y := z.core.ext _ _ (fun x =>
      ⟨s x,fun t => (no ⟨x,t⟩).elim⟩)
    exact e.symm ▸ hy

theorem Double.exhaust (h : Double r H) (d : Down r H) (z : ZFBase r)
    (m : ZFBase (relation r H)) (kw : DualKW (relation r H)) : ∀ x, H x :=
  d.exhaust (h.subsets d z m kw) h.all_ord z m

#print axioms holds_dualKW
#print axioms Double.all_ord
#print axioms Down.cover_image
#print axioms Double.subsets
#print axioms Double.exhaust
#check Double.exhaust
end RJ.Inner
