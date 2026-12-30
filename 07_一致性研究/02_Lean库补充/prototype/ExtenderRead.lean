import ExtenderFamily
/- 先在 H 的纯语言中解码，再用 H 内替代取整张限制图。
   传递性只转移有界断言，不能单独推出两边幂集相同。 -/
set_option autoImplicit false
namespace RJ.Inner
open RJ.Q Formula
universe u
variable {M : Type u} {A : SetStructure M} {H : M → Prop} {r : Rel M}
  {i E : M} {F : Type} {n : Nat}

def Reads (r : Rel M) (E J x y : M) :=
  Sub r y J ∧ ∀ γ, r γ J → (r γ y ↔ ∃ U, Entry r E γ U ∧ r x U)

def reads (E J x y : Term F n) : Formula F n :=
  conj (sub y J) (all (imp (mem v0 J.up) (iff (mem v0 y.up)
    (ex (conj (entry E.up.up v1 v0) (mem x.up.up v0))))))

@[simp] theorem holds_reads (B : Structure F M) (ρ : Val M n) (E J x y : Term F n) :
    (reads E J x y).holds B ρ ↔
      Reads B.mem (E.eval B ρ) (J.eval B ρ) (x.eval B ρ) (y.eval B ρ) := by
  simp only [reads,holds,holds_sub,holds_entry,Term.eval_up]
  rfl

theorem Down.reads (d : Down r H) {e b x y : Dom H} :
    Reads (relation r H) e b x y ↔ Reads r e.val b.val x.val y.val := by
  refine and_congr d.sub ⟨?_,?_⟩
  · intro a γ hg
    let u : Dom H := ⟨γ,d _ b.property _ hg⟩
    refine (a u hg).trans ?_
    constructor
    · rintro ⟨U,hU,hx⟩
      exact ⟨U.val,d.entry.mp hU,hx⟩
    · rintro ⟨U,hU,hx⟩
      exact ⟨⟨U,(d.entry_args e.property hU).2⟩,d.entry.mpr hU,hx⟩
  · intro a γ hg
    refine (a γ.val hg).trans ?_
    constructor
    · rintro ⟨U,hU,hx⟩
      exact ⟨⟨U,(d.entry_args e.property hU).2⟩,d.entry.mpr hU,hx⟩
    · rintro ⟨U,hU,hx⟩
      exact ⟨U.val,d.entry.mp hU,hx⟩

theorem Extender.read (e : Extender A i E) (h : ClassMap A H) (z : ZFExpansion A)
    {x y : M} (s : Sub A.mem x i) : Reads A.mem E (A.j i) x y ↔ y = A.j x := by
  have sub := (h.sub x i).mpr s
  have spec (γ : M) (hg : A.mem γ (A.j i)) :
      A.mem γ (A.j x) ↔ ∃ U, Entry A.mem E γ U ∧ A.mem x U := by
    constructor
    · intro hx
      obtain ⟨U,u,_⟩ := slice_exists z i γ
      exact ⟨U,(e.2 _ _).mpr ⟨hg,u⟩,(u x).mpr ⟨s,hx⟩⟩
    · rintro ⟨U,ent,hx⟩
      exact (((((e.2 _ _).mp ent).2) x).mp hx).2
  constructor
  · rintro ⟨le,b⟩
    apply z.core.ext
    intro γ
    exact ⟨fun hy => (spec γ (le γ hy)).mpr ((b γ (le γ hy)).mp hy),
      fun hx => (b γ (sub γ hx)).mpr ((spec γ (sub γ hx)).mp hx)⟩
  · rintro rfl
    exact ⟨sub,spec⟩

def HasRestrictions (A : SetStructure M) (H : M → Prop) :=
  ∀ i, Ord A.mem i → ∃ P g, Power A.mem P i ∧ H g ∧
    Exact A.mem g P (fun x y => y = A.j x)

theorem HasExtenders.restrictions (s : HasExtenders A H)
    (h : ClassMap A H) (z : ZFExpansion A) : HasRestrictions A H := by
  intro i oi
  obtain ⟨E,he,e⟩ := s i oi
  let t : Dom H := ⟨E,he⟩
  let J := h.image i
  obtain ⟨P,p⟩ := h.inner_power z.base (h.all_ord z i oi) (e.covers h z he)
  let R := Reads (relation A.mem H) t J
  have agree (x y : Dom H) (hx : A.mem x.val P.val) : R x y ↔ y.val = A.j x.val :=
    h.down.reads.trans (e.read h z ((p _).mp hx))
  have f : Functional (relation A.mem H) P R := by
    intro x hx
    exact ⟨h.image x.val,(agree _ _ hx).mpr rfl,fun w hw => Subtype.ext ((agree _ _ hx).mp hw)⟩
  let q : Formula Empty 4 := reads v2 v3 v1 v0
  let ρ := push t (push J Fin.elim0)
  have spec (x y : Dom H) : q.holds (pureH A.mem H) (push y (push x ρ)) ↔ R x y :=
    holds_reads _ _ _ _ _ _
  have m := h.base z.base
  obtain ⟨g,eg⟩ := collect_exact m.core m.sep m.rep q ρ spec P f
  exact ⟨P.val,g.val,p,g.property,h.down.exact_up eg agree
    (fun x y _ eq => eq.symm ▸ h.lands x)⟩

#print axioms holds_reads
#print axioms Down.reads
#print axioms Extender.read
#print axioms HasExtenders.restrictions
#check HasExtenders.restrictions
end RJ.Inner

