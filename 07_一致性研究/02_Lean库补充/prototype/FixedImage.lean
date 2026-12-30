import ReinhardtPrototype
/- 切口闭包和图像固定。高嵌入只转移纯图谓词。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {h : M → M} {B a b : M}

structure Cut (r : Rel M) (h : M → M) (B : M) : Prop where
  trans : Trans r B
  fix : ∀ x, r x B → h x = x
  absorb : ∀ x, Sub r x B → h x = x → r x B

theorem Cut.moved (K : Cut r h B) (c : Core r) : h B ≠ B :=
  fun eq => c.irrefl B (K.absorb B (fun _ h' => h') eq)

theorem Cut.closed_subsets (K : Cut r h B) (c : Core r) (eh : Elementary r h)
    (ha : r a B) (ba : Sub r b a) : r b B := by
  have sub : Sub r (h b) a := by
    have t := (eh.map_sub b a).mpr ba
    rw [K.fix a ha] at t
    exact t
  have small : Sub r b B := fun z hz => K.trans a ha z (ba z hz)
  refine K.absorb b small (c.ext (h b) b ?_)
  intro z
  constructor
  · intro hz
    have f := K.fix z (K.trans a ha z (sub z hz))
    apply (eh.embedding.map_mem z b).mp
    rw [f]
    exact hz
  · intro hz
    have t := (eh.embedding.map_mem z b).mpr hz
    rw [K.fix z (small z hz)] at t
    exact t

/- 允许 c 的像图改变。单值性与精确值域转移足以处理每个原输入。 -/
theorem fixed_range (c : Core r) (eh : Elementary r h) {g : M}
    (fa : h a = a) (fx : ∀ x, r x a → h x = x) (fy : ∀ y, r y b → h y = y)
    (tot : ∀ x, r x a → ∃ y, Entry r g x y)
    (single : SingleOn r g a) (ran : RangeOn r g a b) : h b = b := by
  have rs := (eh.map_rangeOn g a b).mpr ran
  have ss := (eh.map_singleOn g a).mpr single
  rw [fa] at rs ss
  have transfer : ∀ x y, r x a → Entry r g x y → Entry r (h g) x y := by
    intro x y hx hxy
    have hy := (ran y).mpr ⟨x, hx, hxy⟩
    have t := (eh.map_entry g x y).mpr hxy
    rw [fx x hx, fy y hy] at t
    exact t
  refine c.ext (h b) b ?_
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := (rs y).mp hy
    obtain ⟨z, hxz⟩ := tot x hx
    have e := ss x hx y z hxy (transfer x z hx hxz)
    exact (ran y).mpr ⟨x, hx, e.symm ▸ hxz⟩
  · intro hy
    obtain ⟨x, hx, hxy⟩ := (ran y).mp hy
    exact (rs y).mpr ⟨x, hx, transfer x y hx hxy⟩

theorem Cut.range_mem (K : Cut r h B) (c : Core r) (eh : Elementary r h)
    {g : M} (ha : r a B) (sb : Sub r b B)
    (tot : ∀ x, r x a → ∃ y, Entry r g x y)
    (single : SingleOn r g a) (ran : RangeOn r g a b) : r b B :=
  K.absorb b sb (fixed_range c eh (K.fix a ha)
    (fun x hx => K.fix x (K.trans a ha x hx)) (fun y hy => K.fix y (sb y hy))
    tot single ran)

/- Kuratowski 对在任意满足核心的内部成员关系上的唯一解码。 -/
theorem Pair.unique {s t x y : M} (p : Pair r s x y) (q : Pair r t x y)
    (c : Core r) : s = t :=
  c.ext s t (fun z => (p z).trans (q z).symm)

theorem Core.kpair (c : Core r) (x y : M) : ∃ p, KPair r p x y := by
  obtain ⟨s, hs⟩ := c.pair x x
  obtain ⟨d, hd⟩ := c.pair x y
  obtain ⟨p, hp⟩ := c.pair s d
  exact ⟨p, s, d, hs, hd, hp⟩

theorem KPair.unique {p q x y : M} (c : Core r) (hp : KPair r p x y)
    (hq : KPair r q x y) : p = q := by
  obtain ⟨s,d,hs,hd,hp⟩ := hp
  obtain ⟨t,b,ht,hb,hq⟩ := hq
  rw [← hs.unique ht c, ← hd.unique hb c] at hq
  exact hp.unique hq c

theorem KPair.fst {p x y : M} (hp : KPair r p x y) (z : M) :
    (∀ w, r w p → r z w) ↔ z = x := by
  obtain ⟨s,d,hs,hd,hp⟩ := hp
  constructor
  · intro H
    exact ((hs z).mp (H s ((hp s).mpr (.inl rfl)))).elim id id
  · rintro rfl w hw
    rcases (hp w).mp hw with rfl | rfl
    · exact (hs _).mpr (.inl rfl)
    · exact (hd _).mpr (.inl rfl)

theorem KPair.union {p x y : M} (hp : KPair r p x y) (z : M) :
    (∃ w, r w p ∧ r z w) ↔ z = x ∨ z = y := by
  obtain ⟨s,d,hs,hd,hp⟩ := hp
  constructor
  · rintro ⟨w, hw, hz⟩
    rcases (hp w).mp hw with rfl | rfl
    · exact .inl (((hs z).mp hz).elim id id)
    · exact (hd z).mp hz
  · exact fun hz => ⟨d, (hp d).mpr (.inr rfl), (hd z).mpr hz⟩

theorem KPair.decode {p x y z w : M} (hp : KPair r p x y) (hq : KPair r p z w) :
    x = z ∧ y = w := by
  have eq := (hq.fst x).mp ((hp.fst x).mpr rfl)
  subst z
  refine ⟨rfl, ?_⟩
  rcases (hq.union y).mp ((hp.union y).mpr (.inr rfl)) with e | e
  · rcases (hp.union w).mp ((hq.union w).mpr (.inr rfl)) with f | f
    · exact e.trans f.symm
    · exact f.symm
  · exact e

theorem KPair.bounded {p x y P PP : M} (hp : KPair r p x y)
    (hx : r x B) (hy : r y B) (low : Power r P B) (high : Power r PP P) : r p PP := by
  obtain ⟨s,d,hs,hd,hp⟩ := hp
  apply (high p).mpr
  intro w hw
  apply (low w).mpr
  intro v hv
  rcases (hp w).mp hw with rfl | rfl
  · exact (((hs v).mp hv).elim id id).symm ▸ hx
  · rcases (hd v).mp hv with rfl | rfl
    · exact hx
    · exact hy

#print axioms Cut.closed_subsets
#print axioms fixed_range
#print axioms Cut.range_mem
#print axioms KPair.decode
#print axioms KPair.bounded
end RJ
