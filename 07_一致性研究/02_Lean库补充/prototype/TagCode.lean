import OrdinalTags
/- 序列 s 的 γ 处每个子集 x 用 x ∪ {t(γ)} 编码。
   标记在 i 之外且互异，所以既能认出 γ，也能恢复原来的 x。 -/
set_option autoImplicit false
namespace RJ.Inner
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {H : M → Prop} {i k L t x y γ δ s : M}
  {F : Type} {n : Nat}

theorem Down.tags (d : Down r H) {i k L t : Dom H} (g : Tags (relation r H) i k L t) :
    Tags r i.val k.val L.val t.val := by
  refine ⟨d.ord.mp g.ord,d.sub.mp g.sub,?_,?_,?_⟩
  · intro γ hg a b ea eb
    exact congrArg Subtype.val (g.single ⟨γ,d _ k.property _ hg⟩ hg
      ⟨a,(d.entry_args t.property ea).2⟩ ⟨b,(d.entry_args t.property eb).2⟩
      (d.entry.mpr ea) (d.entry.mpr eb))
  · intro γ hg
    obtain ⟨a,e,al,ai⟩ := g.total ⟨γ,d _ k.property _ hg⟩ hg
    exact ⟨a.val,d.entry.mp e,al,ai⟩
  · intro γ hg δ hd a ea eb
    exact congrArg Subtype.val (g.inj ⟨γ,d _ k.property _ hg⟩ hg ⟨δ,d _ k.property _ hd⟩ hd
      ⟨a,(d.entry_args t.property ea).2⟩ (d.entry.mpr ea) (d.entry.mpr eb))

def Tagged (r : Rel M) (t γ x w : M) :=
  ∃ a, Entry r t γ a ∧ ∀ v, r v w ↔ r v x ∨ v = a

def tagged (t γ x w : Term F n) : Formula F n :=
  ex (conj (entry t.up γ.up v0)
    (all (iff (mem v0 w.up.up) (disj (mem v0 x.up.up) (eq v0 v1)))))

@[simp] theorem holds_tagged (B : Structure F M) (ρ : Val M n) (t γ x w : Term F n) :
    (tagged t γ x w).holds B ρ ↔
      Tagged B.mem (t.eval B ρ) (γ.eval B ρ) (x.eval B ρ) (w.eval B ρ) := by
  simp only [tagged,holds,holds_entry,Term.eval_up]
  rfl

theorem Down.tagged (d : Down r H) {t γ x w : Dom H} :
    Tagged (relation r H) t γ x w ↔ Tagged r t.val γ.val x.val w.val := by
  constructor
  · rintro ⟨a,e,b⟩
    refine ⟨a.val,d.entry.mp e,?_⟩
    intro v
    constructor
    · intro hv
      exact ((b ⟨v,d _ w.property _ hv⟩).mp hv).imp id (congrArg Subtype.val)
    · rintro (hx | rfl)
      · exact (b ⟨v,d _ x.property _ hx⟩).mpr (.inl hx)
      · exact (b a).mpr (.inr rfl)
  · rintro ⟨a,e,b⟩
    refine ⟨⟨a,(d.entry_args t.property e).2⟩,d.entry.mpr e,?_⟩
    intro v
    refine (b v.val).trans (or_congr Iff.rfl ?_)
    exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩

theorem Tags.pack (g : Tags r i k L t) (c : Core r)
    (hg : r γ k) (sx : Sub r x i) : ∃ w, Sub r w L ∧ Tagged r t γ x w := by
  obtain ⟨a,ea,al,_⟩ := g.total γ hg
  obtain ⟨b,hb⟩ := c.pair a a
  obtain ⟨p,hp⟩ := c.pair x b
  obtain ⟨w,hw⟩ := c.union p
  have eq (v : M) : r v w ↔ r v x ∨ v = a := by
    rw [hw]
    constructor
    · rintro ⟨u,hu,vu⟩
      rcases (hp u).mp hu with rfl | rfl
      · exact .inl vu
      · exact .inr (((hb v).mp vu).elim id id)
    · rintro (h | rfl)
      · exact ⟨x,(hp x).mpr (.inl rfl),h⟩
      · exact ⟨b,(hp b).mpr (.inr rfl),(hb _).mpr (.inl rfl)⟩
  refine ⟨w,?_,a,ea,eq⟩
  intro v hv
  rcases (eq v).mp hv with h | rfl
  · exact g.sub _ (sx _ h)
  · exact al

theorem Tags.decode (g : Tags r i k L t) (c : Core r) {w : M}
    (hg : r γ k) (hd : r δ k) (sx : Sub r x i) (sy : Sub r y i)
    (a : Tagged r t γ x w) (b : Tagged r t δ y w) : γ = δ ∧ x = y := by
  obtain ⟨v,ev,bv⟩ := a
  obtain ⟨u,eu,bu⟩ := b
  obtain ⟨j,ej,_,ji⟩ := g.total γ hg
  have vi : ¬r v i := (g.single _ hg _ _ ej ev) ▸ ji
  have vu : v = u := ((bu v).mp ((bv v).mpr (.inr rfl))).resolve_left
    (fun vy => vi (sy _ vy))
  subst u
  refine ⟨g.inj _ hg _ hd _ ev eu,c.ext _ _ ?_⟩
  intro z
  constructor
  · intro zx
    exact ((bu z).mp ((bv z).mpr (.inl zx))).resolve_right (fun e => vi (e ▸ sx _ zx))
  · intro zy
    exact ((bv z).mp ((bu z).mpr (.inl zy))).resolve_right (fun e => vi (e ▸ sy _ zy))

#print axioms Down.tags
#print axioms holds_tagged
#print axioms Down.tagged
#print axioms Tags.pack
#print axioms Tags.decode
#check Tags.decode
end RJ.Inner

