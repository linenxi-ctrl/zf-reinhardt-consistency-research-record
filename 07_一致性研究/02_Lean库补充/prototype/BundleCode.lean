import TagCode
/- 任意序数长的序列，只要求每个值是 P(i) 的一个子集。
   用一份 P(L) 的子集编码，L 和标记表预先在内模型中取定。 -/
set_option autoImplicit false
namespace RJ.Inner
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {i k L t s C : M} {H : M → Prop}
  {F : Type} {n : Nat}

def LevelTwo (r : Rel M) (i U : M) := ∀ x, r x U → Sub r x i
def Pack (r : Rel M) (i k L t s C : M) :=
  ∀ w, r w C ↔ Sub r w L ∧ ∃ γ U x, r γ k ∧ Entry r s γ U ∧
    r x U ∧ Sub r x i ∧ Tagged r t γ x w

def Decode (r : Rel M) (i t C γ U : M) :=
  ∀ x, r x U ↔ Sub r x i ∧ ∃ w, r w C ∧ Tagged r t γ x w
def decode (i t C γ U : Term F n) : Formula F n :=
  all (iff (mem v0 U.up) (conj (sub v0 i.up)
    (ex (conj (mem v0 C.up.up) (tagged t.up.up γ.up.up v1 v0)))))

@[simp] theorem holds_decode (B : Structure F M) (ρ : Val M n) (i t C γ U : Term F n) :
    (decode i t C γ U).holds B ρ ↔ Decode B.mem
      (i.eval B ρ) (t.eval B ρ) (C.eval B ρ) (γ.eval B ρ) (U.eval B ρ) := by
  simp only [decode,holds,holds_sub,holds_tagged,Term.eval_up]
  rfl

theorem pack_exists (z : ZFBase r) (i k L t s : M) : ∃ C, Pack r i k L t s C := by
  obtain ⟨P,p⟩ := z.core.power L
  let q : Formula Empty 5 := ex (ex (ex (conj (mem v2 (.var 5))
    (conj (entry (.var 6) v2 v1) (conj (mem v0 v1)
      (conj (sub v0 (.var 7)) (tagged (.var 4) v2 v0 v3)))))))
  obtain ⟨C,c⟩ := z.sep q (push t (push k (push s (push i Fin.elim0)))) P
  refine ⟨C,?_⟩
  intro w
  refine (c w).trans ?_
  refine and_congr (p w) ?_
  simp only [q,holds,holds_entry,holds_sub,holds_tagged]
  rfl

theorem Decode.unique (c : Core r) {γ U V : M}
    (a : Decode r i t C γ U) (b : Decode r i t C γ V) : U = V :=
  c.ext _ _ (fun x => (a x).trans (b x).symm)

theorem Down.decode_in (d : Down r H) {i t C γ U : Dom H}
    (b : Decode r i.val t.val C.val γ.val U.val) :
    Decode (relation r H) i t C γ U := by
  intro x
  refine (b x.val).trans (and_congr d.sub.symm ?_)
  constructor
  · rintro ⟨w,hw,e⟩
    exact ⟨⟨w,d _ C.property _ hw⟩,hw,d.tagged.mpr e⟩
  · rintro ⟨w,hw,e⟩
    exact ⟨w.val,hw,d.tagged.mp e⟩

theorem Pack.value (b : Pack r i k L t s C) (g : Tags r i k L t)
    (c : Core r) (f : FnOn r s k) {γ U : M} (hg : r γ k)
    (e : Entry r s γ U) (u : LevelTwo r i U) : Decode r i t C γ U := by
  intro x
  constructor
  · intro hx
    have sx := u _ hx
    obtain ⟨w,sw,h⟩ := g.pack c hg sx
    exact ⟨sx,w,(b w).mpr ⟨sw,γ,U,x,hg,e,hx,sx,h⟩,h⟩
  · rintro ⟨sx,w,hw,h⟩
    obtain ⟨_,δ,V,y,hd,ev,hy,sy,a⟩ := (b w).mp hw
    obtain ⟨rfl,rfl⟩ := g.decode c hg hd sx sy h a
    exact (f.1 γ hg V U ev e) ▸ hy

theorem FnOn.exact_entry (f : FnOn r s k) : Exact r s k (Entry r s) := by
  refine ⟨f.2.2,fun x y => ⟨?_,And.right⟩⟩
  intro e
  refine ⟨?_,e⟩
  obtain ⟨p,hp,xy⟩ := e
  obtain ⟨a,b,ha,ab⟩ := f.2.2 _ hp
  exact (xy.decode ab).1.symm ▸ ha

#print axioms holds_decode
#print axioms pack_exists
#print axioms Decode.unique
#print axioms Down.decode_in
#print axioms Pack.value
#print axioms FnOn.exact_entry
#check Pack.value
end RJ.Inner

