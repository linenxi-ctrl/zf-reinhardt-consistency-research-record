import SeedFixation

/-!
  不给出两张完整应用图，只用两张原始 SelfGraph 在有界域上的取值。
  G 是 f 在 k 上的图。W 是 w 在 k 的三次幂集上的图。
  读出 T = f(W)(G) 后，只需检验 (f(z), f(z)) 是否属于 T。
-/
set_option autoImplicit false
namespace RJ.Fork
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {f w : M → M} {k z U F B X Y G W P : M}

def Compatible (r : Rel M) (B X Y : M) :=
  ∀ i, r i B → (r i X ↔ r i Y)

def Coherent (r : Rel M) (k U : M) :=
  (∀ B, r B U → Sub r B k) ∧
    ∀ B X Y, r B U → Sub r X k → Sub r Y k → Compatible r B X Y → (r X U ↔ r Y U)

def Diag (r : Rel M) (k G B : M) := ∀ i, r i B ↔ r i k ∧ Entry r G i i

def Reads (r : Rel M) (k Y W z U : M) :=
  ∀ G, Sub r G Y → ∃ T, Entry r W G T ∧
    (∀ T', Entry r W G T' → T' = T) ∧
    ∀ B, Diag r k G B → (r B U ↔ Entry r T z z)

namespace Syntax
variable {n : Nat}

def compat (B X Y : Term Empty n) : Formula Empty n :=
  all (imp (mem v0 B.up) (iff (mem v0 X.up) (mem v0 Y.up)))

def coherent (k U : Term Empty n) : Formula Empty n :=
  conj (all (imp (mem v0 U.up) (sub v0 k.up)))
    (all (all (all (imp (mem v2 U.up.up.up) (imp (sub v1 k.up.up.up)
      (imp (sub v0 k.up.up.up) (imp (compat v2 v1 v0)
        (iff (mem v1 U.up.up.up) (mem v0 U.up.up.up)))))))))

def reads (k Y W z U : Term Empty n) : Formula Empty n :=
  all (imp (sub v0 Y.up) (ex (conj (entry W.up.up v1 v0)
    (conj (all (imp (entry W.up.up.up v2 v0) (eq v0 v1)))
      (all (imp (fix k.up.up.up v0 v2)
        (iff (mem v0 U.up.up.up) (entry v1 z.up.up.up z.up.up.up))))))))

@[simp] theorem holds_compat (r : Rel M) (ρ : Val M n) (b x y : Term Empty n) :
    (compat b x y).holds (pureStruct r) ρ ↔ Compatible r
      (b.eval (pureStruct r) ρ) (x.eval (pureStruct r) ρ) (y.eval (pureStruct r) ρ) := by
  simp only [compat,holds,Term.eval_up]
  rfl

theorem holds_coherent (r : Rel M) (ρ : Val M n) (i d : Term Empty n) :
    (coherent i d).holds (pureStruct r) ρ ↔
    Coherent r (i.eval (pureStruct r) ρ) (d.eval (pureStruct r) ρ) := by
  simp only [coherent,holds,holds_sub,holds_compat,Term.eval_up]
  rfl

theorem holds_reads (r : Rel M) (ρ : Val M n) (i y g x d : Term Empty n) :
    (reads i y g x d).holds (pureStruct r) ρ ↔ Reads r
      (i.eval (pureStruct r) ρ) (y.eval (pureStruct r) ρ) (g.eval (pureStruct r) ρ)
      (x.eval (pureStruct r) ρ) (d.eval (pureStruct r) ρ) := by
  simp only [reads,holds,holds_sub,holds_entry,holds_fix,Term.eval_up]
  rfl
end Syntax

theorem Compatible.move (h : Compatible r B X Y) (el : Elementary r f) :
    Compatible r (f B) (f X) (f Y) := by
  have t := el (Syntax.compat v0 v1 v2) (push B (push X (push Y Fin.elim0)))
  rw [Syntax.holds_compat,Syntax.holds_compat] at t
  exact t.mpr h

theorem Coherent.move (h : Coherent r k U) (a : Acts r k f) : Coherent r k (f U) := by
  have t := a.el (Syntax.coherent v0 v1) (push k (push U Fin.elim0))
  rw [Syntax.holds_coherent,Syntax.holds_coherent] at t
  have d : Coherent r (f k) (f U) := t.mpr h
  rwa [a.fk] at d

theorem derived_coherent (b : Acts r k w) (s : Derived r k z U w) : Coherent r k U := by
  refine ⟨fun B hb => ((s B).mp hb).1,?_⟩
  intro A D E ha hd he eq
  have tr : r z (w D) ↔ r z (w E) := eq.move b.el z ((s A).mp ha).2
  exact ((s D).trans (and_iff_right hd)).trans (tr.trans
    (((s E).trans (and_iff_right he)).symm))

theorem Coherent.fixed_of_image (h0 : Coherent r k U) (c : Core r)
    (a : Acts r k f) (h : Fixed r k F f) (hf : r F (f U)) : f U = U := by
  have h1 := h0.move a
  apply c.ext
  intro X
  rcases Classical.em (Sub r X k) with sx | no
  · have eq : Compatible r F X (f X) := by
      intro i hi
      have tr := (Elementary.embedding a.el).map_mem i X
      rw [((h i).mp hi).2] at tr
      exact tr.symm
    exact (h1.2 F X (f X) hf sx (a.subset sx) eq).trans
      ((Elementary.embedding a.el).map_mem _ _)
  · exact ⟨fun hy => (no (h1.1 X hy)).elim,fun hy => (no (h0.1 X hy)).elim⟩

theorem fixed_iff_member (c : Core r) (o : Ord r k)
    (a : Acts r k f) (b : Acts r k w) (hz : r z k)
    (s : Derived r k z U w) (h : Fixed r k F f) :
    f U = U ↔ r F (f U) := by
  constructor
  · intro e
    rw [e]
    exact fixed_member c o a b hz s h e
  · exact (derived_coherent b s).fixed_of_image c a h

theorem Acts.power (a : Acts r k f) (c : Core r) (p : Power r P k) : Acts r P f := by
  have q := (Elementary.map_power a.el P k).mpr p
  rw [a.fk] at q
  exact ⟨a.el,a.sep,c.ext _ _ (fun x => (q x).trans (p x).symm)⟩

theorem read_code (b : Acts r k w) (hz : r z k) (s : Derived r k z U w)
    (cod : Code r Y W w) : Reads r k Y W z U := by
  intro A ha
  refine ⟨w A,(cod A ha _).mpr rfl,fun T h => ((cod A ha T).mp h).symm,?_⟩
  intro X dx
  have t := b.el (Syntax.fix v0 v1 v2) (push k (push X (push A Fin.elim0)))
  rw [Syntax.holds_fix,Syntax.holds_fix] at t
  have h : Diag r (w k) (w A) (w X) := t.mpr dx
  rw [b.fk] at h
  refine (s X).trans ?_
  have sx : Sub r X k := fun i hi => ((dx i).mp hi).1
  exact (and_iff_right sx).trans ((h z).trans (and_iff_right hz))

#print axioms derived_coherent
#print axioms Coherent.fixed_of_image
#print axioms fixed_iff_member
#print axioms Acts.power
#print axioms read_code
end RJ.Fork

namespace RJ.Fork
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {f w : M → M} {k z U F B X Y G W P : M}

theorem Reads.move (h : Reads r k Y W z U) (a : Acts r k f) (y : f Y = Y) :
    Reads r k Y (f W) (f z) (f U) := by
  have t := a.el (Syntax.reads v0 v1 v2 v3 v4)
    (push k (push Y (push W (push z (push U Fin.elim0)))))
  rw [Syntax.holds_reads,Syntax.holds_reads] at t
  have tr : Reads r (f k) (f Y) (f W) (f z) (f U) := t.mpr h
  rwa [a.fk,y] at tr

def OnBase (r : Rel M) (k G : M) (f : M → M) :=
  ∀ i y, Entry r G i y ↔ r i k ∧ f i = y

theorem bounded_graph (a : Acts r k f) (c : Core r) (p : Power r P k) (y : Power r Y P) :
    ∃ G, Sub r G Y ∧ OnBase r k G f := by
  let q : Formula Unit 2 := eq (.app () v1) v0
  obtain ⟨g,t⟩ := a.sep (Q.recordGraph q) (push k (push k Fin.elim0)) Y
  have spec (u : M) : r u g ↔ r u Y ∧ ∃ i v, r i k ∧ r v k ∧ KPair r u i v ∧ f i = v :=
    (t u).trans (and_congr_right fun _ =>
      Q.holds_recordGraph (expand r f) q Fin.elim0 k k u)
  refine ⟨g,fun x hx => ((spec x).mp hx).1,?_⟩
  intro i v
  constructor
  · rintro ⟨u,hu,hiv⟩
    obtain ⟨_,j,d,hj,_,hjd,e⟩ := (spec u).mp hu
    obtain ⟨rfl,rfl⟩ := hiv.decode hjd
    exact ⟨hj,e⟩
  · rintro ⟨hi,rfl⟩
    obtain ⟨u,b⟩ := c.kpair i (f i)
    have hv := a.maps hi
    exact ⟨u,(spec u).mpr ⟨b.bounded hi hv p y,i,f i,hi,hv,b,rfl⟩,b⟩

/-- 输入固定的 G、W，输出唯一的 T。没有量化完整应用图。 -/
theorem read_iff (c : Core r) (o : Ord r k) (a : Acts r k f) (b : Acts r k w)
    (hz : r z k) (s : Derived r k z U w) (fy : f Y = Y)
    (g : OnBase r k G f) (gy : Sub r G Y) (cod : Code r Y W w) :
    ∃ T, Entry r (f W) G T ∧ (∀ T', Entry r (f W) G T' → T' = T) ∧
      (f U = U ↔ Entry r T (f z) (f z)) := by
  obtain ⟨d,hd⟩ := a.fixed_set
  have gd : Diag r k G d := fun i =>
    (hd i).trans (and_congr_right fun hi => ((g i i).trans (and_iff_right hi)).symm)
  obtain ⟨T,t,u,v⟩ := (read_code b hz s cod).move a fy G gy
  exact ⟨T,t,u,(fixed_iff_member c o a b hz s hd).trans (v d gd)⟩

/-- 同一组有限秩编码同时适用于所有种子。 -/
def Table (r : Rel M) (k : M) (f w : M → M) (P Y G W T : M) :=
  Power r P k ∧ Power r Y P ∧ Sub r G Y ∧ OnBase r k G f ∧ Code r Y W w ∧
    Entry r (f W) G T ∧ (∀ L, Entry r (f W) G L → L = T) ∧
    ∀ z, r z k → ∃ U, Derived r k z U w ∧ (∀ V, Derived r k z V w → V = U) ∧
      (f U = U ↔ Entry r T (f z) (f z))

theorem eval_image (a : Acts r Y f) (wd : Code r Y W w) (gy : Sub r G Y) :
    ∃ T, Entry r (f W) G T ∧ ∀ L, Entry r (f W) G L → L = T := by
  let q : Formula Empty 2 := all (imp (sub v0 v1) (ex
    (conj (entry v3 v1 v0) (all (imp (entry v4 v2 v0) (eq v0 v1))))))
  have spec (ρ : Val M 2) : q.holds (pureStruct r) ρ ↔
      ∀ i, Sub r i (ρ 0) → ∃ h, Entry r (ρ 1) i h ∧ ∀ j, Entry r (ρ 1) i j → j = h := by
    simp only [q,holds,holds_sub,holds_entry]
    rfl
  have tr := a.el q (push Y (push W Fin.elim0))
  rw [spec,spec] at tr
  have res : ∀ i, Sub r i (f Y) → ∃ h, Entry r (f W) i h ∧
      ∀ j, Entry r (f W) i j → j = h :=
    tr.mpr (fun i hi => ⟨w i,(wd i hi _).mpr rfl,fun j e => ((wd i hi j).mp e).symm⟩)
  rw [a.fk] at res
  exact res G gy

/-- 两张初等图确定一份可用于所有序数种子的检验表。包括空序数。 -/
theorem build_table (c : Core r) (o : Ord r k) (a : Acts r k f) (b : Acts r k w) :
    ∃ P Y G W T, Table r k f w P Y G W T := by
  obtain ⟨p,hp⟩ := c.power k
  obtain ⟨y,hy⟩ := c.power p
  have ay := (a.power c hp).power c hy
  have by' := (b.power c hp).power c hy
  obtain ⟨g,gy,fg⟩ := bounded_graph a c hp hy
  obtain ⟨d,wd⟩ := by'.coded c
  obtain ⟨T,t,u⟩ := eval_image ay wd gy
  refine ⟨p,y,g,d,T,hp,hy,gy,fg,wd,t,u,?_⟩
  intro z hz
  obtain ⟨d',s⟩ := b.derive c z
  obtain ⟨L,l,_,ok⟩ := read_iff c o a b hz s ay.fk fg gy wd
  exact ⟨d',s,fun V h => c.ext V d' (fun x => (h x).trans (s x).symm),u L l ▸ ok⟩

#print axioms bounded_graph
#print axioms Reads.move
#print axioms read_iff
#print axioms eval_image
#print axioms build_table
#check build_table
end RJ.Fork

namespace RJ.Fork
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {w f : M → M} {k z U : M}

/-- 验证项目 BasicUltra 的所有字段，不要求局部秩段满足替代。 -/
theorem derived_ultra (b : Acts r k w) (hz : r z k) (s : Derived r k z U w) :
    Inner.BasicUltra r k U := by
  have pos : r z (w k) := by rwa [b.fk]
  refine ⟨fun B hb => ((s B).mp hb).1,?_,?_,?_,?_⟩
  · intro B hb
    have t := b.el (ex (mem v0 v1)) (push B Fin.elim0)
    exact t.mp ⟨z,((s B).mp hb).2⟩
  · rintro B sub ⟨A,ha,le⟩
    exact (s B).mpr ⟨sub,(Elementary.map_sub b.el A B).mpr le z ((s A).mp ha).2⟩
  · intro B C hb hc
    obtain ⟨D,hd⟩ := (forget b.sep) (mem v0 v1) (push C Fin.elim0) B
    have part : Part r D C B := hd
    have mem := ((part.transfer b.el) z).mpr ⟨((s B).mp hb).2,((s C).mp hc).2⟩
    exact ⟨D,(s D).mpr ⟨fun i hi => ((s B).mp hb).1 i ((part i).mp hi).1,mem⟩,
      fun i hi => (part i).mp hi⟩
  · intro B
    rcases Classical.em (r z (w B)) with h | h
    · obtain ⟨D,hd⟩ := get_part b.sep B k
      exact .inl ⟨D,(s D).mpr ⟨fun i hi => ((hd i).mp hi).1,
        ((hd.transfer b.el) z).mpr ⟨pos,h⟩⟩,fun i hi => ((hd i).mp hi).2⟩
    · obtain ⟨D,hd⟩ := (forget b.sep) (imp (mem v0 v1) bot) (push B Fin.elim0) k
      let q : Formula Empty 3 := all (iff (mem v0 v1)
        (conj (mem v0 v2) (imp (mem v0 v3) bot)))
      have tr := b.el q (push D (push k (push B Fin.elim0)))
      have t : ∀ i, r i (w D) ↔ r i (w k) ∧ ¬ r i (w B) := tr.mpr hd
      exact .inr ⟨D,(s D).mpr ⟨fun i hi => ((hd i).mp hi).1,(t z).mpr ⟨pos,h⟩⟩,
        fun i hi => ((hd i).mp hi).2⟩

theorem Table.tests {P Y G W T : M} (h : Table r k f w P Y G W T)
    (b : Acts r k w) (hz : r z k) :
    ∃ U, Derived r k z U w ∧ Inner.BasicUltra r k U ∧
      (∀ V, Derived r k z V w → V = U) ∧ (f U = U ↔ Entry r T (f z) (f z)) := by
  obtain ⟨V,hv,d,e⟩ := h.2.2.2.2.2.2.2 z hz
  exact ⟨V,hv,derived_ultra b hz hv,d,e⟩

variable {D G H κ μ : M} {j : Inside r D → Inside r D} {i : Inside r D}

theorem local_action (c : Core r) (sep : Separation (pureStruct r)) (wide : Wide r D)
    (s : SelfGraph r D G κ) (rep : Represents r D G j)
    (fix : Entry r G i.val i.val) : Acts (insideRel r D) i j :=
  ⟨s.2.2.elementary c rep,rep.code.separation (fun _ h => h) sep wide.trans wide.subsets,
    (rep i i).mp fix⟩

/-- 直接消费两份内部 SelfGraph，不要求它们满足任何全域替代方案。 -/
theorem self_graph_table (c : Core r) (sep : Separation (pureStruct r))
    (wide : Wide r D) (inf : ∃ a, r a D ∧ InductiveSet r a) (oi : Ord r i.val)
    (sg : SelfGraph r D G κ) (sh : SelfGraph r D H μ)
    (gk : Entry r G i.val i.val) (hk : Entry r H i.val i.val) :
    ∃ f w, Represents r D G f ∧ Represents r D H w ∧
      Acts (insideRel r D) i f ∧ Acts (insideRel r D) i w ∧
      ∃ P Y A B T, Table (insideRel r D) i f w P Y A B T := by
  obtain ⟨u,gu⟩ := sg.1.function
  obtain ⟨v,hv⟩ := sh.1.function
  have a := local_action (i := i) c sep wide sg gu gk
  have b := local_action (i := i) c sep wide sh hv hk
  exact ⟨u,v,gu,hv,a,b,build_table (wide.core c inf) (Ord.down oi) a b⟩

/-- 在完整目标模型中对同一 j 及任意固定序数构造上述表。 -/
theorem target_table {A : SetStructure M} (m : ModelOfZFJ A) (o : Ord A.mem k)
    (e : A.j k = k) : ∃ P Y G W T, Table A.mem k A.j A.j P Y G W T := by
  have a : Acts A.mem k A.j := ⟨m.elementary,m.separation,e⟩
  exact build_table m.core o a a

#print axioms derived_ultra
#print axioms Table.tests
#print axioms local_action
#print axioms self_graph_table
#print axioms target_table
#check self_graph_table
#check target_table
end RJ.Fork
