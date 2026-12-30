import ReflectRequests
/- 对固定有限公式表选取最小的下一个见证高度。这是内部可定义函数。 -/
set_option autoImplicit false
namespace RJ.Reflection
open RJ.Q RJ.UF Formula
universe u
variable {M : Type u} {A : SetStructure M} {L : List Request} {i k w a : M}

def Higher (A : SetStructure M) (L : List Request) (i k : M) :=
  A.mem i k ∧ ∃ D E, RankAt A.mem i D ∧ RankAt A.mem k E ∧ Covers A L D E
def Next (A : SetStructure M) (L : List Request) (i k : M) :=
  (Ord A.mem i ∧ LeastOrd A.mem (Higher A L i) k) ∨ (¬ Ord A.mem i ∧ k = i)
def higher (L : List Request) : Formula Unit 2 :=
  conj (mem v1 v0) (ex (ex (conj (rankAt v3 v1) (conj (rankAt v2 v0) (cover v1 v0 L)))))
def nextLevel (L : List Request) : Formula Unit 2 :=
  disj (conj (ord v1) (leastOrd (higher L))) (conj (imp (ord v1) bot) (eq v0 v1))

theorem holds_higher (i k : M) :
    (higher L).holds A (push k (push i Fin.elim0)) ↔ Higher A L i k := by
  simp only [higher,holds,holds_rankAt,holds_cover]
  rfl

theorem holds_nextLevel (i k : M) :
    (nextLevel L).holds A (push k (push i Fin.elim0)) ↔ Next A L i k := by
  simp only [nextLevel,holds,holds_ord,holds_leastOrd,holds_higher]
  rfl

theorem higher_exists (z : ZFExpansion A) (L : List Request) (o : Ord A.mem i) :
    ∃ k, Ord A.mem k ∧ Higher A L i k := by
  obtain ⟨D,s⟩ := z.base.hierarchy o
  obtain ⟨H,h⟩ := cover_exists z D L
  obtain ⟨j,V,v,hv⟩ := z.base.ranked H
  have big : ∃ k, Ord A.mem k ∧ A.mem i k ∧ (j = k ∨ A.mem j k) := by
    obtain ⟨b,su⟩ := z.core.successor i
    have ob : Ord A.mem b := o.succ_properties su
    have ib := (su i).mpr (.inr rfl)
    rcases ordinal_compare z.core z.base.sep v.ord ob with e | lt | gt
    · exact ⟨b,ob,ib,.inl e⟩
    · exact ⟨b,ob,ib,.inr lt⟩
    · exact ⟨j,v.ord,v.ord.1 b gt i ib,.inl rfl⟩
  obtain ⟨k,ok,ik,jk⟩ := big
  obtain ⟨E,t⟩ := z.base.hierarchy ok
  exact ⟨k,ok,ik,D,E,s,t,h.mono (t.trans H (v.mono t z.base jk H hv))⟩

theorem next_function (z : ZFExpansion A) (L : List Request) :
    ∀ i, ∃ k, Next A L i k ∧ ∀ u, Next A L i u → u = k := by
  intro i
  rcases Classical.em (Ord A.mem i) with oi | no
  · obtain ⟨k,ok,h⟩ := higher_exists z L oi
    obtain ⟨b,ob,hb,minim⟩ := z.leastOrd (higher L) (push i Fin.elim0)
      ⟨k,ok,(holds_higher i k).mpr h⟩
    have least : LeastOrd A.mem (Higher A L i) b :=
      ⟨ob,(holds_higher i b).mp hb,fun u hu t => minim u hu ((holds_higher i u).mpr t)⟩
    refine ⟨b,.inl ⟨oi,least⟩,?_⟩
    rintro u (⟨_,l⟩ | ⟨no,_⟩)
    · exact l.unique least z.base
    · exact (no oi).elim
  · refine ⟨i,.inr ⟨no,rfl⟩,?_⟩
    rintro u (⟨oi,_⟩ | ⟨_,e⟩)
    · exact (no oi).elim
    · exact e

theorem Next.step (s : Next A L i k) (oi : Ord A.mem i) : Higher A L i k := by
  rcases s with ⟨_,_,h,_⟩ | ⟨no,_⟩
  · exact h
  · exact (no oi).elim

theorem orbit (z : ZFExpansion A) (o : Omega A.mem w) (L : List Request) (a : M) :
    ∃ t, Orbit A.mem w a (Next A L) t :=
  z.orbit o a (nextLevel L) (holds_nextLevel (L := L) (A := A)) (next_function z L)

variable {t b : M}
theorem orbit_ord (it : Orbit A.mem w a (Next A L) t) (z : ZFExpansion A)
    (o : Omega A.mem w) (oa : Ord A.mem a) :
    ∀ i, A.mem i w → ∀ x, Entry A.mem t i x → Ord A.mem x := by
  let p : Formula Unit 2 := .all (.imp (entry v2 v1 v0) (ord v0))
  refine o.induct z p (push t Fin.elim0) ?_ ?_ ?_
  · intro i
    simp only [p,holds,holds_entry,holds_ord]
    rfl
  · intro i em x hx
    exact (it.single _ (o.1.zero z.core em) a x (it.zero i em) hx) ▸ oa
  · intro i hi ih j su y hy
    obtain ⟨x,hx⟩ := it.total i hi
    obtain ⟨_,_,_,_,s,_⟩ := (it.next i hi j su x y hx hy).step (ih _ hx)
    exact s.ord

#print axioms holds_nextLevel
#print axioms higher_exists
#print axioms next_function
#print axioms orbit
#print axioms orbit_ord
end RJ.Reflection
