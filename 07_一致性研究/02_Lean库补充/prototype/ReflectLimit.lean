import ReflectGrowth
/- 在任意内部 ω 上取递增见证高度的并。参数仅有外部标准有限多个。
   用序数比较将所有参数置于同一个先前高度，不需要外部良基性。 -/
set_option autoImplicit false
namespace RJ.Reflection
open RJ.Q RJ.UF
universe u
variable {M : Type u} {A : SetStructure M} {r : Rel M} {L : List Request} {n : Nat}
  {a b w k D t : M}

theorem tuple_level (z : ZFBase r) (all : ∀ x, r x b → Ord r x)
    (ab : r a b) (un : UnionSet r k b) (d : RankAt r k D)
    (τ : Val M n) (ht : InSet r D τ) :
    ∃ i V, r i b ∧ RankAt r i V ∧ InSet r V τ := by
  induction n with
  | zero =>
    obtain ⟨V,v⟩ := z.hierarchy (all _ ab)
    exact ⟨a,V,ab,v,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨i,V,ib,v,tail⟩ := ih (τ ∘ Fin.succ) (fun i => ht i.succ)
    obtain ⟨t,tow⟩ := d
    obtain ⟨j,jk,W,jw,s⟩ := (tow.2.2 _).mp (ht 0)
    obtain ⟨u,ub,ju⟩ := (un _).mp jk
    obtain ⟨U,vU⟩ := z.hierarchy (all _ ub)
    have xu := RankAt.above_sub (show RankAt r j W from ⟨t,tow.lower jk jw⟩) vU z ju s
    rcases ordinal_compare z.core z.sep v.ord vU.ord with eq | iu | ui
    · exact ⟨u,U,ub,vU,push_eta τ ▸ (tail.mono (v.mono vU z (.inl eq))).push xu⟩
    · exact ⟨u,U,ub,vU,push_eta τ ▸ (tail.mono (v.mono vU z (.inr iu))).push xu⟩
    · exact ⟨i,V,ib,v,push_eta τ ▸ tail.push (vU.mono v z (.inr ui) _ xu)⟩

theorem union_limit (z : ZFBase r) (un : UnionSet r k b)
    (all : ∀ x, r x b → Ord r x) (sub : Sub r b k) : LimitHeight r k := by
  intro x y xk yk
  obtain ⟨u,ub,xu⟩ := (un x).mp xk
  obtain ⟨v,vb,yv⟩ := (un y).mp yk
  rcases ordinal_compare z.core z.sep (all u ub) (all v vb) with eq | uv | vu
  · exact ⟨v,sub v vb,eq ▸ xu,yv⟩
  · exact ⟨v,sub v vb,(all v vb).1 u uv x xu,yv⟩
  · exact ⟨u,sub u ub,xu,(all u ub).1 v vu y yv⟩

theorem orbit_limit (it : Orbit A.mem w a (Next A L) t) (z : ZFExpansion A)
    (o : Omega A.mem w) (oa : Ord A.mem a)
    (ran : RangeOn A.mem t w b) (un : UnionSet A.mem k b) :
    A.mem a k ∧ LimitHeight A.mem k ∧ ∃ D, RankAt A.mem k D ∧ Covers A L D D := by
  have all (x : M) (hx : A.mem x b) : Ord A.mem x := by
    obtain ⟨i,hi,ix⟩ := (ran x).mp hx
    exact orbit_ord it z o oa i hi x ix
  have step (x : M) (hx : A.mem x b) : ∃ y, A.mem y b ∧ Higher A L x y := by
    obtain ⟨i,hi,ix⟩ := (ran x).mp hx
    obtain ⟨j,hj,su⟩ := o.1.2 i hi
    obtain ⟨y,jy⟩ := it.total j hj
    exact ⟨y,(ran _).mpr ⟨j,hj,jy⟩,(it.next i hi j su x y ix jy).step (all _ hx)⟩
  have sub : Sub A.mem b k := by
    intro x hx
    obtain ⟨y,hy,xy,_⟩ := step x hx
    exact (un _).mpr ⟨y,hy,xy⟩
  obtain ⟨e,he,em⟩ := o.1.1
  have ab := (ran a).mpr ⟨e,he,it.zero _ em⟩
  obtain ⟨D,d⟩ := z.base.hierarchy (Ord.union all un)
  refine ⟨sub _ ab,union_limit z.base un all sub,D,d,?_⟩
  intro p hp τ ht ex
  obtain ⟨i,V,ib,v,hv⟩ := tuple_level z.base all ab un d τ ht
  obtain ⟨j,jb,_,W,U,vW,vU,cov⟩ := step i ib
  have eq := vW.unique v z.base
  subst W
  exact (cov.mono (vU.mono d z.base (.inr (sub j jb)))) p hp τ hv ex

theorem closed_level (z : ZFExpansion A) (L : List Request) (x : M) :
    ∃ k D, RankAt A.mem k D ∧ LimitHeight A.mem k ∧ A.mem x D ∧ Covers A L D D := by
  obtain ⟨a,V,v,xv⟩ := z.base.ranked x
  obtain ⟨w,o⟩ := z.base.naturals
  obtain ⟨t,it⟩ := orbit z o L a
  obtain ⟨b,ran⟩ := it.range z.base
  obtain ⟨k,un⟩ := z.core.union b
  obtain ⟨ak,lim',D,d,cov⟩ := orbit_limit it z o v.ord ran un
  exact ⟨k,D,d,lim',v.mono d z.base (.inr ak) _ xv,cov⟩

#print axioms tuple_level
#print axioms union_limit
#print axioms orbit_limit
#print axioms closed_level
#check closed_level
end RJ.Reflection
