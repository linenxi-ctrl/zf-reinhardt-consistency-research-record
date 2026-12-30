import SepCompact
/- 纯 ZF 加扩展分离足以选最小不动点。在此不通过收集全域 j 轨道来取得上界。 -/
set_option autoImplicit false
namespace RJ.SepFix
open RJ.Q Formula
universe u
variable {M : Type u} {r : Rel M} {A : SetStructure M} {k b w D : M} {j : M → M}

theorem critical_high (z : ZFBase r) (el : Elementary r j)
    (cp : CriticalPoint r j k) (o : Omega r w) : r w k := by
  rcases ordinal_compare z.core z.sep cp.ordinal (o.ordinal z) with eq | kw | wk
  · subst w
    exact (cp.moved (el.fix_omega z.core o)).elim
  · rcases o.prior z kw with em | ⟨v,vk,s⟩
    · exact (cp.moved (((el.map_empty _).mpr em).unique em z.core)).elim
    · obtain ⟨a,ak,va,_⟩ := el.limit cp.fixedBelow cp.higher v v vk vk
      rcases (s a).mp ak with av | e
      · exact (z.core.no_pair_cycle av va).elim
      · exact (z.core.irrefl v (e ▸ va)).elim
  · exact wk

theorem Data.first (d : Data A) (z : ZFBase A.mem) :
    ∃ k b, CriticalPoint A.mem A.j k ∧ FirstFixed A.mem A.j k b := by
  obtain ⟨k,⟨ok,fix,up⟩,u,ou,ku,fu⟩ := d.bound
  have cp := critical_of_witness z.core d.elem ok fix up
  obtain ⟨s,hs⟩ := z.core.successor u
  have os : Ord A.mem s := ou.succ_properties hs
  let p : Formula Unit 2 := conj (mem v1 v0) (eq (.app () v0) v0)
  obtain ⟨a,ha⟩ := d.sep p (push k Fin.elim0) s
  have spec (x : M) : A.mem x a ↔ A.mem x s ∧ A.mem k x ∧ A.j x = x := ha x
  obtain ⟨b,hb,least⟩ := z.core.foundation a
    ⟨u,(spec u).mpr ⟨(hs u).mpr (.inr rfl),ku,fu⟩⟩
  obtain ⟨bs,kb,fb⟩ := (spec b).mp hb
  refine ⟨k,b,cp,os.member bs,kb,fb,?_⟩
  intro x xb fx
  have xs := os.1 _ bs _ xb
  rcases ordinal_compare z.core z.sep ok (os.member xs) with eq | lt | gt
  · subst x
    exact (cp.moved fx).elim
  · exact (least x ((spec x).mpr ⟨xs,lt,fx⟩) xb).elim
  · exact gt

theorem fixed_wide (z : ZFBase r) (el : Elementary r j) (fd : j D = D) :
    ∃ U, Wide r U ∧ r D U ∧ j U = U := by
  obtain ⟨i,V,s,li,dv⟩ := Pure.wide_above z D
  let p : Formula Empty 2 := conj (lim v0) (atRank v1 v0)
  have spec (k : M) : p.holds (pureStruct r) (push k (push D Fin.elim0)) ↔
      LimitHeight r k ∧ ∃ H, RankAt r k H ∧ r D H := by
    simp only [p,holds,holds_lim,holds_atRank]
    rfl
  obtain ⟨k,h⟩ := z.expansion.leastOrd p (push D Fin.elim0)
    ⟨i,s.ord,(spec i).mpr ⟨li,V,s,dv⟩⟩
  have fk := el.fixed_least z p _ ((fixed_nil _).cons fd) h
  obtain ⟨lk,U,⟨t,tow⟩,du⟩ := (spec k).mp h.2.1
  exact ⟨U,tow.wide lk,du,el.fixed_rank z ⟨t,tow⟩ fk⟩

theorem Data.fixed_ordinal_card (d : Data A) (z : ZFBase A.mem)
    (cp : CriticalPoint A.mem A.j k) (f : FirstFixed A.mem A.j k b) :
    UncountableCard A.mem b := by
  obtain ⟨w,o⟩ := z.naturals
  exact ⟨f.cardinal cp d.elem z,w,f.ord.1 _ f.above _ (critical_high z d.elem cp o),o.1⟩

#print axioms critical_high
#print axioms Data.first
#print axioms fixed_wide
#print axioms Data.fixed_ordinal_card
end RJ.SepFix

