import NestedStructure
/- 两个互不要求延拓或交换的集合嵌入。高层高度 δ 极限，低层恰为高嵌入的临界秩。 -/
set_option autoImplicit false
namespace RJ
universe u
variable {M : Type u} {r : Rel M} {δ D κ B t H G : M}
  {h : Inside r D → Inside r D} {g : Inside r B → Inside r B}

structure Stage (r : Rel M) (δ D t κ B : M) : Prop where
  tower : Tower r t δ D
  limit : LimitHeight r δ
  below : r κ δ
  inDomain : r κ D
  layer : Entry r t κ B
  infinity : ∃ w, r w B ∧ InductiveSet r w

theorem Stage.mem (s : Stage r δ D t κ B) : r B D :=
  s.tower.level_mem s.below s.layer

theorem Stage.cut (s : Stage r δ D t κ B) (c : Core r) (sep : Separation (pureStruct r))
    (hc : Represents r D H h) (eh : Elementary (insideRel r D) h)
    (fix : FixesBelow (insideRel r D) h ⟨κ,s.inDomain⟩)
    (up : insideRel r D ⟨κ,s.inDomain⟩ (h ⟨κ,s.inDomain⟩)) :
    Cut (insideRel r D) h ⟨B,s.mem⟩ ∧ insideRel r D ⟨B,s.mem⟩ (h ⟨B,s.mem⟩) := by
  have w := s.tower.wide s.limit
  have seph : Separation (func r D h) :=
    CodeOn.separation hc.code (fun _ x => x) sep w.trans w.subsets
  obtain ⟨a,ha,hi⟩ := s.infinity
  have core := w.core c ⟨a,w.trans B s.mem a ha,hi⟩
  obtain ⟨u,tower⟩ := (s.tower.lower s.below s.layer).down w c sep s.inDomain s.mem
  exact tower.cut core eh fix up (badSet_of_separation () seph u ⟨κ,s.inDomain⟩)

theorem Stage.model (s : Stage r δ D t κ B) (c : Core r) (sep : Separation (pureStruct r))
    (hc : Represents r D H h) (eh : Elementary (insideRel r D) h)
    (fix : FixesBelow (insideRel r D) h ⟨κ,s.inDomain⟩)
    (up : insideRel r D ⟨κ,s.inDomain⟩ (h ⟨κ,s.inDomain⟩))
    (gc : Represents r B G g) (eg : Elementary (insideRel r B) g)
    (crit : CriticalWitness (insideRel r B) g) : ModelOfZFJ (func r B g) := by
  have w := s.tower.wide s.limit
  have cut := (s.cut c sep hc eh fix up).1
  have sepg : Separation (func r D (totalize w.trans s.mem g)) :=
    CodeOn.separation (gc.total_code w.trans s.mem) (w.trans B s.mem) sep w.trans w.subsets
  obtain ⟨a,ha,hi⟩ := s.infinity
  have core := w.core c ⟨a,w.trans B s.mem a ha,hi⟩
  have inf : ∃ x, insideRel r D x ⟨B,s.mem⟩ ∧ InductiveSet (insideRel r D) x :=
    ⟨⟨a,w.trans B s.mem a ha⟩,ha,InductiveSet.down w.trans hi⟩
  have st := total_stable w.trans s.mem g
  exact model_of_slice (flatten_iso w.trans s.mem g) (cut.core core eh inf)
    (cut.separation core eh sepg st) (cut.replacement core eh sepg st) eg crit

#print axioms Stage.cut
#print axioms Stage.model
#check Stage.model
end RJ
