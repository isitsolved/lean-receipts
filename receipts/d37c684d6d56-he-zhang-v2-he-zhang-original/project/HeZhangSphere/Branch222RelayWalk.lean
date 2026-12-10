import HeZhangSphere.Branch222SourceRelay

namespace HeZhang.FacialMap.Sphere.Branch222
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable (c : Face G → ZMod 3) (i j : ZMod 3)

/-- Directed alternating walk with its actual edge list and vertex list. -/
inductive RelayWalk : Face G → Face G → List (Face G) → List (Edge G) → Prop where
  | nil (x) : RelayWalk x x [x] []
  | cons {x y z : Face G} {vs es} {e : Edge G} :
    sides e = {x,y} →
    ((c x = i ∧ c y = j ∧ ¬selected P r e) ∨ (c x = j ∧ c y = i ∧ selected P r e)) →
    RelayWalk y z vs es → RelayWalk x z (x :: vs) (e :: es)

theorem RelayWalk.start_mem {x y vs es} (w : RelayWalk P r c i j x y vs es) : x ∈ vs := by
  cases w <;> simp

theorem RelayWalk.suffix {x y z vs es} (w : RelayWalk P r c i j x y vs es) (zv : z ∈ vs) (nd : vs.Nodup) :
    ∃ us ds, RelayWalk P r c i j z y us ds ∧ us.Nodup := by
  induction w with
  | nil x => simp only [List.mem_singleton] at zv; subst z; exact ⟨_,_,.nil _,nd⟩
  | cons side step tail ih =>
    rcases List.mem_cons.mp zv with rfl|rest
    · exact ⟨_,_,.cons side step tail,nd⟩
    · exact ih rest (List.nodup_cons.mp nd).2

theorem RelayWalk.edges_on {x y vs es} (w : RelayWalk P r c i j x y vs es)
    {e : Edge G} (on : e ∈ es) {f : Face G} (hit : f ∈ sides e) : f ∈ vs := by
  induction w with
  | nil => simp at on
  | cons side step tail ih =>
    rcases List.mem_cons.mp on with rfl|next
    · rw [side] at hit
      rcases Finset.mem_insert.mp hit with h|h
      · exact List.mem_cons.mpr (.inl h)
      · obtain rfl := Finset.mem_singleton.mp h
        exact List.mem_cons_of_mem _ tail.start_mem
    · exact List.mem_cons_of_mem _ (ih next)

theorem RelayWalk.edge_nodup {x y vs es} (w : RelayWalk P r c i j x y vs es) (nd : vs.Nodup) : es.Nodup := by
  induction w with
  | nil => simp
  | cons side step tail ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro on
      exact (List.nodup_cons.mp nd).1 (RelayWalk.edges_on P r c i j tail on (by simp [side]))
    · exact ih (List.nodup_cons.mp nd).2

/-- On a distinct-vertex walk, each support edge is toggled at most
once. Loop erasure only uses edges of the original directed relation. -/
theorem simple_relay_walk {x y} (p : RelayPath P r c i j x y) :
    ∃ vs es, RelayWalk P r c i j x y vs es ∧ vs.Nodup := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_,_,.nil _,by simp⟩
  | @head x z step _ ih =>
    obtain ⟨vs,es,tail,nd⟩ := ih
    by_cases on : x ∈ vs
    · exact RelayWalk.suffix P r c i j tail on nd
    · obtain ⟨e,es',dir⟩ := step
      exact ⟨_,_,.cons es' dir tail,List.nodup_cons.mpr ⟨on,nd⟩⟩

end HeZhang.FacialMap.Sphere.Branch222
#print axioms HeZhang.FacialMap.Sphere.Branch222.simple_relay_walk
