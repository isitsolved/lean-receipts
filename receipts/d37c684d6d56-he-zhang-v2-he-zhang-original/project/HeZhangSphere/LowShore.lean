import HeZhangSphere.CutLevel

namespace HeZhang.FacialMap.Sphere
open Site
variable {n : Nat} {G : Map n}

/-- All dual edges of the cut have their two primal endpoints on level k. -/
def BoundaryAt (s : Face G → Bool) (p : Fin n → Nat) (k : Nat) :=
  ∀ e : Edge G, s (left G e) ≠ s (right G e) → p (src G e) = k ∧ p (dst G e) = k

theorem strict_off_level {s : Face G → Bool} {p k} (cut : BoundaryAt s p k)
    {x} (off : p x ≠ k) {f : Face G} (xf : x ∈ f.val) : Strict s (s f) x := by
  intro g xg
  obtain ⟨y,a,b⟩ := common_edge_at_vertex (List.mem_toFinset.mp g.property)
    (List.mem_toFinset.mp f.property) xg xf
  let d := dartOf G (touch_adj (List.mem_toFinset.mp g.property) a)
  have plus {z : Face G} (h : (x,y) ∈ darts z.val) : faceOf G d = z := (faceOf_eq G).mpr h
  have minus {z : Face G} (h : (y,x) ∈ darts z.val) : faceOf G (reverseDart G d) = z := (faceOf_eq G).mpr h
  have same : s (faceOf G d) = s (faceOf G (reverseDart G d)) := by
    by_contra ne
    by_cases h : x < y
    · exact off (cut ⟨d,h⟩ ne).1
    · exact off (cut ⟨reverseDart G d,lt_of_le_of_ne (le_of_not_gt h) (unequal G d).symm⟩ (Ne.symm ne)).2
  rcases a with a|a <;> rcases b with b|b
  · exact congrArg s ((plus a).symm.trans (plus b))
  · rwa [plus a,minus b] at same
  · rwa [plus b,minus a,eq_comm] at same
  · exact congrArg s ((minus a).symm.trans (minus b))

def onRootSide (s : Face G → Bool) (r : Face G) : Site G → Prop
  | corner f => s f = s r
  | center x => Strict s (s r) x

/-- Along every rooted mesh path of length below 6k all corners lie on the
root shore, and every visited centroid is strictly on that shore. -/
theorem short_path_root_side_of_low (P : Bipartition G) (r : Face G) {s k}
    (strict : ∀ x, level P r x < k → ∀ f : Face G, x ∈ f.val → Strict s (s f) x) {a m} (path : MeshPath P (corner r) a m) (lt : m < 6*k) :
    onRootSide s r a := by
  classical
  have low {x : Fin n} {j} (p : MeshPath P (corner r) (center x) j) (hj : j < 6*k) :
      level P r x < k := by
    have h : height P r (center x) ≤ j := Nat.find_min' (mesh_reaches P r _) p
    unfold level; omega
  have ridge {f g : Face G} {x : Fin n} {j} (p : MeshPath P (corner r) (corner f) j)
      (xf : x ∈ f.val) (xg : x ∈ g.val) (hj : j+6 < 6*k) (eq : s f = s r) : s g = s r := by
    have h : j + phase P (center x) < 6*k := by cases b : P.part x <;> simp [phase,b] <;> omega
    exact (strict _ (low (p.step (.radius xf)) h) f xf g xg).trans eq
  induction path with
  | nil => rfl
  | @step t j u w prev step ih =>
    have ss := ih (by omega)
    cases step with
    | ridge e =>
      obtain ⟨ea,_⟩ := dart_ends ((faceOf_eq G).mp (rfl : faceOf G e.val = left G e))
      obtain ⟨_,eb⟩ := dart_ends ((faceOf_eq G).mp (rfl : faceOf G (reverseDart G e.val) = right G e))
      exact ridge prev ea eb lt ss
    | ridgeRev e =>
      obtain ⟨ea,_⟩ := dart_ends ((faceOf_eq G).mp (rfl : faceOf G e.val = left G e))
      obtain ⟨_,eb⟩ := dart_ends ((faceOf_eq G).mp (rfl : faceOf G (reverseDart G e.val) = right G e))
      exact ridge prev eb ea lt ss
    | radius hx =>
      exact fun f hf => (strict _ (low (prev.step (.radius hx)) lt) _ hx f hf).trans ss
    | radiusRev hx => exact ss _ hx
    | across adj =>
      obtain ⟨f,hf,d⟩ := dart_iff.mp adj
      let g : Face G := ⟨f,List.mem_toFinset.mpr hf⟩
      obtain ⟨xg,yg⟩ := dart_ends d
      exact fun f h => (strict _ (low (prev.step (.across adj)) lt) g yg f h).trans (ss g xg)

theorem short_path_root_side (P : Bipartition G) (r : Face G) {s k}
    (cut : BoundaryAt s (level P r) k) {a m} (path : MeshPath P (corner r) a m) (lt : m < 6*k) :
    onRootSide s r a := short_path_root_side_of_low P r
      (fun _ l _ xf => strict_off_level cut l.ne xf) path lt

/-- Every centroid below the missed level belongs strictly to the side
containing the source, including paths that use dual ridge shortcuts. -/
theorem low_strict_root (P : Bipartition G) (r : Face G) {s k}
    (cut : BoundaryAt s (level P r) k) {x} (low : level P r x < k) : Strict s (s r) x := by
  apply short_path_root_side P r cut (a := center x) (height_path P r _)
  unfold level at low; omega

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.low_strict_root
