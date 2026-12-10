import HeZhang.FacialLower

/-!
Example 17, left panel of Figure 6 in Ver6.

Vertex labels agree with the zero-based indices in checks/instances.json
(order 24, index 2). The adjacency rows use the original rotation order.
Each face closes from the last vertex to the first. The external script
checks/check_examples.py matches these data to the triangulation in the
paper. The theorem in Ver6.lean supplies the general equality.
-/

namespace ExampleLeft

open HeZhang.FacialMap

abbrev V := Fin 24

/-- The row at index `i.val` lists the neighbors of vertex `i`. -/
def neighbors (i : V) : List V :=
  ([[1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 10, 11], [1, 11, 12],
    [2, 12, 13], [2, 14, 15], [3, 15, 16], [3, 17, 10], [4, 9, 18], [4, 18, 5],
    [5, 19, 6], [6, 20, 21], [7, 21, 22], [7, 22, 8], [8, 20, 19], [9, 19, 18],
    [10, 17, 11], [12, 17, 16], [13, 16, 23], [13, 23, 14], [14, 23, 15],
    [20, 22, 21]] : List (List V)).getD i.val []

def A : List (List V) :=
  [[0, 1, 5, 12, 6, 2], [3, 8, 16, 19, 17, 9], [4, 10, 18, 11],
   [7, 14, 22, 15], [13, 20, 23, 21]]

def B : List (List V) :=
  [[0, 2, 7, 15, 8, 3], [1, 4, 11, 5], [6, 12, 19, 16, 20, 13],
   [9, 17, 18, 10], [14, 21, 23, 22]]

def C : List (List V) :=
  [[0, 3, 9, 10, 4, 1], [2, 6, 13, 21, 14, 7], [5, 11, 18, 17, 19, 12],
   [8, 15, 22, 23, 20, 16]]

private def vertices : List V := List.finRange 24
private def faces : List (List V) := A ++ B ++ C
private abbrev adj (u v : V) : Prop := v ∈ neighbors u

private theorem vertex_mem (v : V) : v ∈ vertices :=
  List.mem_ofFn.mpr ⟨v, rfl⟩

private theorem check_neighbors :
    vertices.all (fun v =>
      decide ((neighbors v).Nodup ∧ v ∉ neighbors v ∧ (neighbors v).length = 3) &&
      (neighbors v).all (fun w => (neighbors w).contains v)) = true := by
  decide +kernel

private theorem neighbor_properties (v : V) :
    ((neighbors v).Nodup ∧ v ∉ neighbors v ∧ (neighbors v).length = 3) ∧
    (∀ w ∈ neighbors v, adj w v) := by
  have h := List.all_eq_true.mp check_neighbors v (vertex_mem v)
  rw [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, fun w hw =>
    List.contains_iff_mem.mp (List.all_eq_true.mp h.2 w hw)⟩

private theorem check_faces :
    faces.all (fun f => decide (f.Nodup ∧ (f.length = 4 ∨ f.length = 6))) = true := by
  decide +kernel

private theorem check_darts :
    (faces.flatMap darts).Perm (vertices.flatMap fun v => (neighbors v).map (v, ·)) := by
  decide +kernel

/-- Explore from vertices already discovered. The work list consists of
discovered vertices whose neighbors have yet to be inspected. -/
private def explore (deleted : List V) : Nat → List V → List V → List V
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | fuel + 1, x :: pending, seen =>
    let fresh := (neighbors x).filter (fun y => !(deleted.contains y || seen.contains y))
    explore deleted fuel (fresh ++ pending) (fresh ++ seen)

private theorem explore_sound {deleted : List V} {root : V} (fuel : Nat)
    (pending seen : List V)
    (pending_seen : ∀ v ∈ pending, v ∈ seen)
    (seen_reach : ∀ v ∈ seen, Reach adj deleted root v) :
    ∀ v ∈ explore deleted fuel pending seen, Reach adj deleted root v := by
  induction fuel generalizing pending seen with
  | zero => exact seen_reach
  | succ fuel ih =>
    cases pending with
    | nil => exact seen_reach
    | cons x pending =>
      let fresh := (neighbors x).filter (fun y => !(deleted.contains y || seen.contains y))
      change ∀ v ∈ explore deleted fuel (fresh ++ pending) (fresh ++ seen), _
      apply ih
      · intro v hv
        rcases List.mem_append.mp hv with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (pending_seen v (List.mem_cons_of_mem _ h))
      · intro v hv
        rcases List.mem_append.mp hv with h | h
        · obtain ⟨edge, allowed⟩ := List.mem_filter.mp h
          have outside : v ∉ deleted ∧ v ∉ seen := by simpa using allowed
          exact .step (seen_reach x (pending_seen x (by simp))) edge outside.1
        · exact seen_reach v h

private def remaining (deleted : List V) : List V :=
  vertices.filter (fun v => !deleted.contains v)

private theorem mem_remaining {deleted : List V} {v : V} :
    v ∈ remaining deleted ↔ v ∉ deleted := by
  simp [remaining, List.contains_iff_mem, vertex_mem]

private def connectedCheck (deleted : List V) : Bool :=
  let rest := remaining deleted
  match rest.head? with
  | none => true
  | some root =>
    let seen := explore deleted 24 [root] [root]
    rest.all (fun v => seen.contains v)

private theorem reach_trans {deleted : List V} {u v w : V}
    (huv : Reach adj deleted u v) (hvw : Reach adj deleted v w) :
    Reach adj deleted u w := by
  induction hvw with
  | start => exact huv
  | step _ edge allowed ih => exact .step ih edge allowed

private theorem reach_reverse {deleted : List V} {u v : V} (h : Reach adj deleted u v) :
    Reach adj deleted v u := by
  induction h with
  | start allowed => exact .start allowed
  | @step x y path edge allowed ih =>
    have hx : x ∉ deleted := by
      cases path with
      | start hx => exact hx
      | step _ _ hx => exact hx
    exact reach_trans (.step (.start allowed) ((neighbor_properties x).2 y edge) hx) ih

private theorem connected_of_check {deleted : List V} (check : connectedCheck deleted = true)
    {u v : V} (hu : u ∉ deleted) (hv : v ∉ deleted) : Reach adj deleted u v := by
  have ur := mem_remaining.mpr hu
  have vr := mem_remaining.mpr hv
  cases rest : remaining deleted with
  | nil => simp [rest] at ur
  | cons root tail =>
    have root_allowed := mem_remaining.mp (show root ∈ remaining deleted by simp [rest])
    have all : (root :: tail).all (fun v => (explore deleted 24 [root] [root]).contains v) =
        true := by
      simpa only [connectedCheck, rest, List.head?_cons] using check
    have from_root (w : V) (hw : w ∈ remaining deleted) : Reach adj deleted root w := by
      rw [rest] at hw
      have seen_w := List.contains_iff_mem.mp (List.all_eq_true.mp all w hw)
      exact explore_sound 24 [root] [root] (fun _ h => h)
        (by intro _ h; simp only [List.mem_singleton] at h; subst_vars; exact .start root_allowed)
        w seen_w
    exact reach_trans (reach_reverse (from_root u ur)) (from_root v vr)

/-- For two distinct deleted vertices the smaller one appears first. -/
private def pairsFrom (x : V) : List (List V) :=
  (vertices.filter (fun y => decide (x < y))).map (fun y => [x, y])

private def deletions : List (List V) :=
  [[]] ++ vertices.map (fun v => [v]) ++ vertices.flatMap pairsFrom

private theorem checked_cons {α : Type} {p : α → Bool} {x : α} {xs : List α}
    (head : p x = true) (tail : xs.all p = true) : (x :: xs).all p = true := by
  simp only [List.all_cons, head, tail, Bool.and_self]

/- Reduce the searches in separate batches to bound the kernel stack and memory. -/
set_option maxHeartbeats 2000000 in
private theorem check_deletions : deletions.all connectedCheck = true := by
  simp only [deletions, List.all_append, List.all_flatMap, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, by decide +kernel⟩, ?_⟩
  change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    18, 19, 20, 21, 22, 23] : List V).all (fun x => (pairsFrom x).all connectedCheck) = true
  iterate 24
    refine checked_cons (by decide +kernel) ?_
  rfl

private theorem canonical_deletion (s : List V) (hs : s.length ≤ 2) :
    ∃ t ∈ deletions, ∀ x, x ∈ t ↔ x ∈ s := by
  have singleton_mem (x : V) : [x] ∈ deletions := by
    simp [deletions, vertex_mem]
  have pair_mem (x y : V) (h : x < y) : [x, y] ∈ deletions := by
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨x, vertex_mem x,
      List.mem_map.mpr ⟨y, by simp [vertex_mem, h], rfl⟩⟩
  cases s with
  | nil => exact ⟨[], by simp [deletions], fun _ => Iff.rfl⟩
  | cons x s =>
    cases s with
    | nil => exact ⟨[x], singleton_mem x, fun _ => Iff.rfl⟩
    | cons y tail =>
      have ht : tail = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at hs
        omega
      subst tail
      rcases Nat.lt_trichotomy x.val y.val with h | h | h
      · exact ⟨[x, y], pair_mem x y h, fun _ => Iff.rfl⟩
      · have eq := Fin.ext h
        subst y
        exact ⟨[x], singleton_mem x, by simp⟩
      · exact ⟨[y, x], pair_mem y x h, by simp [or_comm]⟩

private theorem connected (s : List V) (hs : s.length ≤ 2)
    (u v : V) (hu : u ∉ s) (hv : v ∉ s) : Reach adj s u v := by
  obtain ⟨t, ht, same⟩ := canonical_deletion s hs
  have walk : Reach adj t u v :=
    connected_of_check (List.all_eq_true.mp check_deletions t ht)
      (fun h => hu ((same u).mp h)) (fun h => hv ((same v).mp h))
  clear hv
  induction walk with
  | start allowed => exact .start (fun h => allowed ((same _).mpr h))
  | step _ edge allowed ih => exact .step ih edge (fun h => allowed ((same _).mpr h))

/-- The numbered left map, including connectivity after any two deletions. -/
def G : HeZhang.FacialMap.Map 24 where
  neighbors := neighbors
  simple v := ⟨(neighbor_properties v).1.1, (neighbor_properties v).1.2.1⟩
  symmetric u v := (neighbor_properties u).2 v
  cubic v := (neighbor_properties v).1.2.2
  order := by decide
  connected := connected
  faces := faces
  facial f hf := of_decide_eq_true (List.all_eq_true.mp check_faces f hf)
  embedding := check_darts
  sphere := by decide +kernel

theorem face_partition : (A ++ B ++ C).Perm G.faces := .refl _

theorem coverA : CoversOnce A :=
  List.isPerm_iff.mp (show A.flatten.isPerm vertices = true by decide +kernel)

theorem coverB : CoversOnce B :=
  List.isPerm_iff.mp (show B.flatten.isPerm vertices = true by decide +kernel)

theorem coverC : CoversOnce C :=
  List.isPerm_iff.mp (show C.flatten.isPerm vertices = true by decide +kernel)

theorem square_distribution : squares A = 3 ∧ squares B = 3 ∧ squares C = 0 := by
  decide +kernel

theorem class_sizes : A.length = 5 ∧ B.length = 5 ∧ C.length = 4 := by
  decide +kernel

theorem face_extrema :
    greatestSize (faceSize G true) 5 ∧ greatestSize (faceSize G false) 10 :=
  exact_colored_face_numbers face_partition coverA coverB coverC (by decide) (by decide)

/-- The all-classes identity and the independently certified face extrema fix
the attained completely forcing minimum of this map. -/
theorem result (h : HeZhang.FacialMap.AllClasses) :
    leastSize (cfSize G) 15 ∧ greatestSize (faceSize G true) 5 ∧
      greatestSize (faceSize G false) 10 := by
  obtain ⟨clar_max, fries_max⟩ := face_extrema
  obtain ⟨cf, clar, fries, cf_min, clar'_max, fries'_max, identity⟩ := h 24 G
  have clar_eq : clar = 5 :=
    Nat.le_antisymm (clar_max.2 _ clar'_max.1) (clar'_max.2 _ clar_max.1)
  have fries_eq : fries = 10 :=
    Nat.le_antisymm (fries_max.2 _ fries'_max.1) (fries'_max.2 _ fries_max.1)
  have cf_eq : cf = 15 := by simpa [clar_eq, fries_eq] using identity
  exact ⟨cf_eq ▸ cf_min, clar_max, fries_max⟩

#print axioms G
#print axioms square_distribution
#print axioms class_sizes
#print axioms face_extrema
#print axioms result

end ExampleLeft
