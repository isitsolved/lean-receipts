import HeZhang.Counts

namespace HeZhang.SideImbalance

/-- The endpoints of the chosen edges, retaining multiplicities. -/
def endpoints : List (V × V) → List V
  | [] => []
  | (u, v) :: es => u :: v :: endpoints es

/-- With a duplicate-free vertex list, this is exactly a perfect matching
of the induced graph: every listed vertex occurs once among the endpoints. -/
def HasPerfectMatching (adj : V → V → Prop) (vertices : List V) : Prop :=
  ∃ es : List (V × V), (∀ e ∈ es, adj e.1 e.2) ∧
    (endpoints es).Perm vertices

/-- Signed black-minus-white count restricted to the chosen strict side. -/
def sideSum (inside black : V → Bool) (vertices : List V) : Int :=
  (vertices.map (fun v => if inside v then (if black v then (1 : Int) else -1) else 0)).sum

theorem matched_side_sum_zero (adj : V → V → Prop) (vertices : List V)
    (inside black : V → Bool)
    (bipartite : ∀ u v, adj u v → black u ≠ black v)
    (separated : ∀ u ∈ vertices, ∀ v ∈ vertices, adj u v → inside u = inside v)
    (matching : HasPerfectMatching adj vertices) : sideSum inside black vertices = 0 := by
  obtain ⟨es, edges, cover⟩ := matching
  have cancel (u v : V) (hu : inside u = inside v) (hc : black u ≠ black v) :
      (if inside u then (if black u then (1 : Int) else -1) else 0) +
      (if inside v then (if black v then (1 : Int) else -1) else 0) = 0 := by
    rw [hu]
    cases inside v <;> cases hb : black u <;> cases hc' : black v <;> simp_all
  have hpair : ∀ e ∈ es, inside e.1 = inside e.2 ∧ black e.1 ≠ black e.2 := by
    have memEnds {e : V × V} {xs : List (V × V)} (h : e ∈ xs) :
        e.1 ∈ endpoints xs ∧ e.2 ∈ endpoints xs := by
      induction xs with
      | nil => simp at h
      | cons p xs ih =>
        rcases List.mem_cons.mp h with rfl | h
        · simp [endpoints]
        · obtain ⟨h₁, h₂⟩ := ih h
          simp [endpoints, h₁, h₂]
    intro e he
    obtain ⟨h₁, h₂⟩ := memEnds he
    exact ⟨separated _ (cover.mem_iff.mp h₁) _ (cover.mem_iff.mp h₂) (edges e he),
           bipartite _ _ (edges e he)⟩
  unfold sideSum
  rw [← perm_sum_int (cover.map _)]
  clear cover edges
  induction es with
  | nil => rfl
  | cons p es ih =>
    have hp := hpair p (by simp)
    have hz := cancel _ _ hp.1 hp.2
    have ht := ih (fun e he => hpair e (by simp [he]))
    simp only [endpoints, List.map_cons, List.sum_cons]
    omega

/-- Three dual corners of a primal vertex. Boundary vertices have corners on
both sides of the cut; the others survive the deletion. -/
structure Corners (D : Type u) where
  a : D
  b : D
  c : D

def Corners.has (t : Corners D) (x : D) : Prop := x = t.a ∨ x = t.b ∨ x = t.c

def pureSide (side : D → Bool) (t : Corners D) (s : Bool) : Bool :=
  (side t.a == s) && (side t.b == s) && (side t.c == s)

private theorem color_of_corner (side : D → Bool) (t : Corners D) (s : Bool)
    (hp : pureSide side t s = true) (x : D) (hx : t.has x) : side x = s := by
  simp [pureSide] at hp
  rcases hx with rfl | rfl | rfl <;> simp_all

/-- Vertices strictly on either side, excluding mixed triangles. -/
def offBoundary (vertices : List V) (corners : V → Corners D) (side : D → Bool) :=
  vertices.filter fun v => pureSide side (corners v) true || pureSide side (corners v) false

/-- A nonzero signed count of pure triangles on either side precludes a
perfect matching after deletion of the mixed triangles. -/
theorem pure_imbalance_excludes_matching (vertices : List V) (adj : V → V → Prop)
    (corners : V → Corners D) (side : D → Bool) (black : V → Bool) (s : Bool)
    (bipartite : ∀ u v, adj u v → black u ≠ black v)
    (incident : ∀ u v, adj u v → ∃ x, (corners u).has x ∧ (corners v).has x)
    (imbalance : sideSum (fun v => pureSide side (corners v) s) black
      (offBoundary vertices corners side) ≠ 0) :
    ¬ HasPerfectMatching adj (offBoundary vertices corners side) := by
  intro m
  apply imbalance
  apply matched_side_sum_zero adj _ _ black bipartite _ m
  intro u hu v hv huv
  obtain ⟨x, hxu, hxv⟩ := incident u v huv
  have sideAt (w : V) (hw : w ∈ offBoundary vertices corners side) (hx : (corners w).has x) :
      pureSide side (corners w) s = (side x == s) := by
    have hp := (List.mem_filter.mp hw).2
    change (_ || _) = true at hp
    rcases Bool.or_eq_true_iff.mp hp with h | h
    · have he := color_of_corner side _ true h _ hx
      cases s <;> simp_all [pureSide]
    · have he := color_of_corner side _ false h _ hx
      cases s <;> simp_all [pureSide]
  exact (sideAt u hu hxu).trans (sideAt v hv hxv).symm

end HeZhang.SideImbalance

#print axioms HeZhang.SideImbalance.matched_side_sum_zero
#print axioms HeZhang.SideImbalance.pure_imbalance_excludes_matching
