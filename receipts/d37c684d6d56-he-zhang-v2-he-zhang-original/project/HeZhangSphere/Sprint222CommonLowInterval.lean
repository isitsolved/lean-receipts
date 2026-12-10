import HeZhangSphere.Branch222FractionalCut

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem adjacent_old_levels (e : Edge G) :
    level P r (src G e) ≤ level P r (dst G e)+1 ∧
      level P r (dst G e) ≤ level P r (src G e)+1 := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  cases color : P.part (src G e)
  · have step := level_step r adj color
    omega
  · have black : P.part (dst G e) = false := by simp [P.cross _ _ adj,color]
    have step := level_step r (G.symmetric _ _ adj) black
    omega

/-- If a missed bond has boundary vertices on both sides of an original
integer threshold, it crosses an old selected edge of that very layer. -/
theorem bond_crosses_intermediate_old_layer {s : Face G → Bool}
    (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (connT : ConnectedSide (fun g => s g = true))
    (connF : ConnectedSide (fun g => s g = false))
    {k : ℕ} {a d : Edge G}
    (ac : s (left G a) ≠ s (right G a)) (dc : s (left G d) ≠ s (right G d))
    (low : level P r (src G a) < k) (high : k ≤ level P r (src G d)) :
    ∃ e : Edge G, s (left G e) ≠ s (right G e) ∧ selected P r e ∧
      max (level P r (src G e)) (level P r (dst G e)) = k := by
  classical
  by_contra! absent
  let q (v : Fin n) : ℚ := if level P r v < k then 0 else 1
  have flat (e : Edge G) (cross : s (left G e) ≠ s (right G e)) :
      q (src G e) = q (dst G e) := by
    have step := adjacent_old_levels P r e
    by_cases x : level P r (src G e) < k <;> by_cases y : level P r (dst G e) < k
    · simp [q,x,y]
    · exact False.elim (absent e cross (by unfold selected; omega) (by omega))
    · exact False.elim (absent e cross (by unfold selected; omega) (by omega))
    · simp [q,x,y]
  obtain ⟨h,constant⟩ := bond_boundary_value s q yes no connT connF flat
  have z := ((constant a ac).1).trans ((constant d dc).1).symm
  norm_num [q,low,not_lt_of_ge high] at z

/-- An interior lower crossing isolates the whole bond in two adjacent
original vertex levels once the lower source gates have distinct values.
The layer immediately above the crossing still belongs to the lower
range, so the bond cannot reach a saddle or a later band. -/
theorem lower_bond_boundary_two_old_levels {s : Face G → Bool}
    (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (connT : ConnectedSide (fun g => s g = true))
    (connF : ConnectedSide (fun g => s g = false))
    {k floor : ℕ} (interior : k+1 < floor) {a : Edge G}
    (ac : s (left G a) ≠ s (right G a))
    (aLayer : max (level P r (src G a)) (level P r (dst G a)) = k)
    (uniqueBelow : ∀ e : Edge G, s (left G e) ≠ s (right G e) → selected P r e →
      max (level P r (src G e)) (level P r (dst G e)) < floor →
      max (level P r (src G e)) (level P r (dst G e)) = k) :
    ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      (k-1 ≤ level P r (src G e) ∧ level P r (src G e) ≤ k) ∧
      (k-1 ≤ level P r (dst G e) ∧ level P r (dst G e) ≤ k) := by
  have step := adjacent_old_levels P r a
  have srcLo : k-1 ≤ level P r (src G a) := by omega
  have srcHi : level P r (src G a) < k+1 := by omega
  have bounds (e : Edge G) (cross : s (left G e) ≠ s (right G e)) :
      k-1 ≤ level P r (src G e) ∧ level P r (src G e) ≤ k := by
    constructor
    · by_contra! below
      obtain ⟨d,dc,dOld,dBand⟩ :=
        bond_crosses_intermediate_old_layer P r yes no connT connF cross ac below srcLo
      have same := uniqueBelow d dc dOld (by omega)
      omega
    · by_contra! above
      obtain ⟨d,dc,dOld,dBand⟩ :=
        bond_crosses_intermediate_old_layer P r yes no connT connF ac cross srcHi above
      have same := uniqueBelow d dc dOld (by omega)
      omega
  intro e cross
  have sourceBounds := bounds e cross
  refine ⟨sourceBounds,?_⟩
  by_cases old : selected P r e
  · have step := adjacent_old_levels P r e
    have m : max (level P r (src G e)) (level P r (dst G e)) = k :=
      uniqueBelow e cross old (by omega)
    omega
  · unfold selected at old
    push_neg at old
    rwa [←old]

/-- Returning all corners through the crossing layer to the root side
restores a constant boundary in the old potential. Strict vertices
above that layer preserve their original shore. -/
theorem lower_bond_upper_rollback {s : Face G → Bool} {k : ℕ}
    (upper : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      level P r (src G e) ≤ k ∧ level P r (dst G e) ≤ k) :
    let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
    BoundaryAt S (level P r) k ∧
      ∀ v, k < level P r v → (Strict S (!S r) v ↔ Strict s (!s r) v) := by
  let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
  have root : S r = s r := by simp [S]
  have radius {g : Face G} {v : Fin n} (vg : v ∈ g.val) :
      (6*k < height P r (corner g) → k ≤ level P r v) ∧
        (height P r (corner g) ≤ 6*k → level P r v ≤ k) := by
    have rad := height_of_radius P r vg
    have hm := height_mod P r (corner g)
    simp only [phase] at hm
    unfold level
    cases color : P.part v <;> simp [phase,color] at rad <;> constructor <;> omega
  constructor
  · intro e cross
    have l : left G e ∈ sides e := by simp [sides]
    have d : right G e ∈ sides e := by simp [sides]
    obtain ⟨xl,yl⟩ := side_contains l
    obtain ⟨xd,yd⟩ := side_contains d
    by_cases hl : 6*k < height P r (corner (left G e)) <;>
      by_cases hd : 6*k < height P r (corner (right G e))
    · have oldCross : s (left G e) ≠ s (right G e) := by simpa [S,hl,hd] using cross
      exact ⟨le_antisymm (upper e oldCross).1 ((radius xl).1 hl),
        le_antisymm (upper e oldCross).2 ((radius yl).1 hl)⟩
    · exact ⟨le_antisymm ((radius xd).2 (by omega)) ((radius xl).1 hl),
        le_antisymm ((radius yd).2 (by omega)) ((radius yl).1 hl)⟩
    · exact ⟨le_antisymm ((radius xl).2 (by omega)) ((radius xd).1 hd),
        le_antisymm ((radius yl).2 (by omega)) ((radius yd).1 hd)⟩
    · exact False.elim (cross (by simp [S,hl,hd]))
  · intro v high
    change (Strict S (!S r) v ↔ Strict s (!s r) v)
    rw [root]
    have agree (g : Face G) (vg : v ∈ g.val) : S g = s g := by
      have above : 6*k < height P r (corner g) := by
        by_contra! low
        exact (not_le_of_gt high) ((radius vg).2 low)
      simp [S,above]
    exact ⟨fun h g vg => (agree g vg).symm.trans (h g vg),
      fun h g vg => (agree g vg).trans (h g vg)⟩

#print axioms bond_crosses_intermediate_old_layer
#print axioms lower_bond_boundary_two_old_levels
#print axioms lower_bond_upper_rollback
end HeZhang.FacialMap.Sphere.Branch222
