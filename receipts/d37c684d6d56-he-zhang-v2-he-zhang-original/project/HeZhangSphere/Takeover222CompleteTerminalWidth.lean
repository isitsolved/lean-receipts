import HeZhangSphere.Takeover222CompleteLowerMatching

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem singleton_high_isolated {L : ℕ} {b : Fin n}
    (single : ∀ x, highComponent P r L b x = true ↔ x = b)
    {x : Fin n} (adj : x ∈ G.neighbors b) : level P r x < L := by
  apply lt_of_not_ge
  intro high
  have eq := (single x).mp (highComponent_of_step P r ((single b).mpr rfl) adj high)
  exact (G.simple b).2 (eq ▸ adj)

private theorem singleton_high_width {L : ℕ} {b : Fin n}
    (single : ∀ x, highComponent P r L b x = true ↔ x = b) :
    boundaryLength (G := G) (highComponent P r L b) = 3 := by
  classical
  have eq : highComponent P r L b = (fun x => !(decide (x ≠ b))) := by
    funext x
    by_cases h : x = b
    · simp [h,(single b).mpr rfl]
    · have off : highComponent P r L b x = false := Bool.eq_false_iff.mpr (fun hit => h ((single x).mp hit))
      simp [off,h]
  rw [eq,reverse_boundary,singleton_boundary]

/-- At the saddle threshold the common component contributes at least
six edges, and each of the two isolated side tips contributes three. -/
theorem square_core_terminal_full_width {q t : Face G}
    (d : SameHeightHalfRepairCase P r q t)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) :
    12 ≤ boundaryLength (G := G) (fun x => decide (d.layer+1 ≤ level P r x)) := by
  classical
  let L := d.layer+1
  let withoutT (x : Fin n) := decide (L ≤ level P r x ∧ x ≠ d.sideT)
  have pos : 0 < L := by dsimp [L]; omega
  have peak : 6*L < height P r (corner d.peak) := by
    have h := d.moveQ.rise
    rw [d.heightQ] at h
    omega
  have width := high_component_width_ge_six P r pos peak d.anchorOnPeak noThree
  have side := singleton_high_width P r d.sideQ_single
  change boundaryLength (G := G) (highComponent P r L d.sideQ) = 3 at side
  have sideTLevel : L ≤ level P r d.sideT :=
    ((highComponent_iff P r).mp ((d.sideT_single _).mpr rfl)).1
  have apart : d.sideQ ≠ d.sideT := by
    intro eq
    have bad := (d.sideQ_single d.sideT).mpr eq.symm
    rw [d.sides_apart] at bad
    contradiction
  have anchorNe : d.anchor ≠ d.sideT := by
    intro eq
    have yes := (d.common d.sideT).mpr (.inr (.inr (eq ▸ d.anchorOnPeak)))
    rw [d.sideT_outside] at yes
    contradiction
  have anchorLevel : L ≤ level P r d.anchor := by
    have yes := (d.common d.anchor).mpr (.inr (.inr d.anchorOnPeak))
    exact ((highComponent_iff P r).mp yes).1
  have sideQLevel : L ≤ level P r d.sideQ :=
    ((highComponent_iff P r).mp ((d.sideQ_single _).mpr rfl)).1
  have high (x : Fin n) (hx : withoutT x = true) : L ≤ level P r x :=
    (of_decide_eq_true hx).1
  have closed (x y : Fin n) (hx : withoutT x = true) (xy : y ∈ G.neighbors x)
      (hy : L ≤ level P r y) : withoutT y = true := by
    apply decide_eq_true
    refine ⟨hy,?_⟩
    intro eq
    subst y
    exact (not_lt_of_ge (high x hx)) (singleton_high_isolated P r d.sideT_single (G.symmetric _ _ xy))
  have bound := split_component_perimeters P r high closed
    (decide_eq_true ⟨anchorLevel,anchorNe⟩) (decide_eq_true ⟨sideQLevel,apart⟩) d.sideQ_outside
  have cut : Disk.inwardDegree G withoutT d.sideT = 0 := by
    unfold Disk.inwardDegree
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_not_mem
    intro x hx
    have info := Finset.mem_filter.mp hx
    exact (not_lt_of_ge (high x info.2))
      (singleton_high_isolated P r d.sideT_single (List.mem_toFinset.mp info.1))
  have perimeter := Disk.adjoin_perimeter (G := G) withoutT d.sideT (by simp [withoutT])
  have eq : Disk.adjoin withoutT d.sideT = (fun x => decide (L ≤ level P r x)) := by
    funext x
    by_cases hx : x = d.sideT
    · subst x; simp [Disk.adjoin,sideTLevel]
    · simp [Disk.adjoin,withoutT,hx]
  rw [eq,cut, mul_zero,add_zero] at perimeter
  change 12 ≤ boundaryLength (G := G) (fun x => decide (L ≤ level P r x))
  omega

private theorem not_white_center_peak {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {q t : Face G}
    (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (d : SameHeightHalfRepairCase P r q t) {k : ℕ}
    (x : Fin n) (white : P.part x = true) (lev : level P r x = k) :
    ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g) := by
  classical
  by_contra! flat
  have atCorner (g : Face G) (xg : x ∈ g.val) : height P r (corner g) = 6*k :=
    le_antisymm (flat g xg) (lower_relay_corner_height_ge_layer P r lev xg)
  have rem := height_mod P r (center x)
  simp [phase,white] at rem
  have xh : height P r (center x) = 6*k+4 := by unfold level at lev; omega
  have peak : CenterPeak P r x := by
    refine ⟨fun g xg => by rw [atCorner g xg,xh]; omega,?_⟩
    intro y xy
    obtain ⟨g,_,_,xg,yg,_,_⟩ := edge_faces xy
    have black : P.part y = false := by simp [P.cross _ _ xy,white]
    have rad := height_of_radius P r yg
    simp [phase,black,atCorner g xg] at rad
    omega
  rcases square_core_center_peaks P r part ac bc cc qa qb qc ra sq qt qs ts d x peak with eq|eq
  · exact (by decide : true ≠ false) (white.symm.trans (eq ▸ ((high_mem P r).mp d.sideQOnSaddle).2.1))
  · exact (by decide : true ≠ false) (white.symm.trans (eq ▸ ((high_mem P r).mp d.sideTOnSaddle).2.1))

/-- A bounded lower bond can have a full upper threshold of at most nine
edges. The adjacent-to-saddle threshold has at least twelve. -/
theorem square_core_no_bounded_bond_below_terminal {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {q t : Face G}
    (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (d : SameHeightHalfRepairCase P r q t) (rep : RankedSquareHalfRepair P r A B d)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    (bond : RelayBond P r A B C rep.potential rep.downB.edges
      (rep.upB.edges ++ rep.upC.edges) rep.downC.edges (d.layer+1))
    (early : bond.firstLayer < d.layer+1)
    (bounds : ∀ e : Edge G, BondEdge bond.shore e →
      level P r (src G e) ≤ bond.firstLayer ∧ level P r (dst G e) ≤ bond.firstLayer) :
    bond.firstLayer+1 < d.layer+1 := by
  classical
  obtain ⟨rootBelow,above⟩ := square_core_lower_shore_labels P r part ac bc cc qa qb qc ra sq qt qs ts
    d rep bond early bounds
  have pure := rep.lower_pure_level P r part ac bc cc ra sq qt qs bond early rootBelow
  obtain ⟨a,_,b,_,_,_,_,pair⟩ := bond.lowPair early
  obtain ⟨width,_⟩ := lower_relay_full_width_le_ear_budget P r above pure
    (not_white_center_peak P r part ac bc cc qa qb qc ra sq qt qs ts d) bond.matching (bond.paired _) pair
  have ears := fullEars_card_le_two P r sq (h := bond.firstLayer+1) (by omega)
  by_contra! last
  have eq : bond.firstLayer+1 = d.layer+1 := by omega
  have threshold := square_core_terminal_full_width P r d noThree
  have mask : (fun x : Fin n => decide (bond.firstLayer < level P r x)) =
      (fun x => decide (d.layer+1 ≤ level P r x)) := by
    funext x
    have iff : bond.firstLayer < level P r x ↔ d.layer+1 ≤ level P r x := by omega
    simp [iff]
  change boundaryLength (G := G) (fun x => decide (bond.firstLayer < level P r x)) ≤ _ at width
  rw [mask] at width
  omega

#print axioms square_core_terminal_full_width
#print axioms square_core_no_bounded_bond_below_terminal

end HeZhang.FacialMap.Sphere.Branch222
