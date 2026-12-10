import HeZhangSphere.Takeover222RelayNineEntry
import HeZhangSphere.Split222RelayAboveWhite
import HeZhangSphere.Branch330IntegerFirstCharge

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem GuardedRelayResidual.no_cut_at_or_past_peaks
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (upper : max (level P r u) (level P r v) < cut.bond.firstLayer)
    (pastB : height P r (corner p) ≤ 6*cut.bond.firstLayer)
    (pastC : height P r (corner t) ≤ 6*cut.bond.firstLayer)
    (pastShared : level P r w ≤ cut.bond.firstLayer) : False := by
  rcases mixed_relay_above_only_before_peak_bands P r part ac bc cc qa qb qc ra sq none pb tc
    first second diff cut.walkA cut.walkB cut.walkC cut.orderA cut.orderC cut.bond cut.loads upper with
    pHigh | tHigh | sharedHigh
  · exact (not_lt_of_ge pastB) pHigh
  · exact (not_lt_of_ge pastC) tHigh
  · exact (not_lt_of_ge pastShared) sharedHigh

private theorem relay_shared_floor_lt_peak
    {u v w : Fin n} {p t : Face G} (first : MixedExit P r u p w)
    (second : MixedExit P r v t w) (diff : u ≠ v) :
    min (level P r u) (level P r v) < level P r w := by
  rcases le_total (level P r u) (level P r v) with ordered | reversed
  · simpa [min_eq_left ordered] using
      upper_arm_floor P r (relay_shared_floors P r first second diff ordered).1
  · simpa [min_eq_right reversed] using
      upper_arm_floor P r (relay_shared_floors P r second first diff.symm reversed).1

private theorem relay_root_vertices_below {k : ℕ} {x : Fin n} (xr : x ∈ r.val) :
    level P r x < k+1 := by
  have rad := height_of_radius P r xr
  unfold level
  cases color : P.part x <;> simp [phase,color,root_height] at rad <;> omega

/-- In the uniform upper shore of a spanning omission, three threshold
edges are possible only if the entire upper threshold is the single black
shared peak in the first band above the saddles. -/
theorem GuardedRelayResidual.spanning_three_threshold_is_single_black_peak
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (different : u ≠ v) (sq : r.val.length = 4)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (noThree : ¬ ∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    (three : boundaryLength (G := G)
      (fun x => decide (min (level P r u) (level P r v)+1 ≤ level P r x)) = 3) :
    let k := min (level P r u) (level P r v)
    P.part w = false ∧ level P r w = k+1 ∧
      ∀ x : Fin n, k+1 ≤ level P r x ↔ x = w := by
  classical
  let k := min (level P r u) (level P r v)
  let R (x : Fin n) := decide (k+1 ≤ level P r x)
  have highW : k+1 ≤ level P r w := relay_shared_floor_lt_peak P r first second different
  obtain ⟨a,ar⟩ := List.exists_mem_of_length_pos (l := r.val) (by omega)
  obtain ⟨b,d,bd,touch,other⟩ := two_neighbors (List.mem_toFinset.mp r.property) ar
  have lowB : R b = false := decide_eq_false
    (Nat.not_le_of_lt (relay_root_vertices_below P r (touch_ends touch).2))
  have lowD : R d = false := decide_eq_false
    (Nat.not_le_of_lt (relay_root_vertices_below P r (touch_ends other).2))
  have lower : largeShore (fun x => !R x) := ⟨b,d,by simp [lowB],by simp [lowD],bd⟩
  have unique (x : Fin n) (hi : k+1 ≤ level P r x) : x = w := by
    by_cases eq : x = w
    · exact eq
    · exact (noThree ⟨R,three,⟨x,w,decide_eq_true hi,decide_eq_true highW,eq⟩,lower⟩).elim
  let z := cut.bond.matching.mate w
  have adj : z ∈ G.neighbors w := cut.bond.matching.adjacent w
  have zw : z ≠ w := fun eq => (G.simple w).2 (eq ▸ adj)
  have lo : level P r z < k+1 := by
    by_contra! hi
    exact zw (unique z hi)
  have black : P.part w = false := by
    cases wc : P.part w
    · rfl
    · have zc : P.part z = false := by simp [P.cross _ _ adj,wc]
      have step := level_step r (G.symmetric _ _ adj) zc
      omega
  have step := level_step r adj black
  exact ⟨black,by omega,fun x => ⟨unique x,fun eq => eq ▸ highW⟩⟩

/-- A spanning omission with a uniform upper shore has at least two
distinct matching ports at the saddle ring, unless the upper threshold
consists of the first-band black shared peak alone. -/
theorem GuardedRelayResidual.spanning_two_ports_or_single_peak
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (diff : u ≠ v) (sq : r.val.length = 4)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (noThree : ¬ ∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    (next : cut.bond.firstLayer+1 = min (level P r u) (level P r v))
    (hit : ∃ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧
      selected P r e ∧ oldEdgeLayer P r e = min (level P r u) (level P r v))
    (above : ∀ g : Face G, 6*min (level P r u) (level P r v) < height P r (corner g) →
      cut.bond.shore g = !cut.bond.shore r) :
    let k := min (level P r u) (level P r v)
    let R (x : Fin n) := decide (k+1 ≤ level P r x)
    let M := cut.bond.matching
    ((P.part w = false ∧ level P r w = k+1 ∧ ∀ x, k+1 ≤ level P r x ↔ x = w) ∨
      (2 ≤ (matchingPorts R M).card ∧ ∀ x ∈ matchingPorts R M,
        P.part (M.mate x) = true ∧ level P r (M.mate x) = k ∧
        Strict cut.bond.shore (!cut.bond.shore r) (M.mate x) ∧
        ∃ g : Face G, M.mate x ∈ g.val ∧ height P r (corner g) = 6*k ∧
          cut.bond.shore g = !cut.bond.shore r)) := by
  classical
  dsimp only
  let k := min (level P r u) (level P r v)
  let R (x : Fin n) := decide (k+1 ≤ level P r x)
  have highW : R w = true := decide_eq_true (relay_shared_floor_lt_peak P r first second diff)
  obtain ⟨a,ar⟩ := List.exists_mem_of_length_pos (l := r.val) (by omega)
  have lowA : R a = false := decide_eq_false (Nat.not_le_of_lt (relay_root_vertices_below P r ar))
  have positive : 0 < boundaryLength (G := G) R := by
    apply Nat.pos_of_ne_zero
    intro zero
    have eq := empty_boundary_constant R zero w a
    rw [highW,lowA] at eq
    contradiction
  by_cases three : boundaryLength (G := G) R = 3
  · exact .inl (cut.spanning_three_threshold_is_single_black_peak P r diff sq first second noThree three)
  · obtain ⟨count,profile⟩ := cut.spanning_upper_ring_mates P r diff sq first second next hit above
    change 3*(matchingPorts R cut.bond.matching).card = boundaryLength (G := G) R at count
    have enough : 2 ≤ (matchingPorts R cut.bond.matching).card := by omega
    exact .inr ⟨enough,profile⟩

/-- The actual upper matching gate of a spanning omission rules out a
ring whose nonroot corners all have a narrow high wedge. -/
theorem GuardedRelayResidual.no_spanning_cut_of_narrow_ring
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (diff : u ≠ v) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (next : cut.bond.firstLayer+1 = min (level P r u) (level P r v))
    (hit : ∃ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧
      selected P r e ∧ oldEdgeLayer P r e = min (level P r u) (level P r v))
    (above : ∀ g : Face G, 6*min (level P r u) (level P r v) < height P r (corner g) →
      cut.bond.shore g = !cut.bond.shore r)
    (narrow : ∀ g : Face G, height P r (corner g) = 6*min (level P r u) (level P r v) →
      cut.bond.shore g = !cut.bond.shore r → ∃ b, HighWedge P r g b) : False := by
  classical
  obtain ⟨x,g,_,white,lev,pure,inc,gh,_,_⟩ :=
    cut.spanning_exists_upper_ring_gate P r diff sq first second next hit above
  obtain ⟨b,wedge⟩ := narrow g gh (pure g inc)
  have high : height P r (corner g) < height P r (center (cut.bond.matching.mate x)) := by
    have mod := height_mod P r (center (cut.bond.matching.mate x))
    simp [phase,white] at mod
    have step : 6 * level P r (cut.bond.matching.mate x) <
        height P r (center (cut.bond.matching.mate x)) := by
      unfold level
      omega
    exact (gh.trans (congrArg (fun a : ℕ => 6*a) lev.symm)).symm ▸ step
  have mem := (high_mem P r).mpr ⟨inc,white,high⟩
  have nonroot : g ≠ r := by
    intro eq
    rw [eq,root_height] at gh
    omega
  have pos : 0 < arity P r g := by
    apply Nat.pos_of_ne_zero
    intro zero
    exact Nat.lt_asymm high (zero_arity_centers P r nonroot zero _ inc)
  have notSaddle : ¬2 ≤ arity P r g := by
    intro tooMany
    have hs : g ∈ saddles P r :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,tooMany⟩
    simp [none] at hs
  have empty := regular_high_wedge_no_high_white P r (by omega) wedge
  rw [empty] at mem
  exact List.not_mem_nil mem

/-- The unique nonflat lower matching port of an interior omission is
matched either to a full old ear or along one of the two actual source
withdrawals. -/
theorem GuardedRelayResidual.interior_unique_lower_source_port
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (sep : ¬ Disk.AdjacentSquares G)
    (noThree : ¬ ∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (interior : cut.bond.firstLayer+1 < min (level P r u) (level P r v)) :
    let k := cut.bond.firstLayer
    let M := cut.bond.matching
    let R := highShore P r (fun g : Face G => decide (6*k ≤ height P r (corner g))) (k-1)
    ∃ a ∈ cut.ab, ∃ d ∈ cut.ca, a ≠ d ∧ ∃ x : Fin n,
      ((matchingPorts R M).filter (fun y => y ∉ flatBlackTriangles P r k)) = {x} ∧
      (M.mate x ∈ fullEars P r k ∨
        let e := undirected (dartOf G (M.adjacent x))
        e = a ∨ e = d) := by
  classical
  dsimp only
  let k := cut.bond.firstLayer
  let M := cut.bond.matching
  let R := highShore P r (fun g : Face G => decide (6*k ≤ height P r (corner g))) (k-1)
  have belowFloor : k < min (level P r u) (level P r v) := by omega
  obtain ⟨a,aOn,d,dOn,ad,_,_,pair⟩ := cut.bond.lowPair belowFloor
  obtain ⟨_,aOld,aLayer⟩ := (pair a).mpr (.inl rfl)
  have pos : 0 < k := by
    change oldEdgeLayer P r a = k at aLayer
    unfold oldEdgeLayer at aLayer
    unfold selected at aOld
    omega
  obtain ⟨below,above,pure⟩ := (cut.lowerShore belowFloor).resolve_right (fun ⟨eq,_⟩ => by omega)
  have count := (cut.interior_two_threshold_ports P r part ac bc cc qa qb qc ra sq none sep noThree
    diff pb tc first second interior).1
  change ((matchingPorts R M).filter (fun y => y ∉ flatBlackTriangles P r k)).card = 1 at count
  obtain ⟨x,only⟩ := Finset.card_eq_one.mp count
  have member : x ∈ (matchingPorts R M).filter (fun y => y ∉ flatBlackTriangles P r k) := by simp [only]
  obtain ⟨port,nonflat⟩ := Finset.mem_filter.mp member
  refine ⟨a,aOn,d,dOn,ad,x,only,?_⟩
  exact (lower_relay_nonflat_port_ear_or_crossing P r pos below above pure M cut.bond.paired
    port nonflat).imp id (fun h => (pair _).mp h)

/-- At unequal saddles a missed bond starting on the first saddle ring
must cross a withdrawal on an outer source walk. The guarded middle
walk alone cannot supply the two directions there. -/
theorem GuardedRelayResidual.first_floor_outer_crossing_of_unequal
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (diff : u ≠ v) (unequal : level P r u ≠ level P r v)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (atFloor : cut.bond.firstLayer = min (level P r u) (level P r v)) :
    ∃ e : Edge G, (e ∈ cut.ab ∨ e ∈ cut.ca) ∧
      cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧ selected P r e ∧
      oldEdgeLayer P r e = cut.bond.firstLayer := by
  classical
  by_contra noOuter
  have centered (e : Edge G) (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
      (old : selected P r e) (layer : oldEdgeLayer P r e = min (level P r u) (level P r v)) :
      e ∈ cut.bt ∧ (atVertex u e ∨ atVertex v e) := by
    have band := layer.trans atFloor.symm
    rcases (relay_crossing P cut.loads cut.bond.flat e cross).mp old with left|middle|right
    · exact (noOuter ⟨e,.inl left,cross,old,band⟩).elim
    · exact ⟨middle,guarded_middle_floor_removal P r cut.gate middle old layer⟩
    · exact (noOuter ⟨e,.inr right,cross,old,band⟩).elim
  obtain ⟨e,eTail,eHead,old,layer,_⟩ := cut.bond.firstCrossings true
  have dir : cut.bond.shore (tail P e) ≠ cut.bond.shore (head P e) := by simp [eTail,eHead]
  have cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) := by
    cases color : P.part (src G e) <;> simpa [tail,head,color,ne_comm] using dir
  exact unequal (centered_floor_crossings_form_pair P r diff first second cut.loads cut.bond.flat
    cross old (layer.trans atFloor) centered).1

/-- The exact relay construction with both terminal peak exclusions
applied to the matched bond of that same support. -/
theorem mixed_relay_forces_or_before_terminal
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬ Disk.AdjacentSquares G)
    (none : saddles P r = ∅) {u v w : Fin n} {p t : Face G}
    (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) :
    cfSize G (2*A.length+B.length) ∨
      ∃ cut : GuardedRelayResidual P r A B C u v w p t,
        cut.bond.firstLayer ≤ max (level P r u) (level P r v) ∨
        6*cut.bond.firstLayer < height P r (corner p) ∨
        6*cut.bond.firstLayer < height P r (corner t) ∨ cut.bond.firstLayer < level P r w := by
  rcases mixed_relay_forces_or_guarded_bond P r part ac bc cc qa qb qc ra sq sep none diff pb tc
    first second with forcing | unsolved
  · exact .inl forcing
  obtain ⟨cut⟩ := unsolved
  refine .inr ⟨cut,?_⟩
  by_cases past : cut.bond.firstLayer ≤ max (level P r u) (level P r v)
  · exact .inl past
  · exact .inr (mixed_relay_above_only_before_peak_bands P r part ac bc cc qa qb qc
      ra sq none pb tc first second diff cut.walkA cut.walkB cut.walkC cut.orderA cut.orderC
      cut.bond cut.loads (Nat.lt_of_not_ge past))

#print axioms GuardedRelayResidual.no_cut_at_or_past_peaks
#print axioms GuardedRelayResidual.spanning_three_threshold_is_single_black_peak
#print axioms GuardedRelayResidual.spanning_two_ports_or_single_peak
#print axioms GuardedRelayResidual.no_spanning_cut_of_narrow_ring
#print axioms GuardedRelayResidual.interior_unique_lower_source_port
#print axioms GuardedRelayResidual.first_floor_outer_crossing_of_unequal
#print axioms mixed_relay_forces_or_before_terminal

end HeZhang.FacialMap.Sphere.Branch222
