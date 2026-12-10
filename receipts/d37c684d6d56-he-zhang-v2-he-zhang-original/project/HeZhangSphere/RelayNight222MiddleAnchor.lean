import HeZhangSphere.RelayNight222MiddleFirst

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private terminal_white_at_source_finish from HeZhangSphere.RelayNight222MiddleSpan
open private selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance
open private relay_rank_at_slot from HeZhangSphere.Branch222FractionalCutGate
open private source_rhombus_old_layer from HeZhangSphere.Takeover222RelayBuildGate

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem Third.corner_height_eq_layer {q : Face G} {v : Fin n} (h : Third P r q v) :
    height P r (corner q) = 6*level P r v := by
  obtain ⟨L⟩ := link_exists (G := G) v
  obtain ⟨a,aq⟩ := L.corners q h.incident
  have vLevel := (third_base_levels P r L a (aq.symm ▸ h)).1
  have residue := height_mod P r (corner q)
  simp [phase] at residue
  rw [aq] at vLevel
  omega

theorem Third.has_positive_level {q : Face G} {v : Fin n} (h : Third P r q v) :
    0 < level P r v := by
  obtain ⟨L⟩ := link_exists (G := G) v
  obtain ⟨a,aq⟩ := L.corners q h.incident
  have low := (third_base_levels P r L a (aq.symm ▸ h)).2
  omega

theorem Third.same_level_neighbor_on_corner {q : Face G} {v x : Fin n}
    (h : Third P r q v) (adjacent : x ∈ G.neighbors v)
    (same : level P r x = level P r v) : x ∈ q.val := by
  obtain ⟨L⟩ := link_exists (G := G) v
  obtain ⟨a,aq⟩ := L.corners q h.incident
  obtain ⟨b,bx⟩ := L.neighbors x adjacent
  have ne : a ≠ b := by
    intro eq
    rw [←bx,←eq] at same
    have low := (third_base_levels P r L a (aq.symm ▸ h)).2
    omega
  exact aq ▸ bx ▸ (neighbor_on_corner L a b).mpr ne

/-- The terminal white is a minimum on the actual third corner. -/
theorem RelayWalk.terminal_third_rim_minimum
    {f : Fin n → ℚ} (binary : Binary P f) {ab bt ca : List (Edge G)}
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bt e + toggle P r ca e)
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    (rootColor : c r = 0) {i j : ZMod 3} (ni : (0 : ZMod 3) ≠ i) (nj : (0 : ZMod 3) ≠ j)
    {p t q : Face G} {va vb vc : List (Face G)}
    (walk : RelayWalk P r c 0 i r p va ab)
    (middle : RelayWalk P r c i j p t vb bt) (peer : RelayWalk P r c j 0 t r vc ca)
    (simple : va.Nodup) (order : va.map (relayRank P r c i) = List.range' 1 (ab.length+1))
    {v : Fin n} (third : Third P r q v) (terminal : va[2*level P r v]? = some q)
    {k : ℕ} (atFloor : k = level P r v) (move : SourceRhombusOnWalk P r (k-1) va ab)
    (off : q ∉ vc) (unit : occupancyQ P f q = 1) : ∀ x ∈ q.val, f move.white ≤ f x := by
  have positive := Third.has_positive_level P r third
  have slot := move.finishSlot
  rw [show 2*(k-1)+2 = 2*level P r v by omega] at slot
  have finish := Option.some.inj (slot.symm.trans terminal)
  have color := (third_base_color P r third c proper).trans rootColor
  intro x xq
  exact terminal_white_at_source_finish P r binary loads ni nj walk middle peer simple order move
    (finish ▸ color) (finish ▸ off) (finish ▸ unit) (finish ▸ xq)

/-- An old source crossing on the terminal third layer bounds every
vertex of the actual terminal corner from below in the repaired potential. -/
theorem RelayWalk.terminal_third_band_lower_bound
    {f : Fin n → ℚ} (binary : Binary P f) {ab bt ca : List (Edge G)}
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bt e + toggle P r ca e)
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    (rootColor : c r = 0) {i j : ZMod 3} (ni : (0 : ZMod 3) ≠ i) (nj : (0 : ZMod 3) ≠ j)
    {p t q : Face G} {va vb vc : List (Face G)}
    (walk : RelayWalk P r c 0 i r p va ab)
    (middle : RelayWalk P r c i j p t vb bt) (peer : RelayWalk P r c j 0 t r vc ca)
    (simple : va.Nodup) (order : va.map (relayRank P r c i) = List.range' 1 (ab.length+1))
    (once : OneRemovalPerLayer P r ab)
    {v : Fin n} (third : Third P r q v) (terminal : va[2*level P r v]? = some q)
    (move : SourceRhombusOnWalk P r (level P r v-1) va ab)
    (off : q ∉ vc) (unit : occupancyQ P f q = 1)
    {e : Edge G} (member : e ∈ ab) (old : selected P r e)
    (atFloor : oldEdgeLayer P r e = level P r v)
    {s : Face G → Bool} {band : ℚ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = band ∧ f (dst G e) = band)
    (cross : s (left G e) ≠ s (right G e)) : ∀ x ∈ q.val, band ≤ f x := by
  have positive := Third.has_positive_level P r third
  have slot := move.finishSlot
  rw [show 2*(level P r v-1)+2 = 2*level P r v by omega] at slot
  have finish := Option.some.inj (slot.symm.trans terminal)
  obtain ⟨on,oldMove,layer⟩ := source_rhombus_old_layer P r ni walk order move
  have same := once _ on oldMove _ member old (show oldEdgeLayer P r move.oldEdge = oldEdgeLayer P r e by
    change oldEdgeLayer P r move.oldEdge = level P r v-1+1 at layer
    omega)
  have atWhite : atVertex move.white e := same ▸ move.atOld
  have h : f move.white = band :=
    atWhite.elim (fun eq => eq ▸ (flat e cross).1) (fun eq => eq ▸ (flat e cross).2)
  have color := (third_base_color P r third c proper).trans rootColor
  intro x xq
  rw [←h]
  exact terminal_white_at_source_finish P r binary loads ni nj walk middle peer simple order move
    (finish ▸ color) (finish ▸ off) (finish ▸ unit) (finish ▸ xq)

/-- A third-saddle terminal is the only face of its source color and
layer on the ranked walk. A live peer at that layer cannot contain it. -/
theorem Third.absent_from_live_ranked_peer {c : Face G → ZMod 3}
    (proper : ∀ e, c (left G e) ≠ c (right G e)) (rootColor : c r = 0)
    {j : ZMod 3} (nonroot : (0 : ZMod 3) ≠ j)
    {q d : Face G} {v b base : Fin n} (h : Third P r q v)
    {vs : List (Face G)} {len : ℕ}
    (order : vs.map (relayRank P r c j) = List.range' 1 len)
    (atD : vs[2*level P r v]? = some d) (live : Arm P r base (level P r v) d b) :
    q ∉ vs := by
  intro found
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp found
  have rank := relay_rank_at_slot P r order atI
  have color : c q = 0 := (third_base_color P r h c proper).trans rootColor
  have heightQ := Third.corner_height_eq_layer P r h
  have eq : i = 2*level P r v := by
    simp [relayRank,color,heightQ,nonroot] at rank
    omega
  rw [eq] at atI
  have qd := Option.some.inj (atI.symm.trans atD)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,noFan⟩ := third_terminal P r h
  exact noFan b (qd.symm ▸ live.fan P r)

private theorem third_low_white_unique {q : Face G} {v a b : Fin n}
    (h : Third P r q v) (aq : a ∈ q.val) (bq : b ∈ q.val)
    (aw : P.part a = true) (bw : P.part b = true)
    (alow : height P r (center a) < height P r (corner q))
    (blow : height P r (center b) < height P r (corner q)) : a = b := by
  obtain ⟨x,y,xy,vx,vy⟩ := two_neighbors (List.mem_toFinset.mp q.property) h.incident
  have xw : P.part x = true := by
    simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) vx),h.black]
  have yw : P.part y = true := by
    simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) vy),h.black]
  have xh := h.rise x vx
  have yh := h.rise y vy
  by_contra ab
  have xa : x ≠ a := fun eq => Nat.lt_asymm (eq ▸ xh) alow
  have xb : x ≠ b := fun eq => Nat.lt_asymm (eq ▸ xh) blow
  have ya : y ≠ a := fun eq => Nat.lt_asymm (eq ▸ yh) alow
  have yb : y ≠ b := fun eq => Nat.lt_asymm (eq ▸ yh) blow
  have count := packing_length [x,y,a,b] (q.val.filter P.part)
    (by simp [xy,xa,xb,ya,yb,ab])
    (by simp [(touch_ends vx).2,(touch_ends vy).2,aq,bq,xw,yw,aw,bw])
  have white := face_whites P q
  have len := (G.facial _ (List.mem_toFinset.mp q.property)).2
  simp only [List.length_cons,List.length_nil] at count
  omega

/-- The actual terminal white ear of a third saddle is never strict
on the nonroot shore at its own layer. Its old source edge either
crosses there, or the entire source prefix ends on the root shore. -/
theorem RelayWalk.terminal_third_ear_not_strict
    {A B C : List (List (Fin n))} {f : Fin n → ℚ} {ab bt ca ds : List (Edge G)}
    {floor : ℕ} (bond : RelayBond P r A B C f ab bt ca floor)
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bt e + toggle P r ca e)
    {c : Face G → ZMod 3} {j : ZMod 3} (nonroot : (0 : ZMod 3) ≠ j)
    {p q : Face G} {vs : List (Face G)}
    (walk : RelayWalk P r c 0 j r p vs ds)
    (order : vs.map (relayRank P r c j) = List.range' 1 (ds.length+1))
    (on : ∀ e ∈ ds, e ∈ ab ∨ e ∈ bt ∨ e ∈ ca)
    (once : OneRemovalPerLayer P r ds)
    {v a : Fin n} (third : Third P r q v) (terminal : vs[2*level P r v]? = some q)
    (ear : LowWedge P r q a) (atFloor : bond.firstLayer = level P r v)
    (move : SourceRhombusOnWalk P r (level P r v-1) vs ds) :
    ¬Strict bond.shore (!bond.shore r) a := by
  have positive := Third.has_positive_level P r third
  have slot := move.finishSlot
  rw [show 2*(level P r v-1)+2 = 2*level P r v by omega] at slot
  have finish := Option.some.inj (slot.symm.trans terminal)
  have w := move.arrival.wedge
  rw [finish] at w
  have agree := third_low_white_unique P r third ear.1 w.1 ear.2.1 w.2.1 ear.2.2.1 w.2.2.1
  obtain ⟨mem,old,layer⟩ := source_rhombus_old_layer P r nonroot walk order move
  have layer' : oldEdgeLayer P r move.oldEdge = bond.firstLayer := by
    change oldEdgeLayer P r move.oldEdge = level P r v-1+1 at layer
    omega
  intro pure
  have atA : atVertex a move.oldEdge := agree.symm ▸ move.atOld
  have noCross : bond.shore (left G move.oldEdge) = bond.shore (right G move.oldEdge) :=
    (pure _ (endpoints_on_face atA (by simp [sides]))).trans
      (pure _ (endpoints_on_face atA (by simp [sides]))).symm
  have layerFresh (e : Edge G) (member : e ∈ ds) (edgeOld : selected P r e)
      (same : oldEdgeLayer P r e = bond.firstLayer) :
      bond.shore (left G e) = bond.shore (right G e) := by
    rw [once e member edgeOld _ mem old (same.trans layer'.symm)]
    exact noCross
  have root := relay_center_pair_source_prefix P r bond loads nonroot walk order on layerFresh
    le_rfl (by simpa [atFloor] using terminal)
  have opp := pure q ear.1
  cases hv : bond.shore r <;> simp [hv,root] at opp

private theorem third_center_old_at_layer {q : Face G} {v : Fin n} (h : Third P r q v) :
    ∃ e : Edge G, atVertex v e ∧ selected P r e ∧ oldEdgeLayer P r e = level P r v := by
  obtain ⟨L⟩ := link_exists (G := G) v
  obtain ⟨a,aq⟩ := L.corners q h.incident
  let e := undirected (dartOf G (L.adjacent a))
  have atV : atVertex v e := (dart_incident (dartOf G (L.adjacent a))).1
  have old : selected P r e := (third_center_selected_spoke P r L (aq.symm ▸ h) e atV).mpr rfl
  exact ⟨e,atV,old,selected_layer_at_black P r old atV h.black⟩

/-- The two terminal white ears exhaust the candidates below a common
third layer. Neither is strict, even when a source edge crosses. -/
theorem GuardedRelayResidual.same_third_floor_strict_levels
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t q z : Face G}
    (sq : r.val.length = 4) (different : u ≠ v)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (third : Third P r q u) (other : Third P r z v)
    (uk : cut.bond.firstLayer = level P r u) (vk : cut.bond.firstLayer = level P r v) :
    ∀ x, Strict cut.bond.shore (!cut.bond.shore r) x → cut.bond.firstLayer ≤ level P r x := by
  obtain ⟨e,eu,old,band⟩ := third_center_old_at_layer P r third
  obtain ⟨d,dv,oldD,bandD⟩ := third_center_old_at_layer P r other
  obtain ⟨a,b,y,x,th,ot,yEar,xEar,_,_,_,low⟩ :=
    relay_center_pair_low_ears P r different sq first second cut.bond eu dv old oldD
      (band.trans uk.symm) (bandD.trans vk.symm)
  obtain ⟨c,proper⟩ := face_three_color G
  have aq := around_distinct G c proper th.incident third.incident
    ((third_base_color P r th c proper).trans (third_base_color P r third c proper).symm)
  have bz := around_distinct G c proper ot.incident other.incident
    ((third_base_color P r ot c proper).trans (third_base_color P r other c proper).symm)
  subst a
  subst b
  obtain ⟨moveA⟩ := source.movesA (level P r u-1) (by
    have := Third.has_positive_level P r third
    omega)
  obtain ⟨moveC⟩ := source.movesC (level P r v-1) (by
    have := Third.has_positive_level P r other
    omega)
  have left := cut.walkA.terminal_third_ear_not_strict P r cut.bond cut.loads (by decide) cut.orderA
    (fun _ h => .inl h) source.onceA third (source.terminalA q third) yEar uk moveA
  have reverse := cut.walkC.reverse P r
  have order : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
      List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
  have once : OneRemovalPerLayer P r cut.ca.reverse := by simpa [OneRemovalPerLayer] using source.onceC
  have right := reverse.terminal_third_ear_not_strict P r cut.bond cut.loads (by decide) order
    (fun _ h => .inr (.inr (List.mem_reverse.mp h))) once other (source.terminalC z other) xEar vk moveC
  intro a strict
  apply Nat.le_of_not_gt
  intro tooLow
  rcases (low a strict tooLow).1 with rfl|rfl
  · exact left strict
  · exact right strict

#print axioms RelayWalk.terminal_third_band_lower_bound
#print axioms RelayWalk.terminal_third_ear_not_strict
#print axioms GuardedRelayResidual.same_third_floor_strict_levels

end HeZhang.FacialMap.Sphere.Branch222
