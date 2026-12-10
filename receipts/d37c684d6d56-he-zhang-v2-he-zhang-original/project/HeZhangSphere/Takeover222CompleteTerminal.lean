import HeZhangSphere.Takeover222CompleteSpan
import HeZhangSphere.Takeover222CompleteTerminalWidth

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330
open private reaches_square_core_peak from HeZhangSphere.Takeover222CompleteOldLayers
open private singleton_high_isolated from HeZhangSphere.Takeover222CompleteTerminalWidth
open private incident_pair_crossing source_prefix_root opened_layer_labels
  from HeZhangSphere.Branch222RelayLowerLabels
open private source_terminal_old_incident rhombus_terminal_wedge
  from HeZhangSphere.Takeover222CompleteSpan
open private old_source_rhombus from HeZhangSphere.Branch222RelayLowerEars
open private Branch222.RelayWalk.last_slot from HeZhangSphere.Branch222FractionalCutTrace
open private source_rhombus_ear from HeZhangSphere.Split222RelayBelowInterior
open private Branch330.strict_of_incident_sealed from HeZhangSphere.Parallel330AdjacentHighOne
open private Branch330.height_level_high_iff Branch330.stable_component_rim
  from HeZhangSphere.Branch330IntegerLowCharge

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

variable {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {q t : Face G}
    (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (d : SameHeightHalfRepairCase P r q t)

include part ac bc cc qa qb qc ra sq qt qs ts

theorem square_core_high_cover (x : Fin n) (high : d.layer+1 ≤ level P r x) :
    highComponent P r (d.layer+1) d.anchor x = true ∨ x = d.sideQ ∨ x = d.sideT := by
  let L := d.layer+1
  have old := square_core_old_arity P r part ac bc cc qa qb qc ra sq qt qs ts d
  have positive (g : Face G) (gr : g ≠ r) (gp : g ≠ d.peak) : 0 < arity P r g := by
    by_cases gq : g = q
    · rw [gq]; omega
    by_cases gt : g = t
    · rw [gt]; omega
    rw [old g gr gp gq gt]; decide
  have peaks := square_core_center_peaks P r part ac bc cc qa qb qc ra sq qt qs ts d
  have hx := (Branch330.height_level_high_iff P r L x).mpr high
  have peakHi : 6*L < height P r (corner d.peak) := by
    have rise := d.moveQ.rise
    rw [d.heightQ] at rise
    omega
  have project {a : Fin n} (walk : Via (fun u => 6*L < height P r u) (center a) (center x)) :
      highComponent P r L a x = true := by
    apply (highComponent_iff P r).mpr
    exact ⟨high,(center_projection walk (fun g hi v vg =>
      (Branch330.height_level_high_iff P r L v).mpr (Branch330.stable_component_rim P r hi vg))).mono
      (fun a b step => ⟨step.1,(Branch330.height_level_high_iff P r L a).mp step.2.1,
        (Branch330.height_level_high_iff P r L b).mp step.2.2⟩)⟩
  obtain ⟨z,where',walk⟩ := reaches_square_core_peak P r positive peaks hx
  rcases where' with rfl|rfl|rfl
  · have fromAnchor : Via (fun u => 6*L < height P r u) (center d.anchor) (corner d.peak) := by
      have anchorHi := (Branch330.height_level_high_iff P r L d.anchor).mpr (Branch330.stable_component_rim P r peakHi d.anchorOnPeak)
      exact ⟨anchorHi,.single ⟨.back d.anchorOnPeak,anchorHi,peakHi⟩⟩
    exact .inl (project ⟨fromAnchor.1,fromAnchor.2.trans (via_symm walk).2⟩)
  · exact .inr (.inl ((d.sideQ_single _).mp (project (via_symm walk))))
  · exact .inr (.inr ((d.sideT_single _).mp (project (via_symm walk))))

/-- The terminal threshold contains only the two saddle corners and
the common peak in the root color. -/
theorem square_core_high_root_faces {g : Face G} (gA : g.val ∈ A) (gHi : 6*(d.layer+1) ≤ height P r (corner g)) :
    g = q ∨ g = t ∨ g = d.peak := by
  by_contra! different
  have gr : g ≠ r := by intro eq; rw [eq,root_height] at gHi; omega
  have one := square_core_old_arity P r part ac bc cc qa qb qc ra sq qt qs ts d g gr
    different.2.2 different.1 different.2.1
  have cap := caps P r g
  have pos : 0 < (highs P r g false).length := by unfold arity at one; omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos pos
  obtain ⟨xg,_,high⟩ := (high_mem P r).mp hx
  have levelHi := (Branch330.height_level_high_iff P r (d.layer+1) x).mp (gHi.trans_lt high)
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have root0 : c r = 0 := by simp [c,classColor,ra]
  have q0 := (saddle_root_color P r c proper qs).trans root0
  have t0 := (saddle_root_color P r c proper ts).trans root0
  have peak0 := (d.moveQ.same_color P r c proper).symm.trans q0
  have g0 : c g = 0 := by simp [c,classColor,gA]
  have eqQ {v : Fin n} (vg : v ∈ g.val) (vq : v ∈ q.val) : g = q :=
    around_distinct G c proper vg vq (g0.trans q0.symm)
  have eqT {v : Fin n} (vg : v ∈ g.val) (vt : v ∈ t.val) : g = t :=
    around_distinct G c proper vg vt (g0.trans t0.symm)
  rcases square_core_high_cover P r part ac bc cc qa qb qc ra sq qt qs ts d x levelHi with core|sideQ|sideT
  · rcases (d.common x).mp core with gateQ|gateT|peak
    · exact different.1 (eqQ (gateQ ▸ xg) d.moveQ.start.onFace)
    · exact different.2.1 (eqT (gateT ▸ xg) d.moveT.start.onFace)
    · exact different.2.2 (around_distinct G c proper xg peak (g0.trans peak0.symm))
  · exact different.1 (eqQ (sideQ ▸ xg) ((high_mem P r).mp d.sideQOnSaddle).1)
  · exact different.2.1 (eqT (sideT ▸ xg) ((high_mem P r).mp d.sideTOnSaddle).1)

theorem square_core_terminal_root_below (rep : RankedSquareHalfRepair P r A B d)
    (bond : RelayBond P r A B C rep.potential rep.downB.edges
      (rep.upB.edges ++ rep.upC.edges) rep.downC.edges (d.layer+1))
    (top : bond.firstLayer = d.layer+1) :
    ∀ g : Face G, height P r (corner g) < 6*(d.layer+1) → bond.shore g = bond.shore r := by
  intro g low
  let k := height P r (corner g)/6
  have hm := height_mod P r (corner g)
  simp only [phase] at hm
  have hg : height P r (corner g) = 6*k := by dsimp [k]; omega
  have klt : k < d.layer+1 := by omega
  by_cases kz : k = 0
  · have gr : g = r := by
      by_contra ne
      obtain ⟨_,_,small⟩ := lower_incident_center P r ne
      omega
    rw [gr]
  have pos : 0 < k := Nat.pos_of_ne_zero kz
  have full : 2*k ≤ rep.downB.edges.length := by rw [rep.downB.length]; omega
  obtain ⟨port⟩ := source_layer_port P r (by decide) rep.downB.walk rep.downB.rank pos full
  have height' := selected_at_height P r port.old_edge (g := port.middle) (by simp [port.remove_sides])
  have band : oldEdgeLayer P r port.remove = k := by rw [port.middle_height] at height'; unfold oldEdgeLayer; omega
  obtain ⟨opened⟩ := square_core_open_layer_below P r part ac bc cc qa qb qc ra sq qt qs ts d pos klt
    ((old_layer_positive_iff P r k port.remove).mpr ⟨port.old_edge,band⟩)
  have unchanged (e : Edge G) (hi : 0 < load P (layerPotential P r k) e) :
      bond.shore (left G e) = bond.shore (right G e) := by
    by_contra cut
    obtain ⟨old,layer⟩ := (old_layer_positive_iff P r k e).mp hi
    have first := bond.first e cut old
    change oldEdgeLayer P r e = k at layer
    omega
  exact (opened_layer_labels P r opened unchanged hg port.above_height).trans
    (source_prefix_root P r rep.downB.walk rep.downB.rank (rep.grouped_loads P r)
      bond.flat bond.first (by omega : 2*k < 2*bond.firstLayer) port.above_slot)

omit part ac bc cc qa qb qc ra sq qt qs ts in
private theorem side_edge_selected {L : ℕ} {b : Fin n}
    (single : ∀ x, highComponent P r L b x = true ↔ x = b) {e : Edge G}
    (be : atVertex b e) : selected P r e := by
  have high : L ≤ level P r b := ((highComponent_iff P r).mp ((single b).mpr rfl)).1
  obtain ⟨w,bw,_,test⟩ := edge_at P r be
  have low := singleton_high_isolated P r single bw
  exact test.mpr (by omega)

omit part ac bc cc qa qb qc ra sq qt qs ts in
private theorem side_edge_avoids_high {L : ℕ} {b x : Fin n}
    (single : ∀ y, highComponent P r L b y = true ↔ y = b)
    (hi : L ≤ level P r x) (ne : x ≠ b) {e : Edge G} (be : atVertex b e) :
    ¬atVertex x e := by
  intro xe
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  rcases be with bs|bd <;> rcases xe with xs|xd
  · exact ne (xs.symm.trans bs)
  · exact (not_lt_of_ge hi) (singleton_high_isolated P r single (bs ▸ xd ▸ adj))
  · exact (not_lt_of_ge hi) (singleton_high_isolated P r single (bd ▸ xs ▸ G.symmetric _ _ adj))
  · exact ne (xd.symm.trans bd)

omit part ac bc cc qa qb qc ra sq qt qs ts in
private theorem strict_of_one_source {s : Face G → Bool} {b : Fin n} {g : Face G}
    (bg : b ∈ g.val) {L : ℕ} {es : List (Edge G)} (once : OneRemovalPerLayer P r es)
    (only : ∀ e : Edge G, BondEdge s e → atVertex b e →
      selected P r e ∧ oldEdgeLayer P r e = L ∧ e ∈ es) :
    Strict s (s g) b := by
  classical
  have cap : (incidentBondEdges s b).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he a ha
    obtain ⟨_,ec,eb⟩ := Finset.mem_filter.mp he
    obtain ⟨_,ac,ab⟩ := Finset.mem_filter.mp ha
    obtain ⟨eo,el,em⟩ := only e ec eb
    obtain ⟨ao,al,am⟩ := only a ac ab
    exact once e em eo a am ao (el.trans al.symm)
  have even := even_boundary_degree s b
  have empty : incidentBondEdges s b = ∅ := Finset.card_eq_zero.mp (by omega)
  refine Branch330.strict_of_incident_sealed s bg ?_
  intro e be
  by_contra cross
  have hit : e ∈ incidentBondEdges s b := Finset.mem_filter.mpr ⟨by simp,cross,be⟩
  rw [empty] at hit
  exact Finset.not_mem_empty _ hit

omit qa qb qc sq in
private theorem terminal_sides_strict (rep : RankedSquareHalfRepair P r A B d)
    (bond : RelayBond P r A B C rep.potential rep.downB.edges
      (rep.upB.edges ++ rep.upC.edges) rep.downC.edges (d.layer+1))
    (top : bond.firstLayer = d.layer+1) :
    Strict bond.shore (bond.shore q) d.sideQ ∧ Strict bond.shore (bond.shore t) d.sideT := by
  have bq := ((high_mem P r).mp d.sideQOnSaddle).1
  have bt := ((high_mem P r).mp d.sideTOnSaddle).1
  let c := classColor (G := G) A B
  have prop := classColor_proper part ac bc cc
  have same := (saddle_root_color P r c prop qs).trans (saddle_root_color P r c prop ts).symm
  have levelEq {e : Edge G} (ec : BondEdge bond.shore e) (eo : selected P r e) :
      oldEdgeLayer P r e = d.layer+1 :=
    le_antisymm (rep.crossed_layer_le P r part ac bc cc ra qs bond ec eo) (top ▸ bond.first e ec eo)
  have gateQHi : d.layer+1 ≤ level P r d.gateQ :=
    ((highComponent_iff P r).mp ((d.common _).mpr (.inl rfl))).1
  have gateTHi : d.layer+1 ≤ level P r d.gateT :=
    ((highComponent_iff P r).mp ((d.common _).mpr (.inr (.inl rfl)))).1
  refine ⟨strict_of_one_source P r (L := d.layer+1) bq rep.downB.once ?_,
    strict_of_one_source P r (L := d.layer+1) bt rep.downC.once ?_⟩
  · intro e ec be
    have old := side_edge_selected P r d.sideQ_single be
    have band := levelEq ec old
    refine ⟨old,band,?_⟩
    rcases (relay_crossing P (rep.grouped_loads P r) bond.flat e ec).mp old with downB|mid|downC
    · exact downB
    · exfalso
      rcases List.mem_append.mp mid with upB|upC
      · have dif : d.gateT ≠ d.sideQ := by
          intro eq
          have hit := (d.common d.sideQ).mpr (.inr (.inl eq.symm))
          rw [d.sideQ_outside] at hit
          contradiction
        exact side_edge_avoids_high P r d.sideQ_single gateTHi dif be (rep.upBGate _ upB old)
      · have dif : d.gateQ ≠ d.sideQ := by
          intro eq
          have hit := (d.common d.sideQ).mpr (.inl eq.symm)
          rw [d.sideQ_outside] at hit
          contradiction
        exact side_edge_avoids_high P r d.sideQ_single gateQHi dif be (rep.upCGate _ upC old)
    · exact False.elim (qt (around_distinct G c prop bq
        (endpoints_on_face be (source_terminal_old_incident P r (by decide) rep.downC downC old band)) same))
  · intro e ec be
    have old := side_edge_selected P r d.sideT_single be
    have band := levelEq ec old
    refine ⟨old,band,?_⟩
    rcases (relay_crossing P (rep.grouped_loads P r) bond.flat e ec).mp old with downB|mid|downC
    · exact False.elim (qt (around_distinct G c prop
        (endpoints_on_face be (source_terminal_old_incident P r (by decide) rep.downB downB old band)) bt same))
    · exfalso
      rcases List.mem_append.mp mid with upB|upC
      · have dif : d.gateT ≠ d.sideT := by
          intro eq
          have hit := (d.common d.sideT).mpr (.inr (.inl eq.symm))
          rw [d.sideT_outside] at hit
          contradiction
        exact side_edge_avoids_high P r d.sideT_single gateTHi dif be (rep.upBGate _ upB old)
      · have dif : d.gateQ ≠ d.sideT := by
          intro eq
          have hit := (d.common d.sideT).mpr (.inl eq.symm)
          rw [d.sideT_outside] at hit
          contradiction
        exact side_edge_avoids_high P r d.sideT_single gateQHi dif be (rep.upCGate _ upC old)
    · exact downC

omit part ac bc cc qa qb qc ra sq qt qs ts in
private theorem strict_below_is_full_ear {s : Face G → Bool} {L : ℕ}
    (lowRoot : ∀ g : Face G, height P r (corner g) < 6*L → s g = s r)
    {x : Fin n} (pure : Strict s (!s r) x) (low : level P r x < L) :
    x ∈ fullEars P r L := by
  have every (g : Face G) (xg : x ∈ g.val) : 6*L ≤ height P r (corner g) := by
    apply le_of_not_gt
    intro small
    have clash := (lowRoot g small).symm.trans (pure g xg)
    cases hs : s r <;> simp [hs] at clash
  have white : P.part x = true := by
    cases b : P.part x
    · obtain ⟨g,xg,small⟩ := black_has_low_corner P r b
      have big := every g xg
      have mod := height_mod P r (center x)
      simp [phase,b] at mod
      unfold level at low
      omega
    · rfl
  have mod := height_mod P r (center x)
  simp [phase,white] at mod
  have atCorner (g : Face G) (xg : x ∈ g.val) : height P r (corner g) = 6*L := by
    have rad := height_of_radius P r xg
    have ge := every g xg
    simp [phase,white] at rad
    unfold level at low
    omega
  obtain ⟨link⟩ := link_exists (G := G) x
  have rad := height_of_radius P r (link.incident 0)
  simp [phase,white,atCorner _ (link.incident 0)] at rad
  exact (mem_fullEars P r).mpr ⟨white,by unfold level at low; omega,atCorner⟩

omit part ac bc cc qa qb qc ra sq qt qs ts in
private theorem high_neighbor_on_terminal {c : Face G → ZMod 3} {j : ZMod 3}
    {q : Face G} {k : ℕ} (source : IntegerHalfSource P r c j q k)
    (mv : SourceRhombusOnWalk P r k source.vertices source.edges)
    (qH : height P r (corner q) = 6*(k+1))
    {x : Fin n} (adj : x ∈ G.neighbors mv.white) (high : k+1 ≤ level P r x) :
    x ∈ q.val := by
  have wedge := rhombus_terminal_wedge P r source mv rfl
  have prev := Branch411.arrival_levels P r mv.fan mv.arrival
  have mvFin : mv.finish = q := by
    have slot := Branch222.RelayWalk.last_slot P r source.walk
    rw [source.length,show 2*(k+1) = 2*k+2 by omega] at slot
    exact Option.some.inj (mv.finishSlot.symm.trans slot)
  have rise := mv.arrival.unitRise
  rw [mvFin,qH] at rise
  have ne : x ≠ mv.black := by
    intro eq
    rw [eq,prev.1] at high
    omega
  have touch := Branch411.external_touch mv.arrival.wedge.1
    (G.symmetric _ _ mv.arrival.across) mv.arrival.leftNew adj ne
  exact mvFin ▸ (touch_ends touch).2

omit part ac bc cc qa qb qc ra sq qt qs ts in
private theorem strict_terminal_white_seals_source {c : Face G → ZMod 3} {j : ZMod 3} (j0 : j ≠ 0)
    {q : Face G} {k : ℕ} (source : IntegerHalfSource P r c j q k)
    (mv : SourceRhombusOnWalk P r k source.vertices source.edges)
    {s : Face G → Bool} {b : Bool} (pure : Strict s b mv.white)
    (first : ∀ e ∈ source.edges, BondEdge s e → selected P r e ∧ k+1 ≤ oldEdgeLayer P r e) :
    s q = s r := by
  obtain ⟨on,old,band,_,_⟩ := old_source_rhombus P r j0.symm source.walk source.rank mv
  have sealed (e : Edge G) (mem : e ∈ source.edges) : s (left G e) = s (right G e) := by
    by_contra cross
    obtain ⟨eOld,hi⟩ := first e mem cross
    have lo := source.removal_layer_le P r j0 mem eOld
    have same := source.once e mem eOld mv.oldEdge on old ((le_antisymm lo hi).trans band.symm)
    have atW : atVertex mv.white e := same.symm ▸ mv.atOld
    exact cross ((pure _ (endpoints_on_face atW (by simp [sides]))).trans
      (pure _ (endpoints_on_face atW (by simp [sides]))).symm)
  have constant {a d : Face G} {vs es} (walk : RelayWalk P r c 0 j a d vs es)
      (agree : ∀ e ∈ es, s (left G e) = s (right G e)) : s a = s d := by
    induction walk with
    | nil => rfl
    | cons ends step rest ih =>
      have start := not_ne_iff.mp (fun h => (incident_pair_crossing ends).mpr h (agree _ (by simp)))
      exact start.trans (ih (fun e mem => agree e (List.mem_cons_of_mem _ mem)))
  exact (constant source.walk sealed).symm

set_option maxHeartbeats 800000 in
/-- At the terminal threshold both isolated side tips have the label
of their own saddles. An opposite-side tip would force a matched low
white that seals the whole source walk to that saddle. -/
theorem square_core_terminal_saddles_root (rep : RankedSquareHalfRepair P r A B d)
    (bond : RelayBond P r A B C rep.potential rep.downB.edges
      (rep.upB.edges ++ rep.upC.edges) rep.downC.edges (d.layer+1))
    (top : bond.firstLayer = d.layer+1) :
    bond.shore q = bond.shore r ∧ bond.shore t = bond.shore r := by
  classical
  let s := bond.shore
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have sameColor := (saddle_root_color P r c proper qs).trans (saddle_root_color P r c proper ts).symm
  obtain ⟨qLast⟩ := rep.downB.moves d.layer le_rfl
  obtain ⟨tLast⟩ := rep.downC.moves d.layer le_rfl
  have qW := rhombus_terminal_wedge P r rep.downB qLast rfl
  have tW := rhombus_terminal_wedge P r rep.downC tLast rfl
  have qwEar : qLast.white ∈ fullEars P r (d.layer+1) := by
    obtain ⟨_,_,_,_,where'⟩ := old_source_rhombus P r (by decide) rep.downB.walk rep.downB.rank qLast
    exact source_rhombus_ear P r qLast (where' qLast.finish qLast.arrival.wedge.1)
  have twEar : tLast.white ∈ fullEars P r (d.layer+1) := by
    obtain ⟨_,_,_,_,where'⟩ := old_source_rhombus P r (by decide) rep.downC.walk rep.downC.rank tLast
    exact source_rhombus_ear P r tLast (where' tLast.finish tLast.arrival.wedge.1)
  have distinct : qLast.white ≠ tLast.white := fun eq =>
    qt (around_distinct G c proper qW.1 (eq.symm ▸ tW.1) sameColor)
  have ears : ({qLast.white,tLast.white} : Finset (Fin n)) = fullEars P r (d.layer+1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact qwEar
      · exact twEar
    · rw [Finset.card_pair distinct]
      exact fullEars_card_le_two P r sq (Nat.succ_pos _)
  have rootBelow := square_core_terminal_root_below P r part ac bc cc qa qb qc ra sq qt qs ts d rep bond top
  obtain ⟨sideQ,sideT⟩ := terminal_sides_strict P r part ac bc cc ra qt qs ts d rep bond top
  have first (e : Edge G) (cross : BondEdge s e)
      (on : e ∈ rep.downB.edges ∨ e ∈ rep.downC.edges) :
      selected P r e ∧ d.layer+1 ≤ oldEdgeLayer P r e := by
    have old := (relay_crossing P (rep.grouped_loads P r) bond.flat e cross).mpr
      (on.elim Or.inl (fun right => .inr (.inr right)))
    exact ⟨old,top ▸ bond.first e cross old⟩
  have mateWhite {b : Fin n} (single : ∀ x, highComponent P r (d.layer+1) b x = true ↔ x = b)
      (strict : Strict s (!s r) b) :
      Strict s (!s r) (bond.matching.mate b) ∧
        (bond.matching.mate b = qLast.white ∨ bond.matching.mate b = tLast.white) := by
    have mate := bond.paired _ _ strict
    have ear := strict_below_is_full_ear P r rootBelow mate (singleton_high_isolated P r single (bond.matching.adjacent b))
    rw [←ears] at ear
    exact ⟨mate,by simpa only [Finset.mem_insert,Finset.mem_singleton] using ear⟩
  have opposite : ∀ a b : Bool, a ≠ b → a = !b := by decide
  constructor
  · apply Classical.byContradiction
    intro diff
    have qOpp : s q = !s r := opposite _ _ diff
    obtain ⟨pure,eq|eq⟩ := mateWhite d.sideQ_single (qOpp ▸ sideQ)
    · exact diff (strict_terminal_white_seals_source P r (by decide) rep.downB qLast
        (eq ▸ pure) (fun e mem cut => first e cut (.inl mem)))
    · have high := ((highComponent_iff P r).mp ((d.sideQ_single _).mpr rfl)).1
      have contact := high_neighbor_on_terminal P r rep.downC tLast d.heightT
        (eq ▸ G.symmetric _ _ (bond.matching.adjacent d.sideQ)) high
      exact qt (around_distinct G c proper ((high_mem P r).mp d.sideQOnSaddle).1 contact sameColor)
  · apply Classical.byContradiction
    intro diff
    have tOpp : s t = !s r := opposite _ _ diff
    obtain ⟨pure,eq|eq⟩ := mateWhite d.sideT_single (tOpp ▸ sideT)
    · have high := ((highComponent_iff P r).mp ((d.sideT_single _).mpr rfl)).1
      have contact := high_neighbor_on_terminal P r rep.downB qLast d.heightQ
        (eq ▸ G.symmetric _ _ (bond.matching.adjacent d.sideT)) high
      exact qt (around_distinct G c proper contact ((high_mem P r).mp d.sideTOnSaddle).1 sameColor)
    · exact diff (strict_terminal_white_seals_source P r (by decide) rep.downC tLast
        (eq ▸ pure) (fun e mem cut => first e cut (.inr mem)))

/-- A terminal-only omission has at most one root-color face on its
nonroot shore, contradicting the matched unit-cut count. -/
theorem square_core_no_terminal_bond (rep : RankedSquareHalfRepair P r A B d)
    (bond : RelayBond P r A B C rep.potential rep.downB.edges
      (rep.upB.edges ++ rep.upC.edges) rep.downC.edges (d.layer+1))
    (top : bond.firstLayer = d.layer+1) : False := by
  classical
  obtain ⟨qRoot,tRoot⟩ := square_core_terminal_saddles_root P r part ac bc cc qa qb qc ra sq qt qs ts d rep bond top
  have below := square_core_terminal_root_below P r part ac bc cc qa qb qc ra sq qt qs ts d rep bond top
  let H := Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ bond.shore g = !bond.shore r)
  have sub : H ⊆ {d.peak} := by
    intro g hg
    obtain ⟨gA,shore⟩ := (Finset.mem_filter.mp hg).2
    have off : bond.shore g ≠ bond.shore r := by
      rw [shore]
      cases hs : bond.shore r <;> decide
    have hi : 6*(d.layer+1) ≤ height P r (corner g) := le_of_not_gt (fun low => off (below g low))
    rcases square_core_high_root_faces P r part ac bc cc qa qb qc ra sq qt qs ts d gA hi with eq|eq|eq
    · exact False.elim (off (eq ▸ qRoot))
    · exact False.elim (off (eq ▸ tRoot))
    · exact Finset.mem_singleton.mpr eq
  have upper := Finset.card_le_card sub
  rw [Finset.card_singleton] at upper
  have lower : 2 ≤ H.card := (bond.covered _).1
  omega

#print axioms square_core_high_cover
#print axioms square_core_high_root_faces
#print axioms square_core_terminal_root_below
#print axioms square_core_terminal_saddles_root
#print axioms square_core_no_terminal_bond

end HeZhang.FacialMap.Sphere.Branch222
