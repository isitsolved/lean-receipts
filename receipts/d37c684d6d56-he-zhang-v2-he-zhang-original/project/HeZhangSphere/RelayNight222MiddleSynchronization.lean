import HeZhangSphere.RelayNight222MiddleAnchor
import HeZhangSphere.Takeover222CompleteBlackTerminal

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private Branch222.RelayWalk.head_slot from HeZhangSphere.Branch222FractionalCutLowTrace
open private guarded_source_gate_rise from HeZhangSphere.RelayNight222MiddleSpan
open private source_rhombus_old_layer from HeZhangSphere.Takeover222RelayBuildGate
open private source_corner_absent_from_peer from HeZhangSphere.Branch222FractionalCutGate
open private white_neighbor_value from HeZhangSphere.Branch222FractionalCutTipValue
open private load_edge_at_black_white from HeZhangSphere.Takeover222CompleteBlackTerminal

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem root_black_adjacent_to_root_white (sq : r.val.length = 4)
    {x b : Fin n} (xr : x ∈ r.val) (br : b ∈ r.val)
    (white : P.part x = true) (black : P.part b = false) : b ∈ G.neighbors x := by
  have facial := List.mem_toFinset.mp r.property
  obtain ⟨a,d,ad,xa,xd⟩ := two_neighbors facial xr
  have aBlack : P.part a = false := by simp [P.cross _ _ (touch_adj facial xa),white]
  have dBlack : P.part d = false := by simp [P.cross _ _ (touch_adj facial xd),white]
  have equal : b = a ∨ b = d := by
    by_contra! diff
    have count := packing_length [a,d,b] (r.val.filter (fun x => !P.part x))
      (by simp [ad,diff.1.symm,diff.2.symm])
      (by simp [(touch_ends xa).2,(touch_ends xd).2,br,aBlack,dBlack,black])
    have whites := face_whites P r
    have split := (List.filter_append_perm P.part r.val).length_eq
    simp only [List.length_cons,List.length_nil,List.length_append] at count split
    omega
  rcases equal with rfl|rfl
  · exact touch_adj facial xa
  · exact touch_adj facial xd

private theorem root_live_edge_controls_other_black (sq : r.val.length = 4)
    {f : Fin n → ℚ} (binary : Binary P f) {e : Edge G} (on : r ∈ sides e)
    (occupied : load P f e = 1) {a b : Fin n} (ae : atVertex a e)
    (aBlack : P.part a = false) (br : b ∈ r.val) (bBlack : P.part b = false) : f b ≤ f a := by
  obtain ⟨x,xa,xe,_⟩ := edge_at P r ae
  have white : P.part x = true := by simp [P.cross _ _ xa,aBlack]
  have xr := endpoints_on_face xe on
  have xb := root_black_adjacent_to_root_white P r sq xr br white bBlack
  have loadEq := load_edge_at_black_white P ae xe aBlack white (F := f)
  have bound := (white_neighbor_value P binary white xb).2
  linarith

private theorem root_arrival_centroids_have_same_potential
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (rootColor : classColor (G := G) A B r = 0)
    (positive : 0 < min (level P r u) (level P r v))
    {vs es} (tr : SourceRhombusOnWalk P r 0 vs es) (starts : tr.start = r) :
    cut.F tr.white = cut.F tr.black := by
  let e := undirected (dartOf G tr.arrival.across)
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have a : atVertex tr.black e := (dart_incident _).1
  have b : atVertex tr.white e := (dart_incident _).2
  have white : P.part tr.white = true := by simp [P.cross _ _ tr.arrival.across,tr.fan.1]
  obtain ⟨blackLev,whiteLev,_,_⟩ := Branch411.arrival_levels P r tr.fan tr.arrival
  have oldNo : ¬selected P r e := by
    have ends : (src G e = tr.black ∧ dst G e = tr.white) ∨
        (src G e = tr.white ∧ dst G e = tr.black) := by
      unfold src dst
      rw [show e.val.val = edge tr.black tr.white from edge_pair _]
      unfold edge
      split <;> simp
    rcases ends with ⟨a,b⟩|⟨a,b⟩ <;> simp [selected,a,b,blackLev,whiteLev]
  have gData (g : Face G) (side : g ∈ sides e) :
      height P r (corner g) = 6 ∧ c g ≠ c r := by
    have bg := endpoints_on_face a side
    have wg := endpoints_on_face b side
    have gn : g ≠ tr.start := fun eq => tr.arrival.leftOld (eq ▸ wg)
    have rise := tr.fan.2.2 g bg gn
    rw [starts,root_height] at rise
    have br : tr.black ∈ r.val := by simpa only [starts] using tr.fan.2.1
    have opposite : c g ≠ c r := fun eq =>
      gn ((around_distinct G c proper bg br eq).trans starts.symm)
    exact ⟨rise,opposite⟩
  have noA : e ∉ cut.ab := by
    intro on
    obtain ⟨g,side,col⟩ := (cut.walkA.edge_colors P r on).1
    exact (gData g side).2 (col.trans rootColor.symm)
  have noC : e ∉ cut.ca := by
    intro on
    obtain ⟨g,side,col⟩ := (cut.walkC.edge_colors P r on).2
    exact (gData g side).2 (col.trans rootColor.symm)
  have noB : e ∉ cut.bt := by
    intro on
    rcases cut.gate e on with old|⟨g,side,higher⟩
    · exact oldNo old.1
    · have height' := (gData g side).1
      omega
  have value := cut.loads e
  unfold initial at value
  rw [height_load,if_neg oldNo,load_edge_at_black_white P a b tr.fan.1 white] at value
  simp [toggle,noA,noB,noC] at value
  linarith

/-- The two repaired source rays enter every common live ring at the
same white potential. The first entrances agree across the root
square, and each subsequent pair gains the same unit. -/
theorem GuardedRelayResidual.source_whites_agree_through_first_floor
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {j : ℕ} (within : j+1 ≤ min (level P r u) (level P r v))
    (a : SourceRhombusOnWalk P r j cut.va cut.ab)
    (d : SourceRhombusOnWalk P r j cut.vc.reverse cut.ca.reverse) :
    cut.F a.white = cut.F d.white := by
  let c := classColor (G := G) A B
  let floor := min (level P r u) (level P r v)
  have proper := classColor_proper part ac bc cc
  have r0 : c r = 0 := by simp [c,classColor,ra]
  have orderC : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) := by
    simpa using cut.orderC
  have revLoads (f : Edge G) : load P cut.F f =
      load P (initial P r) f + toggle P r cut.ca.reverse f + toggle P r cut.bt.reverse f +
        toggle P r cut.ab.reverse f := by
    simpa [toggle,List.mem_reverse] using (cut.loads f).trans
      (by ring : _ = load P (initial P r) f + toggle P r cut.ca f + toggle P r cut.bt f + toggle P r cut.ab f)
  have gate {j : ℕ} (within : j ≤ floor) :
      ∀ e ∈ cut.bt, RelayGateAbove P r j (fun e => selected P r e ∧ (atVertex u e ∨ atVertex v e)) e := by
    intro e mem
    rcases cut.gate e mem with own|⟨g,on,high⟩
    · exact .inl own
    · exact .inr ⟨g,on,by omega⟩
  induction j with
  | zero =>
    have headA := Branch222.RelayWalk.head_slot P r cut.walkA
    have headC := Branch222.RelayWalk.head_slot P r (cut.walkC.reverse P r)
    have rootA : a.start = r := Option.some.inj (a.startSlot.symm.trans headA)
    have rootC : d.start = r := Option.some.inj (d.startSlot.symm.trans headC)
    have edgeA := cut.walkA.edge_slot P r a.newSlot
    have edgeC := (cut.walkC.reverse P r).edge_slot P r d.newSlot
    obtain ⟨ra,_,raAt,_,aSide,aTag⟩ := edgeA
    obtain ⟨rc,_,rcAt,_,dSide,dTag⟩ := edgeC
    have raR := Option.some.inj (raAt.symm.trans headA)
    have rcR := Option.some.inj (rcAt.symm.trans headC)
    have aNew : ¬selected P r a.newEdge := (aTag.resolve_right (fun tag => by
      have color := tag.1
      change c ra = 1 at color
      rw [raR,r0] at color
      exact (by decide : (0 : ZMod 3) ≠ 1) color)).2.2
    have dNew : ¬selected P r d.newEdge := (dTag.resolve_right (fun tag => by
      have color := tag.1
      change c rc = 2 at color
      rw [rcR,r0] at color
      exact (by decide : (0 : ZMod 3) ≠ 2) color)).2.2
    have aLive := cut.added_edge_load_one P r aNew
      (.inl (List.mem_iff_getElem?.mpr ⟨_,a.newSlot⟩))
    have dLive := cut.added_edge_load_one P r dNew
      (.inr (.inr (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨_,d.newSlot⟩))))
    have aBlack := a.fan.1
    have dBlack := d.fan.1
    have ar : a.black ∈ r.val := by simpa only [rootA] using a.fan.2.1
    have dr : d.black ∈ r.val := by simpa only [rootC] using d.fan.2.1
    have aRootSide : r ∈ sides a.newEdge := by simp [aSide,raR]
    have dRootSide : r ∈ sides d.newEdge := by simp [dSide,rcR]
    have ba := root_live_edge_controls_other_black P r sq cut.binary aRootSide aLive a.atNew aBlack dr dBlack
    have ad := root_live_edge_controls_other_black P r sq cut.binary dRootSide dLive d.atNew dBlack ar aBlack
    have ha := root_arrival_centroids_have_same_potential P r part ac bc cc cut r0 (by omega) a rootA
    have hd := root_arrival_centroids_have_same_potential P r part ac bc cc cut r0 (by omega) d rootC
    rw [ha,hd]
    exact le_antisymm ad ba
  | succ j ih =>
    have pos : 0 < j+1 := by omega
    obtain ⟨prevA⟩ := source.movesA j (by omega)
    obtain ⟨prevC⟩ := source.movesC j (by omega)
    obtain ⟨q,b,qa,armA⟩ := source.traceA (j+1) (by omega)
    obtain ⟨z,y,zc,armC⟩ := source.traceC (j+1) (by omega)
    have qA := Option.some.inj (a.startSlot.symm.trans qa)
    have zC := Option.some.inj (d.startSlot.symm.trans zc)
    have q0 : c q = 0 := (fan_root_color P r c proper (armA.fan P r)).trans r0
    have z0 : c z = 0 := (fan_root_color P r c proper (armC.fan P r)).trans r0
    have qOff := source_corner_absent_from_peer P r (by decide) (by decide) cut.orderA cut.orderC
      different source.stopA source.stopC pos armA armC qa zc q0
    have orderA : cut.va.reverse.reverse.map (relayRank P r c 1) = List.range' 1 (cut.ab.length+1) := by
      simpa using cut.orderA
    have markA : cut.va.reverse.reverse[2*(j+1)]? = some q := by simpa using qa
    have zOff := source_corner_absent_from_peer P r (by decide) (by decide) orderC orderA
      different.symm source.stopC source.stopA pos armC armA zc markA z0
    have riseA := guarded_source_gate_rise P r cut.binary cut.loads proper r0 (by decide) (by decide)
      cut.walkA cut.walkB cut.walkC cut.simpleA cut.orderA pos prevA a
      (qA ▸ arm_height P r armA) (qA ▸ qOff) (gate (show j+2 ≤ floor by exact within)) (fun _ h => h.1)
    have revGate (e : Edge G) (mem : e ∈ cut.bt.reverse) :=
      gate (show j+2 ≤ floor by exact within) e (List.mem_reverse.mp mem)
    have riseC := guarded_source_gate_rise P r cut.binary revLoads proper r0 (by decide) (by decide)
      (cut.walkC.reverse P r) (cut.walkB.reverse P r) (cut.walkA.reverse P r) (by simpa using cut.simpleC)
      orderC pos prevC d (zC ▸ arm_height P r armC) (zC ▸ zOff) revGate (fun _ h => h.1)
    linarith [ih (by omega) prevA prevC]

/-- When one old source withdrawal crosses at a common layer, both
actual source ears there take the cut value. -/
theorem GuardedRelayResidual.common_source_ears_at_band
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {k : ℕ} (pos : 0 < k) (within : k ≤ min (level P r u) (level P r v))
    (moveA : SourceRhombusOnWalk P r (k-1) cut.va cut.ab)
    (moveC : SourceRhombusOnWalk P r (k-1) cut.vc.reverse cut.ca.reverse)
    {e : Edge G} (origin : e ∈ cut.ab ∨ e ∈ cut.ca)
    (old : selected P r e) (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (layerE : oldEdgeLayer P r e = k) :
    cut.F moveA.white = cut.bond.band ∧ cut.F moveC.white = cut.bond.band := by
  have equal := cut.source_whites_agree_through_first_floor P r part ac bc cc ra sq different
    source (by omega) moveA moveC
  have atBand {x : Fin n} (on : atVertex x e) : cut.F x = cut.bond.band :=
    on.elim (fun eq => eq ▸ (cut.bond.flat e cross).1) (fun eq => eq ▸ (cut.bond.flat e cross).2)
  rcases origin with left|right
  · obtain ⟨on,oldA,layerA⟩ := source_rhombus_old_layer P r (by decide) cut.walkA cut.orderA moveA
    have eq := source.onceA _ on oldA e left old (show oldEdgeLayer P r moveA.oldEdge = oldEdgeLayer P r e by
      change oldEdgeLayer P r moveA.oldEdge = k-1+1 at layerA
      omega)
    have value := atBand (eq ▸ moveA.atOld)
    exact ⟨value,equal.symm.trans value⟩
  · have orderC : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
        List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
    obtain ⟨on,oldC,layerC⟩ :=
      source_rhombus_old_layer P r (by decide) (cut.walkC.reverse P r) orderC moveC
    have eq := source.onceC _ (List.mem_reverse.mp on) oldC e right old
      (show oldEdgeLayer P r moveC.oldEdge = oldEdgeLayer P r e by
        change oldEdgeLayer P r moveC.oldEdge = k-1+1 at layerC
        omega)
    have value := atBand (eq ▸ moveC.atOld)
    exact ⟨equal.trans value,value⟩

#print axioms GuardedRelayResidual.source_whites_agree_through_first_floor
#print axioms GuardedRelayResidual.common_source_ears_at_band

end HeZhang.FacialMap.Sphere.Branch222
