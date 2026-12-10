import HeZhangSphere.RelayNight222MiddleEntry
import HeZhangSphere.Takeover222CompleteHighProvenance
import HeZhangSphere.Branch222RelayLowerEars
import HeZhangSphere.RelayNight222MiddleBetween
import HeZhangSphere.Takeover222CompleteBlackTerminal
import HeZhangSphere.RelayNight222MiddleUnequal

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Branch600 Branch330
open private selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance
open private relay_walk_one_crossing from HeZhangSphere.RelayNight222MiddleBetween
open private ranked_root_corner_absent from HeZhangSphere.RelayNight222MiddleUnequal
open private terminal_white_at_source_finish from HeZhangSphere.RelayNight222MiddleSpan
open private load_edge_at_black_white from HeZhangSphere.Takeover222CompleteBlackTerminal
open private white_neighbor_value from HeZhangSphere.Branch222FractionalCutTipValue
open private incident_pair_crossing source_prefix_root from HeZhangSphere.Branch222RelayLowerLabels

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- On the first saddle ring, if each saddle on the ring is white,
only the two actual outer source withdrawals can cross at that level. -/
theorem GuardedRelayResidual.white_first_floor_source_pair
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (atFloor : cut.bond.firstLayer = min (level P r u) (level P r v))
    (whiteU : level P r u = cut.bond.firstLayer → P.part u = true)
    (whiteV : level P r v = cut.bond.firstLayer → P.part v = true) :
    ∃ a ∈ cut.ab, ∃ d ∈ cut.ca, a ≠ d ∧
      cut.bond.shore (tail P a) = cut.bond.shore (head P d) ∧
      cut.bond.shore (tail P d) = cut.bond.shore (head P a) ∧
      ∀ e : Edge G, (cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧
        selected P r e ∧ oldEdgeLayer P r e = cut.bond.firstLayer) ↔ e = a ∨ e = d := by
  let k := cut.bond.firstLayer
  have high (e : Edge G) (on : e ∈ cut.bt) (old : selected P r e) :
      k+1 ≤ oldEdgeLayer P r e := by
    rcases cut.gate e on with centered|⟨g,gs,ht⟩
    · by_contra! le
      rcases centered.2 with uOn|vOn
      · obtain ⟨_,third,_⟩ := mixed_centered_old_third P r first.port uOn old
        have eq := selected_layer_at_black P r old uOn third.black
        have floor : k ≤ level P r u := atFloor.trans_le (min_le_left _ _)
        exact Bool.noConfusion ((whiteU (by omega)).symm.trans third.black)
      · obtain ⟨_,third,_⟩ := mixed_centered_old_third P r second.port vOn old
        have eq := selected_layer_at_black P r old vOn third.black
        have floor : k ≤ level P r v := atFloor.trans_le (min_le_right _ _)
        exact Bool.noConfusion ((whiteV (by omega)).symm.trans third.black)
    · have h := selected_at_height P r old gs
      change height P r (corner g) = 6*oldEdgeLayer P r e at h
      change k = min (level P r u) (level P r v) at atFloor
      omega
  obtain ⟨e,et,eh,old,layer,_⟩ := cut.bond.firstCrossings true
  have cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) := by
    have directed : cut.bond.shore (tail P e) ≠ cut.bond.shore (head P e) := by simp [et,eh]
    cases col : P.part (src G e) <;> simpa [tail,head,col,ne_comm] using directed
  exact relay_bond_low_layer_pair P r cut.loads cut.bond.flat
    (cut.walkA.ordered_one_removal P r cut.orderA)
    (by
      have orderC : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
          List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
      simpa [OneRemovalPerLayer] using (cut.walkC.reverse P r).ordered_one_removal P r orderC)
    high (Nat.lt_succ_self _) cross old layer

private theorem first_white_arm_at_floor {v base : Fin n} {seed : Face G} {vs : List (Face G)}
    {es : List (Edge G)} {k : ℕ} (low : k ≤ level P r v)
    (trace : ∀ j < level P r v, ∃ q b, vs[2*j]? = some q ∧ Arm P r base j q b)
    (active : RelayNight222SourcePortOnWalk P r base v seed vs es)
    (color : level P r v = k → P.part v = true) :
    ∃ g b, vs[2*k]? = some g ∧ Arm P r base k g b := by
  rcases low.lt_or_eq with less|same
  · exact trace k less
  · obtain ⟨g,_,_,_,_,_,atG,white⟩ := active
    obtain ⟨b,_,arm,_,_⟩ := white (color same.symm)
    rw [←same] at atG arm
    exact ⟨g,b,atG,arm⟩

/-- If all saddles on the first ring are white, the actual two
source ears already exhaust the possible strict vertices below it. -/
theorem GuardedRelayResidual.white_first_floor_no_strict_low
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (sq : r.val.length = 4)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    (atFloor : cut.bond.firstLayer = min (level P r u) (level P r v))
    (whiteU : level P r u = cut.bond.firstLayer → P.part u = true)
    (whiteV : level P r v = cut.bond.firstLayer → P.part v = true) :
    ∀ x, Strict cut.bond.shore (!cut.bond.shore r) x → cut.bond.firstLayer ≤ level P r x := by
  let k := cut.bond.firstLayer
  have positive : 0 < k := by
    obtain ⟨e,_,_,old,band,_⟩ := cut.bond.firstCrossings true
    unfold oldEdgeLayer at band
    unfold selected at old
    omega
  have ku : k ≤ level P r u := atFloor.trans_le (min_le_left _ _)
  have kv : k ≤ level P r v := atFloor.trans_le (min_le_right _ _)
  obtain ⟨a⟩ := source.movesA (k-1) (by omega)
  obtain ⟨d⟩ := source.movesC (k-1) (by omega)
  obtain ⟨_,_,_,_,sourceA,sourceC,_⟩ := source.ports
  obtain ⟨g,b,atG,armA⟩ := first_white_arm_at_floor P r ku source.traceA sourceA whiteU
  obtain ⟨q,y,atQ,armC⟩ := first_white_arm_at_floor P r kv source.traceC sourceC whiteV
  have index : 2*(k-1)+2 = 2*k := by omega
  have finishA := a.finishSlot
  have finishC := d.finishSlot
  rw [index] at finishA finishC
  have aG := Option.some.inj (finishA.symm.trans atG)
  have dQ := Option.some.inj (finishC.symm.trans atQ)
  have distinct : a.finish ≠ d.finish := by
    rw [aG,dQ]
    exact distinct_stopped_source_corners P r different source.stopA source.stopC positive armA armC
  let bond : RelayBond P r A B C cut.F cut.ab cut.bt cut.ca (k+1) :=
    { cut.bond with
      lowPair := fun _ => cut.white_first_floor_source_pair P r first second atFloor whiteU whiteV }
  have orderC : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
      List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
  exact mixed_lower_pure_at_or_above_first P r (classColor_proper part ac bc cc)
    cut.walkA (cut.walkC.reverse P r) cut.orderA orderC source.onceA source.onceC sq bond
    (Nat.lt_succ_self _) (fun _ h => cut.bond.root_shore_below_first_layer P r h) a d distinct

/-- When the white first-floor bond is bounded, each outer source
crosses once, so both of its actual integer caps lie opposite the root. -/
theorem GuardedRelayResidual.white_first_bounded_outer_peaks
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (atFloor : cut.bond.firstLayer = min (level P r u) (level P r v))
    (whiteU : level P r u = cut.bond.firstLayer → P.part u = true)
    (whiteV : level P r v = cut.bond.firstLayer → P.part v = true)
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) :
    cut.bond.shore p = !cut.bond.shore r ∧ cut.bond.shore t = !cut.bond.shore r := by
  let s := cut.bond.shore
  obtain ⟨a,aOn,d,dOn,_,_,_,pair⟩ :=
    cut.white_first_floor_source_pair P r first second atFloor whiteU whiteV
  obtain ⟨aCross,aOld,aBand⟩ := (pair a).mpr (.inl rfl)
  obtain ⟨dCross,dOld,dBand⟩ := (pair d).mpr (.inr rfl)
  have firstRing {e : Edge G} (old : selected P r e) (hit : s (left G e) ≠ s (right G e)) :
      oldEdgeLayer P r e = cut.bond.firstLayer := by
    have lo := cut.bond.first e hit old
    have hi := bounded e hit
    unfold oldEdgeLayer at *
    omega
  have ordC : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
      List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
  have onceC : OneRemovalPerLayer P r cut.ca := by
    simpa [OneRemovalPerLayer] using (cut.walkC.reverse P r).ordered_one_removal P r ordC
  have aNe := relay_walk_one_crossing P r cut.walkA
    (cut.walkA.edge_nodup P r _ 0 1 cut.simpleA) s aOn aCross (fun e on hit => by
      have old := (relay_crossing P cut.loads cut.bond.flat e hit).mpr (.inl on)
      exact (cut.walkA.ordered_one_removal P r cut.orderA) e on old a aOn aOld
        ((firstRing old hit).trans aBand.symm))
  have dNe := relay_walk_one_crossing P r cut.walkC
    (cut.walkC.edge_nodup P r _ 2 0 cut.simpleC) s dOn dCross (fun e on hit => by
      have old := (relay_crossing P cut.loads cut.bond.flat e hit).mpr (.inr (.inr on))
      exact onceC e on old d dOn dOld ((firstRing old hit).trans dBand.symm))
  have flip : ∀ a b : Bool, a ≠ b → a = !b := by decide
  exact ⟨flip _ _ aNe.symm,flip _ _ dNe⟩

/-- At a white first saddle, the fan black vertex incident with the
actual source addition lies at least one unit above the bond value. -/
theorem GuardedRelayResidual.white_first_source_port_value
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A) (sq : r.val.length = 4)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v)
    (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    (atFloor : cut.bond.firstLayer = min (level P r u) (level P r v))
    (firstAt : cut.bond.firstLayer = level P r u) (white : P.part u = true)
    {e : Edge G} (origin : e ∈ cut.ab ∨ e ∈ cut.ca) (old : selected P r e)
    (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (layer : oldEdgeLayer P r e = cut.bond.firstLayer) :
    cut.bond.band ≤ cut.F u ∧ ∃ q s : Face G, ∃ b : Fin n, ∃ d : Edge G,
      TwoThirds P r q b u s ∧ d ∈ cut.ab ∧ ¬selected P r d ∧ atVertex b d ∧
      q ∈ sides d ∧ cut.bond.band+1 ≤ cut.F b := by
  let k := cut.bond.firstLayer
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have root0 : c r = 0 := by simp [c,classColor,ra]
  have positive : 0 < k := by
    obtain ⟨e,_,_,old,band,_⟩ := cut.bond.firstCrossings true
    unfold oldEdgeLayer at band
    unfold selected at old
    omega
  have kv : k ≤ level P r v := atFloor.trans_le (min_le_right _ _)
  obtain ⟨_,_,_,_,sourceA,sourceC,_⟩ := source.ports
  obtain ⟨q,d,dOn,ends,new,qHeight,qAt,whiteData⟩ := sourceA
  obtain ⟨b,s,arm,two,atB⟩ := whiteData white
  have qSlot := qAt
  have qArm := arm
  rw [←firstAt] at qSlot qArm
  obtain ⟨move⟩ := source.movesA (k-1) (by omega)
  obtain ⟨other⟩ := source.movesC (k-1) (by omega)
  have finish := move.finishSlot
  rw [show 2*(k-1)+2 = 2*k by omega] at finish
  have eq := Option.some.inj (finish.symm.trans qSlot)
  have q0 : c q = 0 := (fan_root_color P r c proper two.fan).trans root0
  have peer : ∃ z, cut.vc.reverse[2*k]? = some z ∧ q ≠ z := by
    have distinct {z : Face G} {y : Fin n} (zArm : Arm P r source.baseC k z y) : q ≠ z :=
      distinct_stopped_source_corners P r different source.stopA source.stopC positive qArm zArm
    rcases kv.lt_or_eq with high|same
    · obtain ⟨z,y,zSlot,zArm⟩ := source.traceC k high
      exact ⟨z,zSlot,distinct zArm⟩
    · cases color : P.part v
      · cases second.port with
        | @third v w t g L i a j ia ij aj third _ _ _ _ =>
          refine ⟨L.face i,by simpa only [←same] using source.terminalC (L.face i) third,?_⟩
          intro eq
          obtain ⟨_,_,_,_,_,_,_,_,_,_,noFan⟩ := third_terminal P r third
          exact noFan _ (eq ▸ two.fan)
        | twoThirds twoV _ _ _ _ _ _ _ =>
          have vWhite := P.cross _ _ twoV.across
          simp [twoV.fan.1,color] at vWhite
      · obtain ⟨z,_,_,_,_,_,zSlot,whiteV⟩ := sourceC
        obtain ⟨y,_,zArm,_,_⟩ := whiteV color
        rw [←same] at zSlot zArm
        exact ⟨z,zSlot,distinct zArm⟩
  obtain ⟨z,zSlot,distinct⟩ := peer
  have orderC : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) := by
    simpa using cut.orderC
  have off : q ∉ cut.vc := by
    intro here
    exact ranked_root_corner_absent P r (by decide) q0 (qHeight.trans (congrArg (fun j => 6*j) firstAt.symm))
      orderC zSlot distinct (List.mem_reverse.mpr here)
  have whiteValue := (cut.common_source_ears_at_band P r part ac bc cc ra sq different source positive atFloor.le
    move other origin old cross layer).1
  obtain ⟨x,adj,atX,_⟩ := edge_at P r atB
  have xWhite : P.part x = true := by simp [P.cross _ _ adj,two.fan.1]
  have qSide : q ∈ sides d := by simp [ends]
  have xOn : x ∈ move.finish.val := eq.symm ▸ endpoints_on_face atX qSide
  have minimum := terminal_white_at_source_finish P r cut.binary cut.loads (by decide) (by decide)
    cut.walkA cut.walkB cut.walkC cut.simpleA cut.orderA move
    (eq.symm ▸ q0) (eq.symm ▸ off) (cut.unit _) xOn
  have live := cut.added_edge_load_one P r new (.inl dOn)
  have diff := load_edge_at_black_white P (F := cut.F) atB atX two.fan.1 xWhite
  have blackValue : cut.bond.band+1 ≤ cut.F b := by linarith
  have limit := (white_neighbor_value P cut.binary white (G.symmetric _ _ two.across)).2
  exact ⟨by linarith, q,s,b,d,two,dOn,new,atB,qSide,blackValue⟩

/-- The same first-ring conclusion for a white saddle on the second
source uses the actual reverse traversal of all three recorded walks. -/
theorem GuardedRelayResidual.white_second_source_port_value_at_first_floor
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A) (sq : r.val.length = 4)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v)
    (first : MixedExit P r u p w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    (atFloor : cut.bond.firstLayer = min (level P r u) (level P r v))
    (secondAt : cut.bond.firstLayer = level P r v) (white : P.part v = true)
    {e : Edge G} (origin : e ∈ cut.ab ∨ e ∈ cut.ca) (old : selected P r e)
    (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (layer : oldEdgeLayer P r e = cut.bond.firstLayer) :
    cut.bond.band ≤ cut.F v ∧ ∃ q s : Face G, ∃ b : Fin n, ∃ d : Edge G,
      TwoThirds P r q b v s ∧ d ∈ cut.ca ∧ ¬selected P r d ∧ atVertex b d ∧
      q ∈ sides d ∧ cut.bond.band+1 ≤ cut.F b := by
  let k := cut.bond.firstLayer
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have root0 : c r = 0 := by simp [c,classColor,ra]
  have positive : 0 < k := by
    unfold oldEdgeLayer at layer
    unfold selected at old
    omega
  have ku : k ≤ level P r u := atFloor.trans_le (min_le_left _ _)
  obtain ⟨_,_,_,_,sourceA,sourceC,_⟩ := source.ports
  obtain ⟨q,d,dOn,ends,new,qHeight,qAt,whiteData⟩ := sourceC
  obtain ⟨b,s,arm,two,atB⟩ := whiteData white
  have qSlot := qAt
  have qArm := arm
  rw [←secondAt] at qSlot qArm
  obtain ⟨move⟩ := source.movesC (k-1) (by omega)
  obtain ⟨other⟩ := source.movesA (k-1) (by omega)
  have finish := move.finishSlot
  rw [show 2*(k-1)+2 = 2*k by omega] at finish
  have eq := Option.some.inj (finish.symm.trans qSlot)
  have q0 : c q = 0 := (fan_root_color P r c proper two.fan).trans root0
  have peer : ∃ z, cut.va[2*k]? = some z ∧ q ≠ z := by
    have distinct {z : Face G} {y : Fin n} (zArm : Arm P r source.baseA k z y) : q ≠ z :=
      distinct_stopped_source_corners P r different.symm source.stopC source.stopA positive qArm zArm
    rcases ku.lt_or_eq with high|same
    · obtain ⟨z,y,zSlot,zArm⟩ := source.traceA k high
      exact ⟨z,zSlot,distinct zArm⟩
    · cases color : P.part u
      · cases first.port with
        | @third u w p g L i a j ia ij aj third _ _ _ _ =>
          refine ⟨L.face i,by simpa only [←same] using source.terminalA (L.face i) third,?_⟩
          intro eq
          obtain ⟨_,_,_,_,_,_,_,_,_,_,noFan⟩ := third_terminal P r third
          exact noFan _ (eq ▸ two.fan)
        | twoThirds twoU _ _ _ _ _ _ _ =>
          have uWhite := P.cross _ _ twoU.across
          simp [twoU.fan.1,color] at uWhite
      · obtain ⟨z,_,_,_,_,_,zSlot,whiteU⟩ := sourceA
        obtain ⟨y,_,zArm,_,_⟩ := whiteU color
        rw [←same] at zSlot zArm
        exact ⟨z,zSlot,distinct zArm⟩
  obtain ⟨z,zSlot,distinct⟩ := peer
  have off : q ∉ cut.va.reverse := by
    intro here
    exact ranked_root_corner_absent P r (by decide) q0 (qHeight.trans (congrArg (fun j => 6*j) secondAt.symm))
      cut.orderA zSlot distinct (List.mem_reverse.mp here)
  have whiteValue := (cut.common_source_ears_at_band P r part ac bc cc ra sq different source positive atFloor.le
    other move origin old cross layer).2
  obtain ⟨x,adj,atX,_⟩ := edge_at P r atB
  have xWhite : P.part x = true := by simp [P.cross _ _ adj,two.fan.1]
  have qSide : q ∈ sides d := by simp [ends]
  have xOn : x ∈ move.finish.val := eq.symm ▸ endpoints_on_face atX qSide
  have loads (f : Edge G) : load P cut.F f = load P (initial P r) f +
      toggle P r cut.ca.reverse f + toggle P r cut.bt.reverse f + toggle P r cut.ab.reverse f := by
    simpa [toggle,List.mem_reverse] using (cut.loads f).trans
      (by ring : _ = load P (initial P r) f + toggle P r cut.ca f + toggle P r cut.bt f + toggle P r cut.ab f)
  have orderC : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) := by
    simpa using cut.orderC
  have minimum := terminal_white_at_source_finish P r cut.binary loads (by decide) (by decide)
    (cut.walkC.reverse P r) (cut.walkB.reverse P r) (cut.walkA.reverse P r)
    (by simpa using cut.simpleC) orderC move (eq.symm ▸ q0) (eq.symm ▸ off) (cut.unit _) xOn
  have dMember := List.mem_reverse.mp dOn
  have live := cut.added_edge_load_one P r new (.inr (.inr dMember))
  have diff := load_edge_at_black_white P (F := cut.F) atB atX two.fan.1 xWhite
  have blackValue : cut.bond.band+1 ≤ cut.F b := by linarith
  have limit := (white_neighbor_value P cut.binary white (G.symmetric _ _ two.across)).2
  exact ⟨by linarith,q,s,b,d,two,dMember,new,atB,qSide,blackValue⟩

private theorem GuardedRelayResidual.first_source_old_index
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {e : Edge G} (on : e ∈ cut.ab) (old : selected P r e)
    {j : ℕ} (layer : oldEdgeLayer P r e = j) :
    0 < j ∧ ∃ a b, cut.va[2*j-1]? = some a ∧ cut.va[2*j]? = some b ∧ sides e = {a,b} := by
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp on
  obtain ⟨a,b,atA,atB,side,kind⟩ := source_edge_slot P r (by decide) cut.walkA cut.orderA atI
  obtain ⟨_,odd,idx⟩ := kind.resolve_left (fun new => new.1 old)
  change oldEdgeLayer P r e = (i+1)/2 at idx
  have key : i = 2*j-1 ∧ i+1 = 2*j ∧ 0 < j := by omega
  exact ⟨key.2.2,a,b,key.1 ▸ atA,key.2.1 ▸ atB,side⟩

/-- The seed reached by an actual first-floor outer source crossing
lies opposite the root. -/
theorem GuardedRelayResidual.first_source_crossing_seed
    {A B C : List (List (Fin n))} {u v w base : Fin n} {p t h : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (entry : RelayNight222SourcePortOnWalk P r base u h cut.va cut.ab)
    (firstAt : cut.bond.firstLayer = level P r u)
    {d : Edge G} (on : d ∈ cut.ab) (old : selected P r d)
    (layer : oldEdgeLayer P r d = cut.bond.firstLayer)
    (cross : cut.bond.shore (left G d) ≠ cut.bond.shore (right G d)) :
    cut.bond.shore h = !cut.bond.shore r := by
  obtain ⟨q,e,eOn,side,new,_,atQ,_⟩ := entry
  obtain ⟨pos,a,b,atA,atB,dSides⟩ := cut.first_source_old_index P r on old (layer.trans firstAt)
  have rootA := source_prefix_root P r cut.walkA cut.orderA cut.loads cut.bond.flat cut.bond.first
    (by omega) atA
  have qEq := Option.some.inj (atB.symm.trans atQ)
  have opposite := (incident_pair_crossing dSides).mp cross
  rw [rootA,qEq] at opposite
  have same : cut.bond.shore q = cut.bond.shore h := by
    by_contra diff
    exact new ((relay_crossing P cut.loads cut.bond.flat e ((incident_pair_crossing side).mpr diff)).mpr
      (.inl eOn))
  exact same.symm.trans ((by decide : ∀ a b : Bool, a ≠ b → b = !a) _ _ opposite)

/-- A successor-level source withdrawal is incident with the same seed
used by the actual first saddle port. -/
theorem GuardedRelayResidual.first_source_successor_on_seed
    {A B C : List (List (Fin n))} {u v w base : Fin n} {p t h : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (entry : RelayNight222SourcePortOnWalk P r base u h cut.va cut.ab)
    (hColor : classColor A B h = 1)
    {d : Edge G} (on : d ∈ cut.ab) (old : selected P r d)
    (layer : oldEdgeLayer P r d = level P r u+1) : h ∈ sides d := by
  let c := classColor (G := G) A B
  obtain ⟨q,e,eOn,eSide,eNew,_,qAt,_⟩ := entry
  obtain ⟨_,a,_,aAt,_,dSide⟩ := cut.first_source_old_index P r on old layer
  obtain ⟨i,eAt⟩ := List.mem_iff_getElem?.mp eOn
  obtain ⟨q0,q1,pos0,pos1,pair,step⟩ := cut.walkA.edge_slot P r eAt
  obtain ⟨col0,_,_⟩ := step.resolve_right (fun old => eNew old.2.2)
  have q0Eq : q0 = q := by
    have has : q0 ∈ sides e := by simp [pair]
    rw [eSide,Finset.mem_insert,Finset.mem_singleton] at has
    exact has.resolve_right (fun eq => (by decide : (0 : ZMod 3) ≠ 1)
      (col0.symm.trans ((congrArg c eq).trans hColor)))
  have q1Eq : q1 = h := by
    have atH : h ∈ sides e := by simp [eSide]
    rw [pair,Finset.mem_insert,Finset.mem_singleton] at atH
    exact (atH.resolve_left (fun eq => (by decide : (0 : ZMod 3) ≠ 1)
      (col0.symm.trans ((congrArg c eq).symm.trans hColor)))).symm
  have sameIndex : i = 2*level P r u := by
    obtain ⟨il,atI⟩ := List.getElem?_eq_some_iff.mp (q0Eq ▸ pos0)
    obtain ⟨kl,atK⟩ := List.getElem?_eq_some_iff.mp qAt
    exact cut.simpleA.getElem_inj_iff.mp (atI.trans atK.symm)
  have aEq : a = h := by
    rw [sameIndex,q1Eq] at pos1
    rw [show 2*(level P r u+1)-1 = 2*level P r u+1 by omega] at aAt
    exact Option.some.inj (aAt.symm.trans pos1)
  simp [dSide,aEq]

#print axioms GuardedRelayResidual.white_first_floor_source_pair
#print axioms GuardedRelayResidual.white_first_floor_no_strict_low
#print axioms GuardedRelayResidual.white_first_bounded_outer_peaks
#print axioms GuardedRelayResidual.white_first_source_port_value
#print axioms GuardedRelayResidual.white_second_source_port_value_at_first_floor
#print axioms GuardedRelayResidual.first_source_crossing_seed
#print axioms GuardedRelayResidual.first_source_successor_on_seed

end HeZhang.FacialMap.Sphere.Branch222
