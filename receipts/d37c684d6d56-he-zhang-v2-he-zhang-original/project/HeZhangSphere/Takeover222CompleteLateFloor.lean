import HeZhangSphere.RelayNight222MiddleBetween
import HeZhangSphere.Takeover222CompleteCloseMiddle
import HeZhangSphere.RelayNight222MiddleCharge

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private high_join edge_has_nonroot_face from HeZhangSphere.Takeover222CompleteHighProvenance
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private source_rhombus_old_layer from HeZhangSphere.Takeover222RelayBuildGate
open private relay_directed_cross relay_first_layer_pos from HeZhangSphere.Split222RelayBetween

open private source_rhombus_ear from HeZhangSphere.Split222RelayBelowInterior
open private relay_night_mixed_ended_ray from HeZhangSphere.RelayNight222Concavity
open private Branch222.RelayWalk.head_slot from HeZhangSphere.Branch222FractionalCutLowTrace
open private incident_pair_crossing from HeZhangSphere.Branch222RelayLowerLabels

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- At the late saddle floor, an old crossing of its source walk
is the withdrawal of the last original source rhombus. -/
theorem GuardedRelayResidual.late_floor_source_withdrawal
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut) (late : cut.bond.firstLayer = level P r v) :
    ∃ move : SourceRhombusOnWalk P r (cut.bond.firstLayer-1) cut.vc.reverse cut.ca.reverse,
      move.oldEdge ∈ cut.ca ∧ selected P r move.oldEdge ∧
      oldEdgeLayer P r move.oldEdge = cut.bond.firstLayer ∧
      ∀ e ∈ cut.ca, selected P r e → oldEdgeLayer P r e = cut.bond.firstLayer → e = move.oldEdge := by
  have pos := relay_first_layer_pos P r cut.bond
  obtain ⟨move⟩ := source.movesC (cut.bond.firstLayer-1) (by omega)
  have orderC : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
      List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
  obtain ⟨on,old,band⟩ := source_rhombus_old_layer P r (by decide) (cut.walkC.reverse P r) orderC move
  have member := List.mem_reverse.mp on
  have atK : oldEdgeLayer P r move.oldEdge = cut.bond.firstLayer := by omega
  exact ⟨move,member,old,atK,fun e eOn eOld eLayer =>
    source.onceC e eOn eOld _ member old (eLayer.trans atK.symm)⟩

/-- The actual late source has the root label at every ranked corner
strictly before its first possible old withdrawal. -/
theorem GuardedRelayResidual.late_source_prefix_root
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {i : ℕ} (low : i < 2*cut.bond.firstLayer)
    {g : Face G} (atG : cut.vc.reverse[i]? = some g) :
    cut.bond.shore g = cut.bond.shore r := by
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let back := cut.walkC.reverse P r
  have orderC : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
      List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
  have earlyRoot {i : ℕ} (lt : i < 2*k) {a : Face G}
      (atA : cut.vc.reverse[i]? = some a) : s a = s r := by
    induction i generalizing a with
    | zero =>
      have head := Branch222.RelayWalk.head_slot P r back
      exact congrArg s (Option.some.inj (atA.symm.trans head))
    | succ i ih =>
      have num := (List.getElem?_eq_some_iff.mp atA).1
      have len : cut.vc.reverse.length = cut.ca.reverse.length+1 := by
        simpa using congrArg List.length orderC
      have iBound : i < cut.ca.reverse.length := by omega
      let e := cut.ca.reverse[i]
      have edgeAt : cut.ca.reverse[i]? = some e := List.getElem?_eq_getElem iBound
      obtain ⟨b,d,bSlot,dSlot,edgeSides,tag⟩ := source_edge_slot P r (by decide) back orderC edgeAt
      have eq := Option.some.inj (atA.symm.trans dSlot)
      have prev := ih (by omega) bSlot
      suffices same : s b = s d by exact (congrArg s eq).trans (same.symm.trans prev)
      by_contra contrary
      have cross := (incident_pair_crossing edgeSides).mpr contrary
      rcases tag with ⟨new,_⟩ | ⟨old,_,layer⟩
      · have eIn : e ∈ cut.ca.reverse := List.mem_iff_getElem?.mpr ⟨i,edgeAt⟩
        exact new ((relay_crossing P cut.loads cut.bond.flat e cross).mpr (.inr (.inr (List.mem_reverse.mp eIn))))
      · have bound := cut.bond.first e cross old
        change oldEdgeLayer P r e = (i+1)/2 at layer
        omega
  exact earlyRoot low atG

/-- The last late source ear still meets the root shore on the
preceding ranked corner, even when its final old edge is a crossing. -/
theorem GuardedRelayResidual.late_floor_no_low_strict
    {A B C : List (List (Fin n))} (sq : r.val.length = 4)
    {u v w : Fin n} {p t : Face G} (first : MixedExit P r u p w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    {x : Fin n} (pure : Strict cut.bond.shore (!cut.bond.shore r) x) :
    cut.bond.firstLayer ≤ level P r x := by
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  by_contra! low
  have lower := (cut.bond.first_layer_matched_root_side P r).2.1 x pure
  have xLayer : level P r x = k-1 := by omega
  have white := (cut.bond.first_layer_strict_vertex_fan P r xLayer pure).1
  have clash : s r ≠ !s r := by cases s r <;> decide
  have xEar : x ∈ fullEars P r k := by
    have residue := height_mod P r (center x)
    simp [phase,white] at residue
    refine (mem_fullEars P r).mpr ⟨white,by unfold level at xLayer; omega,?_⟩
    intro g xg
    have gHigh : 6*k ≤ height P r (corner g) := Nat.le_of_not_gt (fun hg =>
      clash ((cut.bond.root_shore_below_first_layer P r hg).symm.trans (pure g xg)))
    have rad := height_of_radius P r xg
    simp [phase,white] at rad
    unfold level at xLayer
    omega
  have few : (fullEars P r k).card ≤ 1 := by
    have h := relay_night_middle_full_ears_le_one P r sq (relay_night_mixed_ended_ray P r first)
      (show level P r u ≤ k-1 by omega)
    rwa [show k-1+1 = k by omega] at h
  obtain ⟨move,_,old,band,_⟩ := cut.late_floor_source_withdrawal P r source late
  let back := cut.walkC.reverse P r
  have orderC : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
      List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
  obtain ⟨g,q,gSlot,qSlot,sidesEq,_⟩ :=
    source_edge_slot P r (by decide) back orderC move.oldSlot
  have finish : move.finish = q := Option.some.inj (move.finishSlot.symm.trans qSlot)
  have finOn : move.finish ∈ sides move.oldEdge := by simp [sidesEq,finish]
  have heightQ := selected_at_height P r old finOn
  change height P r (corner move.finish) = 6*oldEdgeLayer P r move.oldEdge at heightQ
  rw [band] at heightQ
  have pos := relay_first_layer_pos P r cut.bond
  have moveEar := source_rhombus_ear P r move (by omega)
  rw [show k-1+1 = k by omega] at moveEar
  have xWhite := Finset.card_le_one.mp few x xEar move.white moveEar
  have gRoot := cut.late_source_prefix_root P r (by omega) gSlot
  exact clash (gRoot.symm.trans (pure g (xWhite.symm ▸ endpoints_on_face move.atOld (by simp [sidesEq]))))

/-- After the early saddle has separated, an old crossing in the
component of the late saddle cannot come from the original early source. -/
theorem GuardedRelayResidual.late_mother_no_early_source
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (early : level P r u < cut.bond.firstLayer)
    (late : cut.bond.firstLayer ≤ level P r v)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z) :
    (∀ q, cut.bond.shore q = !cut.bond.shore r → ¬Via (fun z => H < height P r z) (corner q) (corner p)) ∧
    ∀ e : Edge G, (cut.bond.shore (left G e) ≠ cut.bond.shore (right G e)) →
      selected P r e → e ∉ cut.ab := by
  have ordered : height P r (center u) ≤ height P r (center v) := by
    have h := early.trans_le late
    unfold level at h
    omega
  obtain ⟨_,pt,pw,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second uv ordered past
  obtain ⟨z,kind,side⟩ := mother
  have off (q : Face G) (qn : cut.bond.shore q = !cut.bond.shore r)
      (toP : Via (fun z => H < height P r z) (corner q) (corner p)) : False := by
    have path := high_join (via_symm toP) (side q qn)
    rcases kind with rfl|rfl
    · exact pt path
    · exact pw path
  refine ⟨off,?_⟩
  intro e cross old eOn
  obtain ⟨q,qs,qn⟩ := edge_has_nonroot_face r cross
  have min := cut.bond.first e cross old
  exact off q qn (cut.walkA.selected_in_endpoint_component P r (by decide) cut.orderA eOn old
    (by omega : H < 6*oldEdgeLayer P r e) qs)

/-- At a long late saddle, every old first crossing other than the
actual centered withdrawal lies on one of two specified source slots. -/
theorem GuardedRelayResidual.long_late_floor_crossing_slot
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (early : level P r u < cut.bond.firstLayer)
    (late : cut.bond.firstLayer = level P r v) (long : level P r v < level P r w)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z)
    {e : Edge G} (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (old : selected P r e) (band : oldEdgeLayer P r e = cut.bond.firstLayer) :
    atVertex v e ∨ e ∈ cut.ca ∨
      (e ∈ cut.bt ∧ innerU cut.bond.firstLayer = some e ∧ StrandTraceEdge P r 0 (center w) e) := by
  by_cases onV : atVertex v e
  · exact .inl onV
  obtain ⟨apart,noEarly⟩ := cut.late_mother_no_early_source P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second early late.le past near mother
  rcases ((relay_crossing P cut.loads cut.bond.flat e cross).mp old).resolve_left (noEarly e cross old) with on|on
  · obtain ⟨q,qs,qn⟩ := edge_has_nonroot_face r cross
    have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
    exact .inr (.inr ⟨on,(record e on).earlier_shared_slot P r second unique early (.inr ⟨late,long⟩)
      near old band qs (apart q qn) (fun _ => onV)⟩)
  · exact .inr (.inl on)

#print axioms GuardedRelayResidual.late_floor_source_withdrawal
#print axioms GuardedRelayResidual.late_source_prefix_root
#print axioms GuardedRelayResidual.late_floor_no_low_strict
#print axioms GuardedRelayResidual.late_mother_no_early_source
#print axioms GuardedRelayResidual.long_late_floor_crossing_slot

end HeZhang.FacialMap.Sphere.Branch222
