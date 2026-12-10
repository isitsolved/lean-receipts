import HeZhangSphere.Takeover222CompleteEarlyWhiteAnchors

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private late_white_plan_corner_eq from HeZhangSphere.Takeover222CompleteLateWhiteInner
open private late_white_seed_white_touches_wedge from HeZhangSphere.Takeover222CompleteLateWhiteDefectRim
open private white_late_high_face_flanks wedge_is_regular from HeZhangSphere.Takeover222CompleteLateWhiteRim
open private edge_at_dart_source_eq edge_at_dart_target_eq load_edge_at_black_white
  from HeZhangSphere.Takeover222CompleteBlackTerminal
open private two_thirds_higher from HeZhangSphere.Branch222FractionalCutTrace
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private ordered_member_above from HeZhangSphere.RelayNight222MiddleBetween
open private source_rhombus_ear from HeZhangSphere.Split222RelayBelowInterior
open private relay_rank_at_slot from HeZhangSphere.Branch222FractionalCutGate

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The first common and exterior corners of the white early saddle,
with the source departure and the middle strand's actual slots. -/
theorem GuardedRelayResidual.early_white_inner_plan
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut) (white : P.part u = true)
    {slot : ℕ → Option (Edge G)} (inner : RelayNight222InnerSeed P r u w slot)
    (early : level P r u < level P r v) :
    ∃ (q a g h : Face G) (b : Fin n), TwoThirds P r q b u a ∧
      u ∈ g.val ∧ height P r (corner g) = 6*(level P r u+1) ∧ classColor A B g = 2 ∧
      StrandSlots P r g (center w) slot ∧
      u ∈ h.val ∧ b ∈ h.val ∧ b ∈ g.val ∧ g ≠ h ∧
      height P r (corner h) = 6*(level P r u+1) ∧ Strand P r h (corner p) ∧
      RelayNight222SourcePortOnWalk P r source.baseA u h cut.va cut.ab := by
  let c := classColor (G := G) A B
  let K := 6*level P r u+4
  have proper := classColor_proper part ac bc cc
  have r0 : c r = 0 := by simp [c,classColor,ra]
  have p1 : c p = 1 := (main_class_B_iff part).mpr pb
  have order : height P r (center u) ≤ height P r (center v) := by unfold level at early; omega
  have past : height P r (center u) ≤ K := by
    have mod := height_mod P r (center u)
    simp [phase,white] at mod
    dsimp [K]; unfold level; omega
  obtain ⟨_,_,pw,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc first second uv order past
  obtain ⟨h,_,seed,_,entry,_,_⟩ := source.ports
  cases seed with
  | third _ _ _ _ third _ _ _ _ => simp [third.black] at white
  | @twoThirds b u w q a h g p two hg bh uh bg ug out inside =>
    obtain ⟨_,k,_,_,uHeight⟩ := two_thirds_trace P r two
    have uk : level P r u = k := by unfold level; omega
    have heightOf {d : Face G} (bd : b ∈ d.val) (ud : u ∈ d.val) :
        height P r (corner d) = 6*(level P r u+1) := by
      have rise := (two_thirds_higher P r two bd ud).1
      omega
    have hi := heightOf bh uh
    have gi := heightOf bg ug
    have h1 : c h = 1 := (out.endpoint P r c proper).1.symm.trans p1
    have q0 : c q = 0 := (fan_root_color P r c proper two.fan).trans r0
    have gq : g ≠ q := fun eq => two.outside (eq ▸ ug)
    have g0 : c g ≠ 0 := fun eq => gq (around_distinct G c proper bg two.fan.2.1 (eq.trans q0.symm))
    have g1 : c g ≠ 1 := fun eq => hg (around_distinct G c proper bh bg (h1.trans eq.symm))
    have g2 : c g = 2 := (by decide : ∀ x : ZMod 3, x ≠ 0 → x ≠ 1 → x = 2) _ g0 g1
    obtain ⟨f,fh,uf,plan⟩ := inner white
    have eq := late_white_plan_corner_eq P r two ug uh out inside gi hi pw uf (plan.route P r) fh
    exact ⟨q,a,g,h,b,two,ug,gi,g2,eq ▸ plan,uh,bh,bg,hg.symm,hi,out,entry⟩

private theorem early_white_seed_middle_addition
    {u v w b x : Fin n} {p t q a g : Face G}
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (two : TwoThirds P r q b u a) (peak : CenterPeak P r w)
    (early : level P r u < level P r v) (gHeight : height P r (corner g) = 6*(level P r u+1))
    (regular : arity P r g = 1) (wedge : HighWedge P r g x) (ug : u ∈ g.val)
    {e : Edge G} (new : ¬selected P r e) (gs : g ∈ sides e)
    (record : RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e) :
    atVertex u e := by
  have white : P.part u = true := by simp [P.cross _ _ two.across,two.fan.1]
  have flank := white_late_high_face_flanks P r two rfl ug gHeight
  have noHiWhite {y : Fin n} (yg : y ∈ g.val) (whiteY : P.part y = true) : level P r y ≤ level P r u := by
    apply Nat.le_of_not_gt
    intro bad
    have hi : height P r (corner g) < height P r (center y) := by
      have mod := height_mod P r (center y)
      simp [phase,whiteY] at mod
      unfold level at gHeight bad
      omega
    have hit := (high_mem P r).mpr ⟨yg,whiteY,hi⟩
    rw [regular_high_wedge_no_high_white P r regular wedge] at hit
    exact List.not_mem_nil hit
  rcases record.2 with ⟨_,earlyPort|outer|inner⟩ | ⟨_,latePort|outer|inner⟩ | bridge
  · cases earlyPort with
    | third _ _ _ _ _ black _ _ _ _ _ => simp [white] at black
    | twoThirds _ _ atU _ _ _ _ _ _ _ => exact atU
    | selectedAtBase _ _ old _ => exact (new old).elim
  · exact outer.addition_at_narrow_wedge P r regular wedge ug white flank new gs
  · exact inner.addition_at_narrow_wedge P r regular wedge ug white flank new gs
  · cases latePort with
    | third _ _ atY _ _ _ whiteY lev _ _ _ =>
      have low := noHiWhite (endpoints_on_face atY gs) whiteY
      omega
    | twoThirds sideEq _ _ _ _ _ _ _ h1 h2 =>
      rw [sideEq,Finset.mem_insert,Finset.mem_singleton] at gs
      rcases gs with rfl|rfl <;> omega
    | selectedAtBase _ _ old _ => exact (new old).elim
  · exact outer.addition_at_narrow_wedge P r regular wedge ug white flank new gs
  · exact inner.addition_at_narrow_wedge P r regular wedge ug white flank new gs
  · have wOn := bridge.2 new
    have wg := endpoints_on_face wOn gs
    have above := peak.1 g wg
    cases color : P.part w
    · obtain ⟨z,wz,_,sel⟩ := edge_at P r wOn
      have lower := peak.2 z wz
      have gap := centroid_gap r wz color
      have wm := height_mod P r (center w)
      have zm := height_mod P r (center z)
      have zw : P.part z = true := by simp [P.cross _ _ wz,color]
      simp [phase,color,zw] at wm zm
      exact (new (sel.mpr (by unfold level; omega))).elim
    · have hit := (high_mem P r).mpr ⟨wg,color,above⟩
      rw [regular_high_wedge_no_high_white P r regular wedge] at hit
      exact (List.not_mem_nil hit).elim

/-- If the later source meets the early common seed, its actual next
ear raises the high wedge. If it does not meet the seed, the early
saddle white supplies the same strict lower bound. -/
theorem GuardedRelayResidual.early_white_inner_black_above_band
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w b : Fin n} {p t q a g : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (two : TwoThirds P r q b u a)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (atFloor : cut.bond.firstLayer = level P r u) (early : level P r u < level P r v)
    {e : Edge G} (fromSource : e ∈ cut.ab ∨ e ∈ cut.ca) (old : selected P r e)
    (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (layer : oldEdgeLayer P r e = cut.bond.firstLayer)
    (gHeight : height P r (corner g) = 6*(level P r u+1)) (ug : u ∈ g.val)
    (gColor : classColor A B g = 2) (route : Strand P r g (center w))
    {x : Fin n} (wedge : HighWedge P r g x) : cut.bond.band < cut.F x := by
  classical
  let c := classColor (G := G) A B
  let k := cut.bond.firstLayer
  let H := 6*level P r u+4
  have white : P.part u = true := by simp [P.cross _ _ two.across,two.fan.1]
  have gReg := wedge_is_regular P r none (g := g) (fun eq => by rw [eq,root_height] at gHeight; omega) wedge
  have atMin := atFloor.trans (min_eq_left early.le).symm
  have uValue := (cut.white_first_source_port_value P r part ac bc cc ra sq uv second source
    atMin atFloor white fromSource old cross layer).1
  by_cases member : g ∈ cut.vc.reverse
  · obtain ⟨next⟩ := source.movesC k (by omega)
    have rise := cut.unequal_first_next_late_white_rises P r part ac bc cc qa qb qc ra sq none uv pb tc
      first second source record atFloor early fromSource old cross layer next
    let back := cut.walkC.reverse P r
    have ord : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) := by
      simpa using cut.orderC
    obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp member
    have rank := relay_rank_at_slot P r ord atI
    have iEq : i = 2*k+1 := by
      change relayRank P r c 2 g = _ at rank
      have g2 : c g = 2 := gColor
      simp [relayRank,g2,gHeight] at rank
      omega
    obtain ⟨f,j,atF,_,edgeSides,_⟩ := source_edge_slot P r (by decide) back ord next.oldSlot
    have fEq : f = g := Option.some.inj (atF.symm.trans (iEq ▸ atI))
    have inG : g ∈ sides next.oldEdge := by simp [edgeSides,fEq]
    have yG := endpoints_on_face next.atOld inG
    have yWhite := next.arrival.wedge.2.1
    have yOff : next.white ≠ u := by
      intro eq
      obtain ⟨qC,_,qSlot,arm⟩ := source.traceC k (by omega)
      have qEq := Option.some.inj (next.startSlot.symm.trans qSlot)
      have qH : height P r (corner next.start) = 6*k := qEq.symm ▸ arm_height P r arm
      have endH := next.arrival.unitRise
      have full := source_rhombus_ear P r next (by omega : height P r (corner next.finish) = 6*(k+1))
      obtain ⟨_,_,high⟩ := (mem_fullEars P r).mp full
      have ah := high a (eq.symm ▸ two.opposite)
      obtain ⟨_,j,_,qHeight,uHeight⟩ := two_thirds_trace P r two
      have uLevel : level P r u = j := by unfold level; omega
      have aH := two.low.trans qHeight
      omega
    have touch := late_white_seed_white_touches_wedge P r two gHeight ug yG yWhite yOff wedge
    let adj := touch_adj (List.mem_toFinset.mp g.property) touch
    have eq := load_edge_at_black_white P (F := cut.F) (edge_at_dart_source_eq adj) (edge_at_dart_target_eq adj)
      wedge.black yWhite
    rcases cut.binary (undirected (dartOf G adj)) with zero|one <;> linarith
  · have ordered : height P r (center u) ≤ height P r (center v) := by unfold level at early; omega
    have past : height P r (center u) ≤ H := by
      have mod := height_mod P r (center u)
      simp [phase,white] at mod
      dsimp [H]; unfold level; omega
    obtain ⟨_,_,pw,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
      first second uv ordered past
    have addedAt (e : Edge G) (new : ¬selected P r e) (gs : g ∈ sides e)
        (on : e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca) : atVertex u e := by
      rcases on with inA|inB|inC
      · have mem := cut.walkA.edges_on P r c 0 1 inA gs
        have toP := ordered_member_above P r (by decide) cut.walkA cut.orderA
          (show H < 6*(level P r u+1) by dsimp [H]; omega) mem gHeight.ge
        exact (pw (high_join (via_symm toP) (strand_above P r route (by dsimp [H]; omega)))).elim
      · exact early_white_seed_middle_addition P r two second.fractional early gHeight gReg wedge ug new gs (record e inB)
      · exact (member ((cut.walkC.reverse P r).edges_on P r c 0 2 (List.mem_reverse.mpr inC) gs)).elim
    have rise := cut.first_narrow_port_rise P r gHeight gReg wedge ug white addedAt
    linarith

#print axioms GuardedRelayResidual.early_white_inner_plan
#print axioms GuardedRelayResidual.early_white_inner_black_above_band

end HeZhang.FacialMap.Sphere.Branch222
