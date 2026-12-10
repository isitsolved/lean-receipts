import HeZhangSphere.Assembly222WhiteFloor
import HeZhangSphere.RelayNight222MiddleFloorWidth
import HeZhangSphere.Takeover222CompleteLateWhiteSourceDefect

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private first_saddle_root_black_origins from HeZhangSphere.RelayNight222MiddleFloor
open private white_two_thirds_fans_agree from HeZhangSphere.Takeover222CompleteLateWhiteSourceDefect
open private two_thirds_higher from HeZhangSphere.Branch222FractionalCutTrace
open private relay_first_layer_pos from HeZhangSphere.Split222RelayBetween
open private early_terminal_off_late_fan from HeZhangSphere.RelayNight222MiddleUnequal
open private ordinary_late_source_no_middle_addition from HeZhangSphere.RelayNight222MiddleBetween
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem same_white_saddle_fans {u b b' : Fin n} {q a q' a' : Face G}
    (two : TwoThirds P r q b u a) (other : TwoThirds P r q' b' u a') : b' = b ∧ q' = q := by
  obtain ⟨g,h,gh,bg,ug,bh,uh⟩ := edge_faces two.across
  obtain ⟨_,j,_,qHeight,uHeight⟩ := two_thirds_trace P r two
  have height (f : Face G) (bf : b ∈ f.val) (uf : u ∈ f.val) :
      height P r (corner f) = 6*(level P r u+1) := by
    have hh := (two_thirds_higher P r two bf uf).1
    unfold level
    omega
  exact white_two_thirds_fans_agree P r two other ug uh bg bh gh (height _ bg ug) (height _ bh uh)

/-- Both actual source fans are above the cut value at the earlier
white saddle floor. Every original fan on that floor is one of them. -/
theorem GuardedRelayResidual.unequal_first_white_fan_safe
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (atFloor : cut.bond.firstLayer = level P r u) (order : level P r u < level P r v)
    (white : P.part u = true)
    {e : Edge G} (fromSource : e ∈ cut.ab ∨ e ∈ cut.ca)
    (eOld : selected P r e) (eCross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (eLayer : oldEdgeLayer P r e = cut.bond.firstLayer) :
    ∀ {q : Face G} {b : Fin n}, Fan P r q b → level P r b = cut.bond.firstLayer →
      cut.bond.band < cut.F b := by
  let k := cut.bond.firstLayer
  have atMin := atFloor.trans (min_eq_left order.le).symm
  obtain ⟨_,q,a,b,_,two,_,_,_,_,firstValue⟩ := cut.white_first_source_port_value P r part ac bc cc ra sq
    different second source atMin atFloor white fromSource eOld eCross eLayer
  obtain ⟨_,qC,bC,armC,cValue⟩ := cut.unequal_first_late_source_rises_with_fan P r part ac bc cc qa qb qc ra sq none
    different pb tc first second source record atFloor order fromSource eOld eCross eLayer
  obtain ⟨_,_,_,_,aEntry,_,_⟩ := source.ports
  obtain ⟨qA,_,_,_,_,_,_,data⟩ := aEntry
  obtain ⟨bA,aA,armA,twoA,_⟩ := data white
  have same := same_white_saddle_fans P r two twoA
  have armB : Arm P r source.baseA k qA bA := by simpa [k,atFloor] using armA
  intro f x fan lev
  obtain ⟨base,j,arm,qH⟩ := every_fan_on_arm P r fan
  have jEq : j = k := by
    have rad := height_of_radius P r fan.2.1
    have high := fan_black_high P r fan x fan.2.1 fan.1
    simp [phase,fan.1] at rad
    unfold level at lev
    omega
  have baseFan := arm.base_fan P r
  rcases first_saddle_root_black_origins P r sq different source.stopA source.stopC base baseFan.2.1 baseFan.1 with ha|hc
  · have eq := (armB.deterministic P r (ha ▸ (jEq ▸ arm))).2
    linarith [congrArg cut.F (eq.symm.trans same.1)]
  · have eq := (armC.deterministic P r (hc ▸ (jEq ▸ arm))).2
    linarith [congrArg cut.F eq]

/-- The next actual white of the continuing source has repaired
potential strictly above the first omission's band. -/
theorem GuardedRelayResidual.unequal_first_next_late_white_rises
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (atFloor : cut.bond.firstLayer = level P r u) (later : level P r u < level P r v)
    {a : Edge G} (fromSource : a ∈ cut.ab ∨ a ∈ cut.ca)
    (aOld : selected P r a) (aCross : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (aLayer : oldEdgeLayer P r a = cut.bond.firstLayer)
    (next : SourceRhombusOnWalk P r cut.bond.firstLayer cut.vc.reverse cut.ca.reverse) :
    cut.bond.band < cut.F next.white := by
  let k := cut.bond.firstLayer
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have rootColor : c r = 0 := by simp [c,classColor,ra]
  have positive := relay_first_layer_pos P r cut.bond
  obtain ⟨moveA⟩ := source.movesA (k-1) (by omega)
  obtain ⟨moveC⟩ := source.movesC (k-1) (by omega)
  obtain ⟨_,fixedC⟩ := cut.common_source_ears_at_band P r part ac bc cc ra sq different source positive
    (by omega) moveA moveC fromSource aOld aCross aLayer
  have orderC : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) := by
    simpa using cut.orderC
  obtain ⟨q,b,atQ,arm⟩ := source.traceC k (by omega)
  have start := Option.some.inj (next.startSlot.symm.trans atQ)
  have startHeight := start ▸ arm_height P r arm
  have off : next.start ∉ cut.va.reverse := fun mem =>
    early_terminal_off_late_fan P r proper rootColor different first cut source positive atFloor.symm arm
      (start ▸ List.mem_reverse.mp mem)
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  have noMid := ordinary_late_source_no_middle_addition P r first.port second cut record unique
    (show level P r u ≤ k by omega) (show k+1 ≤ level P r v by omega) next startHeight
  have loads (f : Edge G) : load P cut.F f =
      load P (initial P r) f + toggle P r cut.ca.reverse f + toggle P r cut.bt.reverse f +
        toggle P r cut.ab.reverse f := by
    simpa [toggle,List.mem_reverse] using (cut.loads f).trans
      (by ring : _ = load P (initial P r) f + toggle P r cut.ca f + toggle P r cut.bt f + toggle P r cut.ab f)
  have sourceRise (l : ℕ) (pos : 0 < l)
      (prev : SourceRhombusOnWalk P r (l-1) cut.vc.reverse cut.ca.reverse)
      (up : SourceRhombusOnWalk P r l cut.vc.reverse cut.ca.reverse)
      (separate : up.start ∉ cut.va.reverse) (notOn : undirected (dartOf G up.arrival.across) ∉ cut.bt) :
      cut.F up.white = cut.F prev.white+1 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    change SourceRhombusOnWalk P r j cut.vc.reverse cut.ca.reverse at prev
    simpa [List.mem_reverse,notOn] using source_gate_step_across_middle P r cut.binary loads proper rootColor
      (by decide) (by decide) (cut.walkC.reverse P r) (by simpa using cut.simpleC)
      (cut.walkB.reverse P r) (cut.walkA.reverse P r) orderC prev up separate
  linarith [sourceRise k positive moveC next off noMid]

#print axioms GuardedRelayResidual.unequal_first_white_fan_safe
#print axioms GuardedRelayResidual.unequal_first_next_late_white_rises

end HeZhang.FacialMap.Sphere.Branch222
