import HeZhangSphere.Takeover222CompleteLateShortCount
import HeZhangSphere.Takeover222CompleteLateCoarea

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private relay_walk_shore_constant from HeZhangSphere.Split222RelayAboveWhite
open private incident_pair_crossing from HeZhangSphere.Branch222RelayLowerLabels
open private relay_first_layer_pos from HeZhangSphere.Split222RelayBetween
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private strict_above_bounded no_deep_integer_bounded_bond from HeZhangSphere.Takeover222CompleteUpperBounded
open private spoke_shore_constant from HeZhangSphere.Branch222RelayLowerShore
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private flat_white_is_peak from HeZhangSphere.Takeover222CompleteUpperShore

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- In the bounded late band, when the late peak is opposite the
root, the final source rhombus has an old crossing and its final
corner is on the nonroot shore. -/
theorem GuardedRelayResidual.late_source_end_nonroot
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (late : cut.bond.firstLayer = level P r v) (tSide : cut.bond.shore t = !cut.bond.shore r)
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) :
    ∃ move : SourceRhombusOnWalk P r (cut.bond.firstLayer-1) cut.vc.reverse cut.ca.reverse,
      cut.bond.shore (left G move.oldEdge) ≠ cut.bond.shore (right G move.oldEdge) ∧
      cut.bond.shore move.finish = !cut.bond.shore r := by
  let s := cut.bond.shore
  obtain ⟨move,_,_,_,unique⟩ := cut.late_floor_source_withdrawal P r source late
  have cross : s (left G move.oldEdge) ≠ s (right G move.oldEdge) := by
    intro same
    have all (e : Edge G) (member : e ∈ cut.ca) : s (left G e) = s (right G e) := by
      by_contra! diff
      have old := (relay_crossing P cut.loads cut.bond.flat e diff).mpr (.inr (.inr member))
      have lower := cut.bond.first e diff old
      have upper := bounded e diff
      have band : oldEdgeLayer P r e = cut.bond.firstLayer := by unfold oldEdgeLayer at *; omega
      exact diff (unique e member old band ▸ same)
    have constant := relay_walk_shore_constant P r cut.walkC all
    exact (by decide : ∀ b : Bool, b ≠ !b) _ (constant.symm.trans tSide)
  have pos := relay_first_layer_pos P r cut.bond
  have ord : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
      List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
  obtain ⟨a,b,atA,atB,sidesEq,_⟩ := source_edge_slot P r (by decide) (cut.walkC.reverse P r) ord move.oldSlot
  have aRoot := cut.late_source_prefix_root P r (by omega) atA
  have finish := Option.some.inj (move.finishSlot.symm.trans atB)
  have flip : s a ≠ s b := (incident_pair_crossing sidesEq).mp cross
  change s a = s r at aRoot
  rw [aRoot] at flip
  have bOpp : s b = !s r := (by decide : ∀ a b : Bool, a ≠ b → b = !a) _ _ flip
  exact ⟨move,cross,finish.symm ▸ bOpp⟩

/-- The entire bounded short-late mother sector reduces to the
adjacent outer cap, using the one-flat-black correction. -/
theorem GuardedRelayResidual.short_late_outer_adjacent
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (short : ShortArm P r v w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (startT : RelayNight222OuterStart P r v w t outerT)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z) :
    height P r (corner t) = 6*(cut.bond.firstLayer+1) := by
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let K := 6*k+4
  let D (a : Site G) := H < height P r a
  let E (a : Site G) := K < height P r a
  obtain ⟨tSide,bounded⟩ := cut.short_late_outer_nonroot P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second short source record startT early late past near mother
  obtain ⟨off,_⟩ := cut.late_mother_no_early_source P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second early late.le past near mother
  have count := cut.short_late_first_crossings_le_three P r part ac bc cc qa qb qc ra sq none uv pb tc
    first second short source record startT early late past near mother
  have peak := (short_arm_floor P r short).1
  obtain ⟨q,third,touch⟩ := short
  have white : P.part w = true := by
    have adj := touch_adj (List.mem_toFinset.mp q.property) touch
    simp [P.cross _ _ adj,third.black]
  have wLow : height P r (center w) = K := by
    have mod := height_mod P r (center w)
    simp [phase,white] at mod
    dsimp [K]
    unfold level at peak late
    omega
  have uLow : height P r (center u) ≤ K := by dsimp [K]; omega
  have vLow : height P r (center v) ≤ K := by
    have mod := height_mod P r (center v)
    simp [phase,third.black] at mod
    dsimp [K]
    unfold level at late
    omega
  have lo : H ≤ K := by dsimp [K]; omega
  have weak {a b : Site G} (route : Via E a b) : Via D a b :=
    ⟨lo.trans_lt route.1,route.2.mono (fun _ _ step => ⟨step.1,lo.trans_lt step.2.1,lo.trans_lt step.2.2⟩)⟩
  obtain ⟨cover,_,_,_⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv uLow vLow
  obtain ⟨move,_,finishSide⟩ := cut.late_source_end_nonroot P r source late tSide bounded
  have pos := relay_first_layer_pos P r cut.bond
  have atQ := move.finishSlot
  rw [show 2*(cut.bond.firstLayer-1)+2 = 2*level P r v by omega] at atQ
  have qEq := Option.some.inj (atQ.symm.trans (source.terminalC q third))
  have witness : ∃ g, v ∈ g.val ∧ s g = !s r := ⟨q,third.incident,qEq ▸ finishSide⟩
  have pureAt (x : Fin n) (mark : Strict s (!s r) x) : k ≤ level P r x :=
    cut.late_floor_no_low_strict P r sq first source early late mark
  have ears : fullEars P r (k+1) = ∅ :=
    no_full_ear_after_both_mixed_saddles P r sq uv first second (by omega)
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  have whiteHigh (x : Fin n) (xw : x ≠ w) (col : P.part x = true) (layer : level P r x = k)
      (on : ∃ g : Face G, x ∈ g.val ∧ s g = !s r) :
      ∃ h : Face G, x ∈ h.val ∧ 6*k < height P r (corner h) ∧ s h = !s r := by
    obtain ⟨g,xg,gn⟩ := on
    obtain ⟨h,xh,high⟩ : ∃ h : Face G, x ∈ h.val ∧ 6*k < height P r (corner h) := by
      by_contra! absent
      exact xw (unique x (flat_white_is_peak P r col layer absent))
    have modH := height_mod P r (corner h)
    simp [phase] at modH
    have eHigh : E (corner h) := by dsimp [E,K]; omega
    have xHigh : D (center x) := by dsimp [D]; unfold level at layer; omega
    have toG : D (corner g) :=
      near.trans_le (lower_relay_corner_height_ge_layer P r layer xg)
    have gh : Via D (corner g) (corner h) :=
      ⟨toG,(Relation.ReflTransGen.single ⟨Spoke.out xg,toG,xHigh⟩).tail ⟨Spoke.back xh,xHigh,lo.trans_lt eHigh⟩⟩
    rcases cover _ eHigh with atP|atT|atW
    · exact (off g gn (high_join gh (weak atP))).elim
    · have same := spoke_shore_constant (D := E) (fun y yh _ yg => strict_above_bounded P r bounded ?_ yg) atT
      · exact ⟨h,xh,high,same.trans tSide⟩
      · have mod := height_mod P r (center y)
        dsimp [E,K] at yh
        unfold level
        cases col : P.part y <;> simp [phase,col] at mod <;> omega
    · have ge := (via_symm atW).1
      change K < height P r (center w) at ge
      omega
  have lowT : 6*(k+1) ≤ height P r (corner t) := by
    have proper := classColor_proper part ac bc cc
    have root : classColor (G := G) A B r = 0 := by simp [classColor,ra]
    have cT : classColor A B t = 2 := (main_class_C_iff part).mpr tc
    have diff : classColor A B t ≠ classColor A B r := by rw [cT,root]; decide
    obtain ⟨seed,port,plan⟩ := startT
    have seedH := port.seed_height P r proper diff none
    have bound := (via_symm (strand_above P r (plan.route P r) (H := height P r (corner seed)-1)
      (by omega))).1
    omega
  have width := upper_relay_bounded_width_one_white_peak P r bounded pureAt ears cut.bond.matching
    (cut.bond.paired _) third.black white late.symm
    (fun g vg => (third.flat g vg).trans ((Third.corner_height_eq_layer P r third).trans (by omega)))
    witness whiteHigh count
  have rem := height_mod P r (corner t)
  simp [phase] at rem
  by_contra distinct
  exact no_deep_integer_bounded_bond P r cut.bond bounded (by omega) tSide width noThree

#print axioms GuardedRelayResidual.late_source_end_nonroot
#print axioms GuardedRelayResidual.short_late_outer_adjacent

end HeZhang.FacialMap.Sphere.Branch222
