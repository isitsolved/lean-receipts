import HeZhangSphere.RelayNight222MiddleEntry
import HeZhangSphere.Takeover222CompleteInwardFlat

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance
open private color_on_walk_edge dart_rim_data from HeZhangSphere.Branch222FractionalCutGate

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem white_peak_spoke_value
    {A B C : List (List (Fin n))} {u v w x : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (peak : CenterPeak P r w) (white : P.part w = true)
    (adj : w ∈ G.neighbors x) (same : level P r w = level P r x)
    (noMiddle : undirected (dartOf G adj) ∉ cut.bt) :
    cut.F x = cut.F w := by
  let e := undirected (dartOf G adj)
  have pairEq : e.val.val = edge x w := edge_pair _
  have ends : (src G e = x ∧ dst G e = w) ∨ (src G e = w ∧ dst G e = x) := by
    unfold src dst
    rw [pairEq]
    unfold edge
    split <;> simp
  have atW : atVertex w e := ends.elim (fun eq => .inr eq.2) (fun eq => .inl eq.1)
  have new : ¬selected P r e := by
    rcases ends with ⟨l,h⟩|⟨l,h⟩ <;> simp [selected,l,h,same]
  have heightG (g : Face G) (on : g ∈ sides e) : height P r (corner g) = 6*level P r w := by
    have wg := endpoints_on_face atW on
    have high := peak.1 g wg
    have rad := height_of_radius P r wg
    have mod := height_mod P r (corner g)
    simp [phase,white] at rad mod
    unfold level
    omega
  have sameSides : height P r (corner (left G e)) = height P r (corner (right G e)) :=
    (heightG _ (by simp [sides])).trans (heightG _ (by simp [sides])).symm
  have noA : e ∉ cut.ab := fun on =>
    (cut.walkA.ordered_addition_has_distinct_heights P r (by decide) cut.orderA on new) sameSides
  have orderC : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
      List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
  have noC : e ∉ cut.ca := fun on =>
    ((cut.walkC.reverse P r).ordered_addition_has_distinct_heights P r (by decide) orderC
      (List.mem_reverse.mpr on) new) sameSides
  change e ∉ cut.bt at noMiddle
  have load' := cut.loads e
  unfold initial at load'
  rw [height_load,if_neg new] at load'
  have zero : load P cut.F e = 0 := by simpa [toggle,noA,noMiddle,noC] using load'
  have black : P.part x = false := by simpa [white] using P.cross _ _ (G.symmetric _ _ adj)
  rcases ends with ⟨l,h⟩|⟨l,h⟩ <;> simpa [load,l,h,black,white,sub_eq_zero] using zero

/-- The short one-third saddle shares its repaired value with its
white peak. Its original spoke has a root-colored side and remains
unselected throughout the relay. -/
theorem GuardedRelayResidual.short_saddle_peak_value
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A)
    {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (late : MixedExit P r v t w) (short : ShortArm P r v w) :
    cut.F v = cut.F w := by
  have same := (short_arm_floor P r short).1.symm
  obtain ⟨q,third,touch⟩ := short
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have root : c r = 0 := by simp [c,classColor,ra]
  have qColor := (third_base_color P r third c proper).trans root
  have qOn := List.mem_toFinset.mp q.property
  have adj := touch_adj qOn touch
  have white : P.part w = true := by simp [P.cross _ _ adj,third.black]
  have sides : q ∈ sides (undirected (dartOf G adj)) := (dart_rim_data touch).1
  apply white_peak_spoke_value P r cut late.fractional white adj same
  intro mem
  rcases color_on_walk_edge P r cut.walkB mem sides with one|two
  · exact (by decide : (0 : ZMod 3) ≠ 1) (qColor.symm.trans one)
  · exact (by decide : (0 : ZMod 3) ≠ 2) (qColor.symm.trans two)

/-- The black vertex of a white terminal port and the peak have
the same repaired potential. -/
theorem GuardedRelayResidual.white_terminal_peak_value
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {u v w x : Fin n} {p t g : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (peak : CenterPeak P r w) (white : P.part w = true)
    (adj : w ∈ G.neighbors x) (same : level P r w = level P r x)
    (xg : x ∈ g.val) (wg : w ∉ g.val)
    (gColor : classColor (G := G) A B g = 1 ∨ classColor (G := G) A B g = 2) :
    cut.F x = cut.F w := by
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have noMiddle : undirected (dartOf G adj) ∉ cut.bt := by
    intro onSpoke
    let d := undirected (dartOf G adj)
    have eq : d.val.val = edge x w := edge_pair _
    have ends : (src G d = x ∧ dst G d = w) ∨ (src G d = w ∧ dst G d = x) := by
      unfold src dst
      rw [eq]
      unfold edge
      split <;> simp
    have atX' : atVertex x d := ends.elim (fun h => .inl h.1) (fun h => .inr h.2)
    have atW : atVertex w d := ends.elim (fun h => .inr h.2) (fun h => .inl h.1)
    obtain ⟨⟨a,aSide,ca⟩,⟨b,bSide,cb⟩⟩ := cut.walkB.edge_colors P r onSpoke
    rcases gColor with one|two
    · have same := around_distinct G c proper xg (endpoints_on_face atX' aSide) (one.trans ca.symm)
      exact wg (same.symm ▸ endpoints_on_face atW aSide)
    · have same := around_distinct G c proper xg (endpoints_on_face atX' bSide) (two.trans cb.symm)
      exact wg (same.symm ▸ endpoints_on_face atW bSide)
  exact white_peak_spoke_value P r cut peak white adj same noMiddle

/-- Each actual old white-peak bridge withdrawal evaluates at the
same repaired potential as the peak itself. -/
theorem GuardedRelayResidual.white_bridge_black_value
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (peak : CenterPeak P r w) (white : P.part w = true)
    {e : Edge G} (on : e ∈ cut.bt) (old : selected P r e)
    (band : oldEdgeLayer P r e = level P r w)
    (witness : RelayNight222WhiteBridge P r w e) :
    ∃ x, atVertex x e ∧ cut.F x = cut.F w := by
  obtain ⟨x,black,adj,atX,g,gOn,xg,wg⟩ := witness white old
  have levelX := selected_layer_at_black P r old atX black
  have same : level P r w = level P r x := band.symm.trans levelX
  have gColor := color_on_walk_edge P r cut.walkB on gOn
  exact ⟨x,atX,cut.white_terminal_peak_value P r part ac bc cc peak white adj same xg wg gColor⟩

#print axioms GuardedRelayResidual.short_saddle_peak_value
#print axioms GuardedRelayResidual.white_terminal_peak_value
#print axioms GuardedRelayResidual.white_bridge_black_value

end HeZhang.FacialMap.Sphere.Branch222
