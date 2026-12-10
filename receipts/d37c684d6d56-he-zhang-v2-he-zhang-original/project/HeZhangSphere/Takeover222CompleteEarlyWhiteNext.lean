import HeZhangSphere.Takeover222CompleteEarlyWhiteInner
import HeZhangSphere.RelayNight222MiddleUnequalThird

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance
open private late_white_plan_first_slot from HeZhangSphere.Takeover222CompleteLateWhiteShared
open private relay_directed_cross from HeZhangSphere.Split222RelayBetween
open private bridge_old_layer from HeZhangSphere.RelayNight222MiddleBetween
open private RelayBond.crossing_endpoint_value from HeZhangSphere.Takeover222CompleteSharedTerminal

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem inner_start_first_layer_bound
    {v w : Fin n} {slot : ℕ → Option (Edge G)} {front : Face G}
    (start : RelayNight222InnerStart P r v w slot front)
    {j : ℕ} {e : Edge G} (hit : slot j = some e) : level P r v < j := by
  cases start with
  | short empty _ => simp [empty] at hit
  | third height' _ _ plan _ _ =>
    have bound := plan.recorded_layer_ge_start P r hit
    omega
  | twoThirds height' _ _ plan =>
    have bound := plan.recorded_layer_ge_start P r hit
    omega

/-- In the unequal early white case, the continuing source,
the common strand, and the late saddle all have no crossed
withdrawal on the successor ring. Its only possible pair is
the actual AB and BC withdrawals of the early exterior strand. -/
theorem GuardedRelayResidual.early_white_successor_outer_pair
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (white : P.part u = true)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (startT : RelayNight222OuterStart P r v w t outerT)
    (starts : RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV)
    (inner : RelayNight222InnerSeed P r u w innerU)
    (atFloor : cut.bond.firstLayer = level P r u) (early : level P r u < level P r v)
    {a : Edge G} (fromSource : a ∈ cut.ab ∨ a ∈ cut.ca)
    (aOld : selected P r a) (aCross : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (aLayer : oldEdgeLayer P r a = cut.bond.firstLayer)
    {e : Edge G} (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (old : selected P r e) (band : oldEdgeLayer P r e = cut.bond.firstLayer+1) :
    let j := level P r u+1
    ∃ a b : Edge G, a ≠ b ∧ a ∈ cut.ab ∧ b ∈ cut.bt ∧ outerP j = some b ∧
      (∀ d ∈ ({a,b} : Finset (Edge G)), selected P r d ∧ oldEdgeLayer P r d = j ∧
        cut.bond.shore (left G d) ≠ cut.bond.shore (right G d)) ∧
      (∀ d : Edge G, selected P r d → oldEdgeLayer P r d = j →
        cut.bond.shore (left G d) ≠ cut.bond.shore (right G d) → d = a ∨ d = b) := by
  classical
  let j := level P r u+1
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have t2 : c t = 2 := (main_class_C_iff part).mpr tc
  have r0 : c r = 0 := by simp [c,classColor,ra]
  have tr : c t ≠ c r := by rw [t2,r0]; decide
  obtain ⟨offC,lateRise⟩ := cut.unequal_first_late_source_rises P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second source record atFloor early fromSource aOld aCross aLayer
  obtain ⟨q,z,g,h,b,two,ug,gHeight,gColor,plan,_,_,_,_,_,_,_⟩ := cut.early_white_inner_plan P r
    part ac bc cc qa qb qc ra sq none uv pb tc first second source white inner early
  obtain ⟨_,_,_,_,_,startV⟩ := starts
  have classify {d : Edge G} (old : selected P r d) (layer : oldEdgeLayer P r d = j)
      (cross : cut.bond.shore (left G d) ≠ cut.bond.shore (right G d)) :
      d ∈ cut.ab ∨ d ∈ cut.bt ∧ outerP j = some d := by
    have band : oldEdgeLayer P r d = cut.bond.firstLayer+1 := by dsimp [j] at layer; omega
    rcases (relay_crossing P cut.loads cut.bond.flat d cross).mp old with ab|bt|ca
    · exact .inl ab
    · rcases (record d bt).1 old with ap|tp|au|tv|atU|atV|bridge
      · exact .inr ⟨bt,layer ▸ ap.1.2 old⟩
      · have bound := startT.slot_strictly_above_floor P r proper tr none (layer ▸ tp.1.2 old)
        dsimp [j] at bound
        omega
      · obtain ⟨x,wedge,xd⟩ := late_white_plan_first_slot P r plan gHeight (layer ▸ au.1.2 old)
        have high := cut.early_white_inner_black_above_band P r part ac bc cc qa qb qc ra sq none
          uv pb tc first second two source record atFloor early fromSource aOld aCross aLayer gHeight ug gColor
          (plan.route P r) wedge
        linarith [RelayBond.crossing_endpoint_value P r cut.bond cross xd]
      · have bound := inner_start_first_layer_bound P r startV (layer ▸ tv.1.2 old)
        dsimp [j] at bound
        omega
      · simp [white] at atU
      · obtain ⟨z,lateThird,_⟩ := mixed_centered_old_third P r second.port atV.1 old
        have eq := selected_layer_at_black P r old atV.1 atV.2
        linarith [lateRise z lateThird (eq.symm.trans band),
          RelayBond.crossing_endpoint_value P r cut.bond cross atV.1]
      · have wBand := (bridge_old_layer P r second.fractional old bridge.1).symm.trans band
        have close := fractional_arm_height P r second.fractionalArm
        have eq : level P r v = cut.bond.firstLayer+1 := by omega
        obtain ⟨z,lateThird,touch⟩ := second.fractionalArm.resolve_right
          (fun arm => by have := upper_arm_floor P r arm; omega)
        have adj := touch_adj (List.mem_toFinset.mp z.property) touch
        have whiteW : P.part w = true := by simp [P.cross _ _ adj,lateThird.black]
        have short : ShortArm P r v w := ⟨z,lateThird,touch⟩
        have rise := lateRise z lateThird eq
        have values := cut.short_saddle_peak_value P r part ac bc cc ra second short
        obtain ⟨x,xOn,flip⟩ := cut.white_bridge_black_value P r part ac bc cc second.fractional whiteW bt old
          (band.trans wBand.symm) bridge.2.1
        linarith [RelayBond.crossing_endpoint_value P r cut.bond cross xOn]
    · exact (offC d old band cross ca).elim
  obtain ⟨x,xt,xh,xo,xl,_⟩ := relay_bond_layer_opposite_removals P r cut.loads cut.bond.flat
    (cut.bond.firstLayer+1) cross old band true
  obtain ⟨y,yt,yh,yo,yl,_⟩ := relay_bond_layer_opposite_removals P r cut.loads cut.bond.flat
    (cut.bond.firstLayer+1) cross old band false
  have xc := relay_directed_cross P (s := cut.bond.shore) (e := x) (by simp [xt,xh])
  have yc := relay_directed_cross P (s := cut.bond.shore) (e := y) (by simp [yt,yh])
  have xy : x ≠ y := fun eq => by simp [eq,yt] at xt
  change oldEdgeLayer P r x = cut.bond.firstLayer+1 at xl
  change oldEdgeLayer P r y = cut.bond.firstLayer+1 at yl
  have xj : oldEdgeLayer P r x = j := by dsimp [j]; omega
  have yj : oldEdgeLayer P r y = j := by dsimp [j]; omega
  have output {a b : Edge G} (ne : a ≠ b)
      (ao : selected P r a) (ab : oldEdgeLayer P r a = j) (aOn : a ∈ cut.ab)
      (ac : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
      (bo : selected P r b) (bb : oldEdgeLayer P r b = j) (bOn : b ∈ cut.bt) (slot : outerP j = some b)
      (bc : cut.bond.shore (left G b) ≠ cut.bond.shore (right G b)) :
      ∃ a b : Edge G, a ≠ b ∧ a ∈ cut.ab ∧ b ∈ cut.bt ∧ outerP j = some b ∧
        (∀ d ∈ ({a,b} : Finset (Edge G)), selected P r d ∧ oldEdgeLayer P r d = j ∧
          cut.bond.shore (left G d) ≠ cut.bond.shore (right G d)) ∧
        (∀ d : Edge G, selected P r d → oldEdgeLayer P r d = j →
          cut.bond.shore (left G d) ≠ cut.bond.shore (right G d) → d = a ∨ d = b) := by
    refine ⟨a,b,ne,aOn,bOn,slot,?_,?_⟩
    · intro d on
      rcases Finset.mem_insert.mp on with rfl|on
      · exact ⟨ao,ab,ac⟩
      · obtain rfl := Finset.mem_singleton.mp on
        exact ⟨bo,bb,bc⟩
    · intro d dOld dBand dc
      rcases classify dOld dBand dc with dh|dh
      · exact .inl (source.onceA d dh dOld a aOn ao (dBand.trans ab.symm))
      · exact .inr (Option.some.inj (dh.2.symm.trans slot))
  rcases classify xo xj xc with xa|xb <;> rcases classify yo yj yc with ya|yb
  · exact (xy (source.onceA x xa xo y ya yo (xj.trans yj.symm))).elim
  · exact output xy xo xj xa xc yo yj yb.1 yb.2 yc
  · exact output xy.symm yo yj ya yc xo xj xb.1 xb.2 xc
  · exact (xy (Option.some.inj (xb.2.symm.trans yb.2))).elim

#print axioms GuardedRelayResidual.early_white_successor_outer_pair

end HeZhang.FacialMap.Sphere.Branch222
