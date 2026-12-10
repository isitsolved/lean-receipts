import HeZhangSphere.Takeover222CompleteLateWhiteComponent

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private shared_strand_old_below_peak RelayBond.crossing_endpoint_value
  from HeZhangSphere.Takeover222CompleteSharedTerminal
open private local_color_pair_unique from HeZhangSphere.Split222RelayAboveTerminal
open private color_on_walk_edge from HeZhangSphere.Branch222FractionalCutGate
open private bridge_old_layer from HeZhangSphere.RelayNight222MiddleBetween
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private upper_path_lower_threshold from HeZhangSphere.Takeover222CompleteLateWhiteComponent

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem white_end_same_origin {c : Face G → ZMod 3}
    (proper : ∀ e, c (left G e) ≠ c (right G e))
    {w a b : Fin n} {f g : Face G} (wa : w ∈ G.neighbors a) (wb : w ∈ G.neighbors b)
    (af : a ∈ f.val) (bg : b ∈ g.val) (wf : w ∉ f.val) (wg : w ∉ g.val)
    (color : c f = c g) : a = b := by
  obtain ⟨L⟩ := link_exists (G := G) w
  obtain ⟨i,ia⟩ := L.neighbors a (G.symmetric _ _ wa)
  obtain ⟨j,jb⟩ := L.neighbors b (G.symmetric _ _ wb)
  have ci := tip_color L c proper (ia.symm ▸ af) wf
  have cj := tip_color L c proper (jb.symm ▸ bg) wg
  have eq := around_distinct G c proper (L.incident i) (L.incident j) (ci.symm.trans (color.trans cj))
  exact ia.symm.trans ((congrArg L.nbr (L.faces eq)).trans jb)

private theorem late_white_plan_first_slot {g : Face G} {w : Fin n} {slot : ℕ → Option (Edge G)}
    (plan : StrandSlots P r g (center w) slot) {j : ℕ} (gh : height P r (corner g) = 6*j)
    {e : Edge G} (hit : slot j = some e) : ∃ b, HighWedge P r g b ∧ atVertex b e := by
  have idx : height P r (corner g)/6 = j := by omega
  cases plan with
  | blackEnd => simp at hit
  | whiteEnd => simp at hit
  | extend move old atB _ _ =>
    simp [idx] at hit
    exact ⟨_,move.start,hit ▸ atB⟩

private theorem late_white_plan_terminal {g : Face G} {w : Fin n} {slot : ℕ → Option (Edge G)}
    (plan : StrandSlots P r g (center w) slot) {j : ℕ} (gh : height P r (corner g) = 6*j)
    (terminal : level P r w = j) (white : P.part w = true) :
    ∃ b, HighWedge P r g b ∧ w ∈ G.neighbors b ∧ w ∉ g.val := by
  cases plan with
  | blackEnd wedge _ => simp [wedge.black] at white
  | whiteEnd wedge bw peak => exact ⟨_,wedge,bw,white_end_outside P r wedge bw peak⟩
  | @extend g h b x _ slot e mv _ _ _ rest =>
    have hh : 6*j+6 = height P r (corner h) := by rw [mv.rise,gh]
    have above := (via_symm (strand_above P r (rest.route P r)
      (show 6*j+5 < height P r (corner h) by omega))).1
    unfold level at terminal
    omega

/-- Two crossed withdrawals at the successor cannot both be on the
common arm component. The late arm already rises above the bond value
at the actual first old edge, or at the white terminal's bridge port. -/
theorem GuardedRelayResidual.late_white_shared_successor_unique
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t q a g : Face G} {b : Fin n} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (early : level P r u < level P r v) (value : cut.bond.band ≤ cut.F v)
    (two : TwoThirds P r q b v a) (vg : v ∈ g.val)
    (gHeight : height P r (corner g) = 6*(level P r v+1)) (gColor : classColor A B g = 1)
    (plan : StrandSlots P r g (center w) innerV) :
    let j := level P r v+1
    let shared (e : Edge G) := e ∈ cut.bt ∧
      ((StrandTraceEdge P r 0 (center w) e ∧ innerU j = some e) ∨
        (StrandTraceEdge P r 0 (center w) e ∧ innerV j = some e) ∨
        (SharedBridgeTrace w e ∧ RelayNight222WhiteBridge P r w e ∧ (P.part w = false → atVertex w e)))
    ∀ e f, selected P r e → selected P r f → oldEdgeLayer P r e = j → oldEdgeLayer P r f = j →
      cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      cut.bond.shore (left G f) ≠ cut.bond.shore (right G f) → shared e → shared f → e = f := by
  dsimp only
  let j := level P r v+1
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have rise (x : Fin n) (wedge : HighWedge P r g x) : cut.F x = cut.F v+1 :=
    cut.white_late_inner_rim_rise P r part ac bc cc qa qb qc ra sq none uv pb tc first second
      two record early gHeight vg (plan.route P r) wedge
  intro e f eo fo el fl ec fc es fs
  by_cases top : level P r w = j
  · have onlyBridge {d : Edge G} (old : selected P r d) (band : oldEdgeLayer P r d = j)
        (rec : (StrandTraceEdge P r 0 (center w) d ∧ innerU j = some d) ∨
          (StrandTraceEdge P r 0 (center w) d ∧ innerV j = some d) ∨
          (SharedBridgeTrace w d ∧ RelayNight222WhiteBridge P r w d ∧ (P.part w = false → atVertex w d))) :
        RelayNight222WhiteBridge P r w d ∧ (P.part w = false → atVertex w d) := by
      rcases rec with fromU|fromV|bridge
      · have bound := shared_strand_old_below_peak P r fromU.1 old
        omega
      · have bound := shared_strand_old_below_peak P r fromV.1 old
        omega
      · exact bridge.2
    obtain ⟨eb,ebAt⟩ := onlyBridge eo el es.2
    obtain ⟨fb,fbAt⟩ := onlyBridge fo fl fs.2
    cases col : P.part w
    · exact local_color_pair_unique P r c proper (ebAt col) (fbAt col)
        (cut.walkB.edge_colors P r es.1) (cut.walkB.edge_colors P r fs.1)
    · obtain ⟨b,wedge,bw,off⟩ := late_white_plan_terminal P r plan gHeight top col
      have highB := rise b wedge
      have mustC {d : Edge G} (dOn : d ∈ cut.bt)
          (cross : cut.bond.shore (left G d) ≠ cut.bond.shore (right G d))
          (old : selected P r d) (dPort : RelayNight222WhiteBridge P r w d) :
          ∃ z, w ∈ G.neighbors z ∧ atVertex z d ∧ ∃ h, z ∈ h.val ∧ w ∉ h.val ∧ c h = 2 := by
        obtain ⟨z,_,zw,zd,h,hs,zh,out⟩ := dPort col old
        rcases color_on_walk_edge P r cut.walkB dOn hs with one|two
        · have eq := white_end_same_origin proper zw bw zh wedge.onFace out off (one.trans gColor.symm)
          have atBand := RelayBond.crossing_endpoint_value P r cut.bond cross (eq ▸ zd)
          linarith
        · exact ⟨z,zw,zd,h,zh,out,two⟩
      obtain ⟨x,xw,xe,h,xh,woH,h2⟩ := mustC es.1 ec eo eb
      obtain ⟨y,yw,yf,i,yi,woI,i2⟩ := mustC fs.1 fc fo fb
      have eq := white_end_same_origin proper xw yw xh yi woH woI (h2.trans i2.symm)
      exact local_color_pair_unique P r c proper xe (eq.symm ▸ yf)
        (cut.walkB.edge_colors P r es.1) (cut.walkB.edge_colors P r fs.1)
  · have onlyEarly {d : Edge G} (old : selected P r d) (band : oldEdgeLayer P r d = j)
        (cross : cut.bond.shore (left G d) ≠ cut.bond.shore (right G d))
        (rec : (StrandTraceEdge P r 0 (center w) d ∧ innerU j = some d) ∨
          (StrandTraceEdge P r 0 (center w) d ∧ innerV j = some d) ∨
          (SharedBridgeTrace w d ∧ RelayNight222WhiteBridge P r w d ∧ (P.part w = false → atVertex w d))) :
        innerU j = some d := by
      rcases rec with fromU|fromV|bridge
      · exact fromU.2
      · obtain ⟨x,wedge,xd⟩ := late_white_plan_first_slot P r plan gHeight fromV.2
        have atBand := RelayBond.crossing_endpoint_value P r cut.bond cross xd
        linarith [rise x wedge]
      · have bound := bridge_old_layer P r second.fractional old bridge.1
        exact (top (bound.symm.trans band)).elim
    exact Option.some.inj ((onlyEarly eo el ec es.2).symm.trans (onlyEarly fo fl fc fs.2))

#print axioms GuardedRelayResidual.late_white_shared_successor_unique

end HeZhang.FacialMap.Sphere.Branch222
