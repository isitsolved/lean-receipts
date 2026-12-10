import HeZhangSphere.Takeover222CompleteLateWhiteShared

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private upper_path_lower_threshold from HeZhangSphere.Takeover222CompleteLateWhiteComponent
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private bandBlack cross_iff_directed from HeZhangSphere.Sprint222CommonDifferent
open private relay_directed_cross from HeZhangSphere.Split222RelayBetween

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Every crossed edge at the white late saddle's successor layer is
on the exterior late arm. If the layer crosses, it has both the unique
CA and the unique BC withdrawals in opposite directions. -/
theorem GuardedRelayResidual.late_white_successor_outer_pair
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (white : P.part v = true)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (inner : RelayNight222InnerSeed P r v w innerV)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    (long : level P r v < level P r w)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z)
    {e : Edge G} (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (old : selected P r e) (band : oldEdgeLayer P r e = level P r v+1) :
    let j := level P r v+1
    ∃ a b : Edge G, a ≠ b ∧ a ∈ cut.ca ∧ b ∈ cut.bt ∧ outerT j = some b ∧
      (∀ d ∈ ({a,b} : Finset (Edge G)), selected P r d ∧ oldEdgeLayer P r d = j ∧
        cut.bond.shore (left G d) ≠ cut.bond.shore (right G d)) ∧
      (∀ d : Edge G, selected P r d → oldEdgeLayer P r d = j →
        cut.bond.shore (left G d) ≠ cut.bond.shore (right G d) → d = a ∨ d = b) := by
  classical
  let j := level P r v+1
  let K := 6*j-2
  let D (z : Site G) := K < height P r z
  have uLow : height P r (center u) ≤ K := by dsimp [K,j]; unfold level at early late ⊢; omega
  have vLow : height P r (center v) ≤ K := by
    have phi := height_mod P r (center v)
    simp [phase,white] at phi
    dsimp [K,j]; unfold level; omega
  obtain ⟨_,_,_,apart⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv uLow vLow
  obtain ⟨low,on,lc,lo,lb⟩ := cut.white_late_has_source_crossing P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second white record early late long past near mother
  have value := (cut.white_late_source_port_value P r part ac bc cc qa qb qc ra sq none uv pb tc
    first second white source early late past near on lo lb lc).1
  obtain ⟨q,a,g,h,b,two,vg,gi,g1,plan,_,_,_,_,_,_,_⟩ := cut.white_late_inner_plan P r
    part ac bc cc qa qb qc ra sq none uv pb tc first second source white (inner white) (early.trans_eq late)
  have noShared (d : Edge G) (dOld : selected P r d) (dBand : oldEdgeLayer P r d = j)
      (dc : cut.bond.shore (left G d) ≠ cut.bond.shore (right G d))
      (inW : EdgeInUpperComponent P r j (center w) d) : False := by
    have dp := (old_layer_positive_iff P r j d).mpr ⟨dOld,dBand⟩
    obtain ⟨x,y,ne,both,xt,xh,yt,yh⟩ := common_different_component_removals P r cut.loads cut.bond.flat dp inW dc
    have tags {z : Edge G} (zIn : z ∈ ({x,y} : Finset (Edge G)))
        (zc : cut.bond.shore (left G z) ≠ cut.bond.shore (right G z)) :
        selected P r z ∧ oldEdgeLayer P r z = j ∧ z ∈ cut.bt ∧
          ((StrandTraceEdge P r 0 (center w) z ∧ innerU j = some z) ∨
            (StrandTraceEdge P r 0 (center w) z ∧ innerV j = some z) ∨
            (SharedBridgeTrace w z ∧ RelayNight222WhiteBridge P r w z ∧
              (P.part w = false → atVertex w z))) := by
      obtain ⟨zp,zw,_⟩ := both z zIn
      obtain ⟨zo,zj⟩ := (old_layer_positive_iff P r j z).mp zp
      have toW : Via D (center (bandBlack P z)) (center w) :=
        upper_path_lower_threshold P r (by dsimp [K]; omega) zw
      rcases cut.late_successor_crossing_route P r part ac bc cc qa qb qc ra sq none uv pb tc first second
          source record early late past near mother zc zo zj with outer|shared
      · exact (apart (high_join (via_symm outer.1) toW)).elim
      · exact ⟨zo,zj,shared.2⟩
    have xc := relay_directed_cross P (s := cut.bond.shore) (e := x) (by simp [xt,xh])
    have yc := relay_directed_cross P (s := cut.bond.shore) (e := y) (by simp [yt,yh])
    obtain ⟨xo,xj,xs⟩ := tags (by simp : x ∈ ({x,y} : Finset (Edge G))) xc
    obtain ⟨yo,yj,ys⟩ := tags (by simp : y ∈ ({x,y} : Finset (Edge G))) yc
    exact ne (cut.late_white_shared_successor_unique P r part ac bc cc qa qb qc ra sq none
      uv pb tc first second record (early.trans_eq late) value two vg gi g1 plan x y xo yo xj yj xc yc xs ys)
  have classify {d : Edge G} (dOld : selected P r d) (dBand : oldEdgeLayer P r d = j)
      (dc : cut.bond.shore (left G d) ≠ cut.bond.shore (right G d)) :
      d ∈ cut.ca ∨ d ∈ cut.bt ∧ outerT j = some d := by
    rcases cut.late_successor_crossing_route P r part ac bc cc qa qb qc ra sq none uv pb tc first second
        source record early late past near mother dc dOld dBand with outer|shared
    · exact outer.2
    · have toW : Via D (center (bandBlack P d)) (center w) := shared.1
      obtain ⟨_,_,pw,_⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv uLow vLow
      rcases GuardedRelayResidual.late_successor_upper_components P r part ac bc cc qa qb qc ra sq none uv pb tc first second
          (early.trans_eq late) dOld dBand with pPath|tPath|wPath
      · have toP : Via D (center (bandBlack P d)) (corner p) :=
          upper_path_lower_threshold P r (by dsimp [K]; omega) pPath
        exact (pw (high_join (via_symm toP) toW)).elim
      · have toT : Via D (center (bandBlack P d)) (corner t) :=
          upper_path_lower_threshold P r (by dsimp [K]; omega) tPath
        exact (apart (high_join (via_symm toT) toW)).elim
      · exact (noShared d dOld dBand dc wPath).elim
  obtain ⟨x,xt,xh,xo,xj,_⟩ := relay_bond_layer_opposite_removals P r cut.loads cut.bond.flat j cross old band true
  obtain ⟨y,yt,yh,yo,yj,_⟩ := relay_bond_layer_opposite_removals P r cut.loads cut.bond.flat j cross old band false
  have xc := relay_directed_cross P (s := cut.bond.shore) (e := x) (by simp [xt,xh])
  have yc := relay_directed_cross P (s := cut.bond.shore) (e := y) (by simp [yt,yh])
  have xy : x ≠ y := fun eq => by simp [eq,yt] at xt
  have output {a b : Edge G} (ne : a ≠ b)
      (ao : selected P r a) (ab : oldEdgeLayer P r a = j) (aOn : a ∈ cut.ca)
      (ac : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
      (bo : selected P r b) (bb : oldEdgeLayer P r b = j) (bOn : b ∈ cut.bt) (slot : outerT j = some b)
      (bc : cut.bond.shore (left G b) ≠ cut.bond.shore (right G b)) :
      ∃ a b : Edge G, a ≠ b ∧ a ∈ cut.ca ∧ b ∈ cut.bt ∧ outerT j = some b ∧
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
      · exact .inl (source.onceC d dh dOld a aOn ao (dBand.trans ab.symm))
      · exact .inr (Option.some.inj (dh.2.symm.trans slot))
  rcases classify xo xj xc with xa|xb <;> rcases classify yo yj yc with ya|yb
  · exact (xy (source.onceC x xa xo y ya yo (xj.trans yj.symm))).elim
  · exact output xy xo xj xa xc yo yj yb.1 yb.2 yc
  · exact output xy.symm yo yj ya yc xo xj xb.1 xb.2 xc
  · exact (xy (Option.some.inj (xb.2.symm.trans yb.2))).elim

#print axioms GuardedRelayResidual.late_white_successor_outer_pair

end HeZhang.FacialMap.Sphere.Branch222
