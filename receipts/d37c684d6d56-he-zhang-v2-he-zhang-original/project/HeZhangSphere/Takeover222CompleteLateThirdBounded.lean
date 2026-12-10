import HeZhangSphere.Takeover222CompleteLateLongTerminal
import HeZhangSphere.Takeover222CompleteLateShortCap
import HeZhangSphere.Takeover222CompleteLateLong

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private RelayBond.bounded_or_crosses_next from HeZhangSphere.Takeover222CompleteUpperEntry
open private isolated_high_corner from HeZhangSphere.Takeover222CompleteOuterTerminal
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private flat_white_is_peak from HeZhangSphere.Takeover222CompleteUpperShore

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- In the bounded long third-saddle window, every strict white
belongs to the adjacent late integer cap. Its actual entrance
already fixes the other rim potentials above the bond. -/
theorem GuardedRelayResidual.no_bounded_long_third_late_mother_cut
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t q : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (third : Third P r q v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (startT : RelayNight222OuterStart P r v w t outerT)
    (early : level P r u < cut.bond.firstLayer)
    (late : cut.bond.firstLayer = level P r v) (long : level P r v < level P r w)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z)
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) : False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let K := 6*k+4
  obtain ⟨tSide,heightT,allHigh⟩ := cut.bounded_long_late_is_outer_cap P r part ac bc cc qa qb qc ra sq none
    noThree uv pb tc first second source record startT early late long past near mother bounded
  have tr : t ≠ r := by
    intro eq
    have h : height P r (corner t) = 0 := eq.symm ▸ root_height P r
    omega
  have low (x : Fin n) (xt : x ∈ t.val) : height P r (center x) ≤ K := by
    have bound := zero_arity_centers P r tr second.integer x xt
    have rad := height_of_radius P r xt
    dsimp [K]
    cases color : P.part x <;> simp [phase,color] at rad <;> omega
  have wOff : w ∉ t.val := by
    intro on
    have h := low w on
    have mod := height_mod P r (center w)
    dsimp [K] at h
    unfold level at long late
    cases col : P.part w <;> simp [phase,col] at mod <;> omega
  obtain ⟨x,xt,xWhite,_,xValue,rim,_⟩ :=
    cut.late_third_cap_rim P r part ac bc cc ra none pb tc second third.black wOff source early late tSide heightT
  obtain ⟨move,cross,_⟩ := cut.late_source_end_nonroot P r source late tSide bounded
  obtain ⟨a,on,old,band,_⟩ := cut.late_floor_source_withdrawal P r source late
  have eq := Option.some.inj (move.oldSlot.symm.trans a.oldSlot)
  have vValue := cut.third_late_center_ge_band_of_source P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second third source early late on old band (eq ▸ cross)
  apply RelayBond.no_one_white_cap_of_rim_hi P r cut.bond cut.binary cut.unit tSide xt
  · intro y yt yx
    linarith [rim y yt yx]
  · intro y white pure
    have base := cut.late_floor_no_low_strict P r sq first source early late pure
    have someHigh : ∃ g : Face G, y ∈ g.val ∧ 6*k < height P r (corner g) := by
      by_contra! absent
      obtain ⟨L⟩ := link_exists (G := G) y
      have lower := lower_relay_corner_height_ge_layer P r (rfl : level P r y = level P r y) (L.incident 0)
      have yLayer : level P r y = k := by have := absent _ (L.incident 0); omega
      have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
      have eq := unique y (flat_white_is_peak P r white yLayer absent)
      rw [eq] at yLayer
      omega
    obtain ⟨g,yg,high⟩ := someHigh
    have route := allHigh g high (pure g yg)
    exact (isolated_high_corner P r low route) ▸ yg

/-- No actual mother-component cut starts on the strictly late
one-third saddle floor when its common arm continues. -/
theorem GuardedRelayResidual.no_long_third_late_mother_cut
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t q : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (third : Third P r q v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (startT : RelayNight222OuterStart P r v w t outerT)
    (starts : RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV)
    (early : level P r u < cut.bond.firstLayer)
    (late : cut.bond.firstLayer = level P r v) (long : level P r v < level P r w)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z) : False := by
  have bounded := (RelayBond.bounded_or_crosses_next P r cut.bond).resolve_right (by
    rintro ⟨e,cross,old,band⟩
    by_cases top : level P r w = level P r v+1
    · exact cut.no_terminal_third_late_successor_crossing P r part ac bc cc qa qb qc ra sq none uv pb tc
        first second third source record startT starts early late top past near mother cross old band
    · exact cut.no_long_third_late_successor_crossing P r part ac bc cc qa qb qc ra sq none uv pb tc
        first second third source record startT starts early late (by omega) past near mother cross old band)
  exact cut.no_bounded_long_third_late_mother_cut P r part ac bc cc qa qb qc ra sq none noThree uv pb tc
    first second third source record startT early late long past near mother bounded

#print axioms GuardedRelayResidual.no_bounded_long_third_late_mother_cut
#print axioms GuardedRelayResidual.no_long_third_late_mother_cut

end HeZhang.FacialMap.Sphere.Branch222
