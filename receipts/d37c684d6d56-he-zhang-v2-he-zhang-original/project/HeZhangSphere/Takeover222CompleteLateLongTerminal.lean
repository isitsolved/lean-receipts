import HeZhangSphere.Takeover222CompleteLateLongWidth
import HeZhangSphere.Takeover222CompleteLateShort

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private strict_above_bounded no_bounded_large_high no_deep_integer_bounded_bond
  from HeZhangSphere.Takeover222CompleteUpperBounded
open private spoke_shore_constant from HeZhangSphere.Branch222RelayLowerShore
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private flat_white_is_peak from HeZhangSphere.Takeover222CompleteUpperShore
open private StrandSlots.corner_height from HeZhangSphere.Takeover222CompleteOuterTerminal

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A bounded long late omission ends at the adjacent late
integer cap. Every high nonroot face lies in that cap. -/
theorem GuardedRelayResidual.bounded_long_late_is_outer_cap
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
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
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) :
    let k := cut.bond.firstLayer
    let s := cut.bond.shore
    let E (a : Site G) := 6*k+4 < height P r a
    s t = !s r ∧ height P r (corner t) = 6*(k+1) ∧
    (∀ g, 6*k < height P r (corner g) → s g = !s r → Via E (corner g) (corner t)) := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let K := 6*k+4
  let E (a : Site G) := K < height P r a
  let D (a : Site G) := H < height P r a
  have width := cut.bounded_long_late_width P r part ac bc cc qa qb qc ra sq none uv pb tc first second
    source record early late long past near mother bounded
  have cap (atT : s t = !s r) : height P r (corner t) = 6*(k+1) := by
    have proper := classColor_proper part ac bc cc
    have r0 : classColor (G := G) A B r = 0 := by simp [classColor,ra]
    have tc' : classColor A B t = 2 := (main_class_C_iff part).mpr tc
    have ne : classColor A B t ≠ classColor A B r := by rw [tc',r0]; decide
    obtain ⟨q,port,plan⟩ := startT
    have start := port.seed_height P r proper ne none
    have height := (StrandSlots.corner_height P r plan).1
    have mod := height_mod P r (corner t)
    simp [phase] at mod
    by_contra off
    exact no_deep_integer_bounded_bond P r cut.bond bounded (by dsimp [k] at *; omega) atT (by omega) noThree
  have kLT : k < level P r w := late.trans_lt long
  have noW (atW : Strict s (!s r) w) : False := by
    let R (x : Fin n) := decide (k < level P r x ∧ Strict s (!s r) x)
    have wOn : R w = true := decide_eq_true ⟨kLT,atW⟩
    obtain ⟨x,xr⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
    have off : R x = false := by
      apply decide_eq_false
      intro h
      exact (by decide : ∀ a : Bool, a ≠ !a) _ (h.2 r xr)
    have low := at_least_three_crossings (G := G) R ⟨w,wOn⟩ ⟨x,off⟩
    change 3 ≤ boundaryLength (G := G) R at low
    change boundaryLength (G := G) R = 0 at width
    omega
  have uLow : height P r (center u) ≤ K := by dsimp [K]; omega
  have vLow : height P r (center v) ≤ K := by
    have mod := height_mod P r (center v)
    dsimp [K]
    unfold level at late
    cases col : P.part v <;> simp [phase,col] at mod <;> omega
  obtain ⟨cover,_,_,_⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv uLow vLow
  obtain ⟨off,_⟩ := cut.late_mother_no_early_source P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second early late.le past near mother
  have lo : H ≤ K := by dsimp [K]; omega
  have weak {a b : Site G} (route : Via E a b) : Via D a b :=
    ⟨lo.trans_lt route.1,route.2.mono (fun _ _ step => ⟨step.1,lo.trans_lt step.2.1,lo.trans_lt step.2.2⟩)⟩
  have strict (y : Fin n) (yh : E (center y)) (g : Face G) (yg : y ∈ g.val) : Strict s (s g) y := by
    apply strict_above_bounded P r bounded ?_ yg
    have mod := height_mod P r (center y)
    dsimp [E,K] at yh
    unfold level
    cases col : P.part y <;> simp [phase,col] at mod <;> omega
  have locate (g : Face G) (gHigh : 6*k < height P r (corner g)) (opp : s g = !s r) :
      s t = !s r ∧ Via E (corner g) (corner t) := by
    have mod := height_mod P r (corner g)
    simp [phase] at mod
    have gh : E (corner g) := by dsimp [E,K]; omega
    rcases cover _ gh with dest|dest|dest
    · exact (off g opp (weak dest)).elim
    · exact ⟨(spoke_shore_constant (D := E) strict dest).symm.trans opp,dest⟩
    · obtain ⟨L⟩ := link_exists (G := G) w
      have height := lower_relay_corner_height_ge_layer P r (rfl : level P r w = level P r w) (L.incident 0)
      have highF : E (corner (L.face 0)) := by dsimp [E,K]; omega
      have wh := (via_symm dest).1
      have toF : Via E (corner g) (corner (L.face 0)) := ⟨gh,dest.2.tail ⟨.back (L.incident 0),wh,highF⟩⟩
      have side := (spoke_shore_constant (D := E) strict toF).symm.trans opp
      exact (noW (side ▸ strict w wh _ (L.incident 0))).elim
  have existsHigh : ∃ g : Face G, 6*k < height P r (corner g) ∧ s g = !s r := by
    apply Classical.byContradiction
    intro absent
    push_neg at absent
    apply RelayBond.not_unique_strict_white P r part ac bc cc cut.bond cut.unit (z := w)
    intro x white pure
    have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
    obtain ⟨L⟩ := link_exists (G := G) x
    have pureAt := cut.late_floor_no_low_strict P r sq first source early late pure
    have low (g : Face G) (xg : x ∈ g.val) : height P r (corner g) ≤ 6*k :=
      Nat.le_of_not_gt (fun high => absent g high (pure g xg))
    have height := lower_relay_corner_height_ge_layer P r (rfl : level P r x = level P r x) (L.incident 0)
    have xLayer : level P r x = k := by have := low _ (L.incident 0); omega
    exact unique x (flat_white_is_peak P r white xLayer low)
  obtain ⟨g,gHigh,opp⟩ := existsHigh
  have tSide := (locate g gHigh opp).1
  exact ⟨tSide,cap tSide,fun g gHigh opp => (locate g gHigh opp).2⟩

#print axioms GuardedRelayResidual.bounded_long_late_is_outer_cap

end HeZhang.FacialMap.Sphere.Branch222
