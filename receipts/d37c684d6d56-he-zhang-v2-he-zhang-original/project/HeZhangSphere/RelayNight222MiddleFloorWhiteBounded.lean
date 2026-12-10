import HeZhangSphere.RelayNight222MiddleFloorPorts
import HeZhangSphere.RelayNight222MiddleFloorWhiteAnchor

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private flat_white_is_peak from HeZhangSphere.Takeover222CompleteUpperShore
open private no_deep_integer_bounded_bond from HeZhangSphere.Takeover222CompleteUpperBounded
open private isolated_high_corner from HeZhangSphere.Takeover222CompleteOuterTerminal
open private integer_cap_white_exits_le_one from HeZhangSphere.RelayNight222MiddleCaps
open private bounded_high_corner_shore from HeZhangSphere.RelayNight222MiddleFloorWidth
open private two_thirds_only_high_corners from HeZhangSphere.RelayNight222MiddleFloorPorts
open private cross_iff_slots from HeZhangSphere.Branch222FractionalCutLowTrace

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem bounded_white_first_common_side
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (uk : cut.bond.firstLayer = level P r u) (vk : cut.bond.firstLayer = level P r v)
    (white : P.part v = true)
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) :
    ∀ g : Face G, w ∈ g.val → cut.bond.shore g = cut.bond.shore t := by
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let D (z : Site G) := 6*k+4 < height P r z
  have vHeight : height P r (center v) = 6*k+4 := by
    have mod := height_mod P r (center v)
    simp [phase,white] at mod
    unfold level at vk
    dsimp [k]
    omega
  have ordered : height P r (center u) ≤ height P r (center v) := by
    have rem := height_mod P r (center u)
    unfold level at uk
    cases color : P.part u <;> simp [phase,color] at rem <;> omega
  obtain ⟨_,noPT,_,tw⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second different ordered (ordered.trans vHeight.le)
  have noTW : ¬Via D (corner t) (center w) := fun path =>
    (Nat.not_lt_of_ge vHeight.le) (tw.mp path)
  have ord := uk.symm.trans_le vk.le
  have wHigh : k < level P r w := uk.trans_lt
    (upper_arm_floor P r (relay_shared_floors P r first second different ord).1)
  have proper := classColor_proper part ac bc cc
  obtain ⟨_,_,portA,portC,_,_,_,bands⟩ := source.ports
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  have edge := RelayWalk.white_saddle_added_component_edge P r proper cut.walkB first second portA portC
    bands none unique uk.symm vk.symm wHigh white
  obtain ⟨e,on,a,b,side,new,_,toT,toW⟩ := edge noPT noTW
  have aSide := bounded_high_corner_shore P r bounded toT
  have live := cut.added_edge_load_one P r new (.inr (.inl on))
  have bSide : s b = s a := by
    have same (x : Bool) : s a = x → s b = x := by
      intro ax
      by_contra differs
      have gt : cut.bond.shore a ≠ cut.bond.shore b := by change s a ≠ s b; rw [ax]; exact Ne.symm differs
      have cross := (cross_iff_slots (s := s) side).mpr gt
      obtain ⟨leftValue,rightValue⟩ := cut.bond.flat e cross
      unfold load at live
      rw [leftValue,rightValue] at live
      split at live <;> linarith
    exact same (s a) rfl
  intro g wg
  have gh : D (corner g) := by
    have rad := height_of_radius P r wg
    have mod := height_mod P r (center w)
    dsimp [D]
    unfold level at wHigh
    cases col : P.part w <;> simp [phase,col] at rad mod <;> omega
  have toG : Via D (corner b) (corner g) :=
    ⟨toW.1,toW.2.tail ⟨Spoke.back wg,(via_symm toW).1,gh⟩⟩
  exact (bounded_high_corner_shore P r bounded toG).symm.trans (bSide.trans aSide)

/-- A bounded common first-floor cut cannot have an exterior source
withdrawal at a black third and a white two-thirds saddle. -/
theorem GuardedRelayResidual.no_bounded_same_first_third_white_source_cut
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (sep : ¬AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t q : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (third : Third P r q u)
    (uk : cut.bond.firstLayer = level P r u) (vk : cut.bond.firstLayer = level P r v)
    (white : P.part v = true)
    {a : Edge G} (fromSource : a ∈ cut.ab ∨ a ∈ cut.ca)
    (aOld : selected P r a) (aCross : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (aLayer : oldEdgeLayer P r a = cut.bond.firstLayer)
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) : False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let D (z : Site G) := 6*k+4 < height P r z
  let S (x : Fin n) := decide (k < level P r x ∧ Strict s (!s r) x)
  have ord : level P r u ≤ level P r v := uk.symm.trans_le vk.le
  have floor : k = min (level P r u) (level P r v) := uk.trans (min_eq_left ord).symm
  have vHeight : height P r (center v) = 6*k+4 := by
    have rem := height_mod P r (center v)
    simp [phase,white] at rem
    unfold level at vk
    dsimp [k]
    omega
  have uHeight : height P r (center u) = 6*k+2 := by
    have rem := height_mod P r (center u)
    simp [phase,third.black] at rem
    unfold level at uk
    dsimp [k]
    omega
  obtain ⟨cover,noPT,noPW,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second different (uHeight.trans_le (by omega)) (show height P r (center u) ≤ 6*k+4 by omega)
  have wLayer : k < level P r w := uk.trans_lt
    (upper_arm_floor P r (relay_shared_floors P r first second different ord).1)
  have wSide := bounded_white_first_common_side P r part ac bc cc qa qb qc ra sq none different pb tc
    first second cut source uk vk white bounded
  have wFaces (g : Face G) (wg : w ∈ g.val) : D (corner g) := by
    have rad := height_of_radius P r wg
    have mod := height_mod P r (center w)
    dsimp [D]
    unfold level at wLayer
    cases col : P.part w <;> simp [phase,col] at rad mod <;> omega
  obtain ⟨L⟩ := link_exists (G := G) w
  have highCover (g : Face G) (gh : 6*k < height P r (corner g)) :
      (Via D (corner g) (corner p) ∧ s g = s p) ∨ s g = s t := by
    have gHigh : D (corner g) := by
      have rem := height_mod P r (corner g)
      simp [phase] at rem
      dsimp [D]
      omega
    rcases cover _ gHigh with toP|toT|toW
    · exact .inl ⟨toP,bounded_high_corner_shore P r bounded toP⟩
    · exact .inr (bounded_high_corner_shore P r bounded toT)
    · let z := L.face 0
      have wz := L.incident 0
      have h := wFaces z wz
      have into : Via D (corner g) (corner z) :=
        ⟨toW.1,toW.2.tail ⟨Spoke.back wz,(via_symm toW).1,h⟩⟩
      exact .inr ((bounded_high_corner_shore P r bounded into).trans (wSide _ wz))
  have pureAt := cut.first_saddle_no_strict_low P r part ac bc cc sq different first second source floor
  obtain ⟨anchor,vValue,fanSafe⟩ := cut.same_first_third_white_port_values P r part ac bc cc ra sq
    different source third first uk vk white fromSource aOld aCross aLayer
  have width := cut.bounded_first_saddle_high_width P r part ac bc cc qa qb qc ra sq none different pb tc
    first second source floor pureAt fanSafe bounded
  have noEar := no_full_ear_after_both_mixed_saddles P r sq different first second
    (show max (level P r u) (level P r v) ≤ k by omega)
  obtain ⟨aSide,cSide⟩ := cut.bounded_first_source_sides P r source bounded
  let hit (es : List (Edge G)) := ∃ e ∈ es, selected P r e ∧ oldEdgeLayer P r e = k ∧ s (left G e) ≠ s (right G e)
  have noSource {es : List (Edge G)} (absent : ¬hit es) (e : Edge G) (on : e ∈ es)
      (old : selected P r e) (layer : oldEdgeLayer P r e = k) : s (left G e) = s (right G e) :=
    Classical.byContradiction (fun cross => absent ⟨e,on,old,layer,cross⟩)
  have highZero : boundaryLength (G := G) S = 0 := by
    apply Nat.eq_zero_of_le_zero
    have collapsed : boundaryLength (G := G) S ≤ 3*(fullEars P r (k+1)).card := by
      apply width.2
      by_cases onT : hit cut.ca
      · by_cases onP : hit cut.ab
        · right
          right
          have pSide := aSide.mpr onP
          have tSide := cSide.mpr onT
          have above (g : Face G) (gh : 6*k < height P r (corner g)) : s g = !s r :=
            (highCover g gh).elim (fun h => h.2.trans pSide) (fun h => h.trans tSide)
          exact ⟨u,third.black,uk.symm,
            cut.strict_first_third_with_upper_shore P r part ac bc cc qa qb qc ra sq none different
              pb tc first second source third uk.symm (.inr ⟨vk.symm,white⟩) above,
            fun q uq => (third.flat q uq).trans ((Third.corner_height_eq_layer P r third).trans
              (congrArg (fun j => 6*j) uk.symm))⟩
        · left
          exact noSource onP
      · right
        exact .inl (noSource onT)
    simpa [noEar] using collapsed
  obtain ⟨low,lowMem⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  have out : S low = false := by
    apply decide_eq_false
    intro pure
    exact (by decide : ∀ b : Bool, b ≠ !b) _ (pure.2 r lowMem)
  have empty (x : Fin n) (hx : k < level P r x) (strict : Strict s (!s r) x) : False := by
    have pos := at_least_three_crossings (G := G) S ⟨x,decide_eq_true ⟨hx,strict⟩⟩ ⟨low,out⟩
    omega
  have tRoot : s t = s r := by
    by_contra off
    have tOpp := (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ off
    have pure : Strict s (!s r) w := fun g wg => (wSide g wg).trans tOpp
    exact empty w wLayer pure
  have pOpp : s p = !s r := by
    rcases fromSource with aOn|cOn
    · exact aSide.mpr ⟨a,aOn,aOld,aLayer,aCross⟩
    · exact ((by decide : ∀ b : Bool, b ≠ !b) _
        (tRoot.symm.trans (cSide.mpr ⟨a,cOn,aOld,aLayer,aCross⟩))).elim
  have hp : height P r (corner p) = 6*(k+1) := by
    obtain ⟨g,gh,strand⟩ := first.integerArm
    have gh' := gh.trans (congrArg (fun j => 6*(j+1)) uk.symm)
    have high := (via_symm (strand_above P r strand (show 6*(k+1)-1 < height P r (corner g) by omega))).1
    change 6*(k+1)-1 < height P r (corner p) at high
    have mod := height_mod P r (corner p)
    simp [phase] at mod
    apply Nat.le_antisymm ?_ (by omega)
    apply Nat.le_of_not_gt
    intro counter
    have narrow : boundaryLength (G := G) S ≤ 3 := by rw [highZero]; decide
    exact no_deep_integer_bounded_bond P r cut.bond bounded (by omega) pOpp narrow noThree
  have pr : p ≠ r := by intro eq; rw [eq,root_height] at hp; omega
  have point (g : Face G) (high : 6*k < height P r (corner g)) (nonroot : s g = !s r) : g = p := by
    rcases highCover g high with ⟨toP,_⟩|eq
    · apply isolated_high_corner P r ?_ toP
      intro x xp
      have below := zero_arity_centers P r pr first.integer x xp
      have radius := height_of_radius P r xp
      cases col : P.part x <;> simp [phase,col] at radius <;> omega
    · exact ((by decide : ∀ b : Bool, b ≠ !b) _ ((eq.trans tRoot).symm.trans nonroot)).elim
  have whiteOn (x : Fin n) (white : P.part x = true) (strict : Strict s (!s r) x) : x ∈ p.val := by
    have lev : level P r x = k := le_antisymm (Nat.le_of_not_gt (fun hi => empty x hi strict)) (pureAt x strict)
    have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
    obtain ⟨g,xg,hi⟩ : ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g) := by
      apply Classical.byContradiction
      intro absent
      have flat (g : Face G) (xg : x ∈ g.val) : height P r (corner g) ≤ 6*k :=
        Nat.le_of_not_gt (fun h => absent ⟨g,xg,h⟩)
      exact (Nat.ne_of_gt wLayer) (unique x (flat_white_is_peak P r white lev flat) ▸ lev)
    exact point g hi (strict g xg) ▸ xg
  have offLate : v ∉ p.val := by
    intro vp
    cases second.port with
    | third _ _ _ _ th _ _ _ _ => simp [th.black] at white
    | twoThirds two neq bA vA bB vB outer inner =>
      obtain ⟨_,j,_,qh,vh⟩ := two_thirds_trace P r two
      have lev : height P r (center v)/6 = k := vk.symm
      have eq : j = k := by omega
      have qH := qh.trans (congrArg (fun j => 6*j) eq)
      rcases two_thirds_only_high_corners P r two neq bA bB vA vB qH vp (by omega : 6*k < height P r (corner p))
        with own|common
      · exact noPT (strand_above P r (own.symm ▸ outer) (by omega : 6*k+4 < height P r (corner p)))
      · exact noPW (strand_above P r (common.symm ▸ inner) (by omega : 6*k+4 < height P r (corner p)))
  obtain ⟨x,xp,_,xLow,rim⟩ := cut.first_third_shallow_outer_rim P r part ac bc cc qa qb qc ra sq none
    different pb tc first second source third ord (.inr white)
    (hp.trans (congrArg (fun j => 6*(j+1)) uk)) offLate anchor
  let W := (crossings (G := G) (pureShore s (!s r))).filter (fun d => P.part d.val.1)
  let C := (crossings (G := G) (pureShore s (!s r))).filter (fun d => P.part d.val.1 ∧ d.val.1 ∈ p.val)
  have few : C.card ≤ 1 := integer_cap_white_exits_le_one P r cut.bond cut.binary pOpp xp xLow rim
  have contain : W ⊆ C := by
    intro d mem
    obtain ⟨edge,white⟩ := Finset.mem_filter.mp mem
    have strict : Strict s (!s r) d.val.1 := of_decide_eq_true (mem_crossings.mp edge).1
    exact Finset.mem_filter.mpr ⟨edge,white,whiteOn _ white strict⟩
  have upper := Finset.card_le_card contain
  have lower : 3 ≤ W.card := cut.bond.strict_white_exit_count_ge_three P r part ac bc cc sq sep noThree cut.unit
  omega

#print axioms GuardedRelayResidual.no_bounded_same_first_third_white_source_cut

end HeZhang.FacialMap.Sphere.Branch222
