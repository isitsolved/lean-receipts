import HeZhangSphere.Takeover222CompleteEarlyWhiteBounded
import HeZhangSphere.Takeover222CompleteEarlyWhiteCompensation
import HeZhangSphere.Takeover222CompleteEarlyWhiteTransition

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private RelayBond.bounded_or_crosses_next from HeZhangSphere.Takeover222CompleteUpperEntry
open private two_face_vertices strict_above_bounded from HeZhangSphere.Takeover222CompleteUpperBounded
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private flat_white_is_peak from HeZhangSphere.Takeover222CompleteUpperShore
open private third_lost_white_count ringWhite ringBlack ringUpperBlack_card_le from HeZhangSphere.RelayNight222MiddleBounded
open private relay_night_mixed_ended_ray from HeZhangSphere.RelayNight222Concavity
open private bandBlack from HeZhangSphere.Sprint222CommonDifferent
open private rollback_nonnegative_of_ring_balance from HeZhangSphere.Takeover222CompleteLateWhiteCharge
open private rollback_nonnegative_with_reserve from HeZhangSphere.Takeover222CompleteEarlyWhiteCompensation
open private early_white_relabel_black_transition from HeZhangSphere.Takeover222CompleteEarlyWhiteTransition

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- At the unequal first white saddle, clearing the actual exterior successor
seed leaves either one unit of charge or only one ring defect. In both cases
the upper shore containing the later integer peak has boundary at most three. -/
theorem GuardedRelayResidual.no_spanning_unequal_early_white_cut
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (white : P.part u = true)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (outer : RelayNight222OuterStart P r u w p outerP)
    (startT : RelayNight222OuterStart P r v w t outerT)
    (starts : RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV)
    (inner : RelayNight222InnerSeed P r u w innerU)
    (atFloor : cut.bond.firstLayer = level P r u) (early : level P r u < level P r v)
    {e : Edge G} (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (old : selected P r e) (band : oldEdgeLayer P r e = cut.bond.firstLayer+1) : False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  have ku : k = level P r u := atFloor
  have atMin := atFloor.trans (min_eq_left early.le).symm
  have whiteU : level P r u = k → P.part u = true := fun _ => white
  have whiteV : level P r v = k → P.part v = true := fun eq => (by omega : False).elim
  obtain ⟨eA,fromA,eC,_,_,_,_,pair⟩ := cut.white_first_floor_source_pair P r first second atMin whiteU whiteV
  obtain ⟨aCross,aOld,aLayer⟩ := (pair eA).mpr (.inl rfl)
  obtain ⟨q,a,g,h,b,x,d,f,two,ug,uh,bg,bh,gh,gHeight,hHeight,gSide,hSide,gStrand,hStrand,g2,h1,entry,
    reg,wedge,df,hd,hf,_,_,both,all⟩ := cut.early_white_successor_seeds P r part ac bc cc qa qb qc ra sq none
      uv pb tc first second white source record outer startT starts inner atFloor early
      (.inl fromA) aOld aCross aLayer cross old band
  let S (g : Face G) := if g = h then s r else s g
  have sr : S r = s r := by simp [S]
  obtain ⟨bounded,tMark⟩ := cut.early_white_clear_successor_seed P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second white atFloor early gh gHeight hHeight gSide hSide gStrand hStrand
    reg wedge df hd hf both all
  have pureAt (y : Fin n) (pure : Strict S (!S r) y) : k ≤ level P r y := by
    apply cut.white_first_floor_no_strict_low P r part ac bc cc sq uv first second source atMin whiteU whiteV
    intro g yg
    have mark := pure g yg
    by_cases gh : g = h
    · have clash : s r ≠ !s r := by cases s r <;> decide
      exact (clash (by simpa [S,gh,sr] using mark)).elim
    · simpa [S,gh,sr] using mark
  have below (g : Face G) (low : height P r (corner g) < 6*k) : S g = S r := by
    have root : s g = s r := cut.bond.root_shore_below_first_layer P r low
    by_cases gh : g = h <;> simp [S,gh,sr,root]
  have bLevel : level P r b = k := by
    obtain ⟨_,i,_,qh,ul⟩ := two_thirds_trace P r two
    have rad := height_of_radius P r two.fan.2.1
    have hi := fan_black_high P r two.fan b two.fan.2.1 two.fan.1
    simp [phase,two.fan.1] at rad
    rw [ku]
    unfold level
    omega
  have fanAbove := cut.unequal_first_white_fan_safe P r part ac bc cc qa qb qc ra sq none uv pb tc
    first second source record atFloor early white (.inl fromA) aOld aCross aLayer two.fan bLevel
  obtain ⟨chargeS,compensates⟩ := cut.early_white_successor_compensation P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second source atFloor early two ug uh bg bh gh gHeight hHeight hStrand g2 h1 entry
    reg wedge hSide fanAbove df hd hf both pair fromA
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  have wHigh := upper_arm_floor P r (relay_shared_floors P r first second uv early.le).1
  have highWhite (x : Fin n) (whiteX : P.part x = true) (lev : level P r x = k) :
      ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g) := by
    apply Classical.byContradiction
    intro absent
    have flat (f : Face G) (xf : x ∈ f.val) : height P r (corner f) ≤ 6*k :=
      Nat.le_of_not_gt (fun hi => absent ⟨f,xf,hi⟩)
    have eq := unique x (flat_white_is_peak P r whiteX lev flat)
    rw [eq] at lev
    omega
  have transition := early_white_relabel_black_transition P r part ac bc cc qa qb qc ra sq none uv pb tc
    first second white cut source atFloor early two ug uh bg bh gh g2 hHeight entry hSide reg wedge
    df hd hf both pair fromA bounded
  let T (g : Face G) := if 6*k < height P r (corner g) then S g else S r
  have chargeT : 0 ≤ charge P T (!T r) := by
    have sub := ringUpperBlack_card_le P r S k
    rcases compensates with gain|noCA
    · let D : Finset (Fin n) := {b,bandBlack P eC}
      have dc : D.card ≤ 2 := by
        calc
          D.card ≤ ({bandBlack P eC} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by simp
      have count := third_lost_white_count P r (s := S) (k := k) D highWhite (by
        intro z black lev low high
        exact (transition z black lev low high).imp id (by
          rintro (rfl|rfl) <;> simp [D]))
      have loss : (ringWhite P r S k).card ≤ (ringBlack P r S k).card + 1 := by omega
      apply rollback_nonnegative_with_reserve P r (reserve := 1) _ pureAt below loss
      exact gain
    · have count := third_lost_white_count P r (s := S) (k := k) {b} highWhite (by
        intro z black lev low high
        rcases transition z black lev low high with pure|eq|eq
        · exact .inl pure
        · exact .inr (Finset.mem_singleton.mpr eq)
        · obtain ⟨g,zg,gH,mark⟩ := high
          have root := noCA g (eq ▸ zg) gH
          have clash : S r ≠ !S r := by cases S r <;> decide
          exact (clash (root.symm.trans mark)).elim)
      have loss : (ringWhite P r S k).card ≤ (ringBlack P r S k).card := by
        rw [Finset.card_singleton] at count
        omega
      exact rollback_nonnegative_of_ring_balance P r chargeS pureAt below loss
  obtain ⟨upper,kept⟩ := lower_bond_upper_rollback P r (s := S) (k := k) bounded
  have ears := relay_night_middle_full_ears_le_one P r sq (relay_night_mixed_ended_ray P r first) ku.symm.le
  let R := highShore P r T k
  have width := original_cut_boundary_le_ear_history P r upper (h := k+1) (by omega) le_rfl
  change (boundaryLength (G := G) R : ℤ) ≤ -3*charge P T (!T r)+3*((fullEars P r (k+1)).card : ℤ) at width
  have width3 : boundaryLength (G := G) R ≤ 3 := by omega
  obtain ⟨tSeed,tHeight,tPath⟩ := second.integerArm
  have tDeep := (via_symm (strand_above P r tPath
    (show 6*(k+2)-1 < height P r (corner tSeed) by omega))).1
  have tIn {z : Fin n} (zt : z ∈ t.val) : R z = true := by
    have rad := height_of_radius P r zt
    have deep : k < level P r z := by
      unfold level
      cases col : P.part z <;> simp [phase,col] at rad <;> omega
    have strict : Strict S (!S r) z := tMark ▸ strict_above_bounded P r bounded deep zt
    exact decide_eq_true ⟨deep,(kept z deep).mpr strict⟩
  have rootOut {z : Fin n} (zr : z ∈ r.val) : R z = false := by
    apply decide_eq_false
    intro on
    have mark := on.2 r zr
    cases h : T r <;> simp [h] at mark
  obtain ⟨a,b,atOn,bt,ab⟩ := two_face_vertices t
  obtain ⟨x,y,xr,yr,xy⟩ := two_face_vertices r
  have widthLower := at_least_three_crossings (G := G) R ⟨a,tIn atOn⟩ ⟨x,rootOut xr⟩
  exact noThree ⟨R,by omega,⟨a,b,tIn atOn,tIn bt,ab⟩,⟨x,y,by simp [rootOut xr],by simp [rootOut yr],xy⟩⟩

/-- An actual mixed relay omission cannot start at a strictly earlier white saddle. -/
theorem GuardedRelayResidual.no_unequal_first_white_outer_source_cut
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (white : P.part u = true)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (outer : RelayNight222OuterStart P r u w p outerP)
    (startT : RelayNight222OuterStart P r v w t outerT)
    (starts : RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV)
    (inner : RelayNight222InnerSeed P r u w innerU)
    (atFloor : cut.bond.firstLayer = level P r u) (early : level P r u < level P r v) : False := by
  rcases RelayBond.bounded_or_crosses_next P r cut.bond with bounded|⟨e,cross,old,band⟩
  · exact cut.no_bounded_unequal_early_white_cut P r part ac bc cc qa qb qc ra sq none noThree
      uv pb tc first second white source record inner atFloor early bounded
  · exact cut.no_spanning_unequal_early_white_cut P r part ac bc cc qa qb qc ra sq none noThree
      uv pb tc first second white source record outer startT starts inner atFloor early cross old band

#print axioms GuardedRelayResidual.no_spanning_unequal_early_white_cut
#print axioms GuardedRelayResidual.no_unequal_first_white_outer_source_cut

end HeZhang.FacialMap.Sphere.Branch222
