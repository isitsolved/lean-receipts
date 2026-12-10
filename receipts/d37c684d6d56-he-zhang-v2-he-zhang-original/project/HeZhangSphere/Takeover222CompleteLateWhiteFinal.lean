import HeZhangSphere.Takeover222CompleteLateWhiteTransition
import HeZhangSphere.Takeover222CompleteLateWhiteCharge
import HeZhangSphere.Takeover222CompleteLateWhiteBounded
import HeZhangSphere.Takeover222CompleteLateThirdBounded

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private white_late_source_fan_value from HeZhangSphere.Takeover222CompleteLateWhiteSourceDefect
open private exterior_seed_clear_charge rollback_nonnegative_of_ring_balance from HeZhangSphere.Takeover222CompleteLateWhiteCharge
open private late_white_relabel_black_transition from HeZhangSphere.Takeover222CompleteLateWhiteTransition
open private third_lost_white_count ringWhite ringBlack ringUpperBlack_card_le from HeZhangSphere.RelayNight222MiddleBounded
open private flat_white_is_peak from HeZhangSphere.Takeover222CompleteUpperShore
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private RelayBond.bounded_or_crosses_next from HeZhangSphere.Takeover222CompleteUpperEntry

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The only possible successor pair at a white late saddle can be
cleared without losing charge. Rolling back the old saddle ring
then has zero boundary, although the common center remains inside. -/
theorem GuardedRelayResidual.no_spanning_white_late_mother_cut
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (white : P.part v = true)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (outer : RelayNight222OuterStart P r v w t outerT) (inner : RelayNight222InnerSeed P r v w innerV)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    (long : level P r v < level P r w)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z)
    {e : Edge G} (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (old : selected P r e) (band : oldEdgeLayer P r e = cut.bond.firstLayer+1) : False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  obtain ⟨q,a,g,h,b,x,d,f,two,vg,vh,bg,bh,gh,gHeight,hHeight,gSide,hSide,gStrand,hStrand,g1,_,entry,
    reg,wedge,df,hd,hf,_,_,both,all⟩ := cut.late_white_successor_seeds P r part ac bc cc qa qb qc ra sq none
      uv pb tc first second white source record outer inner early late long past near mother cross old (band.trans (by rw [late]))
  let S (g : Face G) := if g = h then s r else s g
  have sr : S r = s r := by simp [S]
  obtain ⟨bounded,wMark,_⟩ := cut.late_white_clear_successor_seed P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second white early late long past near mother gh gHeight hHeight gSide hSide gStrand hStrand
    reg wedge df hd hf both all
  have pureAt (y : Fin n) (pure : Strict S (!S r) y) : k ≤ level P r y := by
    apply cut.late_floor_no_low_strict P r sq first source early late
    intro g yg
    have mark := pure g yg
    by_cases gh : g = h
    · have clash : s r ≠ !s r := by cases s r <;> decide
      exact (clash (by simpa [S,gh,sr] using mark)).elim
    · simpa [S,gh,sr] using mark
  have below (g : Face G) (low : height P r (corner g) < 6*k) : S g = S r := by
    have root : s g = s r := cut.bond.root_shore_below_first_layer P r low
    by_cases gh : g = h <;> simp [S,gh,sr,root]
  obtain ⟨low,on,lc,lo,lb⟩ := cut.white_late_has_source_crossing P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second white record early late long past near mother
  have fanAbove := white_late_source_fan_value P r part ac bc cc qa qb qc ra sq none uv pb tc first second white
    cut source early late past near two vg vh bg bh gh gHeight hHeight on lo lb lc
  have chargeS : 0 ≤ charge P S (!S r) := exterior_seed_clear_charge P r cut two bh vh fanAbove hHeight
    reg wedge hSide df hd hf both
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  have highWhite (y : Fin n) (whiteY : P.part y = true) (lev : level P r y = k) :
      ∃ g : Face G, y ∈ g.val ∧ 6*k < height P r (corner g) := by
    by_contra! absent
    have eq := unique y (flat_white_is_peak P r whiteY lev absent)
    rw [eq] at lev
    omega
  have transition := late_white_relabel_black_transition P r part ac bc cc qa qb qc ra sq none uv pb tc
    first second white cut source record early late long past near mother two vg vh bg bh gh g1 gHeight hHeight
    entry hSide reg wedge df hd hf both bounded
  have chargeLoss := third_lost_white_count P r (s := S) (k := k) {b} highWhite (by
    intro y black lev low high
    exact (transition y black lev low high).imp id (fun eq => Finset.mem_singleton.mpr eq))
  have sub := ringUpperBlack_card_le P r S k
  have loss : (ringWhite P r S k).card ≤ (ringBlack P r S k).card := by
    rw [Finset.card_singleton] at chargeLoss
    omega
  let T (g : Face G) := if 6*k < height P r (corner g) then S g else S r
  have chargeT : 0 ≤ charge P T (!T r) :=
    rollback_nonnegative_of_ring_balance P r chargeS pureAt below loss
  obtain ⟨upper,kept⟩ := lower_bond_upper_rollback P r (s := S) (k := k) bounded
  have ears : fullEars P r (k+1) = ∅ :=
    no_full_ear_after_both_mixed_saddles P r sq uv first second (by dsimp [k]; omega)
  let R := highShore P r T k
  have width := original_cut_boundary_le_ear_history P r upper (h := k+1) (by omega) le_rfl
  change (boundaryLength (G := G) R : ℤ) ≤ -3*charge P T (!T r)+3*((fullEars P r (k+1)).card : ℤ) at width
  rw [ears,Finset.card_empty] at width
  have wk : k < level P r w := late.trans_lt long
  have wIn : R w = true := decide_eq_true ⟨wk,(kept _ wk).mpr wMark⟩
  have vOut : R v = false := by
    apply decide_eq_false
    intro on
    exact (Nat.ne_of_lt on.1) late
  have atLeast := at_least_three_crossings (G := G) R ⟨w,wIn⟩ ⟨v,vOut⟩
  omega

/-- No actual omission starts at a strictly later white saddle in
the component shared with its integer and fractional peaks. -/
theorem GuardedRelayResidual.no_white_late_mother_cut
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (white : P.part v = true)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (outer : RelayNight222OuterStart P r v w t outerT) (inner : RelayNight222InnerSeed P r v w innerV)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z) : False := by
  have long : level P r v < level P r w := by
    rcases second.fractionalArm with short|long
    · obtain ⟨q,third,_⟩ := short
      simp [third.black] at white
    · exact upper_arm_floor P r long
  rcases RelayBond.bounded_or_crosses_next P r cut.bond with bounded|⟨e,cross,old,band⟩
  · exact cut.no_bounded_white_late_mother_cut P r part ac bc cc qa qb qc ra sq none noThree
      uv pb tc first second white source record outer early late long past near mother bounded
  · exact cut.no_spanning_white_late_mother_cut P r part ac bc cc qa qb qc ra sq none
      uv pb tc first second white source record outer inner early late long past near mother cross old band

#print axioms GuardedRelayResidual.no_spanning_white_late_mother_cut
#print axioms GuardedRelayResidual.no_white_late_mother_cut

end HeZhang.FacialMap.Sphere.Branch222
