import HeZhangSphere.RelayNight222MiddleOuter
import HeZhangSphere.RelayNight222MiddleFloorBlack
import HeZhangSphere.Takeover222CompleteBandedOuter
import HeZhangSphere.Takeover222CompleteCutoffClosure
import HeZhangSphere.Takeover222CompleteCloseMiddle

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem relay_night_bounded_or_crosses_next
    {A B C : List (List (Fin n))} {F : Fin n → ℚ}
    {ab bt ca : List (Edge G)} {floor : ℕ} (bond : RelayBond P r A B C F ab bt ca floor) :
    (∀ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) →
      level P r (src G e) ≤ bond.firstLayer ∧ level P r (dst G e) ≤ bond.firstLayer) ∨
    (∃ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) ∧ selected P r e ∧
      oldEdgeLayer P r e = bond.firstLayer+1) := by
  by_cases crosses : ∃ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) ∧ selected P r e ∧
      oldEdgeLayer P r e = bond.firstLayer+1
  · exact .inr crosses
  left
  let k := bond.firstLayer
  let s := bond.shore
  obtain ⟨a,at',ah,_,al,_⟩ := bond.firstCrossings true
  have aCross : s (left G a) ≠ s (right G a) := by
    have directed : s (tail P a) ≠ s (head P a) := by change bond.shore _ ≠ bond.shore _; simp [at',ah]
    cases color : P.part (src G a) <;> simpa [tail,head,color,ne_comm] using directed
  have start : level P r (src G a) < k+1 := by
    unfold oldEdgeLayer at al
    dsimp [k]
    omega
  intro e cross
  change s (left G e) ≠ s (right G e) at cross
  have bSrc : level P r (src G e) ≤ k := by
    by_contra! hi
    obtain ⟨d,dc,old,band⟩ := bond_crosses_intermediate_old_layer P r bond.nonempty bond.proper
      bond.insideConnected bond.outsideConnected aCross cross start (by omega : k+1 ≤ level P r (src G e))
    exact crosses ⟨d,dc,old,band⟩
  refine ⟨bSrc,?_⟩
  by_contra! bad
  have step : level P r (dst G e) ≤ level P r (src G e)+1 := by
    have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
    cases color : P.part (src G e)
    · have := level_step r adj color
      omega
    · have black : P.part (dst G e) = false := by simp [P.cross _ _ adj,color]
      have := level_step r (G.symmetric _ _ adj) black
      omega
  have old : selected P r e := by unfold selected; omega
  have band : oldEdgeLayer P r e = k+1 := by unfold oldEdgeLayer; omega
  exact crosses ⟨e,cross,old,band⟩

/-- An actual withdrawal on one of the two original source trails
crosses the omission bond on the first saddle floor. -/
def RelayNight222FirstWindow {A B C : List (List (Fin n))}
    {u v w : Fin n} {p t : Face G} (cut : GuardedRelayResidual P r A B C u v w p t) : Prop :=
  let s := cut.bond.shore
  let k := cut.bond.firstLayer
  ∃ e : Edge G, (e ∈ cut.ab ∨ e ∈ cut.ca) ∧ s (left G e) ≠ s (right G e) ∧
    selected P r e ∧ oldEdgeLayer P r e = k


def RelayNight222RemainingWindows {A B C : List (List (Fin n))}
    {u v w : Fin n} {p t : Face G} (cut : GuardedRelayResidual P r A B C u v w p t) : Prop :=
  let k := cut.bond.firstLayer
  (k = level P r u ∧ RelayNight222FirstWindow P r cut) ∨
  (level P r u < k ∧ k = level P r v)


def RelayNight222OrderedOmission {A B C : List (List (Fin n))}
    (u v w : Fin n) (p t : Face G) : Prop :=
  level P r u ≤ level P r v ∧
  ∃ cut : GuardedRelayResidual P r A B C u v w p t,
    Nonempty (RelayNight222Sources P r u v cut) ∧ FullRelayRecord P r cut ∧
    RelaySaddleEntries P r u v w p t cut.ab cut.ca ∧
    (∃ outerP outerT innerU innerV,
      (∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e) ∧
      RelayNight222OuterStart P r u w p outerP ∧ RelayNight222OuterStart P r v w t outerT ∧
      RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV) ∧
    RelayNight222RemainingWindows P r cut

/-- Construct the candidate in saddle-floor order and apply the
middle and upper exclusions to that same matched obstruction. -/
theorem mixed_relay_forces_or_ordered_windows
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) :
    cfSize G (2*A.length+B.length) ∨
      RelayNight222OrderedOmission P r (A := A) (B := B) (C := C) u v w p t ∨
      RelayNight222OrderedOmission P r (A := A) (B := C) (C := B) v u w t p := by
  have orderedCase {B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
      (bc : CoversOnce B) (cc : CoversOnce C) (qb : squares B = 2) (qc : squares C = 2)
      {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
      (first : MixedExit P r u p w) (second : MixedExit P r v t w)
      (order : level P r u ≤ level P r v) :
      cfSize G (2*A.length+B.length) ∨
        RelayNight222OrderedOmission P r (A := A) (B := B) (C := C) u v w p t := by
    rcases mixed_relay_forces_or_middle_bond P r part ac bc cc qa qb qc ra sq sep none
        noThree different pb tc first second with done | ⟨cut,low,⟨source⟩,full,entries,a,b,c,d,trace,slotsP,slotsT,innerStarts⟩
    · exact .inl done
    refine .inr ⟨order,cut,⟨source⟩,full,entries,⟨a,b,c,d,trace,slotsP,slotsT,innerStarts⟩,?_⟩
    let k := cut.bond.firstLayer
    let H := 6*k-2
    have uLe : level P r u ≤ k := by simpa [min_eq_left order,k] using low
    by_cases floor : k = level P r u
    · left
      refine ⟨floor,?_⟩
      have actual : k = min (level P r u) (level P r v) := by rw [min_eq_left order,floor]
      by_cases outer : ∃ e : Edge G, (e ∈ cut.ab ∨ e ∈ cut.ca) ∧
          cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧
          selected P r e ∧ oldEdgeLayer P r e = k
      · have findThird {x w : Fin n} {p : Face G} (port : MixedPort P r x p w)
            (black : P.part x = false) : ∃ q, Third P r q x := by
          cases port with
          | third _ _ _ _ third _ _ _ _ => exact ⟨_,third⟩
          | twoThirds white _ _ _ _ _ _ =>
            have col := P.cross _ _ white.across
            simp [black,white.fan.1] at col
        by_cases sameBlack : level P r u = level P r v ∧ P.part u = false ∧ P.part v = false
        · obtain ⟨e,on,cross,old,band⟩ := outer
          obtain ⟨q,third⟩ := findThird first.port sameBlack.2.1
          obtain ⟨z,other⟩ := findThird second.port sameBlack.2.2
          exact (cut.no_same_third_first_outer_source_cut P r part ac bc cc qa qb qc ra sq none
            sep noThree different pb tc first second source trace slotsP slotsT innerStarts third other
            floor.symm (sameBlack.1.symm.trans floor.symm) on old cross band).elim
        by_cases earlyBlack : level P r u < level P r v ∧ P.part u = false
        · obtain ⟨e,on,cross,old,band⟩ := outer
          obtain ⟨q,third⟩ := findThird first.port earlyBlack.2
          exact (cut.no_unequal_first_third_outer_source_cut P r part ac bc cc qa qb qc ra sq none
            sep noThree different pb tc first second source trace slotsP slotsT innerStarts third
            floor earlyBlack.1 on old cross band).elim
        exact outer
      have noOuter (e : Edge G) (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
          (old : selected P r e) (band : oldEdgeLayer P r e = k) : e ∉ cut.ab ∧ e ∉ cut.ca := by
        exact ⟨fun on => outer ⟨e,.inl on,cross,old,band⟩,fun on => outer ⟨e,.inr on,cross,old,band⟩⟩
      rcases relay_night_bounded_or_crosses_next P r cut.bond with bounded | next
      · exact False.elim (cut.no_centered_first_bounded_cut P r part ac bc cc qa qb qc ra sq none
          different pb tc first second source actual noOuter bounded)
      · obtain ⟨e,cross,old,band⟩ := next
        obtain ⟨f,ft,fh,fOld,fBand,_⟩ := cut.bond.firstCrossings true
        have fCross : cut.bond.shore (left G f) ≠ cut.bond.shore (right G f) := by
          have directed : cut.bond.shore (tail P f) ≠ cut.bond.shore (head P f) := by simp [ft,fh]
          cases color : P.part (src G f) <;> simpa [tail,head,color,ne_comm] using directed
        have centered (d : Edge G) (cross : cut.bond.shore (left G d) ≠ cut.bond.shore (right G d))
            (old : selected P r d) (band : oldEdgeLayer P r d = min (level P r u) (level P r v)) :
            d ∈ cut.bt ∧ (atVertex u d ∨ atVertex v d) := by
          have off := noOuter d cross old (band.trans actual.symm)
          have dOn := (((relay_crossing P cut.loads cut.bond.flat d cross).mp old).resolve_left off.1).resolve_right off.2
          exact ⟨dOn,guarded_middle_floor_removal P r cut.gate dOn old band⟩
        obtain ⟨_,a,_,d,_,au,dv,_,_,_,pair⟩ := centered_floor_crossings_form_pair P r different first second
          cut.loads cut.bond.flat fCross fOld (fBand.trans actual) centered
        obtain ⟨aCross,aOld,aBand⟩ := (pair a).mpr (.inl rfl)
        obtain ⟨dCross,dOld,dBand⟩ := (pair d).mpr (.inr rfl)
        exact False.elim (cut.centered_first_no_next_crossing P r part ac bc cc ra pb tc first second
          source trace slotsP slotsT innerStarts au dv aOld dOld aCross dCross
          (aBand.trans actual.symm) (dBand.trans actual.symm) none old cross band)
    have early : level P r u < k := by omega
    by_cases inSaddle : k ≤ level P r v
    · have ordered : height P r (center u) ≤ height P r (center v) := by
        have layers : level P r u < level P r v := early.trans_le inSaddle
        unfold level at layers
        omega
      have past : height P r (center u) ≤ H := by
        have residue := height_mod P r (center u)
        dsimp [H]
        unfold level at early
        cases color : P.part u <;> simp [phase,color] at residue <;> omega
      have near : H < 6*k := by dsimp [H]; omega
      rcases cut.nonroot_component_after_early_saddle_at P r part ac bc cc qa qb qc ra sq none
        different pb tc first second entries ordered past with ⟨outer,_⟩|⟨_,mother⟩
      · have top := cut.ordinary_early_outer_cut_is_adjacent P r part ac bc cc qa qb qc ra sq none
          noThree different pb tc first second source trace (slotsP.plan P r) early inSaddle past near outer
        exact (cut.no_bounded_early_outer_terminal_at P r part ac bc cc qa qb qc ra sq none
          pb tc first second different full source.movesC early inSaddle past near top outer).elim
      · by_cases atLate : k = level P r v
        · exact .inr ⟨early,atLate⟩
        have nextBound : k+1 ≤ level P r v := by omega
        have coverLate : RelayNight222LateCoverage P r v w t b (k+1) := by
          rcases nextBound.eq_or_lt with same | below
          · rcases second.fractionalArm with short | arm
            · exact .inr ⟨same,short,slotsT⟩
            · exact .inl (.inr ⟨same,upper_arm_floor P r arm⟩)
          · exact .inl (.inl below)
        exact (cut.no_ordinary_mother_cut P r part ac bc cc qa qb qc ra sq none
          noThree different pb tc first second source trace early coverLate past near mother).elim
    have above : max (level P r u) (level P r v) < k := by
      simpa [max_eq_right order] using Nat.lt_of_not_ge inSaddle
    exact (cut.no_upper_bond_above_saddle_layers P r part ac bc cc qa qb qc ra sq none pb tc
      first second different full entries above noThree).elim
  by_cases order : level P r u ≤ level P r v
  · exact (orderedCase part bc cc qb qc different pb tc first second order).imp id Or.inl
  · have swap : (A ++ C ++ B).Perm G.faces := by
      simpa only [List.append_assoc] using
        ((List.perm_append_comm : (C ++ B).Perm (B ++ C)).append_left A).trans
          (by simpa only [List.append_assoc] using part)
    have sizes := (balanced_sizes part ac bc cc qa qb qc).2.1
    rw [sizes]
    exact (orderedCase swap cc bc qc qb different.symm tc pb second first (Nat.le_of_not_ge order)).imp id Or.inr

#print axioms mixed_relay_forces_or_ordered_windows

end HeZhang.FacialMap.Sphere.Branch222
