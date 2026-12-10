import HeZhangSphere.Parallel222SingleFraction
import HeZhangSphere.Branch222AdjacentComplete
import HeZhangSphere.Branch222ThreeCut
import HeZhangSphere.Parallel222SingleFractionLower
import HeZhangSphere.Parallel222SingleFractionUpperThird

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

/-- Both residues exclude all missed levels strictly below the junction,
including zero and the last positive pre-junction level. -/
theorem no_single_fractional_bond_below (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : saddles P r = ∅) {w : Fin n} (single : ∀ v, Critical P r (center v) → v = w)
    (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u i j : Face G} {F : Fin n → ℚ} (ur : u ≠ r) (bands : TracedCommonBands P r u i j F)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) (ij : c i ≠ c j)
    (unit : ∀ g, occupancyQ P F g = 1) {s : Face G → Bool} {k : ℕ} {M : Perfect G}
    (bond : SingleFractionBond P s M k F A B C) (below : k < height P r (corner u)/6) : False := by
  cases k with
  | zero =>
    obtain ⟨m,f,rep,_,cut⟩ := bands.lower_boundary P r c proper ij below bond.cut
    have pos : 0 < m := by
      cases m with
      | zero => cases rep; exact False.elim (ur rfl)
      | succ k => omega
    exact (rep.no_zero_cut P r pos sq s bond.yes bond.no) (by simpa using cut)
  | succ k =>
    have ml (e : Edge G) (cross : s (left G e) ≠ s (right G e)) (v : Fin n)
        (on : atVertex v e) (vl : level P r v = height P r (corner u)/6) : (level P r v : ℚ) ≤ F v := by
      rw [bands.cut_unchanged s (↑(k+1 : ℕ)) bond.cut e cross v on vl,initial]
    exact no_common_missed_bond_last_lower P r part ac bc cc qa qb qc ra sq none single separated noThree
      c proper ij bands.toCommonBands unit (j := k) (by omega) ml (by simpa [Branch411.MissedLevel] using bond.cut)
      (bond.charge_zero _) bond.yes bond.no (bond.counts _).1

omit part ac bc cc qa qb qc in
/-- Above the junction, a missed connected shore would connect the two
integer peaks in their strictly separated upper regions. -/
theorem no_single_fractional_bond_above
    (sq : r.val.length = 4) (ends : ∀ v, ¬CenterPeak P r v)
    (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u i j : Face G} {F : Fin n → ℚ} (bands : TracedCommonBands P r u i j F)
    (stop : EndedRay P r (height P r (corner u)/6))
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (ij : c i ≠ c j) (ir : c i ≠ c r) (jr : c j ≠ c r) (peaks : CommonPeakSplit P r u i j c F)
    (unit : ∀ g, occupancyQ P F g = 1) {s : Face G → Bool} {k : ℕ} {M : Perfect G}
    (bond : SingleFractionBond P s M k F A B C) (above : height P r (corner u)/6 < k) : False := by
  obtain ⟨p,t,threshold,thresholdSmall,_,up,ut,split⟩ := peaks.peaks
  obtain ⟨H,hist,_,fixed,agree,cut⟩ := bands.upper_boundary P r above bond.cut
  have fixedZero (v : Fin n) (hv : level P r v = 0) : H v = 0 := by
    rw [fixed v (by omega),initial,hv,Nat.cast_zero]
  have transfer (q : Face G) (_ : s q = !s r) (v : Fin n) (_ : v ∈ q.val) (hv : H v = (k : ℚ)) : F v = (k : ℚ) := by
    have low : k ≤ level P r v := by
      have le : (k : ℚ) ≤ level P r v := by
        rcases hist.range P r c proper ij v with eq|eq <;> unfold initial at eq <;> linarith
      exact_mod_cast le
    exact (agree v (by omega)).trans hv
  have connected : ConnectedSide (fun q => s q = !s r) := by
    cases hr : s r
    · simpa [hr] using bond.connectedTrue
    · simpa [hr] using bond.connectedFalse
  exact no_common_upper_of_separated_peaks P r c proper ij ir jr up ut ends hist stop (by omega)
    (by omega) split sq (by omega) unit fixedZero cut transfer (bond.charge_zero _) bond.yes bond.no
    connected separated noThree

omit part ac bc cc qa qb qc in
/-- At a one-third junction the lowered splice and the last outgoing
move lie on the root shore. Apply the separated-peaks exclusion at the
junction itself, using the actual old base centroid. -/
theorem no_single_fractional_bond_at_third
    (sq : r.val.length = 4) (ends : ∀ v, ¬CenterPeak P r v)
    (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u i j : Face G} {F : Fin n → ℚ} (bands : TracedCommonBands P r u i j F)
    (stop : EndedRay P r (height P r (corner u)/6))
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (ij : c i ≠ c j) (ir : c i ≠ c r) (jr : c j ≠ c r) (peaks : CommonPeakSplit P r u i j c F)
    (unit : ∀ g, occupancyQ P F g = 1) {s : Face G → Bool} {M : Perfect G}
    (bond : SingleFractionBond P s M (height P r (corner u)/6) F A B C)
    {b x y z : Fin n} (bu : b ∈ u.val)
    (bx : x ∈ G.neighbors b) (by' : y ∈ G.neighbors b) (bz : z ∈ G.neighbors b)
    (lb : level P r b = height P r (corner u)/6) (lx : level P r x = level P r b)
    (ly : level P r y = level P r b) (lz : level P r z + 1 = level P r b)
    (base : F z = (level P r b : ℚ)-1)
    (junction : ∀ v, level P r v = height P r (corner u)/6 →
      F v = initial P r v - if v = b ∨ v = x ∨ v = y then 1 else 0) : False := by
  obtain ⟨p,t,threshold,_,thresholdThird,up,ut,split⟩ := peaks.peaks
  obtain ⟨m,f,H,rep,hist,_,fixed,lo,hi,_⟩ := bands.potentials
  have lz' : level P r z < height P r (corner u)/6 := by omega
  have base' : f z = (↑(height P r (corner u)/6 : ℕ) : ℚ)-1 := by rw [←lo z lz',base,lb]
  obtain ⟨cut,transfer⟩ := third_junction_transfers P r rep bu bx by' bz lb lx ly lz' base' lo fixed hi junction bond.cut
  have fixedZero (v : Fin n) (hv : level P r v = 0) : H v = 0 := by
    rw [fixed v (by omega),initial,hv,Nat.cast_zero]
  have conn : ConnectedSide (fun q => s q = !s r) := by
    cases hr : s r
    · simpa [hr] using bond.connectedTrue
    · simpa [hr] using bond.connectedFalse
  have small := thresholdThird ⟨b,lb,by simpa using junction b lb⟩
  exact no_common_upper_of_separated_peaks P r c proper ij ir jr up ut ends hist stop le_rfl
    small split sq (by omega) unit fixedZero cut transfer (bond.charge_zero _) bond.yes bond.no conn separated noThree

/-- The only remaining matched omission is at a two-thirds junction.
The residual retains the full anchor star and a genuine old removed edge. -/
theorem single_fractional_forcing_or_two_thirds_junction (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : saddles P r = ∅) (unique : ∃! v : Fin n, Critical P r (center v))
    (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (u i j : Face G) (F : Fin n → ℚ) (c : Face G → ZMod 3) (s : Face G → Bool) (M : Perfect G),
        u ≠ r ∧ EndedRay P r (height P r (corner u)/6) ∧
        (∀ e : Edge G, c (left G e) ≠ c (right G e)) ∧ c i ≠ c j ∧ c i ≠ c r ∧ c j ≠ c r ∧
        CommonPeakSplit P r u i j c F ∧ Binary P F ∧ (support P F).card = 2*A.length+B.length ∧
        (∀ g, occupancyQ P F g = 1) ∧ TracedCommonBands P r u i j F ∧
        SingleFractionBond P s M (height P r (corner u)/6) F A B C ∧
        (∃ (b w : Fin n) (t : Face G), TwoThirds P r u b w t ∧
          P.part b = false ∧ level P r b = height P r (corner u)/6 ∧
          (∀ e : Edge G, atVertex b e → load P F e = 1) ∧
          ∀ v, level P r v = height P r (corner u)/6 → F v = initial P r v + if v = b then 1 else 0) ∧
        ∃ e : Edge G, s (left G e) ≠ s (right G e) ∧ selected P r e ∧ load P F e = 0 := by
  rcases single_fractional_forcing_or_bond P r part ac bc cc qa qb qc ra sq none unique separated with
    exactSize|⟨u,i,j,F,c,s,k,M,ur,stop,proper,ij,ir,jr,peaks,bin,cost,unit,bands,bond,removed⟩
  · exact .inl exactSize
  obtain ⟨w,_,single⟩ := unique
  have ends := no_fractional_peak_of_single_stop P r part ac bc cc qa qb qc ra sq none single
  rcases lt_trichotomy k (height P r (corner u)/6) with low|eq|high
  · exact False.elim (no_single_fractional_bond_below P r part ac bc cc qa qb qc ra sq none single separated noThree
      ur bands c proper ij unit bond low)
  · subst k
    rcases bands.junction with ⟨b,x,y,z,bu,_,bx,by',_,lb,lx,ly,bz,lz,base,junction⟩|raised
    · exact False.elim (no_single_fractional_bond_at_third P r sq ends separated noThree bands stop
        c proper ij ir jr peaks unit bond bu bx by' bz lb lx ly lz base junction)
    · exact .inr ⟨u,i,j,F,c,s,M,ur,stop,proper,ij,ir,jr,peaks,bin,cost,unit,bands,bond,raised,removed⟩
  · exact False.elim (no_single_fractional_bond_above P r sq ends separated noThree bands stop c proper ij ir jr peaks unit bond high)

/-- The one-third residue realizes the balanced forcing budget whenever
it is the only fractional saddle of the supplied square source. -/
theorem single_one_third_cfSize (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : saddles P r = ∅) {u : Face G} {b : Fin n} (third : Third P r u b)
    (unique : ∀ v, Critical P r (center v) → v = b)
    (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) : cfSize G (2*A.length+B.length) := by
  have only : ∃! v : Fin n, Critical P r (center v) := ⟨b,.inl ⟨u,third⟩,unique⟩
  rcases single_fractional_forcing_or_two_thirds_junction P r part ac bc cc qa qb qc ra sq none only separated noThree with
    done|⟨q,i,j,F,c,s,M,_,_,_,_,_,_,_,_,_,_,_,_,⟨a,w,t,stop,black,_,_,_⟩,_⟩
  · exact done
  · have wb := unique w (.inr ⟨q,a,t,stop⟩)
    have white : P.part w = true := by simp [P.cross _ _ stop.across,black]
    rw [wb,third.black] at white
    contradiction

/-- A source with one one-third saddle realizes the balanced budget.
Adjacent squares and genuine three-edge seams use the existing closures. -/
theorem single_one_third_cfSize_of_source (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : saddles P r = ∅) {u : Face G} {b : Fin n} (third : Third P r u b)
    (unique : ∀ v, Critical P r (center v) → v = b) : cfSize G (2*A.length+B.length) := by
  classical
  by_cases adj : Disk.AdjacentSquares G
  · exact adjacent_squares part ac bc cc qa qb qc adj
  by_cases seam : ∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)
  · obtain ⟨R,len,big,other⟩ := seam
    exact nontrivial_three_cut part ac bc cc qa qb qc R len big other
  exact single_one_third_cfSize P r part ac bc cc qa qb qc ra sq none third unique adj seam

#print axioms no_single_fractional_bond_below
#print axioms no_single_fractional_bond_above
#print axioms no_single_fractional_bond_at_third
#print axioms single_fractional_forcing_or_two_thirds_junction
#print axioms single_one_third_cfSize
#print axioms single_one_third_cfSize_of_source
end HeZhang.FacialMap.Sphere.Branch222
