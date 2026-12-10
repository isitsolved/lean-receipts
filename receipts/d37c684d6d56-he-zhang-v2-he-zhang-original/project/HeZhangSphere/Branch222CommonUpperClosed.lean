import HeZhangSphere.Parallel222SingleFractionCuts
import HeZhangSphere.Parallel222SingleFractionUpperThird
import HeZhangSphere.Branch222CommonHighTrace

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch330
open Branch600 (initial occupancyQ signedValue)
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem common_unit_inward {u : Face G} {H F : Fin n → ℚ} {k : ℕ}
    (high : height P r (corner u)/6 ≤ k)
    (agree : ∀ v, height P r (corner u)/6 < level P r v → F v = H v)
    (unit : ∀ g, occupancyQ P F g = 1) (g : Face G)
    (gh : 6*(k+2) ≤ height P r (corner g)) : occupancyQ P H g = 1 := by
  rw [←unit g]
  unfold occupancyQ
  congr 1
  apply List.map_congr_left
  intro v vg
  have rad := height_of_radius P r vg
  have bound : height P r (corner u)/6 < level P r v := by
    cases co : P.part v <;> simp [phase,co] at rad <;> unfold level <;> omega
  simp [signedValue,agree v bound]

/-- The connected nonroot shore of an upper missed bond would join the
two distinct integer peaks above the actual common saddle. The other
source ray may terminate at a second fractional saddle. -/
theorem no_common_bond_above_junction
    (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u i j : Face G} {F : Fin n → ℚ} (ij : c i ≠ c j) (ir : c i ≠ c r) (jr : c j ≠ c r)
    (data : TracedCommonBands P r u i j F) (peaks : CommonPeakSplit P r u i j c F)
    (stop : EndedRay P r (height P r (corner u)/6))
    (unit : ∀ g, occupancyQ P F g = 1) {s : Face G → Bool} {k : ℕ}
    (high : height P r (corner u)/6 < k)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (zero : charge P s (!s r) = 0) (hi : ∃ g, s g = true) (lo : ∃ g, s g = false)
    (connected : ConnectedSide (fun g => s g = !s r)) : False := by
  obtain ⟨p,t,threshold,thresholdSmall,_,up,ut,split⟩ := peaks.peaks
  obtain ⟨H,hist,_,fixed,agree,hcut⟩ := data.upper_boundary P r high cut
  have fixedZero (v : Fin n) (hv : level P r v = 0) : H v = 0 := by
    rw [fixed v (by omega),initial,hv,Nat.cast_zero]
  have transfer (g : Face G) (_ : s g = !s r) (v : Fin n) (_ : v ∈ g.val) (hv : H v = (k : ℚ)) : F v = (k : ℚ) := by
    have low : k ≤ level P r v := by
      have le : (k : ℚ) ≤ level P r v := by
        rcases hist.range P r c proper ij v with eq|eq <;> unfold initial at eq <;> linarith
      exact_mod_cast le
    exact (agree v (by omega)).trans hv
  exact no_common_upper_of_high_trace_occupancy P r c proper ij ir jr up ut hist stop (by omega)
    (by omega) split sq (by omega) unit (common_unit_inward P r high.le agree unit)
    fixedZero hcut transfer zero hi lo connected separated noThree

/-- At a one-third splice the cut transfers to the two inward strands.
The separated peaks exclude it even when the other source ray reaches
another fractional saddle. -/
theorem no_common_bond_at_third
    (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u i j : Face G} {F : Fin n → ℚ} (ij : c i ≠ c j) (ir : c i ≠ c r) (jr : c j ≠ c r)
    (data : TracedCommonBands P r u i j F) (peaks : CommonPeakSplit P r u i j c F)
    (stop : EndedRay P r (height P r (corner u)/6))
    (unit : ∀ g, occupancyQ P F g = 1) {s : Face G → Bool}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = ((height P r (corner u)/6 : ℕ) : ℚ) ∧
      F (dst G e) = ((height P r (corner u)/6 : ℕ) : ℚ))
    (zero : charge P s (!s r) = 0) (hi : ∃ g, s g = true) (lo : ∃ g, s g = false)
    (connected : ConnectedSide (fun g => s g = !s r))
    {b x y z : Fin n} (bu : b ∈ u.val)
    (bx : x ∈ G.neighbors b) (by' : y ∈ G.neighbors b) (bz : z ∈ G.neighbors b)
    (lb : level P r b = height P r (corner u)/6) (lx : level P r x = level P r b)
    (ly : level P r y = level P r b) (lz : level P r z+1 = level P r b)
    (base : F z = (level P r b : ℚ)-1)
    (junction : ∀ v, level P r v = height P r (corner u)/6 →
      F v = initial P r v - if v = b ∨ v = x ∨ v = y then 1 else 0) : False := by
  obtain ⟨p,t,threshold,_,thresholdThird,up,ut,split⟩ := peaks.peaks
  obtain ⟨m,f,H,rep,hist,_,fixed,low,upper,_⟩ := data.potentials
  have lz' : level P r z < height P r (corner u)/6 := by omega
  have base' : f z = ((height P r (corner u)/6 : ℕ) : ℚ)-1 := by rw [←low z lz',base,lb]
  obtain ⟨hcut,transfer⟩ := third_junction_transfers P r rep bu bx by' bz lb lx ly lz' base' low fixed upper junction cut
  have fixedZero (v : Fin n) (hv : level P r v = 0) : H v = 0 := by
    rw [fixed v (by omega),initial,hv,Nat.cast_zero]
  have thresholdSmall := thresholdThird ⟨b,lb,by simpa using junction b lb⟩
  exact no_common_upper_of_high_trace_occupancy P r c proper ij ir jr up ut hist stop le_rfl
    thresholdSmall split sq (by omega) unit (common_unit_inward P r le_rfl upper unit)
    fixedZero hcut transfer zero hi lo connected separated noThree

#print axioms no_common_bond_above_junction
#print axioms no_common_bond_at_third
end HeZhang.FacialMap.Sphere.Branch222
