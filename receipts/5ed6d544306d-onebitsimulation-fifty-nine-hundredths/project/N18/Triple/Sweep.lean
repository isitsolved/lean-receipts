import N18.Triple.Orbit

/-! # From the spherical integral to a finite sum -/
namespace N18.Triple
open Radial Quadrature MeasureTheory Finset
noncomputable section

theorem sweep_upper (g : Grid) (p : ℝ) (u : Direction) (v b : R3) {h : ℝ}
    (hh : 0 ≤ h) (hu : u.z^2+h^2=1) (x : E) :
    ∃ y, |height x|^2+y^2 ≤ 1 ∧ 0 ≤ y ∧
      sweep p u v b g.n x ≤ lengthMass x *
        (2*row g (bias p) v b (scale p) |u.z| h |height x| y) := by
  obtain ⟨y,t,hY,hy,ht⟩ := around_pole u x hh hu
  refine ⟨y,hY,hy,?_⟩
  let z := |height x|
  let X := |u.z| * z
  let k := scale p*h*y
  have hk : 0 ≤ k := mul_nonneg (mul_nonneg (scale_nonneg _) hh) hy
  have he (r) : both (bias p) v b z X (k*(-r)) = both (bias p) v b z X (k*r) := by
    rw [mul_neg,both_even_right]
  unfold sweep
  simp_rw [fun w => paid_turn p u v b x h y t w (ht w),← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (length_nonneg x)
  refine (orbit_bound (both_along _ _ _ z X k) he g.pos t).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  unfold row
  refine sum_le_sum fun i hi => ?_
  exact both_mono _ _ _ _ _ (mul_nonneg hk (node_nonneg g.pos _ (mem_range.mp hi)))
    ((mul_le_mul_of_nonneg_left (g.upper i (mem_range.mp hi)) hk).trans_eq (by unfold k; ring))

theorem mean_upper (g : Grid) {z : Mesh} (hz : z.Valid)
    (p : ℝ) (u : Direction) (v b : R3) {h : ℝ} (hh : 0 ≤ h) (hu : u.z^2+h^2=1) :
    2*g.n * average p u v b ≤ estimate z g (bias p) v b (scale p) |u.z| h := by
  let F := row g (bias p) v b (scale p) |u.z| h
  have hf : OnPieces F := row_pieces g _ _ _ _ (scale_nonneg p) hh
  have he : OnPieces (fun z y => 2*F z y) := by
    intro a l r s c d t ha hb hc hd hu hv he ht hy hz'
    linarith only [hf a l r s c d t ha hb hc hd hu hv he ht hy hz']
  have hl := latitude_upper _ he hz _ (sweep_int p u v b g.n) (sweep_upper g p u v b hh hu)
  have hA : area (fun z y => 2*F z y) z.p z.ps = 2 * area F z.p z.ps := by
    simpa using area_line F F 2 0 z.p z.ps
  rw [sweep_mean,hA] at hl
  change 2*g.n * ((∫ x, price p u v b x)/(2*total pole)) ≤ area F z.p z.ps
  rw [← mul_div_assoc,div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) (total_pos pole))]
  linarith only [hl]

#print axioms mean_upper
end
end N18.Triple
