import FourierData

/-! §5. Quantitative reciprocal exponential correction for (8).
The constant term cancels; the error is nonnegative and at most x.
The proof uses the second and third order Taylor bounds for exp. -/
noncomputable section
open Polynomial Real Trinomial.FiniteApplication Trinomial.FourierTrace Trinomial.FinalWindow
namespace Trinomial.Uniform

lemma exp_upper_rational {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    (2-x)*(exp x-1) ≤ 2*x := by
  have ht := Real.exp_bound' hx hu (n:=3) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at ht
  have hb : exp x - 1 ≤ x + x^2/2 + 2*x^3/9 := by linarith
  have he := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2-x by linarith)
  linarith [show 0 ≤ x^3 by positivity,show 0 ≤ x^4 by positivity]

lemma exp_lower_rational {x : ℝ} (hx : 0 ≤ x) :
    2*x ≤ (2-x+x^2/2)*(exp x-1) := by
  have ht := Real.quadratic_le_exp_of_nonneg hx
  have hb : x + x^2/2 ≤ exp x - 1 := by linarith
  have hp : 0 ≤ 2-x+x^2/2 := by nlinarith [sq_nonneg (x-1)]
  have he := mul_le_mul_of_nonneg_left hb hp
  linarith [show 0 ≤ x^4 by positivity]

theorem exp_correction_scalar {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    |2/(exp x-1) + 1 - 2/x| ≤ x/2 := by
  have hd : 0 < exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hl : 0 ≤ 2/(exp x-1) + 1 - 2/x := by
    field_simp
    linarith [exp_upper_rational hx.le hu]
  rw [abs_of_nonneg hl]
  field_simp
  linarith [exp_lower_rational hx.le]

variable {p N k n : ℕ} {A : ℤ[X]} {M E L U : ℝ}

theorem exp_correction (d : Data p N k n A M E L U) :
    |(n:ℝ)*(2/(mainExp p N k n - 1)+1) - ((N:ℝ)+1)/Real.log ((p:ℝ)^k)| ≤ M^6/E := by
  have hm : 3 ≤ M := by linarith [d.big]
  have hm0 : 0 < M := by linarith
  have he : 0 < E := lt_of_lt_of_le (by positivity) d.elo
  have hl : 0 < L := lt_of_lt_of_le (by positivity) d.llo
  have hb : 0 < log ((p:ℝ)^k) := lt_of_lt_of_le (by positivity) d.blo
  have hn : (0:ℝ) < n := by exact_mod_cast d.nlo
  let x := step N n * log ((p:ℝ)^k)
  have hx : 0 < x := by unfold x step;positivity
  have hu : x ≤ 1 := by unfold x; linarith [d.half]
  have hre : ((N:ℝ)+1)/Real.log ((p:ℝ)^k) = n*(2/x) := by
    unfold x step
    field_simp
  rw [hre,← mul_sub,abs_mul,abs_of_pos hn]
  change (n:ℝ)*|2/(exp x-1) + 1 - 2/x| ≤ M^6/E
  calc
    _ ≤ (n:ℝ)*(x/2) := mul_le_mul_of_nonneg_left (exp_correction_scalar hx hu) hn.le
    _ ≤ M^2*((6*M^3/E)/2) := by
      have hx' : x ≤ 6*M^3/E := d.smallstep
      gcongr
      exact d.nhi
    _ = M^5*3/E := by ring
    _ ≤ M^5*M/E := by gcongr
    _ = _ := by rw [← pow_succ]

#print axioms exp_correction_scalar
#print axioms exp_correction
end Trinomial.Uniform
