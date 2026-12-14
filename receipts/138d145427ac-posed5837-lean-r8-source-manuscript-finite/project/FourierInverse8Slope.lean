import FourierInverse8Coeff
/-! §9. Divided differences of characters, extended at the origin. -/
noncomputable section
open Real Filter Topology MeasureTheory AddCircle
open scoped ComplexConjugate
namespace Trinomial.LogMultiplier
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩


def geomPhase (m : ℕ) (x : Tor) := ∑ i ∈ Finset.range m, phase x ^ i

lemma geomPhase_cont (m : ℕ) : Continuous (geomPhase m) := by
  unfold geomPhase phase;fun_prop

lemma geomPhase_bound (m : ℕ) (x : Tor) : ‖geomPhase m x‖ ≤ m := by
  unfold geomPhase
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow]

def slopePhase (j : ℤ) (x : Tor) : ℂ :=
  if 0 ≤ j then geomPhase j.natAbs x else -fourier j x * geomPhase j.natAbs x

lemma slopePhase_cont (j : ℤ) : Continuous (slopePhase j) := by
  unfold slopePhase
  by_cases hj : 0 ≤ j
  · simp only [if_pos hj];exact geomPhase_cont _
  · have h : Continuous (fun x : Tor => -fourier j x * geomPhase j.natAbs x) :=
      (fourier j).continuous.neg.mul (geomPhase_cont _)
    simpa only [if_neg hj] using h

lemma slopePhase_bound (j : ℤ) (x : Tor) : ‖slopePhase j x‖ ≤ |(j:ℝ)| := by
  have h := geomPhase_bound j.natAbs x
  rw [Nat.cast_natAbs,Int.cast_abs] at h
  unfold slopePhase
  split_ifs
  · exact h
  rw [norm_mul,norm_neg,norm_fourier,one_mul]
  exact h

lemma slopePhase_zero (j : ℤ) : slopePhase j 0 = (j:ℂ) := by
  have h : geomPhase j.natAbs 0 = (|j|:ℤ) := by
    simp [geomPhase,phase,Nat.cast_natAbs]
  rw [slopePhase,h]
  split_ifs with hj
  · rw [abs_of_nonneg hj]
  · rw [abs_of_neg (lt_of_not_ge hj),fourier_eval_zero];simp

lemma slopePhase_eq (j : ℤ) (x : Tor) : (phase x-1)*slopePhase j x = fourier j x - 1 := by
  have he : (phase x-1)*geomPhase j.natAbs x = fourier |j| x - 1 := by
    rw [geomPhase,mul_geom_sum,phase_pow,Int.natCast_natAbs]
  unfold slopePhase
  split_ifs with hj
  · rwa [abs_of_nonneg hj] at he
  rw [abs_of_neg (lt_of_not_ge hj)] at he
  rw [mul_left_comm,he,neg_mul,mul_sub,←fourier_add,add_neg_cancel,fourier_zero]
  ring

lemma character_scale (n : ℕ) (j : ℤ) (x : Tor) :
    fourier j (n • x) = fourier j x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,pow_succ,←ih]
    simp only [fourier_apply,zsmul_add,toCircle_add,Circle.coe_mul]

lemma phase_near_zero : ∀ᶠ t : ℝ in 𝓝[>] 0, phase (t:Tor) ≠ 1 := by
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with t ht hu
  change 0 < t at ht
  intro he
  rw [phase,fourier_one,Circle.coe_eq_one] at he
  have hz : (t:Tor) = 0 := injective_toCircle one_ne_zero (by simpa using he)
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff _).mp hz
  rw [zsmul_eq_mul,mul_one] at hn
  have hp : (0:ℤ) < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  have hq : n < (1:ℤ) := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
  omega

lemma character_diff (l : ℝ) (H : ℕ) (hs : Summable (coeff l H)) (m k : ℕ) :
    ∃ f : Tor → ℂ, Continuous f ∧ ∀ x,
      HasSum (fun j => coeff l H j * fourier j x ^ k * (fourier j x - 1)^m)
        ((phase x-1)^H * f x) := by
  induction m generalizing k with
  | zero =>
    refine ⟨fun x => (slopePhase k x)^H * angular l 0 (k • x),
      (slopePhase_cont _ |>.pow H).mul (by fun_prop),?_⟩
    intro x
    have h := has_pointwise_sum_fourier_series_of_summable (f:=angular l H) hs (k • x)
    have hp : phase (k • x) = fourier k x := (character_scale k 1 x).trans (phase_pow x k)
    have he : angular l H (k • x) = (phase x-1)^H *
        (slopePhase k x ^ H * angular l 0 (k • x)) := by
      rw [←mul_assoc,←mul_pow,slopePhase_eq,←hp]
      simp only [angular,ContinuousMap.coe_mk,mult,pow_zero];ring
    rw [←he]
    exact h.congr_fun fun j => by rw [smul_eq_mul,character_scale,pow_zero,mul_one];rfl
  | succ m ih =>
    obtain ⟨f,hf,hf'⟩ := ih (k+1)
    obtain ⟨g,hg,hg'⟩ := ih k
    refine ⟨fun x => f x - g x,hf.sub hg,fun x => ?_⟩
    rw [mul_sub]
    exact ((hf' x).sub (hg' x)).congr_fun fun j => by rw [pow_succ,pow_succ];ring

end Trinomial.LogMultiplier
