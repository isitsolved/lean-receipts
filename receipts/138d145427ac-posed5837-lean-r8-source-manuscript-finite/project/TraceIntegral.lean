import TraceFrobenius

/-! §§2–3. Integrality for the short initial range nk < N and the
reciprocal coefficient at 1. This route needs no local preparation. -/
noncomputable section
open Polynomial
namespace Trinomial.FiniteApplication
variable {p N k : ℕ} {s : ℤ} {A : ℤ[X]}

lemma integral_rat {x : ℚ} (h : IsIntegral ℤ (x:ℂ)) : ∃ a : ℤ, (a:ℚ) = x := by
  have hi : IsIntegral ℤ x :=
    (isIntegral_algebraMap_iff (B:=ℂ) (algebraMap ℚ ℂ).injective).mp h
  exact IsIntegrallyClosed.algebraMap_eq_of_integral hi

lemma denominator_power (hp : p.Prime) (h : k < N) (x : ℚ)
    (hi : IsIntegral ℤ ((p:ℂ)^k*(x:ℂ)^N)) : ∃ a : ℤ, (a:ℚ) = x := by
  obtain ⟨a,ha⟩ := integral_rat (x:=(p:ℚ)^k*x^N) (by simpa using hi)
  have he : a*(x.den:ℤ)^N = (p:ℤ)^k*x.num^N := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [ha,mul_assoc,← mul_pow,Rat.mul_den_eq_num]
  have hd : x.den^N ∣ p^k*x.num.natAbs^N := by
    have hk := congrArg Int.natAbs he
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_pow,
      Int.natAbs_natCast,Int.natAbs_natCast] at hk
    exact ⟨_,hk.symm.trans (mul_comm _ _)⟩
  have hdv := (x.reduced.symm.pow N N).dvd_of_dvd_mul_right hd
  have hden : x.den = 1 := by
    by_contra hne
    have hx := Nat.minFac_prime hne
    have hf := Nat.minFac_dvd x.den
    have hd' : x.den.minFac^N ∣ p^k := (pow_dvd_pow_of_dvd hf N).trans hdv
    have hq := hx.dvd_of_dvd_pow ((dvd_pow_self _ (show N ≠ 0 by omega)).trans hd')
    have he' := (hp.eq_one_or_self_of_dvd _ hq).resolve_left hx.ne_one
    rw [he'] at hd'
    exact h.not_ge ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd')
  exact ⟨x.num,(Rat.den_eq_one_iff x).mp hden⟩

lemma scale_exists (hr : (p,s,N,k) ∈ remaining) :
    ∃ R : ℝ, 1 < R ∧ R^N = (p:ℝ)^k := by
  have hn : 0 < N := hr.2.2.1
  refine ⟨((p:ℝ)^k)^((N:ℝ)⁻¹),Real.one_lt_rpow ?_ (by positivity),
    Real.rpow_inv_natCast_pow (by positivity) hn.ne'⟩
  have hx : (2:ℝ) < (p:ℝ)^k := by exact_mod_cast (height_bounds hr).1
  linarith

theorem scaled_inverse_integral (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    {R z : ℂ} (hR : R^N = (p:ℂ)^k) (hz : z ∈ (cpoly A).roots) :
    IsIntegral ℤ (R*z⁻¹) := by
  have hs : s = 1 ∨ s = -1 := hr.2.1
  have hs' : (s:ℂ)*(s:ℂ) = 1 := by rcases hs with rfl|rfl <;> norm_num
  have hn : 0 < N := hr.2.2.1
  have hz0 : z ≠ 0 := by
    have hh := (open_annulus hr (side_eq ha hz)).1
    intro h0;rw [h0,norm_zero] at hh;norm_num at hh
  have he : (R*z⁻¹)^N = (s:ℂ)*(z-1) := by
    rw [mul_pow,hR,inv_pow]
    apply mul_right_cancel₀ (pow_ne_zero N hz0)
    rw [mul_assoc,inv_mul_cancel₀ (pow_ne_zero N hz0),mul_one]
    linear_combination -(s:ℂ)*(side_eq ha hz) - (p:ℂ)^k*hs'
  apply IsIntegral.of_pow hn
  rw [he]
  exact (isIntegral_intCast s).mul ((integral_root ha.monic hz).sub isIntegral_one)

theorem inverse_trace_integer (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    {n : ℕ} (hn : k*n < N) {x : ℚ} (hx : inverseTrace (cpoly A).roots n = (x:ℂ)) :
    ∃ a : ℤ, (a:ℚ) = x := by
  obtain ⟨R,_,hR⟩ := scale_exists hr
  have hR' : (R:ℂ)^N = (p:ℂ)^k := by exact_mod_cast hR
  have hi : IsIntegral ℤ ((R:ℂ)^n * (x:ℂ)) := by
    rw [← hx,inverseTrace,← Multiset.sum_map_mul_left]
    apply IsIntegral.multiset_sum
    intro u hu
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hu
    rw [← mul_pow]
    exact (scaled_inverse_integral hr ha hR' hz).pow n
  apply denominator_power hr.1 hn
  have hw := hi.pow N
  rw [mul_pow,← pow_mul,mul_comm n,pow_mul,hR',← pow_mul] at hw
  exact hw

lemma first_inverse_formula (_ha : A.Monic) (h0 : A.coeff 0 ≠ 0) :
    inverseTrace (cpoly A).roots 1 = -((A.coeff 1:ℂ)/(A.coeff 0:ℂ)) := by
  have hz : (cpoly A).eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero,cpoly,coeff_map,Int.coe_castRingHom]
    change (A.coeff 0 : ℂ) ≠ 0
    exact_mod_cast h0
  have hh := (IsAlgClosed.splits (cpoly A)).eval_derivative_div_eval_of_ne_zero hz
  rw [← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,coeff_derivative] at hh
  simp only [zero_sub,one_div,inv_neg,Multiset.sum_map_neg,Nat.cast_zero,zero_add,mul_one,
    cpoly,coeff_map,Int.coe_castRingHom] at hh
  simp [inverseTrace,cpoly,hh]

theorem first_inverse (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) :
    ∃ T : ℤ, A.coeff 1 = -T * A.coeff 0 := by
  have h0 : A.coeff 0 ≠ 0 := by
    have ht := const_divides ha hr.2.1 hr.2.2.1
    rw [← coeff_zero_eq_eval_zero] at ht
    intro h
    rw [h,Int.natAbs_zero,zero_dvd_iff] at ht
    exact pow_ne_zero _ (show p.Prime from hr.1).ne_zero ht
  obtain ⟨T,hT⟩ := inverse_trace_integer hr ha (n:=1) (by simpa using (box hr).1)
    (x:=-((A.coeff 1:ℚ)/(A.coeff 0:ℚ))) (by simpa using first_inverse_formula ha.monic h0)
  refine ⟨T,?_⟩
  have hh := (eq_div_iff (by exact_mod_cast h0 : (A.coeff 0:ℚ) ≠ 0)).mp
    (show (-(T:ℚ)) = (A.coeff 1:ℚ)/(A.coeff 0:ℚ) by rw [hT,neg_neg])
  exact_mod_cast hh.symm

#print axioms denominator_power
#print axioms scaled_inverse_integral
#print axioms inverse_trace_integer
#print axioms first_inverse
end Trinomial.FiniteApplication
