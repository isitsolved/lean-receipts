import LocalBlock8Approx

/-! The translated trinomial, modulo the square of the parameter order. -/
noncomputable section
open Polynomial
namespace Trinomial.LocalBlock8
variable {p a P H D N m : ℕ} {K : Type*} [Field K]
  [hp : Fact p.Prime] [CharP K p] {Y : K[X]} {z c d : K}

lemma power_linearization {R : Type*} [CommRing R] (x y : R) (D : ℕ) :
    ∃ r : R, (x+y)^D = x^D + (D:R)*x^(D-1)*y + y^2*r := by
  induction D with
  | zero => exact ⟨0, by simp⟩
  | succ D ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨(D:R)*x^(D-1) + (x+y)*r,?_⟩
    rw [pow_succ, hr]
    cases D with
    | zero => simp; ring
    | succ D =>
      simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ x]
      ring

def slopeUnit (z : K) (D P : ℕ) := (D:K) * (z^P)^(D-1)

lemma scalar_expansion (heq : P = p^a) (hn : N=P*D)
    (hy : X^H ∣ (Y - C z)^P) :
    ∃ R : K[X], Y^N = C (z^N) + C (slopeUnit z D P)*(Y-C z)^P + X^(2*H)*R := by
  have hFrob : Y^P = C (z^P) + (Y-C z)^P := by
    rw [heq, sub_pow_char_pow, C_pow]
    ring
  obtain ⟨r,hr⟩ := power_linearization (C (z^P)) ((Y-C z)^P) D
  obtain ⟨W,hw⟩ := hy
  refine ⟨W^2*r,?_⟩
  rw [hn, pow_mul, hFrob, hr, hw, pow_mul z, Nat.mul_comm 2 H, pow_mul X]
  simp only [slopeUnit, map_pow, map_mul, map_natCast]
  ring

lemma translated_value (heq : P = p^a) (hn : N=P*D)
    (hm : H ≤ m) (hc : slopeUnit z D P * c = z^N)
    (hy : C c * X^H * Y - (Y - C z)^P = C d * X^m) :
    ∃ R : K[X], -Y^N + C (z^N) + X^H*Y^(N+1) =
      C (slopeUnit z D P*d)*X^m + X^(2*H)*R := by
  have hdiv : X^H ∣ (Y-C z)^P := by
    rw [← sub_sub_cancel (C c * X^H * Y) ((Y-C z)^P), hy]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow _ hm) _)
  obtain ⟨R,hR⟩ := scalar_expansion heq hn hdiv
  obtain ⟨W,hW⟩ := hdiv
  let u := slopeUnit z D P
  refine ⟨-R + (C u*W + X^H*R)*Y,?_⟩
  have ha : C (z^N) = C u * C c := by rw [← hc, map_mul]
  rw [pow_succ Y N, hR, hW, ha, C_mul, Nat.mul_comm 2 H, pow_mul X]
  rw [hW] at hy
  unfold u
  linear_combination C (slopeUnit z D P) * hy

lemma top_multiplicity (heq : P = p^a) (hn : N=P*D)
    (hu : slopeUnit z D P ≠ 0) :
    -(X + C z)^N + C (z^N) ≠ 0 ∧
    multiplicity (X : K[X]) (-(X + C z)^N + C (z^N)) = P := by
  let W : K[X] := (X+C z)^D - C (z^D)
  have hw : W.coeff 1 = (D:K)*z^(D-1) := by
    have ht := taylor_coeff_one z ((X:K[X])^D)
    rw [taylor_apply, derivative_X_pow] at ht
    unfold W
    rw [coeff_sub, coeff_C, if_neg (by decide), sub_zero]
    simpa using ht
  have hv : W.coeff 1 ≠ 0 := by
    rw [hw]
    unfold slopeUnit at hu
    obtain ⟨hd,hz⟩ := mul_ne_zero_iff.mp hu
    rw [← pow_mul, Nat.mul_comm P, pow_mul] at hz
    exact mul_ne_zero hd (fun hg => hz (by rw [hg,zero_pow (by rw [heq]; exact (pow_pos hp.out.pos a).ne')]))
  have hwn : W ≠ 0 := fun hz => hv (by rw [hz,coeff_zero])
  have hmul : multiplicity X W = 1 := by
    apply multiplicity_eq_of_dvd_of_not_dvd
    · rw [pow_one, X_dvd_iff, coeff_zero_eq_eval_zero]
      simp [W]
    · exact fun h => hv (X_pow_dvd_iff.mp h 1 (by omega))
  have hflip : -(X+C z)^N + C (z^N) = -(W^P) := by
    unfold W
    rw [hn, heq, sub_pow_char_pow, ← pow_mul, ← C_pow, ← pow_mul, Nat.mul_comm D]
    ring
  have hfin := FiniteMultiplicity.of_prime_left (prime_X (R := K)) hwn
  rw [hflip]
  refine ⟨neg_ne_zero.mpr (pow_ne_zero _ hwn), ?_⟩
  have hpow : multiplicity X (W^P) = P := by
    rw [FiniteMultiplicity.multiplicity_pow prime_X hfin, hmul, mul_one]
  apply multiplicity_eq_of_dvd_of_not_dvd
  · rw [dvd_neg]
    exact pow_dvd_of_le_multiplicity hpow.ge
  · rw [dvd_neg]
    exact (FiniteMultiplicity.of_prime_left prime_X (pow_ne_zero P hwn)).not_pow_dvd_of_multiplicity_lt
      (by rw [hpow]; omega)

end Trinomial.LocalBlock8
