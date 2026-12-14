import GeneralCoprime
import CubeEdges

noncomputable section
open Polynomial
namespace Trinomial.Lifting

open Cubic

lemma reverse_power_int (P : ℤ[X]) (e : ℕ) : (P^e).reverse = P.reverse^e := by
  induction e with
  | zero => rw [pow_zero,pow_zero]; simpa only [C_1] using reverse_C (1:ℤ)
  | succ n ih => rw [pow_succ,pow_succ,reverse_mul_of_domain,ih]

def normalized (P : ℤ[X]) := C (P.coeff 0) * P.reverse

lemma normalized_zero {P : ℤ[X]} (hp : P.Monic) :
    (normalized P).coeff 0 = P.coeff 0 := by
  rw [normalized,coeff_C_mul,coeff_reverse,revAt_zero,hp.coeff_natDegree,mul_one]

lemma normalized_degree (P : ℤ[X]) : (normalized P).natDegree ≤ P.natDegree := by
  refine (natDegree_C_mul_le _ _).trans ?_
  unfold reverse
  simpa using (natDegree_reflect_le (N := P.natDegree) (p := P))

lemma normalized_power (P : ℤ[X]) (e : ℕ) :
    normalized (P^e) = (normalized P)^e := by
  rw [normalized,normalized,mul_pow,← C_pow,reverse_power_int,coeff_zero_eq_eval_zero,
      eval_pow,coeff_zero_eq_eval_zero]

lemma normalized_congr {A P : ℤ[X]} {m : ℤ} (hd : A.natDegree = P.natDegree)
    (hh : C m ∣ A-P) : C m ∣ normalized A - normalized P := by
  have h0 := (C_dvd_iff_dvd_coeff _ _).mp hh 0
  rw [coeff_sub] at h0
  have hr : C m ∣ A.reverse - P.reverse := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub,coeff_reverse,coeff_reverse,hd,← coeff_sub]
    exact (C_dvd_iff_dvd_coeff _ _).mp hh _
  have hc : C m ∣ C (A.coeff 0) - C (P.coeff 0) := by
    rw [← map_sub]
    exact map_dvd C h0
  unfold normalized
  convert dvd_add (dvd_mul_of_dvd_right hr (C (A.coeff 0)))
    (dvd_mul_of_dvd_left hc P.reverse) using 1
  ring

lemma power_difference {e : ℕ} {A P : ℤ[X]} {m : ℤ}
    (hd : A.natDegree = (P^e).natDegree) (hh : C m ∣ A-P^e)
    (hu : A.coeff 0 = 1 ∨ A.coeff 0 = -1) :
    C m ∣ ((normalized P)^e - P^e) - C (A.coeff 0)*diff A := by
  have hn := normalized_congr hd hh
  rw [normalized_power] at hn
  have hs : C (A.coeff 0)*C (A.coeff 0) = (1:ℤ[X]) := by
    rcases hu with h|h <;> simp [h]
  convert dvd_sub hh hn using 1
  unfold normalized diff
  linear_combination A * hs

lemma low_vanish {e d : ℕ} {A P : ℤ[X]} {m : ℤ}
    (hd : A.natDegree = (P^e).natDegree) (hh : C m ∣ A-P^e)
    (hu : A.coeff 0 = 1 ∨ A.coeff 0 = -1)
    (hlo : ∀ i ≤ d, (diff A).coeff i = 0) :
    ∀ i ≤ d, m ∣ ((normalized P)^e - P^e).coeff i := by
  intro i hi
  have h := (C_dvd_iff_dvd_coeff _ _).mp (power_difference hd hh hu) i
  rwa [coeff_sub,coeff_C_mul,hlo i hi,mul_zero,sub_zero] at h

#print axioms power_difference
end Trinomial.Lifting
