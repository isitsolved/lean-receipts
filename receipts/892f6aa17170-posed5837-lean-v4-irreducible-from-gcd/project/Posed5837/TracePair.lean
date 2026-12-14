import Posed5837.TraceBridge
import Posed5837.Reduction5837
import Posed5837.Section7_11

noncomputable section
open Polynomial
namespace Posed5837

lemma tri_monic_degree (N : ℕ) (a : ℤ) :
    (X ^ (N + 1) - X ^ N - C a : ℤ[X]).Monic ∧
    (X ^ (N + 1) - X ^ N - C a : ℤ[X]).natDegree = N + 1 := by
  have h : (X ^ N : ℤ[X]).natDegree < (X ^ (N + 1) : ℤ[X]).natDegree := by simp
  have h' : (C a).natDegree < (X ^ (N + 1) - X ^ N : ℤ[X]).natDegree := by
    rw [natDegree_sub_eq_left_of_natDegree_lt h, natDegree_X_pow, natDegree_C]; omega
  exact ⟨((monic_X_pow _).sub_of_left (degree_lt_degree h)).sub_of_left (degree_lt_degree h'),
    by rw [natDegree_sub_eq_left_of_natDegree_lt h', natDegree_sub_eq_left_of_natDegree_lt h,
      natDegree_X_pow]⟩

lemma trace_pair {A B : ℤ[X]} {N : ℕ} (hN : 2 ≤ N) {a : ℤ}
    (hAm : A.Monic) (hBm : B.Monic) (hd : 0 < A.natDegree) (he : 0 < B.natDegree)
    (hA : A.eval 0 ≠ 0) (hB : B.eval 0 ≠ 0)
    (hf : A * B = X ^ (N + 1) - X ^ N - C a)
    (hdiv : A.eval 0 ∣ A.coeff 1) :
    B.eval 0 ∣ B.coeff 1 ∧
    -B.coeff (B.natDegree - 1) + B.coeff 1 / B.eval 0 =
      1 - (-A.coeff (A.natDegree - 1) + A.coeff 1 / A.eval 0) := by
  have hnext : A.nextCoeff + B.nextCoeff = -1 := by
    rw [← hAm.nextCoeff_mul hBm, hf,
      nextCoeff_of_natDegree_pos (by rw [(tri_monic_degree N a).2]; omega),
      (tri_monic_degree N a).2, Nat.add_sub_cancel]
    rw [coeff_sub, coeff_C]
    simp [coeff_X_pow, show N ≠ 0 by omega]
  rw [nextCoeff_of_natDegree_pos hd, nextCoeff_of_natDegree_pos he] at hnext
  have hlin : A.coeff 1 * B.eval 0 + A.eval 0 * B.coeff 1 = 0 := by
    have hc : (derivative (A * B)).eval 0 = 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative, hf]
      rw [coeff_sub, coeff_C]
      simp [coeff_X_pow, show 1 ≠ N by omega, show N ≠ 0 by omega]
    have d (P : ℤ[X]) : (derivative P).eval 0 = P.coeff 1 := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp
    rwa [derivative_mul, eval_add, eval_mul, eval_mul, d, d] at hc
  obtain ⟨u, hu⟩ := hdiv
  rw [hu] at hlin
  have hb1 : B.coeff 1 = B.eval 0 * (-u) := by
    apply mul_left_cancel₀ hA
    linear_combination hlin
  refine ⟨⟨-u, hb1⟩, ?_⟩
  rw [hu, hb1, Int.mul_ediv_cancel_left _ hB, Int.mul_ediv_cancel_left _ hA]
  omega

theorem bounded_traces {A B : ℤ[X]} {N L q r : ℕ}
    (hN : 2 ≤ N) (hq : 3 ≤ q) (hbig : 2 < q ^ L) (hsmall : q ^ L < 2 ^ N)
    (hAm : A.Monic) (hBm : B.Monic) (hd : 0 < A.natDegree) (he : 0 < B.natDegree)
    (hA : (A.eval 0).natAbs = q ^ r) (hB : (B.eval 0).natAbs = q ^ (L - r))
    (hf : A * B = X ^ (N + 1) - X ^ N - C ((q : ℤ)^L))
    (hdiv : A.eval 0 ∣ A.coeff 1) :
    let D : ℤ := -A.coeff (A.natDegree - 1) + A.coeff 1 / A.eval 0
    |(D : ℝ)| ≤ (3 * (r : ℝ) / 2) * (Real.log q / Real.log 2) ∧
    |1 - (D : ℝ)| ≤ (3 * ((L - r : ℕ) : ℝ) / 2) * (Real.log q / Real.log 2) := by
  intro D
  have hq0 : 0 < q := by omega
  have h0 {P : ℤ[X]} {s : ℕ} (h : (P.eval 0).natAbs = q ^ s) : P.eval 0 ≠ 0 := by
    intro hh
    rw [hh, Int.natAbs_zero] at h
    exact (pow_ne_zero s hq0.ne') h.symm
  obtain ⟨hdiv', hcomp⟩ := trace_pair hN hAm hBm hd he (h0 hA) (h0 hB) hf hdiv
  have hc (z : ℂ) (hz : ((A * B).map (Int.castRingHom ℂ)).eval z = 0) :
      1 < ‖z‖ ∧ ‖z‖ < 2 := by
    rw [hf] at hz
    apply trinomial_complex_root_annulus (N := N) (c := (q : ℝ)^L)
      (by exact_mod_cast hbig) (by exact_mod_cast hsmall)
    simpa using hz
  constructor
  · exact factor_trace_bound hAm hd hq0 hA hdiv (fun z hz => hc z (by rw [Polynomial.map_mul, eval_mul, hz, zero_mul]))
  · have h := factor_trace_bound hBm he hq0 hB hdiv' (fun z hz => hc z (by rw [Polynomial.map_mul, eval_mul, hz, mul_zero]))
    rw [hcomp, Int.cast_sub, Int.cast_one] at h
    exact h

lemma strict_small {p m k : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hk : 1 ≤ k)
    (hred : ¬ Irreducible (X * (X ^ 2 + 1) ^ m + C ((p : ℚ) ^ k) : ℚ[X])) :
    p ^ k < 2 ^ m := by
  refine lt_of_le_of_ne (le_of_not_gt (fun h => hred (irreducible_of_two_pow_lt p m k hp hk h))) ?_
  intro he
  have h : p ∣ 2 ^ m := he ▸ dvd_pow_self p (by omega : k ≠ 0)
  have hh := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
  omega

lemma tri_factors {p m k N M : ℕ} (hp : Nat.Prime p)
    (hm : N = 2*m) (hk : M = 2*k)
    (hred : ¬ Irreducible (X * (X ^ 2 + 1) ^ m + C ((p : ℚ) ^ k) : ℚ[X])) :
    ∃ A B : ℤ[X], A.Monic ∧ B.Monic ∧ 1 ≤ A.natDegree ∧ 1 ≤ B.natDegree ∧
      A * B = X ^ (N+1) - X ^ N - C ((p : ℤ)^M) := by
  have hp0 := hp.pos
  have ht := mt (trinomial_iff m ((p : ℚ)^k) (by positivity)).mpr hred
  obtain ⟨hF, hdeg⟩ := tri_monic_degree N ((p : ℤ)^M)
  obtain ⟨A,B,ha,hb,hda,hdb,hAB⟩ :=
    exists_monic_int_factors_of_not_irreducible hF (by omega) (by
      rw [hm, hk, mul_comm 2 k, pow_mul (p : ℤ) k 2]
      simpa using ht)
  exact ⟨A,B,ha,hb,hda,hdb,hAB.symm⟩

end Posed5837
