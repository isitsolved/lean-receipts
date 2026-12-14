import Posed5837.LocalFactorization
import Posed5837.TracePair

/-! # Irreducibility results for Bhattacharjee's Conjecture 9.1

Write m = bE and k = bH with E, H coprime. In this file p does not divide b.
The obstruction below is unconditional under these hypotheses. No numerical
certificate or conjectured bound is used in the two irreducibility results. -/
noncomputable section
open Polynomial
namespace Posed5837

private theorem choose_factor {p N M : ℕ} (hp : Nat.Prime p) (hN : 0 < N)
    (hNe : Even N) (hM : 1 ≤ M)
    (h : ∃ A B : ℤ[X], A.Monic ∧ B.Monic ∧ 1 ≤ A.natDegree ∧ 1 ≤ B.natDegree ∧
      A * B = X ^ (N+1) - X ^ N - C ((p : ℤ)^M)) :
    ∃ A B : ℤ[X], A.Monic ∧ B.Monic ∧ 1 ≤ A.natDegree ∧ 1 ≤ B.natDegree ∧
      A * B = X ^ (N+1) - X ^ N - C ((p : ℤ)^M) ∧
      ∀ x : ℝ, (A.map (Int.castRingHom ℝ)).eval x ≠ 0 := by
  obtain ⟨A,B,ha,hb,hda,hdb,hf⟩ := h
  rcases exists_factor_without_real_roots hp hN hNe hM ha hb hf with hA | hB
  · exact ⟨A,B,ha,hb,hda,hdb,hf,hA⟩
  · exact ⟨B,A,hb,ha,hdb,hda,(mul_comm B A).trans hf,hB⟩

/-- Every proper factorization forces an integral trace difference in two
explicit real intervals and a specified residue class. -/
theorem trace_obstruction {p b E H : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3)
    (hb : 2 ≤ b) (hpb : ¬ p ∣ b) (he : 1 ≤ E) (hh : 1 ≤ H) (hc : Nat.Coprime E H)
    (hred : ¬ Irreducible (X * (X ^ 2 + 1) ^ (b*E) + C ((p : ℚ) ^ (b*H)) : ℚ[X])) :
    ∃ (r : ℕ) (D : ℤ), 1 ≤ r ∧ r < 2*b ∧ (b = 2 → r = 2) ∧
      (((p^H : ℕ) : ℤ) ∣ ((2*b : ℕ) : ℤ)*D - (r : ℤ)) ∧
      |(D : ℝ)| ≤ (3 * (r : ℝ) / 2) * (Real.log (p^H : ℕ) / Real.log 2) ∧
      |1 - (D : ℝ)| ≤ (3 * ((2*b-r : ℕ) : ℝ) / 2) * (Real.log (p^H : ℕ) / Real.log 2) := by
  let : Fact p.Prime := ⟨hp⟩
  have hp' : 3 ≤ p := by omega
  have hL : 2 ≤ 2*b := by omega
  have hpL : ¬ p ∣ 2*b := by
    intro h
    rcases hp.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · exact hpb h
  have hk : 1 ≤ b*H := Nat.mul_pos (by omega) hh
  have hN : 2 ≤ 2*b*E := le_trans hL (Nat.le_mul_of_pos_right _ he)
  have hM : 1 ≤ H * (2*b) := Nat.mul_pos hh (by omega)
  have hs := strict_small hp hp' hk hred
  have hE : 2 ≤ E := by
    by_contra! h
    have h1 : E = 1 := by omega
    rw [h1, mul_one] at hs
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_mul_of_pos_right b hh)).trans
      (Nat.pow_le_pow_left (by omega : 2 ≤ p) (b*H)))) hs
  have hq : 3 ≤ p^H := hp'.trans (Nat.le_self_pow (by omega : H ≠ 0) p)
  have hbig : 2 < (p^H)^(2*b) := hq.trans (Nat.le_self_pow (by omega : 2*b ≠ 0) _)
  have hsmall : (p^H)^(2*b) < 2^(2*b*E) := by
    have hh' := Nat.pow_lt_pow_left hs (by decide : 2 ≠ 0)
    rw [← pow_mul, ← pow_mul] at hh'
    rw [← pow_mul, show H*(2*b) = b*H*2 by ring, show 2*b*E = b*E*2 by ring]
    exact hh'
  obtain ⟨A,B,ha,hb',hda,hdb,hf,hno⟩ := choose_factor hp (by omega : 0 < 2*b*E)
    (by exact ⟨b*E, by ring⟩) hM (tri_factors hp (by ring) (by ring) hred)
  have hbar := (trinomial_factor_signs_and_eval_one hp hp' hM ha hb' hno hf).2.2.1
  rw [pow_mul (p : ℤ) H (2*b)] at hf
  obtain ⟨r,hr,hr',hd,ha0,_,hb0⟩ :=
    trinomial_factor_deg_and_const hL he hh hc ha hb' hda hdb hbar hf
  obtain ⟨hdiv,hcongr,u,U,Ω,S,hΩ,hS,hcard,hpow,_,hfrob⟩ :=
    local_weierstrass_and_congr hp' hL hpL hE hh hc hr hr' ha hb' hd ha0 hbar hf
  let D : ℤ := -A.coeff (A.natDegree - 1) + A.coeff 1 / A.eval 0
  refine ⟨r, D, hr, hr', ?_, ?_, ?_⟩
  · intro hb2
    subst b
    have h2 := frobenius_subset_card_eq_two_L4 hp3 U hΩ hS hpow hfrob (by omega) (by omega)
    omega
  · dsimp only [D]
    rw [hd]
    exact hcongr
  · exact bounded_traces hN hq hbig hsmall ha hb' hda hdb ha0 hb0 (by
      rw [Nat.cast_pow]; exact hf) hdiv

/-- A uniform bound for the reduced prime power, with no upper limit on b. -/
theorem reduced_prime_power_bound {p b E H : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3)
    (hb : 2 ≤ b) (hpb : ¬ p ∣ b) (he : 1 ≤ E) (hh : 1 ≤ H) (hc : Nat.Coprime E H)
    (hred : ¬ Irreducible (X * (X ^ 2 + 1) ^ (b*E) + C ((p : ℚ) ^ (b*H)) : ℚ[X])) :
    (p^H : ℝ) ≤ b * (1 + (3 * (2*b : ℝ) / 2) * (Real.log (p^H : ℕ) / Real.log 2)) := by
  obtain ⟨r,D,hr,hr',_,hdiv,h₁,h₂⟩ := trace_obstruction hp hp3 hb hpb he hh hc hred
  have hq : 0 < p^H := pow_pos hp.pos _
  have h := q_bound_of_congr hr hr' hq hdiv h₁ h₂
  have hmin : min r (2*b-r) ≤ b := by omega
  have hpos : 0 ≤ Real.log (p^H : ℕ) := Real.log_nonneg (by exact_mod_cast hq)
  rw [← Nat.cast_pow]
  refine h.trans ?_
  rw [Nat.cast_mul, Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast hmin
  · have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity

/-- The prime-to-p case for arbitrary gcd b ≥ 2 and p^H ≥ (2b)^5. -/
theorem irreducible_large_reduced_power {p b E H : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3)
    (hb : 2 ≤ b) (hpb : ¬ p ∣ b) (he : 1 ≤ E) (hh : 1 ≤ H) (hc : Nat.Coprime E H)
    (hlarge : (2*b)^5 ≤ p^H) :
    Irreducible (X * (X ^ 2 + 1) ^ (b*E) + C ((p : ℚ) ^ (b*H)) : ℚ[X]) := by
  by_contra hred
  have h := reduced_prime_power_bound hp hp3 hb hpb he hh hc hred
  have hq : 3 ≤ p^H := (by omega : 3 ≤ p).trans (Nat.le_self_pow (by omega : H ≠ 0) p)
  apply (not_lt_of_ge hlarge)
  apply q_lt_L_pow_five (by omega) hq
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  rw [Nat.cast_pow] at h
  convert h using 1
  ring

/-- The gcd-two case outside the small-prime-power range. -/
theorem irreducible_gcd_two_large {p E H : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3)
    (he : 1 ≤ E) (hh : 1 ≤ H) (hc : Nat.Coprime E H) (hlarge : 31 ≤ p^H) :
    Irreducible (X * (X ^ 2 + 1) ^ (2*E) + C ((p : ℚ) ^ (2*H)) : ℚ[X]) := by
  by_contra hred
  have hp2 : ¬ p ∣ 2 := by
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  obtain ⟨r,D,_,_,hr,hdiv,h₁,_⟩ := trace_obstruction hp hp3 le_rfl hp2 he hh hc hred
  have hr2 := hr rfl
  subst r
  have hd : ((p ^ H : ℕ) : ℤ) ∣ 2 * (2*D-1) := by
    convert hdiv using 1
    push_cast
    ring
  have hdn : p^H ∣ 2 * (2*D-1).natAbs := by
    have h := Int.natCast_dvd.mp hd
    simpa [Int.natAbs_mul] using h
  have hd' : ((p ^ H : ℕ) : ℤ) ∣ 2*D-1 :=
    Int.natCast_dvd.mpr (((hp.coprime_iff_not_dvd.mpr hp2).pow_left H).dvd_of_dvd_mul_left hdn)
  have hne : 2*D-1 ≠ 0 := by omega
  have hle : (p^H : ℕ) ≤ (2*D-1).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hd')
  have hreal : ((p^H : ℕ) : ℝ) ≤ |2*(D : ℝ)-1| := by
    have hle' : (((p^H : ℕ) : ℤ)) ≤ |2*D-1| := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hle
    exact_mod_cast hle'
  apply (not_lt_of_ge hlarge)
  apply q_lt_31_of_gcd_two (by omega)
  norm_num only [Nat.cast_ofNat] at h₁
  rw [abs_le] at h₁
  rcases le_total 0 (2*(D : ℝ)-1) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hreal
    linarith
  · rw [abs_of_nonpos hneg] at hreal
    linarith

/-- The bounds in the original exponents. The first branch is sharper for gcd two. -/
theorem irreducible_from_gcd {p m k : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3)
    (hm : 0 < m) (hk : 0 < k)
    (hsize : (Nat.gcd m k = 2 ∧ 31 ≤ p^(k / 2)) ∨
      (¬ p ∣ Nat.gcd m k) ∧ (2 * Nat.gcd m k)^5 ≤ p^(k / Nat.gcd m k)) :
    Irreducible (X * (X ^ 2 + 1) ^ m + C ((p : ℚ) ^ k) : ℚ[X]) := by
  let b := Nat.gcd m k
  have hb : 0 < b := Nat.gcd_pos_of_pos_left k hm
  have hmc : b * (m / b) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)
  have hkc : b * (k / b) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)
  have he : 1 ≤ m/b := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m k)) hb
  have hh : 1 ≤ k/b := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_right m k)) hb
  have hc : Nat.Coprime (m/b) (k/b) := Nat.coprime_div_gcd_div_gcd hb
  by_cases h1 : b = 1
  · exact irreducible_of_coprime p m k hp hp3 hm hk h1
  suffices h : Irreducible (X * (X ^ 2 + 1) ^ (b * (m/b)) +
      C ((p : ℚ) ^ (b * (k/b))) : ℚ[X]) by rwa [hmc, hkc] at h
  rcases hsize with ⟨hg,hq⟩ | ⟨hpb,hq⟩
  · have h2 : b = 2 := hg
    rw [h2] at he hh hc ⊢
    exact irreducible_gcd_two_large hp hp3 he hh hc hq
  · exact irreducible_large_reduced_power hp hp3 (by omega) hpb he hh hc hq

#print axioms irreducible_from_gcd
#print axioms trace_obstruction
#print axioms reduced_prime_power_bound
#print axioms irreducible_large_reduced_power
#print axioms irreducible_gcd_two_large

end Posed5837
