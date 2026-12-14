import Twice

noncomputable section
open Polynomial
namespace Trinomial

private lemma norm_multiset_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map (fun z : ℂ => ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

private lemma one_lt_multiset_prod (s : Multiset ℝ) (hne : s ≠ 0)
    (h : ∀ x ∈ s, 1 < x) : 1 < s.prod := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a t ih =>
    have ha : 1 < a := h a (Multiset.mem_cons_self a t)
    by_cases ht : t = 0
    · subst ht; simpa using ha
    · have ht_prod : 1 < t.prod := ih ht (fun x hx => h x (Multiset.mem_cons_of_mem hx))
      rw [Multiset.prod_cons]
      nlinarith

private lemma prime_dvd_of_mul_eq_pow {p k a b : ℕ} (hp : Nat.Prime p)
    (ha : 2 ≤ a) (hprod : a * b = p ^ k) : p ∣ a := by
  have hne1 : a ≠ 1 := by omega
  let q := a.minFac
  have hq_prime : Nat.Prime q := Nat.minFac_prime hne1
  have hq_dvd_a : q ∣ a := Nat.minFac_dvd a
  have hq_dvd_pk : q ∣ p ^ k := hprod ▸ dvd_mul_of_dvd_left hq_dvd_a b
  have hq_dvd_p : q ∣ p := hq_prime.dvd_of_dvd_pow hq_dvd_pk
  rcases hp.eq_one_or_self_of_dvd q hq_dvd_p with hq1 | hqp
  · exact absurd hq1 hq_prime.ne_one
  · rwa [← hqp]

private lemma root_norm_gt_one_of_two_pow_lt {p m k : ℕ} (hbound : 2 ^ m < p ^ k)
    {z : ℂ} (hz : z * (z ^ 2 + 1) ^ m + (p : ℂ) ^ k = 0) : 1 < ‖z‖ := by
  by_contra hle
  push Not at hle
  have h1 : ‖z ^ 2 + 1‖ ≤ 2 := by
    calc ‖z ^ 2 + 1‖ ≤ ‖z ^ 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ = ‖z‖ ^ 2 + 1 := by simp [norm_pow]
    _ ≤ 1 ^ 2 + 1 := by nlinarith [norm_nonneg z]
    _ = 2 := by norm_num
  have hpow : ‖z ^ 2 + 1‖ ^ m ≤ (2 : ℝ) ^ m :=
    pow_le_pow_left₀ (norm_nonneg _) h1 m
  have heq : (p : ℂ) ^ k = -(z * (z ^ 2 + 1) ^ m) := eq_neg_of_add_eq_zero_right hz
  have hpk_norm : ((p : ℝ) ^ k) ≤ (2 : ℝ) ^ m := by
    have hnorm_eq : ‖(p : ℂ) ^ k‖ = ‖z‖ * ‖z ^ 2 + 1‖ ^ m := by
      rw [heq, norm_neg, norm_mul, norm_pow]
    have hnorm_pk : ‖(p : ℂ) ^ k‖ = (p : ℝ) ^ k := by
      rw [norm_pow, Complex.norm_natCast]
    rw [hnorm_pk] at hnorm_eq
    calc (p : ℝ) ^ k = ‖z‖ * ‖z ^ 2 + 1‖ ^ m := hnorm_eq
    _ ≤ 1 * (2 : ℝ) ^ m := mul_le_mul hle hpow (pow_nonneg (norm_nonneg _) _) zero_le_one
    _ = (2 : ℝ) ^ m := one_mul _
  have hstrict : ((2 : ℝ) ^ m) < (p : ℝ) ^ k := by exact_mod_cast hbound
  linarith

/-- **Section 1, Large-Constant Theorem**: If $p$ is prime, $k > 0$, and $p^k > 2^m$, then
$F(X) = X(X^2 + 1)^m + p^k$ is irreducible over $\mathbb{Q}$. -/
theorem irreducible_of_two_pow_lt (p m k : ℕ) (hp : Nat.Prime p) (_hk : 0 < k)
    (hbound : 2 ^ m < p ^ k) :
    Irreducible (X * (X ^ 2 + 1) ^ m + C ((p : ℚ) ^ k) : ℚ[X]) := by
  let FZ : ℤ[X] := X * (X ^ 2 + 1) ^ m + C ((p : ℤ) ^ k)
  have hbase : (X ^ 2 + 1 : ℤ[X]).Monic := by
    simpa using (monic_X_pow_add_C (1 : ℤ) (n := 2) (by decide))
  have hbase_deg : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by
    simpa only [map_one] using (natDegree_X_pow_add_C (r := (1 : ℤ)) (n := 2))
  have hmul_monic : (X * (X ^ 2 + 1) ^ m : ℤ[X]).Monic :=
    (monic_X (R := ℤ)).mul (hbase.pow m)
  have hmul_deg : (X * (X ^ 2 + 1) ^ m : ℤ[X]).natDegree = 2 * m + 1 := by
    rw [natDegree_mul X_ne_zero (hbase.pow m).ne_zero, natDegree_X, natDegree_pow, hbase_deg]
    omega
  have hdeglt : (C ((p : ℤ) ^ k) : ℤ[X]).degree < (X * (X ^ 2 + 1) ^ m : ℤ[X]).degree := by
    apply lt_of_not_ge
    intro hge
    have := natDegree_le_natDegree hge
    rw [natDegree_C, hmul_deg] at this
    omega
  have hFZ_monic : FZ.Monic := hmul_monic.add_of_left hdeglt
  have hFZ_deg : 1 ≤ FZ.natDegree := by
    have : FZ.natDegree = 2 * m + 1 := by
      rw [natDegree_add_eq_left_of_degree_lt hdeglt, hmul_deg]
    omega
  have hmapQ : FZ.map (Int.castRingHom ℚ) = (X * (X ^ 2 + 1) ^ m + C ((p : ℚ) ^ k) : ℚ[X]) := by
    simp [FZ]
  rw [← hmapQ]
  by_contra hred
  obtain ⟨A, B, hAm, hBm, hAd, hBd, hFAB⟩ :=
    exists_monic_int_factors_of_not_irreducible hFZ_monic hFZ_deg hred
  have factor_const_ge_two : ∀ G : ℤ[X], G.Monic → 1 ≤ G.natDegree → G ∣ FZ →
      2 ≤ (G.eval 0).natAbs := by
    intro G hGm hGd hGdvd
    let GC : ℂ[X] := G.map (Int.castRingHom ℂ)
    have hGCm : GC.Monic := hGm.map _
    have hGCs : GC.Splits := IsAlgClosed.splits GC
    have hGC_deg : GC.natDegree = G.natDegree := hGm.natDegree_map _
    have hcard : GC.roots.card = G.natDegree := by
      rw [← hGCs.natDegree_eq_card_roots, hGC_deg]
    have hne : (GC.roots.map (fun z : ℂ => ‖(0 : ℂ) - z‖)) ≠ 0 := by
      intro h0
      have hc := congrArg Multiset.card h0
      simp only [Multiset.card_map, Multiset.card_zero, hcard] at hc
      omega
    have hall : ∀ x ∈ GC.roots.map (fun z : ℂ => ‖(0 : ℂ) - z‖), 1 < x := by
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨z, hz_mem, rfl⟩
      rw [zero_sub, norm_neg]
      have hz_root_G : GC.IsRoot z := (mem_roots hGCm.ne_zero).mp hz_mem
      have hdvdC : GC ∣ FZ.map (Int.castRingHom ℂ) := map_dvd (Int.castRingHom ℂ) hGdvd
      rcases hdvdC with ⟨H, hH⟩
      have hz_eval : (FZ.map (Int.castRingHom ℂ)).eval z = 0 := by
        rw [hH, eval_mul, hz_root_G.eq_zero, zero_mul]
      have hz_eq : z * (z ^ 2 + 1) ^ m + (p : ℂ) ^ k = 0 := by
        simpa [FZ] using hz_eval
      exact root_norm_gt_one_of_two_pow_lt hbound hz_eq
    have hprod_gt : 1 < (GC.roots.map (fun z : ℂ => ‖(0 : ℂ) - z‖)).prod :=
      one_lt_multiset_prod _ hne hall
    have hevalC : ((G.eval 0 : ℤ) : ℂ) = GC.eval 0 := by
      simp [GC, eval_map, eval₂_at_zero, ← coeff_zero_eq_eval_zero]
    have hnorm_eval : ‖((G.eval 0 : ℤ) : ℂ)‖ =
        (GC.roots.map (fun z : ℂ => ‖(0 : ℂ) - z‖)).prod := by
      rw [hevalC, hGCs.eval_eq_prod_roots_of_monic hGCm 0, norm_multiset_prod, Multiset.map_map]
      rfl
    have hreal : (1 : ℝ) < ‖((G.eval 0 : ℤ) : ℂ)‖ := by rwa [hnorm_eval]
    rw [Complex.norm_intCast] at hreal
    have habs_int : (1 : ℤ) < |G.eval 0| := by exact_mod_cast hreal
    have hnat : 1 < (G.eval 0).natAbs := by
      have : ((G.eval 0).natAbs : ℤ) = |G.eval 0| := Int.natCast_natAbs (G.eval 0)
      omega
    omega
  have hA_ge : 2 ≤ (A.eval 0).natAbs :=
    factor_const_ge_two A hAm hAd ⟨B, hFAB⟩
  have hB_ge : 2 ≤ (B.eval 0).natAbs :=
    factor_const_ge_two B hBm hBd ⟨A, by rw [hFAB, mul_comm]⟩
  have hF0 : FZ.eval 0 = (p : ℤ) ^ k := by simp [FZ]
  have hAB0 : A.eval 0 * B.eval 0 = (p : ℤ) ^ k := by
    rw [← hF0, hFAB, eval_mul]
  have hnat_prod : (A.eval 0).natAbs * (B.eval 0).natAbs = p ^ k := by
    have := congrArg Int.natAbs hAB0
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hpA_nat : p ∣ (A.eval 0).natAbs := prime_dvd_of_mul_eq_pow hp hA_ge hnat_prod
  have hpB_nat : p ∣ (B.eval 0).natAbs :=
    prime_dvd_of_mul_eq_pow hp hB_ge (by rw [mul_comm]; exact hnat_prod)
  have hpA : (p : ℤ) ∣ A.eval 0 := Int.natCast_dvd.mpr hpA_nat
  have hpB : (p : ℤ) ∣ B.eval 0 := Int.natCast_dvd.mpr hpB_nat
  have hderiv_FZ : FZ.derivative.eval 0 = 1 := by
    change (X * (X ^ 2 + 1) ^ m + C ((p : ℤ) ^ k)).derivative.eval 0 = 1
    rw [derivative_add, derivative_C, add_zero, derivative_mul, derivative_X, one_mul]
    simp
  have hderiv_AB : FZ.derivative.eval 0 =
      A.derivative.eval 0 * B.eval 0 + A.eval 0 * B.derivative.eval 0 := by
    rw [hFAB, derivative_mul, eval_add, eval_mul, eval_mul]
  have hp_dvd_one_int : (p : ℤ) ∣ 1 := by
    rw [← hderiv_FZ, hderiv_AB]
    exact dvd_add (dvd_mul_of_dvd_right hpB _) (dvd_mul_of_dvd_left hpA _)
  have hp_dvd_one : p ∣ 1 := Int.ofNat_dvd.mp hp_dvd_one_int
  exact hp.not_dvd_one hp_dvd_one


/-- The reduced exponent two family with all odd primes and positive h. -/
theorem twice_all (p g h : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hg : 0 < g) (hh : 0 < h) :
    Irreducible (X * (X^2+1)^(2*g) + C ((p:ℚ)^(g*h)) : ℚ[X]) := by
  by_cases hq : 4 < p^h
  · apply irreducible_of_two_pow_lt _ _ _ hp (Nat.mul_pos hg hh)
    rw [pow_mul, mul_comm g h, pow_mul]
    exact Nat.pow_lt_pow_left hq hg.ne'
  have h1 : h = 1 := by
    by_contra hne
    have h9 : 3^2 ≤ p^h := (Nat.pow_le_pow_left hp3 2).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  rw [h1,pow_one] at hq
  have h4 : p ≠ 4 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 4) hp
  rw [show p = 3 by omega,h1,mul_one]
  exact posed5837_twice g hg

/-- Main application to the polynomial in Conjecture 9.1. -/
theorem irreducible_reduced_two (p m k : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hm : 0 < m) (hk : 0 < k) (he : m / Nat.gcd m k = 2) :
    Irreducible (X * (X^2+1)^m + C ((p:ℚ)^k) : ℚ[X]) := by
  let g := Nat.gcd m k
  have hg : 0 < g := Nat.gcd_pos_of_pos_left k hm
  have hmg : 2*g=m := by
    rw [← he]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left m k)
  obtain ⟨h,hkh⟩ := (show g ∣ k from Nat.gcd_dvd_right m k)
  have hh : 0 < h := by
    by_contra! h0
    rw [show h=0 by omega,mul_zero] at hkh
    omega
  have hmain := twice_all p g h hp hp3 hg hh
  rwa [hmg, ← hkh] at hmain

#print axioms irreducible_reduced_two
end Trinomial
