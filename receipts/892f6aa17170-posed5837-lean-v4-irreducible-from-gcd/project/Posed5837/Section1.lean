import Mathlib

/-!
# Section 1: Integral Factorization, the Large-Constant Case, and Trinomial Root Bounds

Complete Lean 4 formalization of Section 1 (beyond `trinomial_iff` in `Reduction5837.lean`):
1. Monic integral factorization from rational reducibility (Gauss's lemma).
2. Unconditional irreducibility of $x(x^2+1)^m + p^k$ over $\mathbb{Q}$ whenever $p^k > 2^m$
   (for *every* prime $p$, eliminating the $R \ge 2$ regime).
3. Real root uniqueness in $(1, 2)$, complex root annulus $1 < |\beta| < 2$, and separability
   of the trinomial $f(X) = X^{N+1} - X^N - q^L$ when $N$ is positive even and $q^L < 2^N$.
-/
noncomputable section
open Polynomial
namespace Posed5837

/-! ### 1. Gauss's lemma reduction to monic nonconstant factors over `ℤ` -/

theorem exists_monic_int_factors_of_not_irreducible {F : ℤ[X]} (hF : F.Monic)
    (hdeg : 1 ≤ F.natDegree) (hred : ¬ Irreducible (F.map (Int.castRingHom ℚ))) :
    ∃ A B : ℤ[X], A.Monic ∧ B.Monic ∧ 1 ≤ A.natDegree ∧ 1 ≤ B.natDegree ∧ F = A * B := by
  have hredZ : ¬ Irreducible F := by
    intro hirr
    have hmap : Irreducible (F.map (algebraMap ℤ ℚ)) :=
      (hF.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hirr
    exact hred hmap
  have hnotunit : ¬ IsUnit F := by
    intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    omega
  rw [irreducible_iff, not_and_or] at hredZ
  rcases hredZ with hnu | hfac
  · exact absurd hnotunit hnu
  push Not at hfac
  rcases hfac with ⟨A₀, B₀, hAB₀, hA₀u, hB₀u⟩
  have hlead : A₀.leadingCoeff * B₀.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hAB₀, hF.leadingCoeff]
  have hu_cases : A₀.leadingCoeff = 1 ∨ A₀.leadingCoeff = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one hlead
  let u : ℤ := A₀.leadingCoeff
  have hu2 : u * u = 1 := by
    rcases hu_cases with h1 | hm1
    · simp [u, h1]
    · simp [u, hm1]
  have hBu : u * B₀.leadingCoeff = 1 := hlead
  let A : ℤ[X] := C u * A₀
  let B : ℤ[X] := C u * B₀
  have hFAB : F = A * B := by
    calc F = 1 * (A₀ * B₀) := by rw [one_mul, hAB₀]
    _ = C (u * u) * (A₀ * B₀) := by rw [hu2, C_1]
    _ = (C u * A₀) * (C u * B₀) := by rw [C_mul]; ring
  have hAm : A.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C]
    exact hu2
  have hBm : B.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C]
    exact hBu
  have hAd : 1 ≤ A.natDegree := by
    by_contra hlt
    have h0 : A.natDegree = 0 := by omega
    have hA1 : A = 1 := eq_one_of_monic_natDegree_zero hAm h0
    have : IsUnit A₀ := isUnit_iff_exists_inv.mpr ⟨C u, by rw [mul_comm]; exact hA1⟩
    exact hA₀u this
  have hBd : 1 ≤ B.natDegree := by
    by_contra hlt
    have h0 : B.natDegree = 0 := by omega
    have hB1 : B = 1 := eq_one_of_monic_natDegree_zero hBm h0
    have : IsUnit B₀ := isUnit_iff_exists_inv.mpr ⟨C u, by rw [mul_comm]; exact hB1⟩
    exact hB₀u this
  exact ⟨A, B, hAm, hBm, hAd, hBd, hFAB⟩

/-! ### 2. Unconditional irreducibility when `2 ^ m < p ^ k` -/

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

/-! ### 3. Trinomial root bounds and separability in the regime `R < 2` (`q ^ L < 2 ^ N`) -/

/-- For even $N > 0$ and positive $c$, $X^{N+1} - X^N - c < 0$ for all real $x \le 1$. -/
theorem trinomial_neg_of_le_one {N : ℕ} (hNeven : Even N) {c x : ℝ} (hc : 0 < c) (hx : x ≤ 1) :
    x ^ (N + 1) - x ^ N - c < 0 := by
  rcases hNeven with ⟨m, rfl⟩
  have hxN_nonneg : 0 ≤ x ^ (m + m) := by
    rw [← two_mul, pow_mul]
    exact pow_nonneg (sq_nonneg x) m
  have hprod_nonpos : x ^ (m + m) * (x - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hxN_nonneg (by linarith)
  have hrew : x ^ (m + m + 1) - x ^ (m + m) = x ^ (m + m) * (x - 1) := by ring
  linarith

/-- For $N \ge 1$, $x \mapsto x^{N+1} - x^N - c$ is strictly increasing on $[1, \infty)$,
so it has at most one real root overall when $N$ is even and $c > 0$. -/
theorem trinomial_real_root_unique {N : ℕ} (hNpos : 0 < N) (hNeven : Even N)
    {c x y : ℝ} (hc : 0 < c)
    (hx : x ^ (N + 1) - x ^ N - c = 0) (hy : y ^ (N + 1) - y ^ N - c = 0) : x = y := by
  have hx_gt : 1 < x := by
    by_contra hle
    push Not at hle
    linarith [trinomial_neg_of_le_one hNeven hc hle]
  have hy_gt : 1 < y := by
    by_contra hle
    push Not at hle
    linarith [trinomial_neg_of_le_one hNeven hc hle]
  have mono : ∀ {u v : ℝ}, 1 < u → u < v → u ^ (N + 1) - u ^ N < v ^ (N + 1) - v ^ N := by
    intro u v hu huv
    have hu0 : 0 < u := by linarith
    have huN : u ^ N < v ^ N := pow_lt_pow_left₀ huv hu0.le (by omega)
    have h1 : u - 1 < v - 1 := by linarith
    have hmul : u ^ N * (u - 1) < v ^ N * (v - 1) :=
      mul_lt_mul'' huN h1 (pow_nonneg hu0.le N) (by linarith)
    calc u ^ (N + 1) - u ^ N = u ^ N * (u - 1) := by ring
    _ < v ^ N * (v - 1) := hmul
    _ = v ^ (N + 1) - v ^ N := by ring
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have := mono hx_gt hlt; linarith
  · exact heq
  · have := mono hy_gt hgt; linarith

/-- Every complex root $z$ of $z^{N+1} - z^N - c = 0$ with $2 < c < 2^N$ lies in the open
annulus $1 < \|z\| < 2$. -/
theorem trinomial_complex_root_annulus {N : ℕ} {c : ℝ} (hc_gt : 2 < c) (hc_lt : c < 2 ^ N)
    {z : ℂ} (hz : z ^ (N + 1) - z ^ N - (c : ℂ) = 0) : 1 < ‖z‖ ∧ ‖z‖ < 2 := by
  have heq : z ^ N * (z - 1) = (c : ℂ) := by
    calc z ^ N * (z - 1) = z ^ (N + 1) - z ^ N := by ring
    _ = (c : ℂ) := sub_eq_zero.mp hz
  have hnorm_eq : ‖z‖ ^ N * ‖z - 1‖ = c := by
    have := congrArg norm heq
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg (by linarith : 0 ≤ c)] at this
    exact this
  constructor
  · by_contra hle
    push Not at hle
    have hpow : ‖z‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg z) hle
    have hsub : ‖z - 1‖ ≤ 2 := by
      calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le z 1
      _ ≤ 1 + 1 := by simp [hle]
      _ = 2 := by norm_num
    have : c ≤ 2 := by
      calc c = ‖z‖ ^ N * ‖z - 1‖ := hnorm_eq.symm
      _ ≤ 1 * 2 := mul_le_mul hpow hsub (norm_nonneg _) zero_le_one
      _ = 2 := one_mul 2
    linarith
  · by_contra hge
    push Not at hge
    have hpow : (2 : ℝ) ^ N ≤ ‖z‖ ^ N := pow_le_pow_left₀ (by norm_num) hge N
    have hsub : 1 ≤ ‖z - 1‖ := by
      have := norm_sub_norm_le z (1 : ℂ)
      simp only [norm_one] at this
      linarith
    have : (2 : ℝ) ^ N ≤ c := by
      calc (2 : ℝ) ^ N = (2 : ℝ) ^ N * 1 := (mul_one _).symm
      _ ≤ ‖z‖ ^ N * ‖z - 1‖ := mul_le_mul hpow hsub zero_le_one (pow_nonneg (norm_nonneg z) N)
      _ = c := hnorm_eq
    linarith

/-- Any complex root $z$ of $X^{N+1} - X^N - c$ with $c > 2$ is a simple root
(its derivative $(N+1) z^N - N z^{N-1}$ does not vanish at $z$). -/
theorem trinomial_complex_root_simple {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc_gt : 2 < c)
    {z : ℂ} (hz : z ^ (N + 1) - z ^ N - (c : ℂ) = 0) :
    ((N + 1 : ℂ) * z ^ N - (N : ℂ) * z ^ (N - 1)) ≠ 0 := by
  have hgt1 : 1 < ‖z‖ := by
    by_contra hle
    push Not at hle
    have heq : z ^ N * (z - 1) = (c : ℂ) := by
      calc z ^ N * (z - 1) = z ^ (N + 1) - z ^ N := by ring
      _ = (c : ℂ) := sub_eq_zero.mp hz
    have hnorm_eq : ‖z‖ ^ N * ‖z - 1‖ = c := by
      have := congrArg norm heq
      rw [norm_mul, norm_pow, Complex.norm_of_nonneg (by linarith : 0 ≤ c)] at this
      exact this
    have hpow : ‖z‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg z) hle
    have hsub : ‖z - 1‖ ≤ 2 := by
      calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le z 1
      _ ≤ 1 + 1 := by simp [hle]
      _ = 2 := by norm_num
    linarith [mul_le_mul hpow hsub (norm_nonneg _) zero_le_one]
  intro hderiv
  have hzn : z ^ N = z ^ (N - 1) * z := by
    rw [← pow_succ, Nat.sub_add_cancel hN]
  have hfac : z ^ (N - 1) * (((N + 1 : ℂ) * z - (N : ℂ))) = 0 := by
    calc z ^ (N - 1) * ((N + 1 : ℂ) * z - (N : ℂ))
        = (N + 1 : ℂ) * (z ^ (N - 1) * z) - (N : ℂ) * z ^ (N - 1) := by ring
      _ = (N + 1 : ℂ) * z ^ N - (N : ℂ) * z ^ (N - 1) := by rw [← hzn]
      _ = 0 := hderiv
  rcases mul_eq_zero.mp hfac with hz0 | hlin
  · have hz_zero : z = 0 := eq_zero_of_pow_eq_zero hz0
    rw [hz_zero, norm_zero] at hgt1
    linarith
  · have hNp1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hNp1_ne : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast hNp1_pos.ne'
    have hz_val : z = (N : ℂ) / ((N : ℂ) + 1) := by
      rw [eq_div_iff hNp1_ne]
      linear_combination hlin
    have hnorm_z : ‖z‖ = (N : ℝ) / ((N : ℝ) + 1) := by
      rw [hz_val, norm_div, Complex.norm_natCast]
      have : ((N : ℂ) + 1) = (((N + 1 : ℕ) : ℂ)) := by push_cast; ring
      rw [this, Complex.norm_natCast]
      push_cast; ring
    have : ‖z‖ < 1 := by
      rw [hnorm_z, div_lt_one hNp1_pos]
      linarith
    linarith

#print axioms irreducible_of_two_pow_lt
end Posed5837
