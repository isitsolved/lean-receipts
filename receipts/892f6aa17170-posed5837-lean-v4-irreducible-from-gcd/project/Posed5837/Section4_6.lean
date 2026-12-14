import Mathlib

/-!
# Sections 4 and 6: Global Factor Signs, Trace Bounds, Factor Reversal, and Discriminant Inequality

Complete Lean 4 formalization of the global algebraic and analytic inequalities from
Sections 4 and 6 (and the power-sum bound used again in Section 11):
1. Positivity of a monic real polynomial with no real roots, and $A(1) = 1$.
2. The $\sinh$ trace bound $|D| \le \frac{3r}{2}\log_2 q$ and the $q$-bound (4).
3. Purely algebraic polynomial-reversal identity (5*) and inequality (5) without complex integrals,
   together with the Section 7 lower bound on $|t|$ when $D \notin \{0, 1\}$.
4. Integral Vandermonde discriminant lower bound (via the Fundamental Theorem of Symmetric
   Polynomials and Vieta's formula) and the full all-order power-sum bound yielding (6).
-/
noncomputable section
open Polynomial Finset BigOperators
namespace Posed5837

/-! ### Part A: Positivity of monic polynomials without real roots, and `A(1) = 1` -/

/-- A monic real polynomial with no real roots is strictly positive everywhere on `ℝ`. -/
theorem monic_eval_pos_of_no_real_roots {A : ℝ[X]} (hAm : A.Monic)
    (hno : ∀ x : ℝ, A.eval x ≠ 0) (x : ℝ) : 0 < A.eval x := by
  have hpos_large : ∃ M : ℝ, 0 < A.eval M := by
    by_cases hd : A.natDegree = 0
    · refine ⟨0, ?_⟩
      rw [eq_one_of_monic_natDegree_zero hAm hd]
      simp
    · have hpos_deg : 0 < A.natDegree := Nat.pos_of_ne_zero hd
      have hdeg_pos : 0 < A.degree := by
        rw [Polynomial.degree_eq_natDegree hAm.ne_zero]
        exact_mod_cast hpos_deg
      have htend : Filter.Tendsto (fun t : ℝ => A.eval t) Filter.atTop Filter.atTop :=
        Polynomial.tendsto_atTop_of_leadingCoeff_nonneg A hdeg_pos
          (by rw [hAm.leadingCoeff]; positivity)
      rcases (Filter.tendsto_atTop.mp htend 1).exists with ⟨M, hM⟩
      exact ⟨M, by linarith⟩
  rcases hpos_large with ⟨M, hM⟩
  by_contra hle
  push Not at hle
  have hlt : A.eval x < 0 := lt_of_le_of_ne hle (hno x)
  have hcont : ContinuousOn (fun t : ℝ => A.eval t) (Set.uIcc x M) := A.continuous.continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (A.eval x) (A.eval M) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact ⟨by linarith, by linarith⟩
  rcases intermediate_value_uIcc hcont h0_mem with ⟨r, _, hr⟩
  exact hno r hr

/-- If `A * C = X^(N+1) - X^N - p^M` in `ℤ[X]` with `A` monic, `A` having no real roots,
and `p ∣ A(1) - 1`, then `A(1) = 1`. -/
theorem factor_eval_one_eq_one {A C : ℤ[X]} {p N M : ℕ} (hp : Nat.Prime p)
    (hAm : A.Monic) (hno : ∀ x : ℝ, (A.map (Int.castRingHom ℝ)).eval x ≠ 0)
    (hfac : A * C = X ^ (N + 1) - X ^ N - Polynomial.C ((p : ℤ) ^ M))
    (hmod : (p : ℤ) ∣ A.eval 1 - 1) : A.eval 1 = 1 := by
  have hposR : 0 < (A.map (Int.castRingHom ℝ)).eval 1 :=
    monic_eval_pos_of_no_real_roots (hAm.map _) hno 1
  have hposZ : (0 : ℤ) < A.eval 1 := by
    have hev : ((A.eval 1 : ℤ) : ℝ) = (A.map (Int.castRingHom ℝ)).eval 1 := by
      simp [eval_map]
    exact_mod_cast (hev.symm ▸ hposR)
  have hAC1 : A.eval 1 * C.eval 1 = -((p : ℤ) ^ M) := by
    have := congrArg (Polynomial.eval 1) hfac
    simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_C] using this
  have hdvd_nat : (A.eval 1).natAbs ∣ p ^ M := by
    refine ⟨(C.eval 1).natAbs, ?_⟩
    have := congrArg Int.natAbs hAC1
    simpa [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow] using this.symm
  have hnotdvd : ¬ (p ∣ (A.eval 1).natAbs) := by
    intro hpd
    have hpdZ : (p : ℤ) ∣ A.eval 1 := Int.natCast_dvd.mpr hpd
    have h1 : (p : ℤ) ∣ 1 := by
      have := dvd_sub hpdZ hmod
      simpa using this
    exact hp.not_dvd_one (Int.ofNat_dvd.mp h1)
  rcases (Nat.dvd_prime_pow hp).mp hdvd_nat with ⟨j, _, hj⟩
  cases j with
  | zero =>
    simp only [pow_zero] at hj
    omega
  | succ j' =>
    exfalso
    apply hnotdvd
    rw [hj, pow_succ']
    exact dvd_mul_right p _

/-! ### Part B: The `sinh` trace inequality and the `q`-bound (4) -/

/-- For `0 ≤ λ ≤ log 2`, we have `exp λ - exp (-λ) ≤ (3 / (2 * log 2)) * λ`. -/
theorem exp_sub_exp_neg_le_linear {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.log 2) :
    Real.exp x - Real.exp (-x) ≤ (3 / (2 * Real.log 2)) * x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let f : ℝ → ℝ := fun t => Real.exp t - Real.exp (-t)
  have hderiv1_at : ∀ u : ℝ, HasDerivAt f (Real.exp u + Real.exp (-u)) u := by
    intro u
    have hneg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u := by
      have h1 := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
      simpa [Function.comp_def] using h1
    have hsub := (Real.hasDerivAt_exp u).fun_sub hneg
    simpa [f, sub_neg_eq_add] using hsub
  have hderiv1 : deriv f = fun u => Real.exp u + Real.exp (-u) := by
    ext u
    exact (hderiv1_at u).deriv
  have hderiv2_at : ∀ u : ℝ, HasDerivAt (fun t : ℝ => Real.exp t + Real.exp (-t)) (Real.exp u - Real.exp (-u)) u := by
    intro u
    have hneg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u := by
      have h1 := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
      simpa [Function.comp_def] using h1
    have hadd := (Real.hasDerivAt_exp u).fun_add hneg
    simpa [sub_eq_add_neg] using hadd
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) f := by
    refine convexOn_of_deriv2_nonneg (convex_Ici 0) ?_ ?_ ?_ ?_
    · exact (Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
    · intro t _
      exact (hderiv1_at t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [hderiv1]
      exact (hderiv2_at t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := by simp only [interior_Ici, Set.mem_Ioi] at ht; linarith
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      rw [hderiv1, (hderiv2_at t).deriv]
      have : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
      linarith
  let θ : ℝ := x / Real.log 2
  have hθ0 : 0 ≤ θ := div_nonneg hx0 hlog2_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hlog2_pos).mpr hx1
  have hcomb : (1 - θ) * 0 + θ * Real.log 2 = x := by
    simp only [θ, mul_zero, zero_add]
    exact div_mul_cancel₀ x hlog2_pos.ne'
  have hineq := hconv.2 (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
    (Set.mem_Ici.mpr hlog2_pos.le)
    (show 0 ≤ 1 - θ by linarith) hθ0 (by ring)
  simp only [smul_eq_mul, hcomb] at hineq
  have hf0 : f 0 = 0 := by simp [f]
  have hflog2 : f (Real.log 2) = 3 / 2 := by
    simp only [f, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hf0, hflog2] at hineq
  calc f x ≤ (1 - θ) * 0 + θ * (3 / 2) := hineq
  _ = (3 / (2 * Real.log 2)) * x := by simp only [θ]; ring

/-- For any complex number `z` with `1 < ‖z‖ < 2`,
`|Re(z - z⁻¹)| ≤ (3 / (2 * log 2)) * log ‖z‖`. -/
theorem abs_re_sub_inv_le {z : ℂ} (h1 : 1 < ‖z‖) (h2 : ‖z‖ < 2) :
    |(z - z⁻¹).re| ≤ (3 / (2 * Real.log 2)) * Real.log ‖z‖ := by
  have hpos : 0 < ‖z‖ := by linarith
  have hnsq : ‖z‖ ^ 2 = Complex.normSq z := by rw [Complex.normSq_eq_norm_sq]
  have hre_inv : z⁻¹.re = z.re / ‖z‖ ^ 2 := by
    rw [Complex.inv_re, hnsq]
  have hre_sub : (z - z⁻¹).re = z.re * (1 - (‖z‖ ^ 2)⁻¹) := by
    rw [Complex.sub_re, hre_inv]
    ring
  have hfac_nonneg : 0 ≤ 1 - (‖z‖ ^ 2)⁻¹ := by
    have : 1 ≤ ‖z‖ ^ 2 := by nlinarith
    have : (‖z‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
    linarith
  have habs_re : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hstep1 : |(z - z⁻¹).re| ≤ ‖z‖ - ‖z‖⁻¹ := by
    rw [hre_sub, abs_mul, abs_of_nonneg hfac_nonneg]
    calc |z.re| * (1 - (‖z‖ ^ 2)⁻¹) ≤ ‖z‖ * (1 - (‖z‖ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right habs_re hfac_nonneg
    _ = ‖z‖ - ‖z‖⁻¹ := by field_simp [hpos.ne']
  have hlog0 : 0 ≤ Real.log ‖z‖ := Real.log_nonneg h1.le
  have hlog2 : Real.log ‖z‖ ≤ Real.log 2 := Real.log_le_log hpos h2.le
  have hstep2 := exp_sub_exp_neg_le_linear hlog0 hlog2
  rw [Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos] at hstep2
  linarith

/-- **Section 4, Equation (4)**: If `L * D ≡ r (mod q)` with `0 < r < L` and `D : ℤ` satisfies
both trace bounds `|D| ≤ (3*r/2)*log₂(q)` and `|1 - D| ≤ (3*(L-r)/2)*log₂(q)`, then
`q ≤ min(r, L - r) * (1 + (3 * L / 2) * log₂(q))`. -/
theorem q_bound_of_congr {L r q : ℕ} {D : ℤ}
    (hr0 : 0 < r) (hrL : r < L) (hq : 0 < q)
    (hcongr : (q : ℤ) ∣ (L : ℤ) * D - (r : ℤ))
    (hD1 : |(D : ℝ)| ≤ (3 * (r : ℝ) / 2) * (Real.log q / Real.log 2))
    (hD2 : |(1 - (D : ℝ))| ≤ (3 * ((L - r : ℕ) : ℝ) / 2) * (Real.log q / Real.log 2)) :
    (q : ℝ) ≤ (min r (L - r) : ℕ) * (1 + (3 * (L : ℝ) / 2) * (Real.log q / Real.log 2)) := by
  have hne0 : (L : ℤ) * D - (r : ℤ) ≠ 0 := by
    intro h0
    have hEq : (L : ℤ) * D = (r : ℤ) := sub_eq_zero.mp h0
    have hD_pos : 0 < D := by nlinarith
    have hD_lt : D < 1 := by nlinarith
    omega
  have hq_le_abs : (q : ℝ) ≤ |(L : ℝ) * (D : ℝ) - (r : ℝ)| := by
    rcases hcongr with ⟨k, hk⟩
    have hk_ne : k ≠ 0 := by
      intro hk0; rw [hk0, mul_zero] at hk; exact hne0 hk
    have hk_abs : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
    have hZ : (q : ℤ) ≤ |(L : ℤ) * D - (r : ℤ)| := by
      rw [hk, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ q)]
      nlinarith
    exact_mod_cast hZ
  have h1 : (q : ℝ) ≤ (r : ℝ) * (1 + (3 * (L : ℝ) / 2) * (Real.log q / Real.log 2)) := by
    have hL_abs : |(L : ℝ)| = L := abs_of_nonneg (Nat.cast_nonneg L)
    have hr_abs : |(r : ℝ)| = r := abs_of_nonneg (Nat.cast_nonneg r)
    have htri : |(L : ℝ) * (D : ℝ) - (r : ℝ)| ≤ (L : ℝ) * |(D : ℝ)| + (r : ℝ) := by
      calc |(L : ℝ) * (D : ℝ) - (r : ℝ)| ≤ |(L : ℝ) * (D : ℝ)| + |(r : ℝ)| := abs_sub _ _
      _ = (L : ℝ) * |(D : ℝ)| + (r : ℝ) := by rw [abs_mul, hL_abs, hr_abs]
    have hmul : (L : ℝ) * |(D : ℝ)| ≤ (L : ℝ) * ((3 * (r : ℝ) / 2) * (Real.log q / Real.log 2)) :=
      mul_le_mul_of_nonneg_left hD1 (Nat.cast_nonneg L)
    linarith
  have h2 : (q : ℝ) ≤ ((L - r : ℕ) : ℝ) * (1 + (3 * (L : ℝ) / 2) * (Real.log q / Real.log 2)) := by
    have hsub_cast : ((L - r : ℕ) : ℝ) = (L : ℝ) - (r : ℝ) := by
      rw [Nat.cast_sub hrL.le]
    have hrew : (L : ℝ) * (D : ℝ) - (r : ℝ) = ((L - r : ℕ) : ℝ) - (L : ℝ) * (1 - (D : ℝ)) := by
      rw [hsub_cast]; ring
    have htri : |(L : ℝ) * (D : ℝ) - (r : ℝ)| ≤ ((L - r : ℕ) : ℝ) + (L : ℝ) * |1 - (D : ℝ)| := by
      rw [hrew]
      calc |((L - r : ℕ) : ℝ) - (L : ℝ) * (1 - (D : ℝ))|
          ≤ |((L - r : ℕ) : ℝ)| + |(L : ℝ) * (1 - (D : ℝ))| := abs_sub _ _
        _ = ((L - r : ℕ) : ℝ) + (L : ℝ) * |1 - (D : ℝ)| := by
          rw [abs_of_nonneg (Nat.cast_nonneg (L - r)), abs_mul, abs_of_nonneg (Nat.cast_nonneg L)]
    have hmul : (L : ℝ) * |1 - (D : ℝ)| ≤
        (L : ℝ) * ((3 * ((L - r : ℕ) : ℝ) / 2) * (Real.log q / Real.log 2)) :=
      mul_le_mul_of_nonneg_left hD2 (Nat.cast_nonneg L)
    linarith
  rcases le_total r (L - r) with hle | hge
  · rw [Nat.min_eq_left hle]; exact h1
  · rw [Nat.min_eq_right hge]; exact h2

/-! ### Part C: Purely algebraic factor reversal identity (5*) and inequality (5) -/

private lemma coeff_mul_reflect_self {M : ℕ} (F : ℝ[X]) :
    (F * F.reflect M).coeff M = ∑ k ∈ Finset.range (M + 1), (F.coeff k) ^ 2 := by
  rw [coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F.coeff i * (F.reflect M).coeff j) M]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_reflect, revAt_le (Nat.sub_le M k), Nat.sub_sub_self hkM, sq]

private lemma reflect_reflect_self {M : ℕ} (F : ℝ[X]) :
    (F.reflect M).reflect M = F := by
  ext k
  rw [coeff_reflect, coeff_reflect, revAt_invol]

private lemma coeff_mul_one_eq (F G : ℝ[X]) :
    (F * G).coeff 1 = F.coeff 0 * G.coeff 1 + F.coeff 1 * G.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F.coeff i * G.coeff j) 1]
  simp [Finset.sum_range_succ]

private lemma coeff_mul_top {d1 d2 : ℕ} {F G : ℝ[X]}
    (hF : F.natDegree ≤ d1) (hG : G.natDegree ≤ d2) :
    (F * G).coeff (d1 + d2) = F.coeff d1 * G.coeff d2 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F.coeff i * G.coeff j) (d1 + d2)]
  rw [Finset.sum_eq_single d1]
  · simp
  · intro i hi hne
    rw [Finset.mem_range] at hi
    by_cases hgt : d1 < i
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < i), zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < d1 + d2 - i), mul_zero]
  · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))

private lemma coeff_mul_sub_one {d1 d2 : ℕ} (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    {F G : ℝ[X]} (hF : F.natDegree ≤ d1) (hG : G.natDegree ≤ d2) :
    (F * G).coeff (d1 + d2 - 1) = F.coeff d1 * G.coeff (d2 - 1) + F.coeff (d1 - 1) * G.coeff d2 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F.coeff i * G.coeff j) (d1 + d2 - 1)]
  have hpair : ({d1, d1 - 1} : Finset ℕ) ⊆ Finset.range (d1 + d2 - 1 + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]
    rcases hi with rfl | rfl <;> omega
  rw [← Finset.sum_subset hpair]
  · rw [Finset.sum_pair (by omega : d1 ≠ d1 - 1)]
    have h1 : d1 + d2 - 1 - d1 = d2 - 1 := by omega
    have h2 : d1 + d2 - 1 - (d1 - 1) = d2 := by omega
    rw [h1, h2]
  · intro i hi hnot
    rw [Finset.mem_range] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    by_cases hgt : d1 < i
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < i), zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < d1 + d2 - 1 - i), mul_zero]

/-- **Section 6, Factor Reversal Inequality (5)**: Purely algebraic polynomial-reflection proof
that for `P₀ = R*X^(N+1) - X^N - 1 = A_tilde * C_tilde` with `A_tilde` of degree `d` having
`coeff 0 = coeff d = 1`, `coeff 1 = -R*t`, `coeff (d-1) = -s/R`, and `Y = s - R^2 * t`,
we have `Y^2 / R^2 + (Y - 1)^2 ≤ 1`. -/
theorem factor_reversal_ineq {N d : ℕ} {R s t : ℝ} (hN : 2 ≤ N) (hd1 : 1 ≤ d) (hdN : d ≤ N)
    (hR : 0 < R)
    {At Ct : ℝ[X]}
    (hP0 : At * Ct = Polynomial.C R * X ^ (N + 1) - X ^ N - 1)
    (hAt_deg : At.natDegree = d)
    (hCt_deg : Ct.natDegree ≤ N + 1 - d)
    (hAt0 : At.coeff 0 = 1)
    (hAt1 : At.coeff 1 = -(R * t))
    (hAt_dm1 : At.coeff (d - 1) = -(s / R))
    (hAt_d : At.coeff d = 1) :
    let Y := s - R ^ 2 * t
    Y ^ 2 / R ^ 2 + (Y - 1) ^ 2 ≤ 1 := by
  intro Y
  let P0 : ℝ[X] := Polynomial.C R * X ^ (N + 1) - X ^ N - 1
  let d' : ℕ := N + 1 - d
  have hd'1 : 1 ≤ d' := by omega
  have hdd' : d + d' = N + 1 := Nat.add_sub_of_le (by omega)
  have hdd'm1 : d + d' - 1 = N := by omega
  let Ar : ℝ[X] := At.reflect d
  have hAr_deg : Ar.natDegree ≤ d := by
    simpa [Ar, hAt_deg] using (natDegree_reflect_le (N := d) (p := At))
  let Q : ℝ[X] := Ar * Ct
  -- Core algebraic identity: Q * reflect(N+1, Q) = P0 * reflect(N+1, P0)
  have hQ_refl : Q.reflect (N + 1) = At * Ct.reflect d' := by
    rw [← hdd']
    dsimp only [Q]
    rw [reflect_mul Ar Ct hAr_deg hCt_deg, reflect_reflect_self At]
  have hP0_eq : At * Ct = P0 := hP0
  have hP0_refl : P0.reflect (N + 1) = Ar * Ct.reflect d' := by
    rw [← hP0_eq, ← hdd']
    exact reflect_mul At Ct hAt_deg.le hCt_deg
  have hprod_eq : Q * Q.reflect (N + 1) = P0 * P0.reflect (N + 1) := by
    rw [hQ_refl, hP0_refl, ← hP0_eq]
    dsimp only [Q]
    ring
  -- Compare coefficients at X^(N+1)
  have hsum_sq : ∑ k ∈ Finset.range (N + 2), (Q.coeff k) ^ 2 =
      ∑ k ∈ Finset.range (N + 2), (P0.coeff k) ^ 2 := by
    rw [← coeff_mul_reflect_self Q, ← coeff_mul_reflect_self P0, hprod_eq]
  -- Evaluate coefficients of P0
  have hP0_coeff : ∀ k, P0.coeff k =
      (if k = N + 1 then R else 0) - (if k = N then 1 else 0) - (if k = 0 then 1 else 0) := by
    intro k
    simp [P0, coeff_C_mul, coeff_X_pow, coeff_one]
  have hN0 : N ≠ 0 := by omega
  have hN1 : N ≠ 1 := by omega
  have hNp10 : N + 1 ≠ 0 := by omega
  have hNp11 : N + 1 ≠ 1 := by omega
  have hNneNp1 : N ≠ N + 1 := by omega
  have hsum_P0 : ∑ k ∈ Finset.range (N + 2), (P0.coeff k) ^ 2 = 2 + R ^ 2 := by
    have hsplit : ∀ k ∈ Finset.range (N + 2),
        (P0.coeff k) ^ 2 =
          (if k = 0 then (1 : ℝ) else 0) + (if k = N then 1 else 0) + (if k = N + 1 then R ^ 2 else 0) := by
      intro k _
      rw [hP0_coeff k]
      by_cases hk0 : k = 0
      · subst hk0; simp [hN0.symm]
      · by_cases hkN : k = N
        · subst hkN; simp [hk0]
        · by_cases hkN1 : k = N + 1
          · subst hkN1; simp
          · simp [hk0, hkN, hkN1]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [Finset.mem_range, show 0 < N + 2 by omega, show N < N + 2 by omega]
    ring
  -- Determine boundary coefficients of Ct from P0 = At * Ct
  have hCt0 : Ct.coeff 0 = -1 := by
    have h := congrArg (fun p : ℝ[X] => p.coeff 0) hP0_eq
    rw [mul_coeff_zero, hAt0, one_mul, hP0_coeff 0] at h
    simp [hN0.symm] at h
    exact h
  have hCt1 : Ct.coeff 1 = -(R * t) := by
    have h := congrArg (fun p : ℝ[X] => p.coeff 1) hP0_eq
    rw [coeff_mul_one_eq, hAt0, hAt1, hCt0, hP0_coeff 1] at h
    simp [hN0, hN1.symm] at h
    linarith
  have hCt_top : Ct.coeff d' = R := by
    have h := congrArg (fun p : ℝ[X] => p.coeff (N + 1)) hP0_eq
    rw [hP0_coeff (N + 1)] at h
    simp at h
    rw [← hdd', coeff_mul_top hAt_deg.le hCt_deg, hAt_d, one_mul] at h
    exact h
  have hCt_sub : Ct.coeff (d' - 1) = s - 1 := by
    have h := congrArg (fun p : ℝ[X] => p.coeff N) hP0_eq
    rw [hP0_coeff N] at h
    simp [hN0] at h
    rw [← hdd'm1, coeff_mul_sub_one hd1 hd'1 hAt_deg.le hCt_deg, hAt_d, hAt_dm1, hCt_top, one_mul] at h
    have hsimp : -(s / R) * R = -s := by field_simp [hR.ne']
    linarith
  -- Compute coefficients of Ar = reflect d At
  have hAr0 : Ar.coeff 0 = 1 := by simp [Ar, coeff_reflect, hAt_d]
  have hAr1 : Ar.coeff 1 = -(s / R) := by
    rw [show Ar.coeff 1 = At.coeff (d - 1) by simp [Ar, coeff_reflect, hd1]]
    exact hAt_dm1
  have hAr_dm1 : Ar.coeff (d - 1) = -(R * t) := by
    have : revAt d (d - 1) = 1 := by rw [revAt_le (Nat.sub_le d 1)]; omega
    rw [show Ar.coeff (d - 1) = At.coeff 1 by simp [Ar, coeff_reflect, this]]
    exact hAt1
  have hAr_d : Ar.coeff d = 1 := by simp [Ar, coeff_reflect, hAt0]
  -- Compute Q.coeff at 0, 1, N, N+1
  have hQ0 : Q.coeff 0 = -1 := by
    dsimp only [Q]; rw [mul_coeff_zero, hAr0, hCt0, one_mul]
  have hQ1 : Q.coeff 1 = Y / R := by
    dsimp only [Q, Y]
    rw [coeff_mul_one_eq, hAr0, hAr1, hCt0, hCt1]
    field_simp [hR.ne']
    ring
  have hQN1 : Q.coeff (N + 1) = R := by
    dsimp only [Q]
    rw [← hdd', coeff_mul_top hAr_deg hCt_deg, hAr_d, hCt_top, one_mul]
  have hQN : Q.coeff N = Y - 1 := by
    dsimp only [Q, Y]
    rw [← hdd'm1, coeff_mul_sub_one hd1 hd'1 hAr_deg hCt_deg, hAr_d, hAr_dm1, hCt_sub, hCt_top]
    ring
  -- Keep only the 4 distinct indices {0, 1, N, N+1} in the sum of squares
  have hfour_sub : ({0, 1, N, N + 1} : Finset ℕ) ⊆ Finset.range (N + 2) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]
    rcases hk with rfl | rfl | rfl | rfl <;> omega
  have hle_sum : ∑ k ∈ ({0, 1, N, N + 1} : Finset ℕ), (Q.coeff k) ^ 2 ≤
      ∑ k ∈ Finset.range (N + 2), (Q.coeff k) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hfour_sub (fun _ _ _ => sq_nonneg _)
  rw [hsum_sq, hsum_P0] at hle_sum
  have hfour_eval : ∑ k ∈ ({0, 1, N, N + 1} : Finset ℕ), (Q.coeff k) ^ 2 =
      (Q.coeff 0) ^ 2 + (Q.coeff 1) ^ 2 + (Q.coeff N) ^ 2 + (Q.coeff (N + 1)) ^ 2 := by
    rw [Finset.sum_insert (by simp [hN0.symm])]
    rw [Finset.sum_insert (by simp [hN0, hN1.symm])]
    rw [Finset.sum_insert (by simp)]
    rw [Finset.sum_singleton]
    ring
  rw [hfour_eval, hQ0, hQ1, hQN, hQN1, div_pow] at hle_sum
  linarith

/-- Consequence of (5) for Section 7: `0 ≤ Y ≤ 2 * R^2 / (R^2 + 1)`, and when `D = s - t ∉ {0, 1}`
we obtain the explicit lower bound on `|t|`. -/
theorem trace_lower_bound_of_reversal {R s t : ℝ} (hR : 1 < R)
    (h5 : (s - R ^ 2 * t) ^ 2 / R ^ 2 + (s - R ^ 2 * t - 1) ^ 2 ≤ 1) :
    let Y := s - R ^ 2 * t
    (0 ≤ Y ∧ Y ≤ 1 + (R ^ 2 - 1) / (R ^ 2 + 1)) ∧
    (∀ Δ : ℝ, s - t ≤ -Δ → Δ / (R ^ 2 - 1) ≤ -t) ∧
    (∀ Δ : ℝ, 1 + Δ ≤ s - t → Δ / (R ^ 2 - 1) - 1 / 2 ≤ t) := by
  intro Y
  have hR_pos : 0 < R := by linarith
  have hR2_pos : 0 < R ^ 2 := by positivity
  have hR2m1_pos : 0 < R ^ 2 - 1 := by nlinarith
  have hR2p1_pos : 0 < R ^ 2 + 1 := by linarith
  have hquad : Y * ((R ^ 2 + 1) * Y - 2 * R ^ 2) ≤ 0 := by
    have hmul : Y ^ 2 + R ^ 2 * (Y - 1) ^ 2 ≤ R ^ 2 := by
      have := mul_le_mul_of_nonneg_left h5 hR2_pos.le
      have hsimp : R ^ 2 * (Y ^ 2 / R ^ 2 + (Y - 1) ^ 2) = Y ^ 2 + R ^ 2 * (Y - 1) ^ 2 := by
        field_simp [hR2_pos.ne']
      linarith
    nlinarith
  have hY0 : 0 ≤ Y := by
    by_contra hlt
    push Not at hlt
    have : (R ^ 2 + 1) * Y - 2 * R ^ 2 < 0 := by nlinarith
    have : 0 < Y * ((R ^ 2 + 1) * Y - 2 * R ^ 2) := mul_pos_of_neg_of_neg hlt this
    linarith
  have hY1 : Y ≤ 1 + (R ^ 2 - 1) / (R ^ 2 + 1) := by
    have hbound : (R ^ 2 + 1) * Y ≤ 2 * R ^ 2 := by
      by_contra hgt
      push Not at hgt
      have hpos1 : 0 < (R ^ 2 + 1) * Y - 2 * R ^ 2 := by linarith
      have hposY : 0 < Y := by nlinarith
      have : 0 < Y * ((R ^ 2 + 1) * Y - 2 * R ^ 2) := mul_pos hposY hpos1
      linarith
    rw [show 1 + (R ^ 2 - 1) / (R ^ 2 + 1) = (2 * R ^ 2) / (R ^ 2 + 1) by
      field_simp [hR2p1_pos.ne']; ring]
    exact (le_div_iff₀ hR2p1_pos).mpr (by linarith)
  refine ⟨⟨hY0, hY1⟩, ?_, ?_⟩
  · intro Δ hD
    rw [div_le_iff₀ hR2m1_pos]
    have : (-t) * (R ^ 2 - 1) = Y - (s - t) := by dsimp only [Y]; ring
    linarith
  · intro Δ hD
    have hhalf : 1 / (R ^ 2 + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hR2p1_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hkey : Δ - (R ^ 2 - 1) / (R ^ 2 + 1) ≤ t * (R ^ 2 - 1) := by
      have : t * (R ^ 2 - 1) = (s - t) - Y := by dsimp only [Y]; ring
      linarith
    have hdiv : (Δ - (R ^ 2 - 1) / (R ^ 2 + 1)) / (R ^ 2 - 1) ≤ t :=
      (div_le_iff₀ hR2m1_pos).mpr hkey
    have hrew : (Δ - (R ^ 2 - 1) / (R ^ 2 + 1)) / (R ^ 2 - 1) =
        Δ / (R ^ 2 - 1) - 1 / (R ^ 2 + 1) := by
      field_simp [hR2m1_pos.ne', hR2p1_pos.ne']
    linarith

/-! ### Part D: Vandermonde discriminant bound and Section 6 / Section 11 power-sum inequality (6) -/

/-- For a monic integer polynomial `A` whose complex roots are `β : Fin d → ℂ`, the squared
Vandermonde determinant `(det (vandermonde β)) ^ 2` is a rational integer. -/
theorem vandermonde_det_sq_isInt {d : ℕ} {A : ℤ[X]} (_hAm : A.Monic) (_hAd : A.natDegree = d)
    (β : Fin d → ℂ)
    (hsplit : A.map (Int.castRingHom ℂ) = ∏ i : Fin d, (X - Polynomial.C (β i))) :
    ∃ n : ℤ, (Matrix.vandermonde β).det ^ 2 = (n : ℂ) := by
  let discPoly : MvPolynomial (Fin d) ℤ := (Matrix.vandermonde MvPolynomial.X).det ^ 2
  have hsym : discPoly.IsSymmetric := by
    intro σ
    dsimp only [discPoly]
    rw [map_pow]
    have hmat : MvPolynomial.rename σ (Matrix.vandermonde MvPolynomial.X).det =
        (Matrix.vandermonde (fun i : Fin d => (MvPolynomial.X (σ i) : MvPolynomial (Fin d) ℤ))).det := by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp [Matrix.vandermonde_apply]
    rw [hmat]
    have hperm : Matrix.vandermonde (fun i : Fin d => (MvPolynomial.X (σ i) : MvPolynomial (Fin d) ℤ)) =
        (Matrix.vandermonde MvPolynomial.X).submatrix σ id := by
      ext i j
      simp [Matrix.vandermonde_apply]
    rw [hperm, Matrix.det_permute, mul_pow]
    have hsign : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin d) ℤ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · simp [h1]
      · simp [hm1]
    rw [hsign, one_mul]
  obtain ⟨P, hP⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin d) ℤ (by simp : Fintype.card (Fin d) ≤ d)
    ⟨discPoly, hsym⟩
  -- Evaluate each elementary symmetric polynomial at β using Vieta's formula
  let eInt : Fin d → ℤ := fun i => (-1 : ℤ) ^ (i.1 + 1) * A.coeff (d - (i.1 + 1))
  have hesymm_eval : ∀ i : Fin d,
      MvPolynomial.aeval β (MvPolynomial.esymm (Fin d) ℤ (i.1 + 1)) = (eInt i : ℂ) := by
    intro i
    let s : Multiset ℂ := Finset.univ.val.map β
    have hcard : Multiset.card s = d := by simp [s]
    have hprod_ms : (s.map fun t => X - Polynomial.C t).prod = A.map (Int.castRingHom ℂ) := by
      rw [hsplit, Finset.prod_eq_multiset_prod]
      simp [s, Function.comp_def]
    have hk : d - (i.1 + 1) ≤ Multiset.card s := by omega
    have hvieta := Multiset.prod_X_sub_C_coeff s hk
    rw [hprod_ms, coeff_map, hcard, Nat.sub_sub_self (by omega : i.1 + 1 ≤ d)] at hvieta
    have hmv_eq : MvPolynomial.aeval β (MvPolynomial.esymm (Fin d) ℤ (i.1 + 1)) = s.esymm (i.1 + 1) := by
      rw [MvPolynomial.esymm, map_sum]
      simp_rw [map_prod, MvPolynomial.aeval_X]
      exact (Finset.esymm_map_val β Finset.univ (i.1 + 1)).symm
    rw [hmv_eq]
    have hsign_sq : ((-1 : ℂ) ^ (i.1 + 1)) * ((-1 : ℂ) ^ (i.1 + 1)) = 1 := by
      rw [← mul_pow]; norm_num
    have hcoeff : ((A.coeff (d - (i.1 + 1)) : ℤ) : ℂ) = (-1 : ℂ) ^ (i.1 + 1) * s.esymm (i.1 + 1) := by
      simpa using hvieta
    dsimp only [eInt]
    push_cast
    calc s.esymm (i.1 + 1) = ((-1 : ℂ) ^ (i.1 + 1) * (-1 : ℂ) ^ (i.1 + 1)) * s.esymm (i.1 + 1) := by
          rw [hsign_sq, one_mul]
      _ = (-1 : ℂ) ^ (i.1 + 1) * ((-1 : ℂ) ^ (i.1 + 1) * s.esymm (i.1 + 1)) := by ring
      _ = (-1 : ℂ) ^ (i.1 + 1) * ((A.coeff (d - (i.1 + 1)) : ℤ) : ℂ) := by rw [← hcoeff]
  refine ⟨MvPolynomial.eval eInt P, ?_⟩
  have heval_disc : MvPolynomial.aeval β discPoly = (Matrix.vandermonde β).det ^ 2 := by
    dsimp only [discPoly]
    rw [map_pow, AlgHom.map_det]
    congr 2
    ext i j
    simp [Matrix.vandermonde_apply]
  rw [← heval_disc]
  have hP_val : ((MvPolynomial.esymmAlgHom (Fin d) ℤ d P) : MvPolynomial (Fin d) ℤ) = discPoly :=
    congrArg Subtype.val hP
  rw [← hP_val]
  suffices hgen : ∀ Q : MvPolynomial (Fin d) ℤ,
      MvPolynomial.aeval β ((MvPolynomial.esymmAlgHom (Fin d) ℤ d Q) : MvPolynomial (Fin d) ℤ) =
      ((MvPolynomial.eval eInt Q : ℤ) : ℂ) from hgen P
  intro Q
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp [MvPolynomial.esymmAlgHom]
  | add p q hp hq =>
    simp only [map_add, Subalgebra.coe_add, Int.cast_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Subalgebra.coe_mul, Int.cast_mul, hp]
    congr 1
    simpa [MvPolynomial.esymmAlgHom] using hesymm_eval i

/-- Elementary unit-disk inequality: for `‖u‖ ≤ 1` and `‖v‖ ≤ 1`, `‖u - v‖ ≤ ‖1 - u * conj v‖`. -/
lemma norm_sub_le_norm_one_sub_mul_conj {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖u - v‖ ≤ ‖1 - u * starRingEnd ℂ v‖ := by
  have hsq : ‖u - v‖ ^ 2 ≤ ‖1 - u * starRingEnd ℂ v‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have hdiff : Complex.normSq (1 - u * starRingEnd ℂ v) - Complex.normSq (u - v) =
        (1 - Complex.normSq u) * (1 - Complex.normSq v) := by
      simp [Complex.normSq_apply]
      ring
    have hu1 : 0 ≤ 1 - Complex.normSq u := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg u]
    have hv1 : 0 ≤ 1 - Complex.normSq v := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg v]
    have hprod : 0 ≤ (1 - Complex.normSq u) * (1 - Complex.normSq v) := mul_nonneg hu1 hv1
    linarith
  nlinarith [norm_nonneg (u - v), norm_nonneg (1 - u * starRingEnd ℂ v)]

/-- Elementary log inequality: for `d ≥ 2`, `-(d - 1) * log (1 - 1 / d) ≤ 1`. -/
lemma neg_mul_log_one_sub_inv_le {d : ℕ} (hd : 2 ≤ d) :
    -((d : ℝ) - 1) * Real.log (1 - 1 / (d : ℝ)) ≤ 1 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hinv_eq : (1 - 1 / (d : ℝ))⁻¹ = 1 + 1 / ((d : ℝ) - 1) := by
    field_simp [hd_pos.ne', hdm1_pos.ne']
    ring
  have hlog_inv : -Real.log (1 - 1 / (d : ℝ)) = Real.log (1 + 1 / ((d : ℝ) - 1)) := by
    rw [← Real.log_inv, hinv_eq]
  have hlog_le : Real.log (1 + 1 / ((d : ℝ) - 1)) ≤ 1 / ((d : ℝ) - 1) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((d : ℝ) - 1) by positivity)
    linarith
  calc -((d : ℝ) - 1) * Real.log (1 - 1 / (d : ℝ))
      = ((d : ℝ) - 1) * (-Real.log (1 - 1 / (d : ℝ))) := by ring
    _ = ((d : ℝ) - 1) * Real.log (1 + 1 / ((d : ℝ) - 1)) := by rw [hlog_inv]
    _ ≤ ((d : ℝ) - 1) * (1 / ((d : ℝ) - 1)) := mul_le_mul_of_nonneg_left hlog_le hdm1_pos.le
    _ = 1 := by field_simp [hdm1_pos.ne']

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a t)
    have h2 : 1 ≤ ∏ i ∈ t, f i := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- **Sections 6 & 11, All-Order Discriminant Power-Sum Bound**:
Let `z : Fin d → ℂ` be the reciprocal roots `z i = (β i)⁻¹` of a monic squarefree integer
polynomial `A` of degree `d ≥ 2` with `1 < ‖β i‖` and `a = ∏ i, ‖β i‖ > 0`.
With `ρ = √(1 - 1 / d)`, for every `n ≥ 1`:
`ρ ^ (2 * n) / n * ‖∑ i, z i ^ n‖ ^ 2 ≤ d * (log d + 1 / 2 + 2 * log a)`. -/
theorem discriminant_power_sum_bound {d : ℕ} (hd : 2 ≤ d)
    {A : ℤ[X]} (hAm : A.Monic) (hAd : A.natDegree = d)
    (β : Fin d → ℂ) (hinj : Function.Injective β)
    (hsplit : A.map (Int.castRingHom ℂ) = ∏ i : Fin d, (X - Polynomial.C (β i)))
    (hgt1 : ∀ i : Fin d, 1 < ‖β i‖)
    {a : ℝ} (ha : a = ∏ i : Fin d, ‖β i‖) :
    let ρ : ℝ := Real.sqrt (1 - 1 / (d : ℝ))
    let Ksq : ℝ := (d : ℝ) * (Real.log d + 1 / 2 + 2 * Real.log a)
    ∀ n : ℕ, 1 ≤ n → (ρ ^ (2 * n) / (n : ℝ)) * ‖∑ i : Fin d, (β i)⁻¹ ^ n‖ ^ 2 ≤ Ksq := by
  intro ρ Ksq n hn
  have hd_pos : (0 : ℝ) < d := by positivity
  have hinv_d_pos : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have h1md_pos : 0 < 1 - 1 / (d : ℝ) := by
    have : 1 / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by exact_mod_cast (by omega : 1 < d))
    linarith
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr h1md_pos
  have hρ_sq : ρ ^ 2 = 1 - 1 / (d : ℝ) := Real.sq_sqrt h1md_pos.le
  have hρ2_lt1 : ρ ^ 2 < 1 := by linarith
  have hρ_lt1 : ρ < 1 := by nlinarith
  let z : Fin d → ℂ := fun i => (β i)⁻¹
  have hz_lt1 : ∀ i, ‖z i‖ < 1 := by
    intro i
    dsimp only [z]
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ (hgt1 i)
  have hβ_ne : ∀ i, β i ≠ 0 := by
    intro i h0; have := hgt1 i; rw [h0, norm_zero] at this; linarith
  -- Step 1: Lower bound on ∏_{i ≠ j} ‖z i - z j‖ from integrality of Vandermonde^2
  obtain ⟨m_disc, hm_disc⟩ := vandermonde_det_sq_isInt hAm hAd β hsplit
  have hdet_ne : (Matrix.vandermonde β).det ≠ 0 :=
    mt Matrix.det_vandermonde_eq_zero_iff.mp (by
      intro ⟨i, j, hij, hne⟩; exact hne (hinj hij))
  have hm_ne : m_disc ≠ 0 := by
    intro hm0
    rw [hm0, Int.cast_zero] at hm_disc
    exact hdet_ne (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp hm_disc)
  have hdet_sq_ge1 : (1 : ℝ) ≤ ‖(Matrix.vandermonde β).det‖ ^ 2 := by
    rw [← norm_pow, hm_disc, Complex.norm_intCast]
    have : (1 : ℤ) ≤ |m_disc| := Int.one_le_abs hm_ne
    exact_mod_cast this
  -- Relate ∏_{i, j : i ≠ j} ‖β i - β j‖ = ‖det(vandermonde β)‖ ^ 2
  have hprod_off_β : ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖β i - β j‖ =
      ‖(Matrix.vandermonde β).det‖ ^ 2 := by
    have hnorm_det : ‖(Matrix.vandermonde β).det‖ = ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖β j - β i‖ := by
      rw [Matrix.det_vandermonde, norm_prod]
      refine Finset.prod_congr rfl fun i _ => norm_prod _ _
    rw [hnorm_det]
    have hlt_eq : (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖β j - β i‖) ^ 2 =
        (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖β j - β i‖) *
        (∏ i : Fin d, ∏ j ∈ Finset.Iio i, ‖β j - β i‖) := by
      rw [sq]
      congr 1
      rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_Iio, true_and] at hp ⊢
        exact hp
      · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
        simp only [Sigma.mk.inj_iff] at h
        rcases h with ⟨rfl, h2⟩
        cases eq_of_heq h2
        rfl
      · intro ⟨i, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and] at hp ⊢
        exact ⟨⟨j, i⟩, hp, rfl⟩
      · intro ⟨i, j⟩ _
        exact norm_sub_rev (β j) (β i)
    rw [hlt_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Ioi, Finset.mem_Iio] at hj1 hj2
      exact lt_asymm hj1 hj2
    have hunion : Finset.Ioi i ∪ Finset.Iio i = Finset.univ.erase i := by
      ext j
      simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => lt_or_gt_of_ne h.symm⟩
    rw [← Finset.prod_union hdisj, hunion]
    refine Finset.prod_congr rfl fun j _ => norm_sub_rev (β i) (β j)
  -- Relate ∏_{i ≠ j} ‖z i - z j‖ = (∏_{i ≠ j} ‖β i - β j‖) / a ^ (2 * (d - 1))
  have ha_pos : 0 < a := by
    rw [ha]
    exact Finset.prod_pos fun i _ => by linarith [hgt1 i]
  have hprod_off_z : ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖ =
      (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖β i - β j‖) / a ^ (2 * (d - 1)) := by
    have hterm : ∀ i : Fin d, ∀ j ∈ Finset.univ.erase i,
        ‖z i - z j‖ = ‖β i - β j‖ / (‖β i‖ * ‖β j‖) := by
      intro i j _
      have hsub : z i - z j = (β j - β i) / (β i * β j) := by
        dsimp only [z]
        field_simp [hβ_ne i, hβ_ne j]
      rw [hsub, norm_div, norm_mul, norm_sub_rev]
    have hnum_den : ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖ =
        (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖β i - β j‖) /
        (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, (‖β i‖ * ‖β j‖)) := by
      simp_rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => hterm i j hj
    rw [hnum_den]
    congr 1
    have hden1 : ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖β i‖ = a ^ (d - 1) := by
      calc ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖β i‖
          = ∏ i : Fin d, ‖β i‖ ^ (d - 1) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        _ = (∏ i : Fin d, ‖β i‖) ^ (d - 1) := Finset.prod_pow _ _ _
        _ = a ^ (d - 1) := by rw [ha]
    have hden2 : ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖β j‖ = a ^ (d - 1) := by
      have hswap : ∀ i : Fin d, (∏ j ∈ Finset.univ.erase i, ‖β j‖) * ‖β i‖ = a := by
        intro i
        rw [ha, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      have hmul : (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖β j‖) * a = a ^ d := by
        calc (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖β j‖) * a
            = (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖β j‖) * (∏ i : Fin d, ‖β i‖) := by rw [ha]
          _ = ∏ i : Fin d, ((∏ j ∈ Finset.univ.erase i, ‖β j‖) * ‖β i‖) := (Finset.prod_mul_distrib).symm
          _ = ∏ i : Fin d, a := Finset.prod_congr rfl fun i _ => hswap i
          _ = a ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have had : a ^ d = a ^ (d - 1) * a := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      rw [had] at hmul
      exact mul_right_cancel₀ ha_pos.ne' hmul
    calc ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, (‖β i‖ * ‖β j‖)
        = (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖β i‖) *
          (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖β j‖) := by
            simp_rw [Finset.prod_mul_distrib]
      _ = a ^ (d - 1) * a ^ (d - 1) := by rw [hden1, hden2]
      _ = a ^ (2 * (d - 1)) := by rw [two_mul, pow_add]
  have hlog_z_lower : -((2 * (d - 1) : ℕ) : ℝ) * Real.log a ≤
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, Real.log ‖z i - z j‖ := by
    have hpos_pair : ∀ i : Fin d, ∀ j ∈ Finset.univ.erase i, ‖z i - z j‖ ≠ 0 := by
      intro i j hj
      have hij : j ≠ i := Finset.ne_of_mem_erase hj
      intro h0
      have : z i = z j := sub_eq_zero.mp (norm_eq_zero.mp h0)
      have : β i = β j := inv_injective this
      exact hij (hinj this).symm
    have hsum_eq_log : ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, Real.log ‖z i - z j‖ =
        Real.log (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖) := by
      rw [Real.log_prod (fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => hpos_pair i j hj)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.log_prod (fun j hj => hpos_pair i j hj)]
    rw [hsum_eq_log, hprod_off_z, hprod_off_β]
    have hdiv_ge : (a ^ (2 * (d - 1)))⁻¹ ≤ ‖(Matrix.vandermonde β).det‖ ^ 2 / a ^ (2 * (d - 1)) := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right hdet_sq_ge1 (pow_nonneg ha_pos.le _)
    have hlog_le := Real.log_le_log (inv_pos.mpr (pow_pos ha_pos _)) hdiv_ge
    rw [Real.log_inv, Real.log_pow] at hlog_le
    linarith
  -- Step 2: Upper bound on -∑_{i,j} log ‖1 - ρ^2 * z i * conj(z j)‖
  have hdiag : ∀ i : Fin d, -Real.log ‖1 - (ρ ^ 2 : ℂ) * z i * starRingEnd ℂ (z i)‖ ≤ Real.log d := by
    intro i
    have hmul_conj : z i * starRingEnd ℂ (z i) = (‖z i‖ ^ 2 : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hval : (1 : ℂ) - (ρ ^ 2 : ℂ) * z i * starRingEnd ℂ (z i) = ((1 - ρ ^ 2 * ‖z i‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, hmul_conj]; push_cast; ring
    have hge : 1 / (d : ℝ) ≤ 1 - ρ ^ 2 * ‖z i‖ ^ 2 := by
      have hz2 : ‖z i‖ ^ 2 ≤ 1 := by nlinarith [hz_lt1 i, norm_nonneg (z i)]
      have h1 : ρ ^ 2 * ‖z i‖ ^ 2 ≤ ρ ^ 2 := mul_le_of_le_one_right (sq_nonneg ρ) hz2
      linarith [hρ_sq]
    have hpos_val : 0 < 1 - ρ ^ 2 * ‖z i‖ ^ 2 := lt_of_lt_of_le hinv_d_pos hge
    rw [hval, Complex.norm_of_nonneg hpos_val.le]
    have hlog_ge := Real.log_le_log hinv_d_pos hge
    rw [one_div, Real.log_inv] at hlog_ge
    linarith
  have hoff : ∀ i : Fin d, ∀ j ∈ Finset.univ.erase i,
      -Real.log ‖1 - (ρ ^ 2 : ℂ) * z i * starRingEnd ℂ (z j)‖ ≤
        -Real.log ρ - Real.log ‖z i - z j‖ := by
    intro i j hj
    have hu : ‖(ρ : ℂ) * z i‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_of_nonneg hρ_pos.le]
      nlinarith [hz_lt1 i, norm_nonneg (z i)]
    have hv : ‖(ρ : ℂ) * z j‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_of_nonneg hρ_pos.le]
      nlinarith [hz_lt1 j, norm_nonneg (z j)]
    have h1 := norm_sub_le_norm_one_sub_mul_conj hu hv
    have hrew1 : (ρ : ℂ) * z i - (ρ : ℂ) * z j = (ρ : ℂ) * (z i - z j) := by ring
    have hrew2 : 1 - (ρ : ℂ) * z i * starRingEnd ℂ ((ρ : ℂ) * z j) =
        1 - (ρ ^ 2 : ℂ) * z i * starRingEnd ℂ (z j) := by
      rw [map_mul, Complex.conj_ofReal]
      ring
    rw [hrew1, hrew2, norm_mul, Complex.norm_of_nonneg hρ_pos.le] at h1
    have hne : ‖z i - z j‖ ≠ 0 := by
      have hij : j ≠ i := Finset.ne_of_mem_erase hj
      intro h0
      exact hij (hinj (inv_injective (sub_eq_zero.mp (norm_eq_zero.mp h0)))).symm
    have hpos_lhs : 0 < ρ * ‖z i - z j‖ := mul_pos hρ_pos (lt_of_le_of_ne (norm_nonneg _) hne.symm)
    have hlog_le := Real.log_le_log hpos_lhs h1
    rw [Real.log_mul hρ_pos.ne' hne] at hlog_le
    linarith
  have hsum_log_upper : ∑ i : Fin d, ∑ j : Fin d,
      (-Real.log ‖1 - (ρ ^ 2 : ℂ) * z i * starRingEnd ℂ (z j)‖) ≤ Ksq := by
    have hsplit_sum : ∀ i : Fin d,
        ∑ j : Fin d, (-Real.log ‖1 - (ρ ^ 2 : ℂ) * z i * starRingEnd ℂ (z j)‖) =
        (-Real.log ‖1 - (ρ ^ 2 : ℂ) * z i * starRingEnd ℂ (z i)‖) +
        ∑ j ∈ Finset.univ.erase i, (-Real.log ‖1 - (ρ ^ 2 : ℂ) * z i * starRingEnd ℂ (z j)‖) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp_rw [hsplit_sum, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin d, (-Real.log ‖1 - (ρ ^ 2 : ℂ) * z i * starRingEnd ℂ (z i)‖) ≤ (d : ℝ) * Real.log d := by
      calc ∑ i : Fin d, (-Real.log ‖1 - (ρ ^ 2 : ℂ) * z i * starRingEnd ℂ (z i)‖)
          ≤ ∑ _i : Fin d, Real.log d := Finset.sum_le_sum fun i _ => hdiag i
        _ = (d : ℝ) * Real.log d := by simp
    have h2 : ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          (-Real.log ‖1 - (ρ ^ 2 : ℂ) * z i * starRingEnd ℂ (z j)‖) ≤
        -((d : ℝ) * ((d : ℝ) - 1)) * Real.log ρ + (2 * ((d : ℝ) - 1)) * Real.log a := by
      calc ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
            (-Real.log ‖1 - (ρ ^ 2 : ℂ) * z i * starRingEnd ℂ (z j)‖)
          ≤ ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (-Real.log ρ - Real.log ‖z i - z j‖) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hoff i j hj
        _ = (∑ i : Fin d, ∑ _j ∈ Finset.univ.erase i, (-Real.log ρ)) -
            (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, Real.log ‖z i - z j‖) := by
            simp_rw [Finset.sum_sub_distrib]
        _ ≤ (∑ i : Fin d, ((d - 1 : ℕ) : ℝ) * (-Real.log ρ)) + ((2 * (d - 1) : ℕ) : ℝ) * Real.log a := by
            have hconst : ∀ i : Fin d, ∑ _j ∈ Finset.univ.erase i, (-Real.log ρ) =
                ((d - 1 : ℕ) : ℝ) * (-Real.log ρ) := by
              intro i
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            simp_rw [hconst]
            linarith [hlog_z_lower]
        _ = -((d : ℝ) * ((d : ℝ) - 1)) * Real.log ρ + (2 * ((d : ℝ) - 1)) * Real.log a := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hd1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
              simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ d)
            push_cast [hd1_cast]
            ring
    have hlogρ : -((d : ℝ) * ((d : ℝ) - 1)) * Real.log ρ ≤ (d : ℝ) / 2 := by
      have hρ_log : Real.log ρ = Real.log (1 - 1 / (d : ℝ)) / 2 := by
        dsimp only [ρ]
        rw [Real.log_sqrt h1md_pos.le]
      rw [hρ_log]
      have hstep := neg_mul_log_one_sub_inv_le hd
      have : -((d : ℝ) * ((d : ℝ) - 1)) * (Real.log (1 - 1 / (d : ℝ)) / 2) =
          ((d : ℝ) / 2) * (-((d : ℝ) - 1) * Real.log (1 - 1 / (d : ℝ))) := by ring
      rw [this]
      nlinarith
    have hloga_nonneg : 0 ≤ Real.log a := by
      apply Real.log_nonneg
      rw [ha]
      exact one_le_prod_real Finset.univ (fun i => ‖β i‖) fun i _ => (hgt1 i).le
    have h2a : (2 * ((d : ℝ) - 1)) * Real.log a ≤ (d : ℝ) * (2 * Real.log a) := by nlinarith
    dsimp only [Ksq]
    linarith
  -- Step 3: Relate -∑_{i,j} log ‖1 - ρ^2 z i conj(z j)‖ to the nonnegative Taylor series
  have hhasSum_pair : ∀ i j : Fin d,
      HasSum (fun m : ℕ => (((ρ ^ 2 : ℂ) * z i * starRingEnd ℂ (z j)) ^ m / (m : ℂ)).re)
        (-Real.log ‖1 - (ρ ^ 2 : ℂ) * z i * starRingEnd ℂ (z j)‖) := by
    intro i j
    have hw_lt1 : ‖(ρ ^ 2 : ℂ) * z i * starRingEnd ℂ (z j)‖ < 1 := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hρ_pos.le, Complex.norm_conj]
      have hprod_le1 : ‖z i‖ * ‖z j‖ ≤ 1 := by
        nlinarith [hz_lt1 i, hz_lt1 j, norm_nonneg (z i), norm_nonneg (z j)]
      nlinarith [sq_nonneg ρ, norm_nonneg (z i), norm_nonneg (z j), hρ2_lt1]
    have hC := Complex.hasSum_taylorSeries_neg_log hw_lt1
    have hR := Complex.reCLM.hasSum hC
    have hre_log : (-(Complex.log (1 - (ρ ^ 2 : ℂ) * z i * starRingEnd ℂ (z j)))).re =
        -Real.log ‖1 - (ρ ^ 2 : ℂ) * z i * starRingEnd ℂ (z j)‖ := by
      rw [Complex.neg_re, Complex.log_re]
    simpa [hre_log] using hR
  have hhasSum_total :
      HasSum (fun m : ℕ => if m = 0 then (0 : ℝ) else (ρ ^ (2 * m) / (m : ℝ)) * ‖∑ i : Fin d, z i ^ m‖ ^ 2)
        (∑ i : Fin d, ∑ j : Fin d, (-Real.log ‖1 - (ρ ^ 2 : ℂ) * z i * starRingEnd ℂ (z j)‖)) := by
    have hsum1 := hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
      hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => hhasSum_pair i j
    refine hsum1.congr_fun fun m => ?_
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg hm]
      have hterm_eq : ∀ i j : Fin d,
          (((ρ ^ 2 : ℂ) * z i * starRingEnd ℂ (z j)) ^ m / (m : ℂ)).re =
          (ρ ^ (2 * m) / (m : ℝ)) * (z i ^ m * starRingEnd ℂ (z j ^ m)).re := by
        intro i j
        have hpow : ((ρ ^ 2 : ℂ) * z i * starRingEnd ℂ (z j)) ^ m / (m : ℂ) =
            ((ρ ^ (2 * m) / (m : ℝ) : ℝ) : ℂ) * (z i ^ m * starRingEnd ℂ (z j ^ m)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← map_pow]
          push_cast
          ring
        rw [hpow, Complex.re_ofReal_mul]
      simp_rw [hterm_eq, ← Finset.mul_sum]
      congr 1
      have hnorm_sq : ‖∑ i : Fin d, z i ^ m‖ ^ 2 =
          ((∑ i : Fin d, z i ^ m) * starRingEnd ℂ (∑ j : Fin d, z j ^ m)).re := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hnorm_sq, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]
  have hnonneg : ∀ m : ℕ, 0 ≤ (if m = 0 then (0 : ℝ) else (ρ ^ (2 * m) / (m : ℝ)) * ‖∑ i : Fin d, z i ^ m‖ ^ 2) := by
    intro m
    split_ifs
    · exact le_rfl
    · positivity
  have hle_single : (ρ ^ (2 * n) / (n : ℝ)) * ‖∑ i : Fin d, z i ^ n‖ ^ 2 ≤
      ∑ i : Fin d, ∑ j : Fin d, (-Real.log ‖1 - (ρ ^ 2 : ℂ) * z i * starRingEnd ℂ (z j)‖) := by
    have hle := le_hasSum hhasSum_total n (fun m _ => hnonneg m)
    rwa [if_neg (by omega : n ≠ 0)] at hle
  exact hle_single.trans hsum_log_upper

/-- **Section 6, Discriminant Trace Bound (6)**: Specializing `discriminant_power_sum_bound` to `n = 1`
gives `‖∑ i, (β i)⁻¹‖ ^ 2 ≤ d * (log d + 1 / 2 + 2 * log a) / (1 - 1 / d)`. -/
theorem discriminant_trace_bound {d : ℕ} (hd : 2 ≤ d)
    {A : ℤ[X]} (hAm : A.Monic) (hAd : A.natDegree = d)
    (β : Fin d → ℂ) (hinj : Function.Injective β)
    (hsplit : A.map (Int.castRingHom ℂ) = ∏ i : Fin d, (X - Polynomial.C (β i)))
    (hgt1 : ∀ i : Fin d, 1 < ‖β i‖)
    {a : ℝ} (ha : a = ∏ i : Fin d, ‖β i‖) :
    ‖∑ i : Fin d, (β i)⁻¹‖ ^ 2 ≤
      (d : ℝ) * (Real.log d + 1 / 2 + 2 * Real.log a) / (1 - 1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have h1md_pos : 0 < 1 - 1 / (d : ℝ) := by
    have : 1 / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by exact_mod_cast (by omega : 1 < d))
    linarith
  have h1 := discriminant_power_sum_bound hd hAm hAd β hinj hsplit hgt1 ha 1 le_rfl
  simp only [mul_one, Nat.cast_one, div_one, pow_one, Real.sq_sqrt h1md_pos.le] at h1
  exact (le_div_iff₀ h1md_pos).mpr (by linarith)

#print axioms factor_eval_one_eq_one
#print axioms q_bound_of_congr
#print axioms factor_reversal_ineq
#print axioms discriminant_power_sum_bound
#print axioms discriminant_trace_bound
end Posed5837
