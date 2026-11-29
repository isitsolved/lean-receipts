import Mathlib

/-!
# Practical numbers and Egyptian fractions

Let `c₀ = 14 / log 2`. We then have the following three results:

* There are infinitely many `n` such that every  `1 ≤ m ≤ n` is a sum of at most
  `c₀ (log log n)²` distinct divisors of `n`;
* Every rational `a / b ∈ (0,1)` with `b` sufficiently large is the sum of at
  most `2 c₀ (log log b)²` distinct unit fractions;
* For every sufficiently large `k` and every integer `b` with
 `2 ≤ b ≤ exp (exp (√(k / (2 c₀))))` there is a `k`-element set `A` of positive
 integers containing `b` with `∑_{n ∈ A} 1/n = 1`.

These results provide bounds Erdős Problems 18, 293 and 304 respectively. The
proofs were written down by ChatGPT and inspired by an earlier write-up of
ChatGPT and posted by Liam Price, on the first of the problems mentioned above.

https://www.overleaf.com/project/6a6209b061d71464999ab0e6

All results have been formalized by Aristotle (aristotle-harmonic@harmonic.fun)

https://github.com/Woett/ChatGPT-s-note-on-Erdos18/tree/main

Lean version: leanprover/lean4:v4.28.0
-/

open Finset

namespace SDS

/-! ## The constant `c₀` and elementary `log log` facts -/

/-- `c₀ = 14 / log 2`. -/
noncomputable def c0 : ℝ := 14 / Real.log 2

theorem c0_pos : 0 < c0 := by
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold c0; positivity

/-- For `x > e^e` one has `log (log x) > 1`. -/
theorem one_lt_loglog {x : ℝ} (hx : Real.exp (Real.exp 1) < x) : 1 < Real.log (Real.log x) := by
  have hx0 : 0 < Real.exp (Real.exp 1) := Real.exp_pos _
  have hlog : Real.exp 1 < Real.log x := by
    have := Real.log_lt_log hx0 hx
    rwa [Real.log_exp] at this
  have h1 : Real.log (Real.exp 1) < Real.log (Real.log x) :=
    Real.log_lt_log (Real.exp_pos 1) hlog
  rwa [Real.log_exp] at h1

/-- `log ∘ log` is monotone above `e^e`. -/
theorem loglog_le_loglog {x y : ℝ} (hx : Real.exp (Real.exp 1) < x) (hxy : x ≤ y) :
    Real.log (Real.log x) ≤ Real.log (Real.log y) := by
  have hx0 : (0:ℝ) < x := lt_trans (Real.exp_pos _) hx
  have hlogx : Real.exp 1 < Real.log x := by
    have := Real.log_lt_log (Real.exp_pos (Real.exp 1)) hx
    rwa [Real.log_exp] at this
  have h1 : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  exact Real.log_le_log (lt_trans (Real.exp_pos 1) hlogx) h1

/-! ## A Chebyshev-type lower bound and primes in `(q, 4q]`

Mathlib provides the upper bound `θ x ≤ x log 4` and the comparison
`|ψ x - θ x| ≤ 2 √x log x`.  Here we prove the matching lower bound
`log (centralBinom m) ≤ ψ (2m)` and deduce that the interval `(q, 4q]`
contains at least `q / log (4q)` primes for all large `q`.
-/

section Chebyshev

open Filter Asymptotics ArithmeticFunction

/-- `log` is little-o of `√·`. -/
theorem log_isLittleO_sqrt : (fun x : ℝ => Real.log x) =o[atTop] Real.sqrt := by
  have h := isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)
  refine h.congr' (by rfl) ?_
  filter_upwards with x
  rw [Real.sqrt_eq_rpow]

theorem sqrt_mul_log_isLittleO :
    (fun x : ℝ => Real.sqrt x * Real.log (4 * x)) =o[atTop] (fun x => x) := by
  have h1 : (fun x : ℝ => Real.log (4 * x)) =o[atTop] Real.sqrt := by
    have h2 : (fun x : ℝ => Real.log (4 * x)) =ᶠ[atTop] (fun x => Real.log 4 + Real.log x) := by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      rw [Real.log_mul (by norm_num) (ne_of_gt hx)]
    refine Asymptotics.IsLittleO.congr' ?_ h2.symm (by rfl)
    refine Asymptotics.IsLittleO.add ?_ log_isLittleO_sqrt
    exact Asymptotics.isLittleO_const_left.mpr (Or.inr (by
      simpa using Filter.tendsto_abs_atTop_atTop.comp Real.tendsto_sqrt_atTop))
  have := (Asymptotics.isBigO_refl Real.sqrt atTop).mul_isLittleO h1
  refine this.congr' (by rfl) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  simp [Real.mul_self_sqrt hx]

theorem half_lt_log_two : (1:ℝ)/2 < Real.log 2 := by
  have hsq : Real.exp (1/2) * Real.exp (1/2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hpos : 0 < Real.exp (1/2 : ℝ) := Real.exp_pos _
  have h : Real.exp (1/2 : ℝ) < 2 := by nlinarith
  have := Real.log_lt_log hpos h
  rwa [Real.log_exp] at this

theorem one_lt_log_four : (1:ℝ) < Real.log 4 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have := half_lt_log_two
  linarith

/-- The error terms in the Chebyshev bounds are eventually small. -/
theorem eventually_error_small : ∀ᶠ x : ℝ in atTop,
    Real.log (2 * x) + 4 * Real.sqrt x * Real.log (4 * x) ≤ (Real.log 4 - 1) * x := by
  have hc : 0 < (Real.log 4 - 1) / 2 := by linarith [one_lt_log_four]
  have h1 : (fun x : ℝ => Real.log (2 * x)) =o[atTop] (fun x => x) := by
    have h2 : (fun x : ℝ => Real.log (2 * x)) =ᶠ[atTop] (fun x => Real.log 2 + Real.log x) := by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      rw [Real.log_mul (by norm_num) (ne_of_gt hx)]
    refine Asymptotics.IsLittleO.congr' ?_ h2.symm (by rfl)
    refine Asymptotics.IsLittleO.add ?_ Real.isLittleO_log_id_atTop
    exact Asymptotics.isLittleO_const_left.mpr (Or.inr (by
      simpa using Filter.tendsto_abs_atTop_atTop))
  have b1 := h1.bound hc
  have b2 := (sqrt_mul_log_isLittleO.const_mul_left (4:ℝ)).bound hc
  filter_upwards [b1, b2, eventually_ge_atTop (0:ℝ)] with x hx1 hx2 hx0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx0] at hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx0] at hx2
  have e1 : Real.log (2 * x) ≤ (Real.log 4 - 1) / 2 * x := le_trans (le_abs_self _) hx1
  have e2 : 4 * (Real.sqrt x * Real.log (4 * x)) ≤ (Real.log 4 - 1) / 2 * x :=
    le_trans (le_abs_self _) hx2
  linarith

/-- The central binomial coefficient is at most `exp (ψ (2m))`. -/
theorem log_centralBinom_le_psi {m : ℕ} (hm : 1 ≤ m) :
    Real.log (Nat.centralBinom m) ≤ Chebyshev.psi ((2 * m : ℕ) : ℝ) := by
  classical
  set N := Nat.centralBinom m with hNdef
  have hNpos : 0 < N := Nat.centralBinom_pos m
  have hchoose : N = (2 * m).choose m := rfl
  have hlog : Real.log N = ∑ p ∈ N.primeFactors, (N.factorization p : ℝ) * Real.log p := by
    conv_lhs => rw [show N = ∏ p ∈ N.primeFactors, p ^ N.factorization p from by
      rw [← Nat.support_factorization]; exact (Nat.factorization_prod_pow_eq_self hNpos.ne').symm]
    push_cast
    rw [Real.log_prod]
    · exact Finset.sum_congr rfl fun p hp => by rw [Real.log_pow]
    · intro p hp
      have : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
      positivity
  set S : Finset ℕ := N.primeFactors.biUnion
    (fun p => (Finset.Icc 1 (N.factorization p)).image (fun j => p ^ j)) with hSdef
  have hple : ∀ p ∈ N.primeFactors, p ^ N.factorization p ≤ 2 * m := by
    intro p hp
    rw [hchoose]
    exact Nat.pow_factorization_choose_le (by omega)
  have hsub : S ⊆ Finset.Ioc 0 (2 * m) := by
    intro n hn
    rw [hSdef, Finset.mem_biUnion] at hn
    obtain ⟨p, hp, hn⟩ := hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_Icc] at hj
    have hprime := Nat.prime_of_mem_primeFactors hp
    refine Finset.mem_Ioc.mpr ⟨Nat.pow_pos hprime.pos, ?_⟩
    calc p ^ j ≤ p ^ N.factorization p := Nat.pow_le_pow_right hprime.pos hj.2
      _ ≤ 2 * m := hple p hp
  have hdisj : (N.primeFactors : Set ℕ).PairwiseDisjoint
      (fun p => (Finset.Icc 1 (N.factorization p)).image (fun j => p ^ j)) := by
    intro p hp q hq hpq
    simp only [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hx'
    rw [Finset.mem_Icc] at hi hj
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hdvd : p ∣ q ^ j := by
      rw [hji]
      exact dvd_pow_self p (by omega)
    exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hdvd))
  have hsum : ∑ n ∈ S, Λ n = Real.log N := by
    rw [hSdef, Finset.sum_biUnion hdisj, hlog]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hprime := Nat.prime_of_mem_primeFactors hp
    rw [Finset.sum_image (by
      intro x _ y _ h
      exact Nat.pow_right_injective hprime.two_le h)]
    have hval : ∀ j ∈ Finset.Icc 1 (N.factorization p), Λ (p ^ j) = Real.log p := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hprime]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, Nat.card_Icc]
    simp
  have hpsi : Chebyshev.psi ((2 * m : ℕ) : ℝ) = ∑ n ∈ Finset.Ioc 0 (2 * m), Λ n := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
  rw [hpsi, ← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => vonMangoldt_nonneg)

/-- Chebyshev's lower bound for `ψ`. -/
theorem psi_lower {m : ℕ} (hm : 4 ≤ m) :
    (m : ℝ) * Real.log 4 - Real.log m ≤ Chebyshev.psi ((2 * m : ℕ) : ℝ) := by
  have h := Nat.four_pow_lt_mul_centralBinom m hm
  have hm0 : (0:ℝ) < (m:ℝ) := by positivity
  have hc0 : (0:ℝ) < (Nat.centralBinom m : ℝ) := by
    exact_mod_cast Nat.centralBinom_pos m
  have hcast : ((4:ℝ)) ^ m < (m:ℝ) * (Nat.centralBinom m : ℝ) := by exact_mod_cast h
  have hlog : Real.log ((4:ℝ) ^ m) ≤ Real.log ((m:ℝ) * (Nat.centralBinom m : ℝ)) :=
    Real.log_le_log (by positivity) hcast.le
  rw [Real.log_pow, Real.log_mul (ne_of_gt hm0) (ne_of_gt hc0)] at hlog
  have hkey := log_centralBinom_le_psi (show 1 ≤ m by omega)
  push_cast at hlog hkey ⊢
  linarith

/-- Chebyshev's lower bound for `θ`. -/
theorem theta_lower {m : ℕ} (hm : 4 ≤ m) :
    (m : ℝ) * Real.log 4 - Real.log m
      - 2 * Real.sqrt ((2 * m : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ)
      ≤ Chebyshev.theta ((2 * m : ℕ) : ℝ) := by
  have h1 : (1:ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
    have : (8:ℕ) ≤ 2 * m := by omega
    have : (8:ℝ) ≤ ((2*m : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h2 := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log h1
  have h3 := psi_lower hm
  have h4 : Chebyshev.psi ((2*m:ℕ):ℝ) - Chebyshev.theta ((2*m:ℕ):ℝ)
      ≤ 2 * Real.sqrt ((2*m:ℕ):ℝ) * Real.log ((2*m:ℕ):ℝ) :=
    le_trans (le_abs_self _) h2
  linarith

/-- **Primes in an interval.** -/
theorem exists_q0 : ∃ q₀ : ℕ, 2 ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
    (q : ℝ) / Real.log (4 * q) ≤ (((Finset.Ioc q (4 * q)).filter Nat.Prime).card : ℝ) := by
  classical
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp eventually_error_small
  refine ⟨max 2 ⌈X⌉₊, le_max_left _ _, ?_⟩
  intro q hq
  have hq2 : 2 ≤ q := le_trans (le_max_left _ _) hq
  have hqX : X ≤ (q : ℝ) := by
    have h1 : ⌈X⌉₊ ≤ q := le_trans (le_max_right _ _) hq
    exact le_trans (Nat.le_ceil X) (by exact_mod_cast h1)
  have hq0 : (0:ℝ) < (q:ℝ) := by positivity
  have hlog4q : 0 < Real.log (4 * (q:ℝ)) := by
    refine Real.log_pos ?_
    have : (2:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq2
    linarith
  -- the Chebyshev bounds
  have hthlow := theta_lower (m := 2 * q) (by omega)
  have hcast4 : ((2 * (2 * q) : ℕ) : ℝ) = 4 * (q:ℝ) := by push_cast; ring
  have hcast2 : ((2 * q : ℕ) : ℝ) = 2 * (q:ℝ) := by push_cast; ring
  rw [hcast4, hcast2] at hthlow
  have hsqrt : Real.sqrt (4 * (q:ℝ)) = 2 * Real.sqrt (q:ℝ) := by
    rw [show (4:ℝ) * (q:ℝ) = 2 ^ 2 * (q:ℝ) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at hthlow
  have hthup : Chebyshev.theta ((q : ℕ) : ℝ) ≤ Real.log 4 * (q:ℝ) :=
    Chebyshev.theta_le_log4_mul_x (by positivity)
  have herr := hX (q:ℝ) hqX
  have hdiff : (q:ℝ) ≤ Chebyshev.theta (4 * (q:ℝ)) - Chebyshev.theta ((q:ℕ):ℝ) := by
    nlinarith [hthlow, hthup, herr]
  -- identify the difference as a sum over primes in the interval
  set f : ℕ → ℝ := fun p => if p.Prime then Real.log p else 0 with hf
  have hth1 : Chebyshev.theta ((q:ℕ):ℝ) = ∑ p ∈ Finset.Ioc 0 q, f p := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast, Finset.sum_filter]
  have hth2 : Chebyshev.theta (4 * (q:ℝ)) = ∑ p ∈ Finset.Ioc 0 (4 * q), f p := by
    have : (4 : ℝ) * (q:ℝ) = ((4 * q : ℕ) : ℝ) := by push_cast; ring
    rw [this]
    unfold Chebyshev.theta
    rw [Nat.floor_natCast, Finset.sum_filter]
  have hsplit : (∑ p ∈ Finset.Ioc 0 q, f p) + (∑ p ∈ Finset.Ioc q (4 * q), f p)
      = ∑ p ∈ Finset.Ioc 0 (4 * q), f p :=
    Finset.sum_Ioc_consecutive f (Nat.zero_le q) (by omega)
  have hsum : Chebyshev.theta (4 * (q:ℝ)) - Chebyshev.theta ((q:ℕ):ℝ)
      = ∑ p ∈ Finset.Ioc q (4 * q), f p := by
    rw [hth1, hth2, ← hsplit]; ring
  -- bound the sum by the number of primes times log (4q)
  have hbound : (∑ p ∈ Finset.Ioc q (4 * q), f p)
      ≤ (((Finset.Ioc q (4 * q)).filter Nat.Prime).card : ℝ) * Real.log (4 * (q:ℝ)) := by
    have hrw : ∑ p ∈ Finset.Ioc q (4 * q), f p
        = ∑ p ∈ (Finset.Ioc q (4 * q)).filter Nat.Prime, Real.log p := by
      rw [Finset.sum_filter]
    rw [hrw]
    have hle : ∀ p ∈ (Finset.Ioc q (4 * q)).filter Nat.Prime,
        Real.log p ≤ Real.log (4 * (q:ℝ)) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      have hp1 : (p:ℝ) ≤ 4 * (q:ℝ) := by
        have : (p : ℝ) ≤ ((4 * q : ℕ) : ℝ) := by exact_mod_cast hp.1.2
        rwa [show ((4 * q : ℕ) : ℝ) = 4 * (q:ℝ) by push_cast; ring] at this
      have hp0 : (0:ℝ) < p := by
        have := hp.2.pos
        exact_mod_cast this
      exact Real.log_le_log hp0 hp1
    calc ∑ p ∈ (Finset.Ioc q (4 * q)).filter Nat.Prime, Real.log p
        ≤ ∑ _p ∈ (Finset.Ioc q (4 * q)).filter Nat.Prime, Real.log (4 * (q:ℝ)) :=
          Finset.sum_le_sum hle
      _ = (((Finset.Ioc q (4 * q)).filter Nat.Prime).card : ℝ) * Real.log (4 * (q:ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [div_le_iff₀ hlog4q]
  calc (q:ℝ) ≤ Chebyshev.theta (4 * (q:ℝ)) - Chebyshev.theta ((q:ℕ):ℝ) := hdiff
    _ = ∑ p ∈ Finset.Ioc q (4 * q), f p := hsum
    _ ≤ _ := hbound

end Chebyshev

/-! ## The parameters `Q(k)`, `t(k)` and the threshold `K₁` -/

/-- `λ = log 2`. -/
noncomputable def lam : ℝ := Real.log 2

theorem lam_pos : 0 < lam := Real.log_pos (by norm_num)

theorem lam_lt_one : lam < 1 := by
  have h2 : (2:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have := Real.log_lt_log (by norm_num : (0:ℝ) < 2) h2
  rwa [Real.log_exp] at this

theorem half_lt_lam : 1/2 < lam := half_lt_log_two

/-- `Q(k) = ⌈k⁶ log k⌉` for `k ≥ 3`, and `1` otherwise. -/
noncomputable def Qp (k : ℕ) : ℕ := if 3 ≤ k then ⌈(k:ℝ)^6 * Real.log k⌉₊ else 1

/-- `a(k) = λ / (7 log k + 3 log log k)`. -/
noncomputable def ap (k : ℕ) : ℝ := lam / (7 * Real.log k + 3 * Real.log (Real.log k))

/-- `t(k) = ⌊a(k) k⌋` for `k ≥ 3`, and `0` otherwise. -/
noncomputable def tp (k : ℕ) : ℕ := if 3 ≤ k then ⌊ap k * k⌋₊ else 0

theorem Qp_pos (k : ℕ) : 0 < Qp k := by
  unfold Qp
  split
  · rename_i h
    have hk : (3:ℝ) ≤ (k:ℝ) := by exact_mod_cast h
    have : (1:ℝ) ≤ (k:ℝ)^6 * Real.log k := by
      have h1 : (1:ℝ) ≤ (k:ℝ)^6 := one_le_pow₀ (by linarith)
      have h2 : (1:ℝ) ≤ Real.log k := by
        have : Real.log 3 ≤ Real.log k := Real.log_le_log (by norm_num) hk
        have h3 : (1:ℝ) ≤ Real.log 3 := by
          have : Real.exp 1 < 3 := by
            have := Real.exp_one_lt_d9
            linarith
          have := Real.log_le_log (Real.exp_pos 1) (le_of_lt this)
          rwa [Real.log_exp] at this
        linarith
      nlinarith
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_ceil_iff.mpr (by linarith))
  · norm_num

theorem one_le_log_of_three_le {k : ℕ} (hk : 3 ≤ k) : 1 ≤ Real.log k := by
  have hk3 : (3:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have h3 : (1:ℝ) ≤ Real.log 3 := by
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) (le_of_lt he)
    rwa [Real.log_exp] at this
  exact le_trans h3 (Real.log_le_log (by norm_num) hk3)

theorem ap_pos {k : ℕ} (hk : 3 ≤ k) : 0 < ap k := by
  have h1 : 1 ≤ Real.log k := one_le_log_of_three_le hk
  have h2 : 0 ≤ Real.log (Real.log k) := Real.log_nonneg h1
  have hden : 0 < 7 * Real.log k + 3 * Real.log (Real.log k) := by linarith
  exact div_pos lam_pos hden

theorem ap_mul_den {k : ℕ} (hk : 3 ≤ k) :
    ap k * (7 * Real.log k + 3 * Real.log (Real.log k)) = lam := by
  have h1 : 1 ≤ Real.log k := one_le_log_of_three_le hk
  have h2 : 0 ≤ Real.log (Real.log k) := Real.log_nonneg h1
  have hden : 0 < 7 * Real.log k + 3 * Real.log (Real.log k) := by linarith
  unfold ap
  field_simp

theorem tp_le_ap_mul {k : ℕ} (hk : 3 ≤ k) : (tp k : ℝ) ≤ ap k * k := by
  have hap := ap_pos hk
  have hk0 : (0:ℝ) ≤ (k:ℝ) := by positivity
  unfold tp
  rw [if_pos hk]
  exact Nat.floor_le (by positivity)

/-- `Q` is nondecreasing on integers `≥ 3`. -/
theorem Qp_mono {j k : ℕ} (hj : 3 ≤ j) (hjk : j ≤ k) : Qp j ≤ Qp k := by
  have hk : 3 ≤ k := le_trans hj hjk
  unfold Qp
  rw [if_pos hj, if_pos hk]
  apply Nat.ceil_le_ceil
  have hlj : 1 ≤ Real.log j := one_le_log_of_three_le hj
  have hlk : Real.log j ≤ Real.log k := by
    have hj0 : (0:ℝ) < (j:ℝ) := by positivity
    exact Real.log_le_log hj0 (by exact_mod_cast hjk)
  have hpow : (j:ℝ) ^ 6 ≤ (k:ℝ) ^ 6 := by
    have : (j:ℝ) ≤ (k:ℝ) := by exact_mod_cast hjk
    have hj0 : (0:ℝ) ≤ (j:ℝ) := by positivity
    exact pow_le_pow_left₀ hj0 this 6
  have hj6 : (0:ℝ) ≤ (j:ℝ) ^ 6 := by positivity
  nlinarith

theorem log_ge_three {k : ℕ} (hk : 21 ≤ k) : 3 ≤ Real.log k := by
  have he3 : Real.exp 3 < 21 := by
    have h1 : Real.exp 3 = Real.exp 1 * (Real.exp 1 * Real.exp 1) := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have h2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h3 : 0 < Real.exp 1 := Real.exp_pos 1
    rw [h1]
    nlinarith
  have hk21 : (21:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have : Real.exp 3 ≤ (k:ℝ) := le_of_lt (lt_of_lt_of_le he3 hk21)
  have := Real.log_le_log (Real.exp_pos 3) this
  rwa [Real.log_exp] at this

theorem log_three_lt_log_eight : Real.log 8 ≤ 3 := by
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
  have := lam_lt_one
  unfold lam at this
  linarith

/-- The package of parameter bounds valid for all large `k`. -/
def K1P (k : ℕ) : Prop :=
    3 ≤ Real.log k ∧
    800 * (Real.log k) ^ 2 ≤ (k:ℝ) ∧
    16 * ((k:ℝ) + 1) ≤ (k:ℝ) ^ 6 ∧
    32 * (k:ℝ) ≤ (k:ℝ) ^ 6 ∧
    (k:ℝ) ^ 6 * Real.log k ≤ (Qp k : ℝ) ∧
    (Qp k : ℝ) ≤ 2 * (k:ℝ) ^ 6 * Real.log k ∧
    Real.log (4 * Qp k) ≤ 8 * Real.log k ∧
    Real.log (4 * Qp k) ≤ 7 * Real.log k + 3 * Real.log (Real.log k) ∧
    1 / (20 * Real.log k) ≤ ap k ∧
    ap k ≤ 1 / (7 * Real.log k) ∧
    ap k ≤ 1 / 2 ∧
    1 / (k:ℝ) ≤ (ap k) ^ 2 / 2 ∧
    1 ≤ tp k ∧ tp k ≤ k

/-- **Bounds for the parameters.** -/
theorem exists_K1 : ∃ K₁ : ℕ, 3 ≤ K₁ ∧ ∀ k : ℕ, K₁ ≤ k → K1P k := by
  unfold K1P
  have hlogsqrt := log_isLittleO_sqrt
  have hlittle : (fun x : ℝ => Real.log x ^ 2) =o[Filter.atTop] (fun x : ℝ => x) := by
    have h := hlogsqrt.mul hlogsqrt
    refine h.congr' ?_ ?_
    · filter_upwards with x; ring
    · filter_upwards [Filter.eventually_ge_atTop (0:ℝ)] with x hx
      simp [Real.mul_self_sqrt hx]
  have hb := hlittle.bound (show (0:ℝ) < 1/800 by norm_num)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hb
  refine ⟨max 21 ⌈X⌉₊, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro k hk
  have hk21 : 21 ≤ k := le_trans (le_max_left _ _) hk
  have hk3 : 3 ≤ k := by omega
  have hkX : X ≤ (k:ℝ) := by
    have h1 : ⌈X⌉₊ ≤ k := le_trans (le_max_right _ _) hk
    exact le_trans (Nat.le_ceil X) (by exact_mod_cast h1)
  have hkR : (21:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk21
  have hk0 : (0:ℝ) < (k:ℝ) := by linarith
  set u := Real.log k with hu
  have hu3 : 3 ≤ u := log_ge_three hk21
  have hu0 : (0:ℝ) < u := by linarith
  have hlogu0 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hlogu : Real.log u ≤ u := by
    have := Real.log_le_sub_one_of_pos hu0
    linarith
  have hlog8 : Real.log 8 ≤ 3 := log_three_lt_log_eight
  -- a quadratic bound for `log k`
  have hii : 800 * u ^ 2 ≤ (k:ℝ) := by
    have hb1 := hX (k:ℝ) hkX
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_of_lt hk0)] at hb1
    have h2 : u ^ 2 ≤ |u ^ 2| := le_abs_self _
    have h3 : u ^ 2 ≤ 1/800 * (k:ℝ) := le_trans h2 hb1
    linarith
  -- powers of `k`
  have h5 : (32:ℝ) ≤ (k:ℝ) ^ 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith : (2:ℝ) ≤ (k:ℝ)) 5
    norm_num at h
    linarith
  have hk6 : 32 * (k:ℝ) ≤ (k:ℝ) ^ 6 := by
    have hrw : (k:ℝ) ^ 6 = (k:ℝ) ^ 5 * (k:ℝ) := by ring
    rw [hrw]
    exact mul_le_mul_of_nonneg_right h5 (by linarith)
  have hiii : 16 * ((k:ℝ) + 1) ≤ (k:ℝ) ^ 6 := by linarith
  -- two-sided bounds for `Q k`
  have hk6one : (1:ℝ) ≤ (k:ℝ) ^ 6 := one_le_pow₀ (by linarith)
  have hxge : (1:ℝ) ≤ (k:ℝ) ^ 6 * u := by nlinarith
  have hQdef : (Qp k : ℝ) = (⌈(k:ℝ) ^ 6 * u⌉₊ : ℝ) := by
    unfold Qp; rw [if_pos hk3]
  have hQlow : (k:ℝ) ^ 6 * u ≤ (Qp k : ℝ) := by
    rw [hQdef]; exact Nat.le_ceil _
  have hQhigh : (Qp k : ℝ) ≤ 2 * (k:ℝ) ^ 6 * u := by
    rw [hQdef]
    have h := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (k:ℝ) ^ 6 * u by positivity)
    linarith
  -- logs of Q
  have hQpos : (0:ℝ) < (Qp k : ℝ) := by
    have := Qp_pos k
    exact_mod_cast this
  have hlogQ : Real.log (4 * (Qp k : ℝ)) ≤ Real.log 8 + 6 * u + Real.log u := by
    have h1 : (4:ℝ) * (Qp k : ℝ) ≤ 8 * (k:ℝ) ^ 6 * u := by linarith
    have h2 : Real.log ((4 : ℝ) * (Qp k : ℝ)) ≤ Real.log (8 * (k:ℝ) ^ 6 * u) :=
      Real.log_le_log (by positivity) h1
    have h3 : Real.log (8 * (k:ℝ) ^ 6 * u) = Real.log 8 + 6 * u + Real.log u := by
      rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow]
      push_cast
      ring
    linarith [h3 ▸ h2]
  have hvi : Real.log (4 * (Qp k : ℝ)) ≤ 8 * u := by linarith
  have hvii : Real.log (4 * (Qp k : ℝ)) ≤ 7 * u + 3 * Real.log u := by linarith
  -- the parameter a
  have hden2 : 7 * u + 3 * Real.log u ≤ 10 * u := by linarith
  have hdenpos : (0:ℝ) < 7 * u + 3 * Real.log u := by linarith
  have hapdef : ap k = lam / (7 * u + 3 * Real.log u) := rfl
  have hlam1 : (1:ℝ)/2 < lam := half_lt_lam
  have hlam2 : lam < 1 := lam_lt_one
  have hviii1 : 1 / (20 * u) ≤ ap k := by
    rw [hapdef, div_le_div_iff₀ (by positivity) hdenpos]
    nlinarith [mul_pos (sub_pos.mpr hlam1) hu0]
  have hviii2 : ap k ≤ 1 / (7 * u) := by
    rw [hapdef, div_le_div_iff₀ hdenpos (by positivity)]
    nlinarith [mul_pos (sub_pos.mpr hlam2) hu0]
  have hviii3 : ap k ≤ 1 / 2 := by
    have hstep : 1 / (7 * u) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  -- a lower bound for `a k ^ 2`
  have hix : 1 / (k:ℝ) ≤ (ap k) ^ 2 / 2 := by
    have hpos20 : (0:ℝ) < 1 / (20 * u) := by positivity
    have h2 : (1 / (20 * u)) ^ 2 ≤ (ap k) ^ 2 := pow_le_pow_left₀ hpos20.le hviii1 2
    have h3 : (1 / (20 * u)) ^ 2 / 2 = 1 / (800 * u ^ 2) := by
      field_simp
      ring
    have h4 : 1 / (k:ℝ) ≤ 1 / (800 * u ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hii
    linarith [h3 ▸ h4]
  -- `t k` lies between `1` and `k`
  have h40 : 40 * u ≤ (k:ℝ) := by nlinarith
  have hak2 : (2:ℝ) ≤ ap k * (k:ℝ) := by
    have h1 : (1 / (20 * u)) * (k:ℝ) ≤ ap k * (k:ℝ) :=
      mul_le_mul_of_nonneg_right hviii1 hk0.le
    have h2 : (2:ℝ) ≤ (1 / (20 * u)) * (k:ℝ) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      linarith
    linarith
  have hapk_le : ap k * (k:ℝ) ≤ (k:ℝ) := by
    have h1 : ap k * (k:ℝ) ≤ (1/2) * (k:ℝ) := mul_le_mul_of_nonneg_right hviii3 hk0.le
    linarith
  have hx1 : 1 ≤ tp k := by
    have hfl : (1:ℕ) ≤ ⌊ap k * (k:ℝ)⌋₊ := (Nat.one_le_floor_iff _).mpr (by linarith)
    unfold tp; rw [if_pos hk3]; exact hfl
  have hx2 : tp k ≤ k := by
    have hfl : ⌊ap k * (k:ℝ)⌋₊ ≤ ⌊((k:ℕ):ℝ)⌋₊ := Nat.floor_le_floor hapk_le
    rw [Nat.floor_natCast] at hfl
    unfold tp; rw [if_pos hk3]; exact hfl
  exact ⟨hu3, hii, hiii, hk6, hQlow, hQhigh, hvi, hvii, hviii1, hviii2, hviii3, hix, hx1, hx2⟩

/-! ## The potential function

`F(u) = (7/(2λ)) u² + (3/λ)(u log u - u)` is convex with `F'(u) = (7u + 3 log u)/λ`,
and each step of the recursion increases `F(u) + 2u` by at least `1`.
-/

/-- The potential `F`. -/
noncomputable def Fpot (u : ℝ) : ℝ := (7 / (2 * lam)) * u ^ 2 + (3 / lam) * (u * Real.log u - u)

theorem Fpot_nonneg {u : ℝ} (hu : 1 ≤ u) : 0 ≤ Fpot u := by
  have hl : 0 < lam := lam_pos
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu
  have h1 : 0 ≤ (7 / (2 * lam)) * u ^ 2 - (3 / lam) * u := by
    have h2 : (7 / (2 * lam)) * u ^ 2 - (3 / lam) * u = (u / lam) * (7 * u / 2 - 3) := by
      field_simp
    rw [h2]
    have h4 : (0:ℝ) ≤ 7 * u / 2 - 3 := by linarith
    have h5 : (0:ℝ) ≤ u / lam := by positivity
    exact mul_nonneg h5 h4
  have h3 : 0 ≤ (3 / lam) * (u * Real.log u) := by positivity
  unfold Fpot
  nlinarith

/-- Convexity of `F`, in the form of the tangent-line inequality. -/
theorem Fpot_tangent {u u' : ℝ} (hu : 1 ≤ u) (hle : u ≤ u') :
    (u' - u) * (7 * u + 3 * Real.log u) / lam ≤ Fpot u' - Fpot u := by
  have hl : 0 < lam := lam_pos
  have hu0 : 0 < u := by linarith
  have hu'0 : 0 < u' := by linarith
  -- key: u' * log (u'/u) ≥ u' - u
  have hkey : u' - u ≤ u' * (Real.log u' - Real.log u) := by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have hr : 0 < u / u' := by positivity
      have h1 : Real.log (u / u') ≤ u / u' - 1 := Real.log_le_sub_one_of_pos hr
      rw [Real.log_div (ne_of_gt hu0) (ne_of_gt hu'0)] at h1
      have h2 : Real.log u' - Real.log u ≥ 1 - u / u' := by linarith
      have h3 : u' * (1 - u / u') = u' - u := by field_simp
      nlinarith
  have hexp : Fpot u' - Fpot u - (u' - u) * (7 * u + 3 * Real.log u) / lam
      = ((7 / 2) * (u' - u) ^ 2 + 3 * (u' * (Real.log u' - Real.log u) - (u' - u))) / lam := by
    unfold Fpot
    field_simp
    ring
  have hnn : 0 ≤ ((7:ℝ) / 2) * (u' - u) ^ 2 + 3 * (u' * (Real.log u' - Real.log u) - (u' - u)) := by
    nlinarith [sq_nonneg (u' - u)]
  have : 0 ≤ Fpot u' - Fpot u - (u' - u) * (7 * u + 3 * Real.log u) / lam := by
    rw [hexp]
    positivity
  linarith

/-- `log (1 + x) ≥ x - x²` for `x ≥ 0`. -/
theorem log_one_add_ge {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 ≤ Real.log (1 + x) := by
  have hpos : (0:ℝ) < 1 + x := by linarith
  have h1 : Real.log (1 / (1 + x)) ≤ 1 / (1 + x) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by norm_num) (ne_of_gt hpos), Real.log_one] at h1
  have h2 : 1 - 1 / (1 + x) ≤ Real.log (1 + x) := by linarith
  have h3 : x - x ^ 2 ≤ 1 - 1 / (1 + x) := by
    have key : (1 - 1 / (1 + x)) - (x - x ^ 2) = x ^ 3 / (1 + x) := by
      field_simp
      ring
    have hnn : 0 ≤ x ^ 3 / (1 + x) := by positivity
    linarith
  linarith

/-- One logarithmic increment. -/
theorem delta_lower {k : ℕ} (hk : K1P k) :
    ap k - (3/2) * (ap k) ^ 2 ≤ Real.log ((k : ℝ) + tp k) - Real.log k := by
  obtain ⟨hu3, h800, -, -, -, -, -, -, hap1, hap2, hap3, hkinv, ht1, ht2⟩ := hk
  have hk0 : (0:ℝ) < (k:ℝ) := by nlinarith
  have hap0 : 0 < ap k := by
    have : (0:ℝ) < 1 / (20 * Real.log k) := by positivity
    linarith
  set x : ℝ := (tp k : ℝ) / (k:ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have htfloor : (tp k : ℝ) ≤ ap k * (k:ℝ) := by
    unfold tp
    have hk3 : 3 ≤ k := by
      by_contra hcon
      push_neg at hcon
      have : (k:ℝ) < 3 := by exact_mod_cast hcon
      nlinarith
    rw [if_pos hk3]
    exact Nat.floor_le (by positivity)
  have htfloor2 : ap k * (k:ℝ) < (tp k : ℝ) + 1 := by
    unfold tp
    have hk3 : 3 ≤ k := by
      by_contra hcon
      push_neg at hcon
      have : (k:ℝ) < 3 := by exact_mod_cast hcon
      nlinarith
    rw [if_pos hk3]
    exact Nat.lt_floor_add_one _
  have hxle : x ≤ ap k := by
    rw [hx, div_le_iff₀ hk0]
    linarith
  have hxge : ap k - 1 / (k:ℝ) ≤ x := by
    rw [hx, le_div_iff₀ hk0]
    have : (ap k - 1 / (k:ℝ)) * (k:ℝ) = ap k * (k:ℝ) - 1 := by
      field_simp
    rw [this]
    linarith
  have hlogsplit : Real.log ((k:ℝ) + tp k) - Real.log k = Real.log (1 + x) := by
    rw [hx]
    rw [show (1:ℝ) + (tp k : ℝ) / (k:ℝ) = ((k:ℝ) + tp k) / (k:ℝ) by field_simp]
    rw [Real.log_div (by positivity) (ne_of_gt hk0)]
  rw [hlogsplit]
  have hmain : x - x ^ 2 ≤ Real.log (1 + x) := log_one_add_ge hx0
  have hx2 : x ^ 2 ≤ (ap k) ^ 2 := by
    apply pow_le_pow_left₀ hx0 hxle
  linarith

/-- Each step increases the potential `F(u) + 2u` by at least `1`. -/
theorem potential_step {k : ℕ} (hk : K1P k) :
    Fpot (Real.log k) + 2 * Real.log k + 1
      ≤ Fpot (Real.log ((k:ℝ) + tp k)) + 2 * Real.log ((k:ℝ) + tp k) := by
  have hkc := hk
  obtain ⟨hu3, h800, -, -, -, -, -, -, hap1, hap2, hap3, hkinv, ht1, ht2⟩ := hk
  have hk0 : (0:ℝ) < (k:ℝ) := by nlinarith
  set u := Real.log k with hu
  set u' := Real.log ((k:ℝ) + tp k) with hu'
  have hap0 : 0 < ap k := by
    have : (0:ℝ) < 1 / (20 * Real.log k) := by positivity
    linarith
  have hapsmall : ap k ≤ 1 / 21 := by
    have h1 : 1 / (7 * u) ≤ 1 / 21 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hδ := delta_lower hkc
  have huu' : u ≤ u' := by
    rw [hu, hu']
    apply Real.log_le_log hk0
    have : (1:ℝ) ≤ (tp k : ℝ) := by exact_mod_cast ht1
    linarith
  have htangent := Fpot_tangent (u := u) (u' := u') (by linarith) huu'
  -- rewrite the tangent slope in terms of `ap k`
  have hlogu0 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hdenpos : (0:ℝ) < 7 * u + 3 * Real.log u := by linarith
  have hslope : (7 * u + 3 * Real.log u) / lam = 1 / ap k := by
    unfold ap
    rw [hu]
    field_simp
  have hδa : 1 - (3/2) * ap k ≤ (u' - u) / ap k := by
    rw [le_div_iff₀ hap0]
    nlinarith
  have hkey : (u' - u) * (7 * u + 3 * Real.log u) / lam = (u' - u) / ap k := by
    rw [mul_div_assoc, hslope]
    field_simp
  rw [hkey] at htangent
  have h2δ : 2 * ap k - 3 * (ap k) ^ 2 ≤ 2 * (u' - u) := by linarith
  nlinarith [sq_nonneg (ap k)]

/-- **Counting the steps.** -/
theorem step_count {k₀ : ℕ} (hK1 : ∀ k : ℕ, k₀ ≤ k → K1P k)
    (kseq : ℕ → ℕ) (h0 : k₀ ≤ kseq 0)
    (hrec : ∀ j, kseq (j + 1) = kseq j + tp (kseq j)) :
    ∀ j : ℕ, (j:ℝ) ≤ Fpot (Real.log (kseq j)) + 2 * Real.log (kseq j) := by
  have hmono : ∀ j, k₀ ≤ kseq j := by
    intro j
    induction j with
    | zero => exact h0
    | succ j ih =>
      rw [hrec j]
      omega
  intro j
  induction j with
  | zero =>
    have hk := hK1 (kseq 0) (hmono 0)
    have hu3 : 3 ≤ Real.log (kseq 0) := hk.1
    have := Fpot_nonneg (u := Real.log (kseq 0)) (by linarith)
    push_cast
    linarith
  | succ j ih =>
    have hk := hK1 (kseq j) (hmono j)
    have hstep := potential_step hk
    have hcast : ((kseq j : ℝ) + tp (kseq j)) = ((kseq (j+1) : ℕ) : ℝ) := by
      rw [hrec j]; push_cast; ring
    rw [hcast] at hstep
    push_cast
    push_cast at ih
    linarith

/-- **Absorbing the lower-order terms.** -/
theorem absorb (c D L : ℝ) (hc : 0 < c) (hL : 0 ≤ L) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ u H : ℝ, U ≤ u → u + Real.log u - L ≤ H →
      c * u ^ 2 + (6 * c / 7) * u * Real.log u + D * u + 1 ≤ c * H ^ 2 := by
  have hpos : 0 < 8 * c / 7 := by positivity
  set M : ℝ := max L ((2 * c * L + D + 1) / (8 * c / 7)) with hM
  have hM0 : 0 ≤ M := le_trans hL (le_max_left _ _)
  refine ⟨Real.exp M, Real.one_le_exp hM0, ?_⟩
  intro u H hu hH
  have hlogU : Real.log (Real.exp M) = M := Real.log_exp M
  have hu1 : 1 ≤ u := le_trans (Real.one_le_exp hM0) hu
  have hu0 : (0:ℝ) < u := by linarith
  have hMlogu : M ≤ Real.log u := by
    have := Real.log_le_log (Real.exp_pos M) hu
    rwa [hlogU] at this
  have hlogu : L ≤ Real.log u := le_trans (le_max_left _ _) hMlogu
  have hbracket : 2 * c * L + D + 1 ≤ (8 * c / 7) * Real.log u := by
    have h1 : (2 * c * L + D + 1) / (8 * c / 7) ≤ M := le_max_right _ _
    rw [div_le_iff₀ hpos] at h1
    nlinarith
  have h1 : 0 ≤ u + Real.log u - L := by linarith
  have hHu : u ≤ H := by linarith
  have hsq : (u + Real.log u - L) ^ 2 ≤ H ^ 2 := by nlinarith
  have hstep1 : c * (u + Real.log u - L) ^ 2 ≤ c * H ^ 2 := by nlinarith
  have hstep2 : c * u ^ 2 + 2 * c * u * (Real.log u - L) ≤ c * (u + Real.log u - L) ^ 2 := by
    nlinarith [mul_nonneg hc.le (sq_nonneg (Real.log u - L))]
  have hstep3 : c * u ^ 2 + (6 * c / 7) * u * Real.log u + D * u + 1
      ≤ c * u ^ 2 + 2 * c * u * (Real.log u - L) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu1)
      (sub_nonneg.mpr (show (1:ℝ) ≤ (8 * c / 7) * Real.log u - 2 * c * L - D by linarith))]
  linarith


/-! ## Squarefree integers, their divisors and differences

The number of divisors, the splitting of the prime factors into two halves, and the
bound for the number of large primes dividing the difference of two divisors.
-/

theorem three_le_of_mem_primeFactors {V p : ℕ} (hodd : Odd V) (hp : p ∈ V.primeFactors) :
    3 ≤ p := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hne2 : p ≠ 2 := by
    intro h
    rw [h] at hdvd
    rw [Nat.odd_iff] at hodd
    omega
  have := hprime.two_le
  omega

theorem three_pow_le_self {V : ℕ} (hodd : Odd V) (hsq : Squarefree V) :
    3 ^ V.primeFactors.card ≤ V := by
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
  calc 3 ^ V.primeFactors.card = ∏ _p ∈ V.primeFactors, 3 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ V.primeFactors, p :=
        Finset.prod_le_prod' (fun p hp => three_le_of_mem_primeFactors hodd hp)

theorem self_le_pow_of_primeFactors_le {V M : ℕ} (hsq : Squarefree V)
    (hle : ∀ p ∈ V.primeFactors, p ≤ M) : V ≤ M ^ V.primeFactors.card := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
  calc ∏ p ∈ V.primeFactors, p ≤ ∏ _p ∈ V.primeFactors, M := Finset.prod_le_prod' hle
    _ = M ^ V.primeFactors.card := by rw [Finset.prod_const]

/-- A squarefree integer has exactly `2^ω` divisors. -/
theorem card_divisors_squarefree {n : ℕ} (hn : n ≠ 0) (h : Squarefree n) :
    n.divisors.card = 2 ^ n.primeFactors.card := by
  rw [Nat.card_divisors hn]
  have hc : ∀ p ∈ n.primeFactors, n.factorization p + 1 = 2 := by
    intro p hp
    have h1 : n.factorization p ≤ 1 := Squarefree.natFactorization_le_one p h
    have h2 : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd
      (Nat.prime_of_mem_primeFactors hp) hn (Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [Finset.prod_congr rfl hc, Finset.prod_const]

/-- **Splitting the prime factors.** -/
theorem factor_split {V : ℕ} (hsq : Squarefree V) {k : ℕ}
    (hcard : V.primeFactors.card = k) :
    ∃ V₁ V₂ : ℕ, 0 < V₁ ∧ 0 < V₂ ∧ V₁ * V₂ = V ∧ Nat.Coprime V₁ V₂ ∧
      V₁.primeFactors.card = k/2 ∧ V₂.primeFactors.card = k - k/2 := by
  classical
  obtain ⟨S, hS, hScard⟩ : ∃ S ⊆ V.primeFactors, S.card = k/2 :=
    Finset.le_card_iff_exists_subset_card.mp (by omega)
  refine ⟨∏ p ∈ S, p, ∏ p ∈ V.primeFactors \ S, p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (hS hp)).pos)
  · exact Finset.prod_pos (fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos)
  · rw [mul_comm, Finset.prod_sdiff hS, Nat.prod_primeFactors_of_squarefree hsq]
  · refine Nat.Coprime.prod_left (fun p hp => Nat.Coprime.prod_right (fun q hq => ?_))
    have hpp := Nat.prime_of_mem_primeFactors (hS hp)
    have hqq := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
    have hne : p ≠ q := by
      rintro rfl
      exact (Finset.mem_sdiff.mp hq).2 hp
    exact (Nat.coprime_primes hpp hqq).mpr hne
  · rw [Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (hS hp)), hScard]
  · rw [Nat.primeFactors_prod (fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1),
      Finset.card_sdiff_of_subset hS, hScard, hcard]

/-- **Differences of divisors**: at most `2k` primes larger than `Q` divide the difference
of two distinct divisors of `V`. -/
theorem prime_divisors_of_diff {V Q k : ℕ} (hsq : Squarefree V)
    (hcard : V.primeFactors.card = k) (hle : ∀ p ∈ V.primeFactors, p ≤ 4*Q) (hQ4 : 4 ≤ Q)
    {x y : ℕ} (hx : x ∈ V.divisors) (hy : y ∈ V.divisors) (hxy : x ≠ y)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ Q < p) :
    (P.filter (fun p : ℕ => (p:ℤ) ∣ (x:ℤ) - (y:ℤ))).card ≤ 2*k := by
  classical
  set T := P.filter (fun p : ℕ => (p:ℤ) ∣ (x:ℤ) - (y:ℤ)) with hT
  have hV0 : V ≠ 0 := (Nat.mem_divisors.mp hx).2
  have hxdvd := (Nat.mem_divisors.mp hx).1
  have hydvd := (Nat.mem_divisors.mp hy).1
  have hxle : x ≤ V := Nat.le_of_dvd (Nat.pos_of_ne_zero hV0) hxdvd
  have hyle : y ≤ V := Nat.le_of_dvd (Nat.pos_of_ne_zero hV0) hydvd
  have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hxdvd (Nat.pos_of_ne_zero hV0)
  have hy0 : 0 < y := Nat.pos_of_dvd_of_pos hydvd (Nat.pos_of_ne_zero hV0)
  set M := ((x:ℤ) - (y:ℤ)).natAbs with hM
  have hM0 : 0 < M := by
    rw [hM, Int.natAbs_pos]
    omega
  have hMlt : M < V := by
    rw [hM]
    omega
  have hdvd : ∀ p ∈ T, p ∣ M := by
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    have h2 := Int.natAbs_dvd_natAbs.mpr h
    simpa using h2
  have hprod : (∏ p ∈ T, p) ∣ M :=
    Finset.prod_primes_dvd M (fun p hp => ((hP p (Finset.mem_filter.mp hp).1).1).prime) hdvd
  have hQpow : Q ^ T.card ≤ ∏ p ∈ T, p := by
    calc Q ^ T.card = ∏ _p ∈ T, Q := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ T, p := Finset.prod_le_prod' (fun p hp =>
          le_of_lt (hP p (Finset.mem_filter.mp hp).1).2)
  have hVle : V ≤ (4*Q) ^ k := by
    have h := self_le_pow_of_primeFactors_le hsq hle
    rwa [hcard] at h
  have h4Q : (4*Q) ^ k ≤ Q ^ (2*k) := by
    have h1 : 4*Q ≤ Q * Q := by nlinarith
    calc (4*Q)^k ≤ (Q*Q)^k := Nat.pow_le_pow_left h1 k
      _ = Q ^ (2*k) := by rw [← pow_two, ← pow_mul]
  have hchain : Q ^ T.card < Q ^ (2*k) := by
    have h1 : ∏ p ∈ T, p ≤ M := Nat.le_of_dvd hM0 hprod
    omega
  have hQ1 : 1 < Q := by omega
  exact le_of_lt ((Nat.pow_lt_pow_iff_right hQ1).mp hchain)

/-! ## Finite character sums

Additive characters modulo `d`, the Fourier coefficients of a finite set of natural
numbers, and the collision moments `M_d(X)`.  The main result is `coverage`: a moment
condition guaranteeing that every residue class modulo an odd `A > 1` is of the form
`z₀ + 2 z₁ + 4 z₂ + 8 z₃` with `zᵢ` divisors of `V`.
-/

/-! ### Additive characters -/

/-- A primitive `d`-th root of unity. -/
noncomputable def zet (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

/-- The additive character `z ↦ exp (2πi z / d)`. -/
noncomputable def ee (d : ℕ) (z : ℤ) : ℂ := (zet d) ^ z

theorem zet_ne_zero (d : ℕ) : zet d ≠ 0 := Complex.exp_ne_zero _

theorem zet_norm (d : ℕ) : ‖zet d‖ = 1 := by
  rw [zet, Complex.norm_exp]; norm_num

theorem ee_norm (d : ℕ) (z : ℤ) : ‖ee d z‖ = 1 := by
  simp [ee, norm_zpow, zet_norm]

theorem ee_conj (d : ℕ) (z : ℤ) : (starRingEnd ℂ) (ee d z) = ee d (-z) := by
  have h1 : (starRingEnd ℂ) (zet d) = (zet d)⁻¹ := by rw [← Complex.inv_eq_conj (zet_norm d)]
  simp [ee, map_zpow₀, h1, zpow_neg]

theorem ee_add (d : ℕ) (z w : ℤ) : ee d (z + w) = ee d z * ee d w :=
  zpow_add₀ (zet_ne_zero d) z w

theorem ee_eq_one_iff {d : ℕ} (hd : d ≠ 0) (z : ℤ) : ee d z = 1 ↔ (d:ℤ) ∣ z :=
  (Complex.isPrimitiveRoot_exp d hd).zpow_eq_one_iff_dvd z

/-- **Orthogonality.** -/
theorem sum_ee {d : ℕ} (hd : d ≠ 0) (z : ℤ) :
    ∑ h ∈ range d, ee d (h * z) = if (d:ℤ) ∣ z then (d:ℂ) else 0 := by
  have hpow : ∀ h : ℕ, ee d (h * z) = (ee d z) ^ h := by
    intro h
    rw [ee, ee, ← zpow_natCast (zet d ^ z) h, ← zpow_mul]; ring_nf
  simp only [hpow]
  by_cases hdvd : (d:ℤ) ∣ z
  · have h1 : ee d z = 1 := (ee_eq_one_iff hd z).mpr hdvd
    simp [h1, hdvd]
  · have h1 : ee d z ≠ 1 := fun h => hdvd ((ee_eq_one_iff hd z).mp h)
    have h2 : (ee d z) ^ d = 1 := by
      rw [← ee_eq_one_iff hd ((d : ℤ) * z) |>.mpr ⟨z, rfl⟩, ee, ee,
        ← zpow_natCast (zet d ^ z) d, ← zpow_mul]
      ring_nf
    rw [geom_sum_eq h1, h2]; simp [hdvd]

/-! ### Moments and Fourier coefficients -/

/-- The collision moment `M_d(X)`. -/
noncomputable def Mmom (X : Finset ℕ) (d : ℕ) : ℝ :=
  (((X ×ˢ X).filter (fun q => (d:ℤ) ∣ (q.1:ℤ) - (q.2:ℤ))).card : ℝ) / (X.card : ℝ) ^ 2

/-- The Fourier coefficient `X̂_d(h)`. -/
noncomputable def Xhat (X : Finset ℕ) (d : ℕ) (h : ℤ) : ℂ :=
  (X.card : ℂ)⁻¹ * ∑ x ∈ X, ee d (h * x)

theorem Mmom_nonneg (X : Finset ℕ) (d : ℕ) : 0 ≤ Mmom X d := by
  unfold Mmom; positivity

theorem norm_sq_Xhat (X : Finset ℕ) (d : ℕ) (h : ℤ) :
    ((‖Xhat X d h‖ : ℝ) : ℂ) ^ 2
      = (X.card : ℂ)⁻¹ * (X.card : ℂ)⁻¹ * ∑ q ∈ X ×ˢ X, ee d (h * ((q.1 : ℤ) - (q.2 : ℤ))) := by
  rw [← Complex.mul_conj' (Xhat X d h)]
  simp only [Xhat, map_mul, map_inv₀, Complex.conj_natCast, map_sum, ee_conj]
  rw [mul_mul_mul_comm, Finset.sum_product]
  congr 1
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  rw [← ee_add]
  ring_nf

/-- **Plancherel identity.** -/
theorem plancherel {X : Finset ℕ} (hX : X.Nonempty) {d : ℕ} (hd : d ≠ 0) :
    ∑ h ∈ range d, ‖Xhat X d h‖ ^ 2 = d * Mmom X d := by
  have hT0 : (X.card : ℝ) ≠ 0 := by
    have : 0 < X.card := Finset.card_pos.mpr hX
    positivity
  have hTC : (X.card : ℂ) ≠ 0 := by
    simpa using (Nat.cast_ne_zero (R := ℂ)).mpr (Finset.card_ne_zero.mpr hX)
  have key : ((∑ h ∈ range d, ‖Xhat X d h‖ ^ 2 : ℝ) : ℂ) = ((d * Mmom X d : ℝ) : ℂ) := by
    push_cast
    rw [Finset.sum_congr rfl (fun h (_ : h ∈ range d) => norm_sq_Xhat X d h), ← Finset.mul_sum,
      Finset.sum_comm]
    have hinner : ∀ q ∈ X ×ˢ X, (∑ h ∈ range d, ee d (h * ((q.1:ℤ) - (q.2:ℤ))))
        = if (d:ℤ) ∣ (q.1:ℤ) - (q.2:ℤ) then (d:ℂ) else 0 := fun q _ => sum_ee hd _
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
      Mmom]
    push_cast
    field_simp
    ring
  exact_mod_cast key

/-! ### Residue classes -/

/-- The number of elements of `X` in the residue class `b` modulo `d`. -/
def resCount (X : Finset ℕ) (d b : ℕ) : ℕ := (X.filter (fun x => x % d = b)).card

theorem sum_resCount_smul {M : Type*} [AddCommMonoid M] (X : Finset ℕ) {d : ℕ} (hd : d ≠ 0)
    (f : ℕ → M) : ∑ b ∈ range d, (resCount X d b) • f b = ∑ x ∈ X, f (x % d) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := range d) (g := fun x => x % d)
      (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hd)))
      (fun x => f (x % d))]
  refine Finset.sum_congr rfl fun b hb => ?_
  have : ∀ x ∈ X.filter (fun x => x % d = b), f (x % d) = f b := by
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl this, Finset.sum_const, resCount]

theorem dvd_sub_iff_mod_eq {d x y : ℕ} : ((d:ℤ) ∣ (x:ℤ) - (y:ℤ)) ↔ x % d = y % d := by
  constructor
  · intro h
    have : (y:ℕ) ≡ x [MOD d] := (Nat.modEq_iff_dvd (n := d) (a := y) (b := x)).mpr (by
      simpa using h)
    exact this.symm
  · intro h
    have : (y:ℕ) ≡ x [MOD d] := h.symm
    have := (Nat.modEq_iff_dvd (n := d) (a := y) (b := x)).mp this
    simpa using this

theorem card_collision_eq (X : Finset ℕ) {d : ℕ} (hd : d ≠ 0) :
    ((X ×ˢ X).filter (fun q => (d:ℤ) ∣ (q.1:ℤ) - (q.2:ℤ))).card
      = ∑ b ∈ range d, resCount X d b * resCount X d b := by
  classical
  have h1 : ((X ×ˢ X).filter (fun q => (d:ℤ) ∣ (q.1:ℤ) - (q.2:ℤ))).card
      = ∑ x ∈ X, ∑ y ∈ X, if x % d = y % d then 1 else 0 := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    by_cases h : x % d = y % d
    · rw [if_pos h, if_pos (dvd_sub_iff_mod_eq.mpr h)]
    · rw [if_neg h, if_neg (fun hc => h (dvd_sub_iff_mod_eq.mp hc))]
  have h2 : ∀ x : ℕ, (∑ y ∈ X, if x % d = y % d then 1 else 0) = resCount X d (x % d) := by
    intro x
    rw [resCount, Finset.card_filter]
    refine Finset.sum_congr rfl fun y hy => ?_
    by_cases h : x % d = y % d
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun hc => h hc.symm)]
  rw [h1, Finset.sum_congr rfl (fun x _ => h2 x)]
  rw [← sum_resCount_smul X hd (fun b => resCount X d b)]
  exact Finset.sum_congr rfl fun b _ => by simp [smul_eq_mul]

theorem Mmom_eq_sum_sq (X : Finset ℕ) {d : ℕ} (hd : d ≠ 0) :
    Mmom X d = ∑ b ∈ range d, ((resCount X d b : ℝ) / X.card) ^ 2 := by
  rw [Mmom, card_collision_eq X hd]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by ring

/-! ### Invariance and permutations -/

theorem ee_congr {d : ℕ} {z w : ℤ} (h : (d:ℤ) ∣ z - w) : ee d z = ee d w := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at h
    rw [h]
  · have hd0 : d ≠ 0 := by omega
    have h1 : ee d (z - w) = 1 := (ee_eq_one_iff hd0 _).mpr h
    have h2 : ee d z = ee d (z - w) * ee d w := by rw [← ee_add]; ring_nf
    rw [h2, h1, one_mul]

theorem Xhat_congr (X : Finset ℕ) {d : ℕ} {z w : ℤ} (h : (d:ℤ) ∣ z - w) :
    Xhat X d z = Xhat X d w := by
  unfold Xhat
  congr 1
  refine Finset.sum_congr rfl fun x hx => ee_congr ?_
  have : z * x - w * x = (z - w) * x := by ring
  rw [this]
  exact Dvd.dvd.mul_right h _

theorem sum_range_unit_perm {M : Type*} [AddCommMonoid M] {d u : ℕ} (hd : d ≠ 0)
    (hu : Nat.Coprime u d) (G : ℕ → M) :
    ∑ b ∈ range d, G ((u * b) % d) = ∑ b ∈ range d, G b := by
  classical
  have hinj : Set.InjOn (fun b => (u * b) % d) ((range d : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.coe_range, Set.mem_Iio] at hx hy
    have h1 : (u * x) ≡ (u * y) [MOD d] := hxy
    have h2 : x ≡ y [MOD d] :=
      Nat.ModEq.cancel_left_of_coprime (by simpa [Nat.Coprime, Nat.gcd_comm] using hu) h1
    exact Nat.ModEq.eq_of_lt_of_lt h2 hx hy
  have himage : (range d).image (fun b => (u * b) % d) = range d := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨b, hb, rfl⟩ := hy
      exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hd))
    · rw [Finset.card_image_of_injOn hinj]
  calc ∑ b ∈ range d, G ((u * b) % d)
      = ∑ y ∈ (range d).image (fun b => (u * b) % d), G y := (Finset.sum_image hinj).symm
    _ = ∑ b ∈ range d, G b := by rw [himage]

/-- Plancherel along a dilated frequency. -/
theorem plancherel_unit {X : Finset ℕ} (hX : X.Nonempty) {d u : ℕ} (hd : d ≠ 0)
    (hu : Nat.Coprime u d) :
    ∑ b ∈ range d, ‖Xhat X d (u * b)‖ ^ 2 = d * Mmom X d := by
  have hstep : ∀ b : ℕ, ‖Xhat X d (u * b)‖ ^ 2 = ‖Xhat X d (((u * b) % d : ℕ) : ℤ)‖ ^ 2 := by
    intro b
    congr 2
    refine Xhat_congr X ?_
    have hz : ((u : ℤ) * (b : ℤ)) = ((u * b : ℕ) : ℤ) := by push_cast; ring
    rw [hz]
    exact dvd_sub_iff_mod_eq.mpr (by simp)
  rw [Finset.sum_congr rfl (fun b _ => hstep b)]
  rw [sum_range_unit_perm hd hu (fun b => ‖Xhat X d b‖ ^ 2)]
  exact plancherel hX hd

/-! ### The bilinear estimate -/

theorem sum_divisors_mul_coprime {M : Type*} [AddCommMonoid M] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : Nat.Coprime m n) (f : ℕ → M) :
    ∑ q ∈ m.divisors ×ˢ n.divisors, f (q.1 * q.2) = ∑ x ∈ (m * n).divisors, f x := by
  refine Finset.sum_nbij' (i := fun q => q.1 * q.2) (j := fun x => (Nat.gcd x m, Nat.gcd x n))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_product, Nat.mem_divisors] at hab ⊢
    exact ⟨mul_dvd_mul hab.1.1 hab.2.1, by positivity⟩
  · intro x hx
    simp only [Nat.mem_divisors, Finset.mem_product] at hx ⊢
    exact ⟨⟨Nat.gcd_dvd_right x m, hm.ne'⟩, ⟨Nat.gcd_dvd_right x n, hn.ne'⟩⟩
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_product, Nat.mem_divisors] at hab
    have h1 : Nat.gcd (a * b) m = a := by
      have hb : Nat.Coprime b m := Nat.Coprime.coprime_dvd_left hab.2.1 h.symm
      rw [Nat.Coprime.gcd_mul_right_cancel a hb]
      exact Nat.gcd_eq_left hab.1.1
    have h2 : Nat.gcd (a * b) n = b := by
      have ha : Nat.Coprime a n := Nat.Coprime.coprime_dvd_left hab.1.1 h
      rw [Nat.Coprime.gcd_mul_left_cancel b ha]
      exact Nat.gcd_eq_left hab.2.1
    simp [h1, h2]
  · intro x hx
    simp only [Nat.mem_divisors] at hx
    show Nat.gcd x m * Nat.gcd x n = x
    rw [← Nat.Coprime.gcd_mul x h]
    exact Nat.gcd_eq_left hx.1
  · intro q hq
    rfl

theorem Xhat_mod (X : Finset ℕ) (d xi a : ℕ) :
    Xhat X d ((xi : ℤ) * (a : ℤ)) = Xhat X d ((xi : ℤ) * ((a % d : ℕ) : ℤ)) := by
  refine Xhat_congr X ?_
  have hrw : (xi:ℤ) * (a:ℤ) - (xi:ℤ) * ((a % d : ℕ):ℤ)
      = (xi:ℤ) * ((a:ℤ) - ((a % d : ℕ):ℤ)) := by ring
  rw [hrw]
  exact Dvd.dvd.mul_left (dvd_sub_iff_mod_eq.mpr (by simp)) _

/-- **Bilinear estimate.** -/
theorem bilinear {V₁ V₂ : ℕ} (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (hcop : Nat.Coprime V₁ V₂)
    {d : ℕ} (hd : d ≠ 0) {xi : ℕ} (hxi : Nat.Coprime xi d) :
    ‖Xhat (V₁ * V₂).divisors d xi‖ ^ 2
      ≤ d * (Mmom V₁.divisors d * Mmom V₂.divisors d) := by
  classical
  set X₁ := V₁.divisors with hX₁
  set X₂ := V₂.divisors with hX₂
  have hX₁ne : X₁.Nonempty := ⟨1, Nat.one_mem_divisors.mpr hV₁.ne'⟩
  have hX₂ne : X₂.Nonempty := ⟨1, Nat.one_mem_divisors.mpr hV₂.ne'⟩
  have hT₁ : (0:ℝ) < (X₁.card : ℝ) := by
    have := Finset.card_pos.mpr hX₁ne; exact_mod_cast this
  have hT₂ : (0:ℝ) < (X₂.card : ℝ) := by
    have := Finset.card_pos.mpr hX₂ne; exact_mod_cast this
  have hT₁C : (X₁.card : ℂ) ≠ 0 := by
    simpa using (Nat.cast_ne_zero (R := ℂ)).mpr (Finset.card_ne_zero.mpr hX₁ne)
  have hT₂C : (X₂.card : ℂ) ≠ 0 := by
    simpa using (Nat.cast_ne_zero (R := ℂ)).mpr (Finset.card_ne_zero.mpr hX₂ne)
  -- the Fourier coefficient factors as an average
  have hcard : ((V₁ * V₂).divisors.card : ℂ) = (X₁.card : ℂ) * (X₂.card : ℂ) := by
    rw [hX₁, hX₂, ← Nat.cast_mul, Nat.Coprime.card_divisors_mul hcop]
  have h1 : Xhat (V₁ * V₂).divisors d xi
      = (X₁.card : ℂ)⁻¹ * ∑ a ∈ X₁, Xhat X₂ d ((xi : ℤ) * (a : ℤ)) := by
    unfold Xhat
    rw [hcard, ← sum_divisors_mul_coprime hV₁ hV₂ hcop (fun x => ee d ((xi:ℤ) * (x:ℤ))),
      Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hee : ee d ((xi:ℤ) * ((a * b : ℕ):ℤ)) = ee d ((xi:ℤ) * (a:ℤ) * (b:ℤ)) := by
      congr 1; push_cast; ring
    rw [hee, mul_inv]
    ring
  -- triangle inequality and grouping into residue classes
  have h2 : ‖Xhat (V₁ * V₂).divisors d xi‖
      ≤ ∑ b ∈ range d, ((resCount X₁ d b : ℝ) / X₁.card) * ‖Xhat X₂ d ((xi : ℤ) * (b : ℤ))‖ := by
    rw [h1, norm_mul, norm_inv, Complex.norm_natCast]
    have hstep : ‖∑ a ∈ X₁, Xhat X₂ d ((xi : ℤ) * (a : ℤ))‖
        ≤ ∑ a ∈ X₁, ‖Xhat X₂ d ((xi : ℤ) * ((a % d : ℕ) : ℤ))‖ := by
      refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
      exact Finset.sum_congr rfl fun a _ => by rw [Xhat_mod]
    rw [← sum_resCount_smul X₁ hd (fun b => ‖Xhat X₂ d ((xi : ℤ) * (b : ℤ))‖)] at hstep
    have hrw : ∑ b ∈ range d, ((resCount X₁ d b : ℝ) / X₁.card)
          * ‖Xhat X₂ d ((xi : ℤ) * (b : ℤ))‖
        = (X₁.card : ℝ)⁻¹ * ∑ b ∈ range d,
            (resCount X₁ d b) • ‖Xhat X₂ d ((xi : ℤ) * (b : ℤ))‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [nsmul_eq_mul, div_eq_inv_mul, mul_assoc]
    rw [hrw]
    exact mul_le_mul_of_nonneg_left hstep (by positivity)
  -- Cauchy-Schwarz
  have hCS : (∑ b ∈ range d, ((resCount X₁ d b : ℝ) / X₁.card)
        * ‖Xhat X₂ d ((xi : ℤ) * (b : ℤ))‖) ^ 2
      ≤ (∑ b ∈ range d, ((resCount X₁ d b : ℝ) / X₁.card) ^ 2)
        * ∑ b ∈ range d, ‖Xhat X₂ d ((xi : ℤ) * (b : ℤ))‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hM₁ : ∑ b ∈ range d, ((resCount X₁ d b : ℝ) / X₁.card) ^ 2 = Mmom X₁ d :=
    (Mmom_eq_sum_sq X₁ hd).symm
  have hM₂ : ∑ b ∈ range d, ‖Xhat X₂ d ((xi : ℤ) * (b : ℤ))‖ ^ 2 = d * Mmom X₂ d := by
    have := plancherel_unit hX₂ne hd hxi
    simpa using this
  have hnn : 0 ≤ ∑ b ∈ range d, ((resCount X₁ d b : ℝ) / X₁.card)
      * ‖Xhat X₂ d ((xi : ℤ) * (b : ℤ))‖ :=
    Finset.sum_nonneg fun b _ => by positivity
  calc ‖Xhat (V₁ * V₂).divisors d xi‖ ^ 2
      ≤ (∑ b ∈ range d, ((resCount X₁ d b : ℝ) / X₁.card)
          * ‖Xhat X₂ d ((xi : ℤ) * (b : ℤ))‖) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _) h2
    _ ≤ Mmom X₁ d * ((d : ℝ) * Mmom X₂ d) := by rw [← hM₁, ← hM₂]; exact hCS
    _ = d * (Mmom X₁ d * Mmom X₂ d) := by ring

/-! ### Four factors at one modulus -/

theorem bilinear' {V₁ V₂ : ℕ} (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (hcop : Nat.Coprime V₁ V₂)
    {d : ℕ} (hd : d ≠ 0) {m xi : ℕ} (hxi : Nat.Coprime (m * xi) d) :
    ‖Xhat (V₁ * V₂).divisors d ((m : ℤ) * (xi : ℤ))‖ ^ 2
      ≤ d * (Mmom V₁.divisors d * Mmom V₂.divisors d) := by
  have h := bilinear hV₁ hV₂ hcop hd hxi
  have hcast : ((m * xi : ℕ) : ℤ) = (m : ℤ) * (xi : ℤ) := by push_cast; ring
  rwa [hcast] at h

/-- **Four factors at one modulus.** -/
theorem four_factors {V₁ V₂ : ℕ} (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (hcop : Nat.Coprime V₁ V₂)
    {d : ℕ} (hd1 : 1 < d) (hdodd : Odd d) :
    ∑ xi ∈ (range d).filter (fun xi => Nat.Coprime xi d),
        ‖Xhat (V₁ * V₂).divisors d ((1:ℤ) * (xi:ℤ))‖
        * ‖Xhat (V₁ * V₂).divisors d ((2:ℤ) * (xi:ℤ))‖
        * (‖Xhat (V₁ * V₂).divisors d ((4:ℤ) * (xi:ℤ))‖
          * ‖Xhat (V₁ * V₂).divisors d ((8:ℤ) * (xi:ℤ))‖)
      ≤ (d:ℝ) ^ 2 * (Mmom V₁.divisors d * Mmom V₂.divisors d
          * Mmom (V₁ * V₂).divisors d) := by
  classical
  have hd : d ≠ 0 := by omega
  set X := (V₁ * V₂).divisors with hX
  have hXne : X.Nonempty := ⟨1, Nat.one_mem_divisors.mpr (by positivity)⟩
  set M₁ := Mmom V₁.divisors d with hM₁
  set M₂ := Mmom V₂.divisors d with hM₂
  set M := Mmom X d with hM
  have hM₁0 : 0 ≤ M₁ := Mmom_nonneg _ _
  have hM₂0 : 0 ≤ M₂ := Mmom_nonneg _ _
  have hM0 : 0 ≤ M := Mmom_nonneg _ _
  have hd0 : (0:ℝ) ≤ (d:ℝ) := by positivity
  have h2cop : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hdodd
  -- the first two factors are uniformly bounded
  have hpair : ∀ xi ∈ (range d).filter (fun xi => Nat.Coprime xi d),
      ‖Xhat X d ((1:ℤ) * (xi:ℤ))‖ * ‖Xhat X d ((2:ℤ) * (xi:ℤ))‖ ≤ (d:ℝ) * (M₁ * M₂) := by
    intro xi hxi
    have hxic : Nat.Coprime xi d := (Finset.mem_filter.mp hxi).2
    have hb1 : ‖Xhat X d ((1:ℤ) * (xi:ℤ))‖ ^ 2 ≤ (d:ℝ) * (M₁ * M₂) :=
      bilinear' hV₁ hV₂ hcop hd (m := 1) (by simpa using hxic)
    have hb2 : ‖Xhat X d ((2:ℤ) * (xi:ℤ))‖ ^ 2 ≤ (d:ℝ) * (M₁ * M₂) :=
      bilinear' hV₁ hV₂ hcop hd (m := 2) (Nat.Coprime.mul_left h2cop hxic)
    have hnn1 : (0:ℝ) ≤ ‖Xhat X d ((1:ℤ) * (xi:ℤ))‖ := norm_nonneg _
    have hnn2 : (0:ℝ) ≤ ‖Xhat X d ((2:ℤ) * (xi:ℤ))‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖Xhat X d ((1:ℤ) * (xi:ℤ))‖ - ‖Xhat X d ((2:ℤ) * (xi:ℤ))‖)]
  -- Cauchy-Schwarz for the last two factors
  have hCS : ∑ xi ∈ range d, ‖Xhat X d ((4:ℤ) * (xi:ℤ))‖ * ‖Xhat X d ((8:ℤ) * (xi:ℤ))‖
      ≤ (d:ℝ) * M := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (range d)
      (fun xi => ‖Xhat X d ((4:ℤ) * (xi:ℤ))‖) (fun xi => ‖Xhat X d ((8:ℤ) * (xi:ℤ))‖)
    have h4 : ∑ xi ∈ range d, ‖Xhat X d ((4:ℤ) * (xi:ℤ))‖ ^ 2 = (d:ℝ) * M := by
      have := plancherel_unit (X := X) hXne hd (u := 4) (Nat.Coprime.mul_left h2cop h2cop)
      simpa using this
    have h8 : ∑ xi ∈ range d, ‖Xhat X d ((8:ℤ) * (xi:ℤ))‖ ^ 2 = (d:ℝ) * M := by
      have := plancherel_unit (X := X) hXne hd (u := 8)
        (Nat.Coprime.mul_left h2cop (Nat.Coprime.mul_left h2cop h2cop))
      simpa using this
    rw [h4, h8] at h1
    have hnn : 0 ≤ ∑ xi ∈ range d, ‖Xhat X d ((4:ℤ) * (xi:ℤ))‖ * ‖Xhat X d ((8:ℤ) * (xi:ℤ))‖ :=
      Finset.sum_nonneg fun xi _ => by positivity
    nlinarith [mul_nonneg hd0 hM0]
  calc ∑ xi ∈ (range d).filter (fun xi => Nat.Coprime xi d),
        ‖Xhat X d ((1:ℤ) * (xi:ℤ))‖ * ‖Xhat X d ((2:ℤ) * (xi:ℤ))‖
        * (‖Xhat X d ((4:ℤ) * (xi:ℤ))‖ * ‖Xhat X d ((8:ℤ) * (xi:ℤ))‖)
      ≤ ∑ xi ∈ (range d).filter (fun xi => Nat.Coprime xi d),
        ((d:ℝ) * (M₁ * M₂)) * (‖Xhat X d ((4:ℤ) * (xi:ℤ))‖ * ‖Xhat X d ((8:ℤ) * (xi:ℤ))‖) := by
        refine Finset.sum_le_sum fun xi hxi => ?_
        exact mul_le_mul_of_nonneg_right (hpair xi hxi) (by positivity)
    _ = ((d:ℝ) * (M₁ * M₂)) * ∑ xi ∈ (range d).filter (fun xi => Nat.Coprime xi d),
        (‖Xhat X d ((4:ℤ) * (xi:ℤ))‖ * ‖Xhat X d ((8:ℤ) * (xi:ℤ))‖) := by
        rw [Finset.mul_sum]
    _ ≤ ((d:ℝ) * (M₁ * M₂)) * ∑ xi ∈ range d,
        (‖Xhat X d ((4:ℤ) * (xi:ℤ))‖ * ‖Xhat X d ((8:ℤ) * (xi:ℤ))‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => by positivity)
    _ ≤ ((d:ℝ) * (M₁ * M₂)) * ((d:ℝ) * M) := by
        exact mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = (d:ℝ) ^ 2 * (M₁ * M₂ * M) := by ring

/-! ### Counting four-term representations -/

/-- The number of four-term representations of `c` modulo `A` by elements of `X`. -/
def Ncount (X : Finset ℕ) (A c : ℕ) : ℕ :=
  ((X ×ˢ X ×ˢ X ×ˢ X).filter
    (fun z => (z.1 + 2 * z.2.1 + 4 * z.2.2.1 + 8 * z.2.2.2) % A = c % A)).card

theorem sum_mul_sum_product {R α β : Type*} [CommRing R] (s : Finset α) (t : Finset β)
    (f : α → R) (g : β → R) :
    (∑ i ∈ s, f i) * (∑ j ∈ t, g j) = ∑ q ∈ s ×ˢ t, f q.1 * g q.2 := by
  rw [Finset.sum_product, Finset.sum_mul_sum]

theorem sum_prod4 {R : Type*} [CommRing R] (X : Finset ℕ) (f₀ f₁ f₂ f₃ : ℕ → R) :
    (∑ z ∈ X, f₀ z) * (∑ z ∈ X, f₁ z) * (∑ z ∈ X, f₂ z) * (∑ z ∈ X, f₃ z)
      = ∑ q ∈ X ×ˢ X ×ˢ X ×ˢ X, f₀ q.1 * f₁ q.2.1 * f₂ q.2.2.1 * f₃ q.2.2.2 := by
  calc (∑ z ∈ X, f₀ z) * (∑ z ∈ X, f₁ z) * (∑ z ∈ X, f₂ z) * (∑ z ∈ X, f₃ z)
      = (∑ z ∈ X, f₀ z) * ((∑ z ∈ X, f₁ z) * ((∑ z ∈ X, f₂ z) * (∑ z ∈ X, f₃ z))) := by ring
    _ = (∑ z ∈ X, f₀ z) * ((∑ z ∈ X, f₁ z) * ∑ r ∈ X ×ˢ X, f₂ r.1 * f₃ r.2) := by
        rw [sum_mul_sum_product]
    _ = (∑ z ∈ X, f₀ z) * ∑ p ∈ X ×ˢ X ×ˢ X, f₁ p.1 * (f₂ p.2.1 * f₃ p.2.2) := by
        rw [sum_mul_sum_product]
    _ = ∑ q ∈ X ×ˢ X ×ˢ X ×ˢ X, f₀ q.1 * (f₁ q.2.1 * (f₂ q.2.2.1 * f₃ q.2.2.2)) := by
        rw [sum_mul_sum_product]
    _ = ∑ q ∈ X ×ˢ X ×ˢ X ×ˢ X, f₀ q.1 * f₁ q.2.1 * f₂ q.2.2.1 * f₃ q.2.2.2 :=
        Finset.sum_congr rfl fun q _ => by ring

/-- **Counting four-term representations.** -/
theorem four_count {X : Finset ℕ} (hX : X.Nonempty) {A : ℕ} (hA : A ≠ 0) (c : ℕ) :
    ∑ h ∈ range A, ee A (-((h : ℤ) * (c : ℤ)))
        * (Xhat X A ((1:ℤ) * (h:ℤ)) * Xhat X A ((2:ℤ) * (h:ℤ))
          * Xhat X A ((4:ℤ) * (h:ℤ)) * Xhat X A ((8:ℤ) * (h:ℤ)))
      = (A : ℂ) * (Ncount X A c : ℂ) / (X.card : ℂ) ^ 4 := by
  classical
  have hT : (X.card : ℂ) ≠ 0 := by
    simpa using (Nat.cast_ne_zero (R := ℂ)).mpr (Finset.card_ne_zero.mpr hX)
  have hterm : ∀ h ∈ range A, ee A (-((h : ℤ) * (c : ℤ)))
        * (Xhat X A ((1:ℤ) * (h:ℤ)) * Xhat X A ((2:ℤ) * (h:ℤ))
          * Xhat X A ((4:ℤ) * (h:ℤ)) * Xhat X A ((8:ℤ) * (h:ℤ)))
      = ((X.card : ℂ)⁻¹) ^ 4 * ∑ q ∈ X ×ˢ X ×ˢ X ×ˢ X,
          ee A ((h:ℤ) * (((q.1 + 2 * q.2.1 + 4 * q.2.2.1 + 8 * q.2.2.2 : ℕ) : ℤ) - (c:ℤ))) := by
    intro h _
    unfold Xhat
    have hS : (∑ z ∈ X, ee A ((1:ℤ) * (h:ℤ) * (z:ℤ))) * (∑ z ∈ X, ee A ((2:ℤ) * (h:ℤ) * (z:ℤ)))
        * (∑ z ∈ X, ee A ((4:ℤ) * (h:ℤ) * (z:ℤ))) * (∑ z ∈ X, ee A ((8:ℤ) * (h:ℤ) * (z:ℤ)))
        = ∑ q ∈ X ×ˢ X ×ˢ X ×ˢ X,
            ee A ((h:ℤ) * ((q.1 + 2 * q.2.1 + 4 * q.2.2.1 + 8 * q.2.2.2 : ℕ) : ℤ)) := by
      rw [sum_prod4]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← ee_add, ← ee_add, ← ee_add]
      congr 1
      push_cast
      ring
    calc ee A (-((h : ℤ) * (c : ℤ)))
          * (((X.card : ℂ)⁻¹ * ∑ z ∈ X, ee A ((1:ℤ) * (h:ℤ) * (z:ℤ)))
          * ((X.card : ℂ)⁻¹ * ∑ z ∈ X, ee A ((2:ℤ) * (h:ℤ) * (z:ℤ)))
          * ((X.card : ℂ)⁻¹ * ∑ z ∈ X, ee A ((4:ℤ) * (h:ℤ) * (z:ℤ)))
          * ((X.card : ℂ)⁻¹ * ∑ z ∈ X, ee A ((8:ℤ) * (h:ℤ) * (z:ℤ))))
        = ((X.card : ℂ)⁻¹) ^ 4 * (ee A (-((h : ℤ) * (c : ℤ)))
            * ((∑ z ∈ X, ee A ((1:ℤ) * (h:ℤ) * (z:ℤ)))
              * (∑ z ∈ X, ee A ((2:ℤ) * (h:ℤ) * (z:ℤ)))
              * (∑ z ∈ X, ee A ((4:ℤ) * (h:ℤ) * (z:ℤ)))
              * (∑ z ∈ X, ee A ((8:ℤ) * (h:ℤ) * (z:ℤ))))) := by ring
      _ = ((X.card : ℂ)⁻¹) ^ 4 * ∑ q ∈ X ×ˢ X ×ˢ X ×ˢ X,
            ee A ((h:ℤ) * (((q.1 + 2 * q.2.1 + 4 * q.2.2.1 + 8 * q.2.2.2 : ℕ) : ℤ) - (c:ℤ))) := by
          rw [hS, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← ee_add]
          congr 1
          ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ q ∈ X ×ˢ X ×ˢ X ×ˢ X,
      (∑ h ∈ range A,
        ee A ((h:ℤ) * (((q.1 + 2 * q.2.1 + 4 * q.2.2.1 + 8 * q.2.2.2 : ℕ) : ℤ) - (c:ℤ))))
      = if (A:ℤ) ∣ (((q.1 + 2 * q.2.1 + 4 * q.2.2.1 + 8 * q.2.2.2 : ℕ) : ℤ) - (c:ℤ))
        then (A:ℂ) else 0 := fun q _ => sum_ee hA _
  rw [Finset.sum_congr rfl hinner]
  have hfilter : ((X ×ˢ X ×ˢ X ×ˢ X).filter
      (fun q => (A:ℤ) ∣ (((q.1 + 2 * q.2.1 + 4 * q.2.2.1 + 8 * q.2.2.2 : ℕ) : ℤ) - (c:ℤ))))
      = ((X ×ˢ X ×ˢ X ×ˢ X).filter
        (fun z => (z.1 + 2 * z.2.1 + 4 * z.2.2.1 + 8 * z.2.2.2) % A = c % A)) := by
    refine Finset.filter_congr fun q _ => ?_
    constructor
    · intro h; exact dvd_sub_iff_mod_eq.mp h
    · intro h; exact dvd_sub_iff_mod_eq.mpr h
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, hfilter, ← Ncount]
  field_simp
  ring

/-! ### Grouping the frequencies by their conductor -/

theorem ee_conductor {A d g : ℕ} (hg : g ≠ 0) (hd : d ≠ 0) (hA : A = g * d) (z : ℤ) :
    ee A ((g : ℤ) * z) = ee d z := by
  have hzet : zet A ^ (g : ℕ) = zet d := by
    rw [zet, zet, ← Complex.exp_nat_mul]
    congr 1
    have hg0 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    rw [hA]
    push_cast
    field_simp
  rw [ee, ee, ← hzet, ← zpow_natCast (zet A) g, ← zpow_mul]

theorem Xhat_conductor (X : Finset ℕ) {A d g : ℕ} (hg : g ≠ 0) (hd : d ≠ 0) (hA : A = g * d)
    (m : ℤ) (xi : ℕ) : Xhat X A (m * ((g * xi : ℕ) : ℤ)) = Xhat X d (m * (xi:ℤ)) := by
  unfold Xhat
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  have hrw : m * ((g * xi : ℕ):ℤ) * (x:ℤ) = (g:ℤ) * (m * (xi:ℤ) * (x:ℤ)) := by
    push_cast; ring
  rw [hrw, ee_conductor hg hd hA]

/-- The four-factor sum over all nonzero frequencies, grouped by conductor. -/
theorem sum_by_conductor {V₁ V₂ : ℕ} (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (hcop : Nat.Coprime V₁ V₂)
    {A : ℕ} (hA1 : 1 < A) (hAodd : Odd A) :
    ∑ h ∈ (range A).erase 0,
        (‖Xhat (V₁ * V₂).divisors A ((1:ℤ) * (h:ℤ))‖
          * ‖Xhat (V₁ * V₂).divisors A ((2:ℤ) * (h:ℤ))‖
          * (‖Xhat (V₁ * V₂).divisors A ((4:ℤ) * (h:ℤ))‖
            * ‖Xhat (V₁ * V₂).divisors A ((8:ℤ) * (h:ℤ))‖))
      ≤ ∑ d ∈ A.divisors.filter (fun d => 1 < d),
          (d:ℝ) ^ 2 * (Mmom V₁.divisors d * Mmom V₂.divisors d
            * Mmom (V₁ * V₂).divisors d) := by
  classical
  have hA0 : A ≠ 0 := by omega
  set X := (V₁ * V₂).divisors with hXdef
  set F : ℕ → ℝ := fun h => ‖Xhat X A ((1:ℤ) * (h:ℤ))‖ * ‖Xhat X A ((2:ℤ) * (h:ℤ))‖
      * (‖Xhat X A ((4:ℤ) * (h:ℤ))‖ * ‖Xhat X A ((8:ℤ) * (h:ℤ))‖) with hF
  have hmaps : ∀ h ∈ (range A).erase 0, A / Nat.gcd A h ∈ A.divisors.filter (fun d => 1 < d) := by
    intro h hh
    have hh0 : h ≠ 0 := (Finset.mem_erase.mp hh).1
    have hhA : h < A := Finset.mem_range.mp (Finset.mem_erase.mp hh).2
    have hgcddvd : Nat.gcd A h ∣ A := Nat.gcd_dvd_left A h
    have hgcdpos : 0 < Nat.gcd A h := Nat.gcd_pos_of_pos_left _ (by omega)
    have hgcdle : Nat.gcd A h ≤ h := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right A h)
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hgcddvd, hA0⟩, ?_⟩
    by_contra hcon
    push_neg at hcon
    have heq : A / Nat.gcd A h * Nat.gcd A h = A := Nat.div_mul_cancel hgcddvd
    have hle : A ≤ Nat.gcd A h := by
      calc A = A / Nat.gcd A h * Nat.gcd A h := heq.symm
        _ ≤ 1 * Nat.gcd A h := Nat.mul_le_mul_right _ hcon
        _ = Nat.gcd A h := one_mul _
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps F]
  refine Finset.sum_le_sum fun d hd => ?_
  have hdmem := Finset.mem_filter.mp hd
  have hdA : d ∣ A := (Nat.mem_divisors.mp hdmem.1).1
  have hd1 : 1 < d := hdmem.2
  have hd0 : d ≠ 0 := by omega
  have hdodd : Odd d := by
    obtain ⟨k, hk⟩ := hdA
    rw [hk, Nat.odd_mul] at hAodd
    exact hAodd.1
  set g := A / d with hgdef
  have hgd : A = g * d := by
    rw [hgdef]
    exact (Nat.div_mul_cancel hdA).symm
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hgd
    omega
  -- every frequency in the fibre is `g` times a reduced frequency
  have hfib : ∀ h ∈ (range A).erase 0, A / Nat.gcd A h = d →
      (h / g ∈ (range d).filter (fun xi => Nat.Coprime xi d) ∧ h = g * (h / g)) := by
    intro h hh hgc
    have hh0 : h ≠ 0 := (Finset.mem_erase.mp hh).1
    have hhA : h < A := Finset.mem_range.mp (Finset.mem_erase.mp hh).2
    have hgcddvd : Nat.gcd A h ∣ A := Nat.gcd_dvd_left A h
    have hgcdpos : 0 < Nat.gcd A h := Nat.gcd_pos_of_pos_left _ (by omega)
    have hgg : Nat.gcd A h = g := by
      rw [hgdef, ← hgc]
      exact (Nat.div_div_self hgcddvd hA0).symm
    have hdvdh : g ∣ h := hgg ▸ Nat.gcd_dvd_right A h
    have hhg : h = g * (h / g) := (Nat.mul_div_cancel' hdvdh).symm
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, hhg⟩
    · have hlt : g * (h / g) < g * d := by rw [← hhg, ← hgd]; exact hhA
      exact lt_of_mul_lt_mul_left hlt (Nat.zero_le g)
    · have hcopd := Nat.coprime_div_gcd_div_gcd (m := A) (n := h) hgcdpos
      rw [hgc, hgg] at hcopd
      exact hcopd.symm
  -- the injection into the reduced frequencies
  have hinj : Set.InjOn (fun h => h / g)
      (((range A).erase 0).filter (fun h => A / Nat.gcd A h = d) : Finset ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
    have hx' := hfib x hx.1 hx.2
    have hy' := hfib y hy.1 hy.2
    have hxy' : x / g = y / g := hxy
    rw [hx'.2, hy'.2, hxy']
  have hterm : ∀ h ∈ ((range A).erase 0).filter (fun h => A / Nat.gcd A h = d),
      F h = ‖Xhat X d ((1:ℤ) * ((h / g : ℕ):ℤ))‖ * ‖Xhat X d ((2:ℤ) * ((h / g : ℕ):ℤ))‖
        * (‖Xhat X d ((4:ℤ) * ((h / g : ℕ):ℤ))‖ * ‖Xhat X d ((8:ℤ) * ((h / g : ℕ):ℤ))‖) := by
    intro h hh
    have hmem := Finset.mem_filter.mp hh
    obtain ⟨-, hhg⟩ := hfib h hmem.1 hmem.2
    have hconv : ∀ m : ℤ, Xhat X A (m * (h:ℤ)) = Xhat X d (m * ((h / g : ℕ):ℤ)) := by
      intro m
      have hcast : ((h : ℕ) : ℤ) = ((g * (h / g) : ℕ) : ℤ) := by rw [← hhg]
      rw [hcast, Xhat_conductor X hg0 hd0 hgd]
    simp only [hF]
    rw [hconv 1, hconv 2, hconv 4, hconv 8]
  calc ∑ h ∈ ((range A).erase 0).filter (fun h => A / Nat.gcd A h = d), F h
      = ∑ h ∈ ((range A).erase 0).filter (fun h => A / Nat.gcd A h = d),
          (‖Xhat X d ((1:ℤ) * ((h / g : ℕ):ℤ))‖ * ‖Xhat X d ((2:ℤ) * ((h / g : ℕ):ℤ))‖
            * (‖Xhat X d ((4:ℤ) * ((h / g : ℕ):ℤ))‖
              * ‖Xhat X d ((8:ℤ) * ((h / g : ℕ):ℤ))‖)) := Finset.sum_congr rfl hterm
    _ = ∑ xi ∈ (((range A).erase 0).filter (fun h => A / Nat.gcd A h = d)).image
            (fun h => h / g),
          (‖Xhat X d ((1:ℤ) * (xi:ℤ))‖ * ‖Xhat X d ((2:ℤ) * (xi:ℤ))‖
            * (‖Xhat X d ((4:ℤ) * (xi:ℤ))‖ * ‖Xhat X d ((8:ℤ) * (xi:ℤ))‖)) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ xi ∈ (range d).filter (fun xi => Nat.Coprime xi d),
          (‖Xhat X d ((1:ℤ) * (xi:ℤ))‖ * ‖Xhat X d ((2:ℤ) * (xi:ℤ))‖
            * (‖Xhat X d ((4:ℤ) * (xi:ℤ))‖ * ‖Xhat X d ((8:ℤ) * (xi:ℤ))‖)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => by positivity)
        intro xi hxi
        rw [Finset.mem_image] at hxi
        obtain ⟨h, hh, rfl⟩ := hxi
        exact (hfib h (Finset.mem_filter.mp hh).1 (Finset.mem_filter.mp hh).2).1
    _ ≤ (d:ℝ) ^ 2 * (Mmom V₁.divisors d * Mmom V₂.divisors d * Mmom X d) :=
        four_factors hV₁ hV₂ hcop hd1 hdodd

/-! ### The moment condition -/

theorem cube_rpow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x ^ ((2:ℝ)/3) * y ^ ((1:ℝ)/3)) ^ (3:ℕ) = x ^ (2:ℕ) * y := by
  rw [mul_pow, ← Real.rpow_natCast (x ^ ((2:ℝ)/3)) 3, ← Real.rpow_natCast (y ^ ((1:ℝ)/3)) 3,
      ← Real.rpow_mul hx, ← Real.rpow_mul hy]
  norm_num

theorem sum_cube_le {s : Finset ℕ} {a : ℕ → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, (a i) ^ (3:ℕ) ≤ (∑ i ∈ s, a i) ^ (3:ℕ) := by
  set S := ∑ i ∈ s, a i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg ha
  have h1 : ∀ i ∈ s, (a i) ^ (3:ℕ) ≤ a i * S ^ 2 := by
    intro i hi
    have hai : a i ≤ S := Finset.single_le_sum ha hi
    have h2 : 0 ≤ a i * (S - a i) * (S + a i) :=
      mul_nonneg (mul_nonneg (ha i hi) (by linarith)) (by linarith [ha i hi])
    nlinarith
  calc ∑ i ∈ s, (a i) ^ (3:ℕ) ≤ ∑ i ∈ s, a i * S ^ 2 := Finset.sum_le_sum h1
    _ = S * S ^ 2 := by rw [← Finset.sum_mul]
    _ = S ^ (3:ℕ) := by ring

theorem Xhat_zero {X : Finset ℕ} (hX : X.Nonempty) (d : ℕ) : Xhat X d 0 = 1 := by
  have hT : (X.card : ℂ) ≠ 0 := by
    simpa using (Nat.cast_ne_zero (R := ℂ)).mpr (Finset.card_ne_zero.mpr hX)
  unfold Xhat
  have hone : ∀ x ∈ X, ee d ((0:ℤ) * (x:ℤ)) = 1 := by
    intro x _
    simp [ee]
  rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hT]

/-- **A sufficient moment condition.** -/
theorem coverage {V₁ V₂ : ℕ} (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (hcop : Nat.Coprime V₁ V₂)
    {A : ℕ} (hA1 : 1 < A) (hAodd : Odd A)
    (hS : ∑ d ∈ A.divisors.filter (fun d => 1 < d),
        (d:ℝ) ^ ((2:ℝ)/3) * (Mmom V₁.divisors d * Mmom V₂.divisors d
          * Mmom (V₁ * V₂).divisors d) ^ ((1:ℝ)/3) < 1) (c : ℕ) :
    0 < Ncount (V₁ * V₂).divisors A c := by
  classical
  set X := (V₁ * V₂).divisors with hXdef
  have hXne : X.Nonempty := ⟨1, Nat.one_mem_divisors.mpr (by positivity)⟩
  have hA0 : A ≠ 0 := by omega
  by_contra hcon
  push_neg at hcon
  have hN0 : Ncount X A c = 0 := Nat.le_zero.mp hcon
  have hid := four_count hXne hA0 c
  rw [hN0] at hid
  simp only [Nat.cast_zero, mul_zero, zero_div] at hid
  set G : ℕ → ℂ := fun h => ee A (-((h : ℤ) * (c : ℤ)))
      * (Xhat X A ((1:ℤ) * (h:ℤ)) * Xhat X A ((2:ℤ) * (h:ℤ))
        * Xhat X A ((4:ℤ) * (h:ℤ)) * Xhat X A ((8:ℤ) * (h:ℤ))) with hG
  have h0mem : (0:ℕ) ∈ range A := Finset.mem_range.mpr (by omega)
  have hsplit : ∑ h ∈ (range A).erase 0, G h + G 0 = ∑ h ∈ range A, G h :=
    Finset.sum_erase_add _ _ h0mem
  have hG0 : G 0 = 1 := by
    simp only [hG]
    rw [show ((0:ℕ) : ℤ) = 0 by norm_num]
    simp only [mul_zero, zero_mul, neg_zero]
    rw [show ee A 0 = 1 by simp [ee], Xhat_zero hXne]
    ring
  rw [hG0, hid] at hsplit
  have hnorm1 : ‖∑ h ∈ (range A).erase 0, G h‖ = 1 := by
    have : ∑ h ∈ (range A).erase 0, G h = -1 := by linear_combination (norm := ring_nf) hsplit
    rw [this]
    simp
  -- the triangle inequality
  have htri : (1:ℝ) ≤ ∑ h ∈ (range A).erase 0,
      (‖Xhat X A ((1:ℤ) * (h:ℤ))‖ * ‖Xhat X A ((2:ℤ) * (h:ℤ))‖
        * (‖Xhat X A ((4:ℤ) * (h:ℤ))‖ * ‖Xhat X A ((8:ℤ) * (h:ℤ))‖)) := by
    have h1 : ‖∑ h ∈ (range A).erase 0, G h‖ ≤ ∑ h ∈ (range A).erase 0, ‖G h‖ :=
      norm_sum_le _ _
    have h2 : ∀ h : ℕ, ‖G h‖ = ‖Xhat X A ((1:ℤ) * (h:ℤ))‖ * ‖Xhat X A ((2:ℤ) * (h:ℤ))‖
        * (‖Xhat X A ((4:ℤ) * (h:ℤ))‖ * ‖Xhat X A ((8:ℤ) * (h:ℤ))‖) := by
      intro h
      simp only [hG, norm_mul, ee_norm, one_mul]
      ring
    rw [hnorm1] at h1
    calc (1:ℝ) ≤ ∑ h ∈ (range A).erase 0, ‖G h‖ := h1
      _ = _ := Finset.sum_congr rfl fun h _ => h2 h
  -- the conductor bound
  have hgroup := sum_by_conductor hV₁ hV₂ hcop hA1 hAodd
  -- the moment condition
  have hcube : ∑ d ∈ A.divisors.filter (fun d => 1 < d),
      (d:ℝ) ^ (2:ℕ) * (Mmom V₁.divisors d * Mmom V₂.divisors d * Mmom X d)
      ≤ (∑ d ∈ A.divisors.filter (fun d => 1 < d),
        (d:ℝ) ^ ((2:ℝ)/3) * (Mmom V₁.divisors d * Mmom V₂.divisors d
          * Mmom X d) ^ ((1:ℝ)/3)) ^ (3:ℕ) := by
    have hterm : ∀ d ∈ A.divisors.filter (fun d => 1 < d),
        (d:ℝ) ^ (2:ℕ) * (Mmom V₁.divisors d * Mmom V₂.divisors d * Mmom X d)
        = ((d:ℝ) ^ ((2:ℝ)/3) * (Mmom V₁.divisors d * Mmom V₂.divisors d
            * Mmom X d) ^ ((1:ℝ)/3)) ^ (3:ℕ) := by
      intro d _
      rw [cube_rpow (by positivity)
        (mul_nonneg (mul_nonneg (Mmom_nonneg _ _) (Mmom_nonneg _ _)) (Mmom_nonneg _ _))]
    rw [Finset.sum_congr rfl hterm]
    refine sum_cube_le (fun d _ => ?_)
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (mul_nonneg (mul_nonneg (Mmom_nonneg _ _) (Mmom_nonneg _ _))
        (Mmom_nonneg _ _)) _)
  have hlt : (∑ d ∈ A.divisors.filter (fun d => 1 < d),
      (d:ℝ) ^ ((2:ℝ)/3) * (Mmom V₁.divisors d * Mmom V₂.divisors d
        * Mmom X d) ^ ((1:ℝ)/3)) ^ (3:ℕ) < 1 := by
    have hnn : 0 ≤ ∑ d ∈ A.divisors.filter (fun d => 1 < d),
        (d:ℝ) ^ ((2:ℝ)/3) * (Mmom V₁.divisors d * Mmom V₂.divisors d
          * Mmom X d) ^ ((1:ℝ)/3) := Finset.sum_nonneg fun d _ =>
        mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg (mul_nonneg (mul_nonneg (Mmom_nonneg _ _) (Mmom_nonneg _ _))
            (Mmom_nonneg _ _)) _)
    exact pow_lt_one₀ hnn hS (by norm_num)
  have hsq : ∑ d ∈ A.divisors.filter (fun d => 1 < d),
      (d:ℝ) ^ 2 * (Mmom V₁.divisors d * Mmom V₂.divisors d * Mmom X d)
      = ∑ d ∈ A.divisors.filter (fun d => 1 < d),
        (d:ℝ) ^ (2:ℕ) * (Mmom V₁.divisors d * Mmom V₂.divisors d * Mmom X d) := rfl
  rw [hsq] at hgroup
  linarith [htri, hgroup, hcube, hlt]

/-! ## Finite averaging

The combinatorial heart of the selection argument.  We average the moment quantity
`∑_{d ∣ A, d > 1} d^{2/3} (M_d(X₁) M_d(X₂) M_d(X))^{1/3}` over all moduli `A = ∏_{p ∈ I} p`
obtained from `t`-element subsets `I` of a fixed set `P` of primes, and deduce from a
numerical inequality that some modulus satisfies the moment condition of `coverage`.
-/

/-! ### Products of distinct primes -/

theorem squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hap := hs a (Finset.mem_insert_self a s)
    have hsq := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
    refine (Nat.squarefree_mul_iff).mpr ⟨?_, hap.squarefree, hsq⟩
    have hnd : ¬ (a ∣ ∏ p ∈ s, p) := by
      intro hdvd
      obtain ⟨p, hp, hpa⟩ := Prime.exists_mem_finset_dvd hap.prime hdvd
      have := (Nat.prime_dvd_prime_iff_eq hap (hs p (Finset.mem_insert_of_mem hp))).mp hpa
      exact ha (this ▸ hp)
    exact (Nat.Prime.coprime_iff_not_dvd hap).mpr hnd

/-- The divisors of a product of distinct primes are exactly the subproducts. -/
theorem sum_divisors_prod_primes {I : Finset ℕ} (hI : ∀ p ∈ I, p.Prime) (g : ℕ → ℝ) :
    ∑ d ∈ (∏ p ∈ I, p).divisors, g d = ∑ J ∈ I.powerset, g (∏ p ∈ J, p) := by
  classical
  have hsq : Squarefree (∏ p ∈ I, p) := squarefree_prod_primes hI
  have hA0 : (∏ p ∈ I, p) ≠ 0 := hsq.ne_zero
  have hpf : (∏ p ∈ I, p).primeFactors = I := Nat.primeFactors_prod hI
  refine (Finset.sum_nbij' (i := fun J => ∏ p ∈ J, p) (j := fun d => d.primeFactors)
    ?_ ?_ ?_ ?_ ?_).symm
  · intro J hJ
    rw [Finset.mem_powerset] at hJ
    exact Nat.mem_divisors.mpr ⟨Finset.prod_dvd_prod_of_subset _ _ _ hJ, hA0⟩
  · intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_powerset, ← hpf]
    exact Nat.primeFactors_mono hd.1 hA0
  · intro J hJ
    rw [Finset.mem_powerset] at hJ
    exact Nat.primeFactors_prod (fun p hp => hI p (hJ hp))
  · intro d hd
    rw [Nat.mem_divisors] at hd
    exact Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hd.1)
  · intro J hJ
    rfl

/-- The nontrivial divisors of `∏_{p ∈ I} p`, organised by the size of the subset. -/
theorem sum_divisors_prod_primes_filter {I : Finset ℕ} (hI : ∀ p ∈ I, p.Prime) (g : ℕ → ℝ) :
    ∑ d ∈ (∏ p ∈ I, p).divisors.filter (fun d => 1 < d), g d
      = ∑ s ∈ Finset.Icc 1 I.card, ∑ J ∈ I.powersetCard s, g (∏ p ∈ J, p) := by
  classical
  set h : Finset ℕ → ℝ := fun J => g (∏ p ∈ J, p) with hh
  have h2 : ∑ d ∈ (∏ p ∈ I, p).divisors.filter (fun d => ¬ (1 < d)), g d = g 1 := by
    have hfil : (∏ p ∈ I, p).divisors.filter (fun d => ¬ (1 < d)) = {1} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton, not_lt]
      constructor
      · rintro ⟨⟨hdvd, h0⟩, hd1⟩
        have : d ≠ 0 := by
          rintro rfl
          exact h0 (Nat.eq_zero_of_zero_dvd hdvd)
        omega
      · rintro rfl
        exact ⟨⟨one_dvd _, (Finset.prod_pos (fun q hq => (hI q hq).pos)).ne'⟩, le_refl 1⟩
    rw [hfil, Finset.sum_singleton]
  have h3 : ∑ J ∈ I.powerset.filter (fun J => ¬ J.Nonempty), h J = g 1 := by
    have hfil : I.powerset.filter (fun J => ¬ J.Nonempty) = {∅} := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton,
        Finset.not_nonempty_iff_eq_empty]
      constructor
      · rintro ⟨-, rfl⟩; rfl
      · rintro rfl; exact ⟨Finset.empty_subset _, rfl⟩
    rw [hfil, Finset.sum_singleton]
    simp [hh]
  have e1 := Finset.sum_filter_add_sum_filter_not (∏ p ∈ I, p).divisors (fun d => 1 < d) g
  have e2 := Finset.sum_filter_add_sum_filter_not I.powerset (fun J => J.Nonempty) h
  have hpow : ∑ J ∈ I.powerset, h J
      = ∑ j ∈ range (I.card + 1), ∑ J ∈ I.powersetCard j, h J := Finset.sum_powerset I h
  have hshift : ∑ j ∈ range (I.card + 1), (∑ J ∈ I.powersetCard j, h J)
      = ∑ s ∈ Finset.Icc 1 I.card, (∑ J ∈ I.powersetCard s, h J)
        + ∑ J ∈ I.powersetCard 0, h J := by
    rw [Finset.sum_range_succ']
    congr 1
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]
  have hzero : ∑ J ∈ I.powersetCard 0, h J = g 1 := by
    rw [Finset.powersetCard_zero, Finset.sum_singleton]
    simp [hh]
  have hdiv : ∑ d ∈ (∏ p ∈ I, p).divisors, g d = ∑ J ∈ I.powerset, h J :=
    sum_divisors_prod_primes hI g
  rw [hzero] at hshift
  linarith [e1, e2, hpow, hshift, hdiv, h2, h3]

/-! ### Binomial ratios -/

theorem descFactorial_mul_pow_le {N R s : ℕ} (hRN : R ≤ N) :
    R.descFactorial s * N ^ s ≤ N.descFactorial s * R ^ s := by
  have hc : ∀ c : ℕ, c ^ s = ∏ _i ∈ range s, c := by intro c; simp
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, hc N, hc R,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' ?_
  intro i _
  rcases le_or_gt i R with h | h
  · obtain ⟨a, ha⟩ : ∃ a, R = i + a := ⟨R - i, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, N = R + b := ⟨N - R, by omega⟩
    subst ha; subst hb
    have h1 : i + a + b - i = a + b := by omega
    have h2 : i + a - i = a := by omega
    rw [h1, h2]
    nlinarith
  · have : R - i = 0 := by omega
    simp [this]

/-- **Binomial ratio.** -/
theorem binom_ratio {N R s : ℕ} (hRN : R ≤ N) (hN : 0 < N) :
    ((R.choose s : ℝ)) / (N.choose s) ≤ ((R:ℝ)/N) ^ s := by
  have hNR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  rcases Nat.eq_zero_or_pos (N.choose s) with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, div_zero]
    positivity
  · have key := descFactorial_mul_pow_le (N := N) (R := R) (s := s) hRN
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at key
    have keyR : (R.choose s : ℝ) * (N:ℝ) ^ s ≤ (N.choose s : ℝ) * (R:ℝ) ^ s := by
      have h' : ((s.factorial * R.choose s * N ^ s : ℕ) : ℝ)
          ≤ ((s.factorial * N.choose s * R ^ s : ℕ):ℝ) := by exact_mod_cast key
      push_cast at h'
      have hf : (0:ℝ) < s.factorial := by positivity
      nlinarith [h']
    rw [div_pow, div_le_div_iff₀ (by exact_mod_cast hpos) (by positivity)]
    linarith [keyR]

/-! ### Nested subsets -/

theorem card_nested {α : Type*} [DecidableEq α] {P : Finset α} {s t : ℕ} (hst : s ≤ t)
    {J : Finset α} (hJP : J ⊆ P) (hJcard : J.card = s) :
    ((P.powersetCard t).filter (fun I => J ⊆ I)).card = (P.card - s).choose (t - s) := by
  classical
  have hcard : ((P \ J).powersetCard (t - s)).card = (P.card - s).choose (t - s) := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hJP, hJcard]
  rw [← hcard]
  refine Finset.card_bij' (fun I _ => I \ J) (fun K _ => K ∪ J) ?_ ?_ ?_ ?_
  · intro I hI
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hI
    obtain ⟨⟨hIP, hIcard⟩, hJI⟩ := hI
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_sdiff] at hx ⊢
      exact ⟨hIP hx.1, hx.2⟩
    · rw [Finset.card_sdiff_of_subset hJI, hIcard, hJcard]
  · intro K hK
    simp only [Finset.mem_powersetCard] at hK
    obtain ⟨hKP, hKcard⟩ := hK
    have hdisj : Disjoint K J := Finset.disjoint_right.mpr (fun x hxJ hxK =>
      (Finset.mem_sdiff.mp (hKP hxK)).2 hxJ)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.subset_union_right⟩
    · exact Finset.union_subset (hKP.trans Finset.sdiff_subset) hJP
    · rw [Finset.card_union_of_disjoint hdisj, hKcard, hJcard]
      omega
  · intro I hI
    simp only [Finset.mem_filter] at hI
    exact Finset.sdiff_union_of_subset hI.2
  · intro K hK
    simp only [Finset.mem_powersetCard] at hK
    have hdisj : Disjoint K J := Finset.disjoint_right.mpr (fun x hxJ hxK =>
      (Finset.mem_sdiff.mp (hK.1 hxK)).2 hxJ)
    exact Finset.union_sdiff_cancel_right hdisj

/-- **Nested subsets.** -/
theorem sum_nested {α : Type*} [DecidableEq α] {P : Finset α} {s t : ℕ} (hst : s ≤ t)
    (f : Finset α → ℝ) :
    ∑ I ∈ P.powersetCard t, ∑ J ∈ I.powersetCard s, f J
      = ((P.card - s).choose (t - s) : ℝ) * ∑ J ∈ P.powersetCard s, f J := by
  classical
  have hinner : ∀ I ∈ P.powersetCard t, ∑ J ∈ I.powersetCard s, f J
      = ∑ J ∈ P.powersetCard s, if J ⊆ I then f J else 0 := by
    intro I hI
    have hIP : I ⊆ P := (Finset.mem_powersetCard.mp hI).1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext J
    simp only [Finset.mem_powersetCard, Finset.mem_filter]
    constructor
    · rintro ⟨hJI, hJc⟩; exact ⟨⟨hJI.trans hIP, hJc⟩, hJI⟩
    · rintro ⟨⟨-, hJc⟩, hJI⟩; exact ⟨hJI, hJc⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  obtain ⟨hJP, hJc⟩ := Finset.mem_powersetCard.mp hJ
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    card_nested hst hJP hJc, nsmul_eq_mul]

/-! ### The three-factor Hölder inequality -/

theorem holder3 {α : Type*} (s : Finset α) {f₁ f₂ f₃ : α → ℝ}
    (h₁ : ∀ x ∈ s, 0 ≤ f₁ x) (h₂ : ∀ x ∈ s, 0 ≤ f₂ x) (h₃ : ∀ x ∈ s, 0 ≤ f₃ x) :
    ∑ x ∈ s, (f₁ x * f₂ x * f₃ x) ^ ((1:ℝ)/3)
      ≤ ((∑ x ∈ s, f₁ x) * (∑ x ∈ s, f₂ x) * (∑ x ∈ s, f₃ x)) ^ ((1:ℝ)/3) := by
  set F₁ := ∑ x ∈ s, f₁ x with hF₁
  set F₂ := ∑ x ∈ s, f₂ x with hF₂
  set F₃ := ∑ x ∈ s, f₃ x with hF₃
  have hF₁0 : 0 ≤ F₁ := Finset.sum_nonneg h₁
  have hF₂0 : 0 ≤ F₂ := Finset.sum_nonneg h₂
  have hF₃0 : 0 ≤ F₃ := Finset.sum_nonneg h₃
  by_cases hz : F₁ = 0 ∨ F₂ = 0 ∨ F₃ = 0
  · have hzero : ∀ x ∈ s, (f₁ x * f₂ x * f₃ x) ^ ((1:ℝ)/3) = 0 := by
      intro x hx
      have hx0 : f₁ x * f₂ x * f₃ x = 0 := by
        rcases hz with h | h | h
        · have := (Finset.sum_eq_zero_iff_of_nonneg h₁).mp h x hx
          rw [this]; ring
        · have := (Finset.sum_eq_zero_iff_of_nonneg h₂).mp h x hx
          rw [this]; ring
        · have := (Finset.sum_eq_zero_iff_of_nonneg h₃).mp h x hx
          rw [this]; ring
      rw [hx0, Real.zero_rpow (by norm_num)]
    rw [Finset.sum_congr rfl hzero]
    simp only [Finset.sum_const_zero]
    positivity
  push_neg at hz
  obtain ⟨hz1, hz2, hz3⟩ := hz
  have hp1 : 0 < F₁ := lt_of_le_of_ne hF₁0 (Ne.symm hz1)
  have hp2 : 0 < F₂ := lt_of_le_of_ne hF₂0 (Ne.symm hz2)
  have hp3 : 0 < F₃ := lt_of_le_of_ne hF₃0 (Ne.symm hz3)
  have hstep : ∀ x ∈ s, (f₁ x * f₂ x * f₃ x) ^ ((1:ℝ)/3)
      ≤ (F₁ * F₂ * F₃) ^ ((1:ℝ)/3)
        * ((1/3) * (f₁ x / F₁) + (1/3) * (f₂ x / F₂) + (1/3) * (f₃ x / F₃)) := by
    intro x hx
    have hq1 : 0 ≤ f₁ x / F₁ := div_nonneg (h₁ x hx) hF₁0
    have hq2 : 0 ≤ f₂ x / F₂ := div_nonneg (h₂ x hx) hF₂0
    have hq3 : 0 ≤ f₃ x / F₃ := div_nonneg (h₃ x hx) hF₃0
    have hgm := Real.geom_mean_le_arith_mean3_weighted (by norm_num : (0:ℝ) ≤ 1/3)
      (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (0:ℝ) ≤ 1/3) hq1 hq2 hq3 (by norm_num)
    have hfac : f₁ x * f₂ x * f₃ x
        = (F₁ * F₂ * F₃) * ((f₁ x / F₁) * (f₂ x / F₂) * (f₃ x / F₃)) := by
      field_simp
    rw [hfac, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hq3, Real.mul_rpow hq1 hq2, mul_assoc]
    exact mul_le_mul_of_nonneg_left hgm (by positivity)
  calc ∑ x ∈ s, (f₁ x * f₂ x * f₃ x) ^ ((1:ℝ)/3)
      ≤ ∑ x ∈ s, (F₁ * F₂ * F₃) ^ ((1:ℝ)/3)
          * ((1/3) * (f₁ x / F₁) + (1/3) * (f₂ x / F₂) + (1/3) * (f₃ x / F₃)) :=
        Finset.sum_le_sum hstep
    _ = (F₁ * F₂ * F₃) ^ ((1:ℝ)/3) := by
        rw [← Finset.mul_sum]
        have hone : ∑ x ∈ s, ((1/3) * (f₁ x / F₁) + (1/3) * (f₂ x / F₂) + (1/3) * (f₃ x / F₃))
            = 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div,
            ← hF₁, ← hF₂, ← hF₃]
          field_simp
          norm_num
        rw [hone, mul_one]

/-! ### The average collision bound -/

theorem card_filter_dvd_prod_le {P : Finset ℕ} {s R : ℕ} {d : ℤ}
    (hR : (P.filter (fun p : ℕ => (p:ℤ) ∣ d)).card ≤ R) :
    ((P.powersetCard s).filter (fun J => ((∏ p ∈ J, p : ℕ) : ℤ) ∣ d)).card ≤ R.choose s := by
  classical
  have hsub : (P.powersetCard s).filter (fun J => ((∏ p ∈ J, p : ℕ) : ℤ) ∣ d)
      ⊆ (P.filter (fun p : ℕ => (p:ℤ) ∣ d)).powersetCard s := by
    intro J hJ
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hJ ⊢
    obtain ⟨⟨hJP, hJc⟩, hdvd⟩ := hJ
    refine ⟨?_, hJc⟩
    intro p hp
    refine Finset.mem_filter.mpr ⟨hJP hp, ?_⟩
    have h1 : (p:ℤ) ∣ ((∏ q ∈ J, q : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ hp)
    exact h1.trans hdvd
  calc ((P.powersetCard s).filter (fun J => ((∏ p ∈ J, p : ℕ) : ℤ) ∣ d)).card
      ≤ ((P.filter (fun p : ℕ => (p:ℤ) ∣ d)).powersetCard s).card := Finset.card_le_card hsub
    _ = ((P.filter (fun p : ℕ => (p:ℤ) ∣ d)).card).choose s := Finset.card_powersetCard _ _
    _ ≤ R.choose s := Nat.choose_le_choose s hR

/-- **Average collision bound.** -/
theorem collision_average {P : Finset ℕ} {Y : Finset ℕ} (hY : Y.Nonempty) {R s : ℕ}
    (hcol : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y →
      (P.filter (fun p : ℕ => (p:ℤ) ∣ (x:ℤ) - (y:ℤ))).card ≤ R) :
    ∑ J ∈ P.powersetCard s, Mmom Y (∏ p ∈ J, p)
      ≤ ((P.powersetCard s).card : ℝ) * (1 / (Y.card:ℝ)) + ((R.choose s : ℝ)) := by
  classical
  set T := Y.card with hT
  have hT0 : 0 < T := Finset.card_pos.mpr hY
  have hTR : (0:ℝ) < (T:ℝ) := by exact_mod_cast hT0
  set c : Finset ℕ → ℕ := fun J =>
    ((Y ×ˢ Y).filter (fun q => ((∏ p ∈ J, p : ℕ):ℤ) ∣ (q.1:ℤ) - (q.2:ℤ))).card with hc
  have hMmom : ∀ J, Mmom Y (∏ p ∈ J, p) = (c J : ℝ) / (T:ℝ)^2 := by
    intro J; rfl
  have hswap : ∑ J ∈ P.powersetCard s, c J
      = ∑ q ∈ Y ×ˢ Y, ((P.powersetCard s).filter
          (fun J => ((∏ p ∈ J, p : ℕ):ℤ) ∣ (q.1:ℤ) - (q.2:ℤ))).card := by
    simp only [hc, Finset.card_filter]
    rw [Finset.sum_comm]
  have hpoint : ∀ q ∈ Y ×ˢ Y, ((P.powersetCard s).filter
      (fun J => ((∏ p ∈ J, p : ℕ):ℤ) ∣ (q.1:ℤ) - (q.2:ℤ))).card
      ≤ (if q.1 = q.2 then (P.powersetCard s).card else 0) + R.choose s := by
    intro q hq
    simp only [Finset.mem_product] at hq
    by_cases hqe : q.1 = q.2
    · rw [if_pos hqe]
      exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (Nat.le_add_right _ _)
    · rw [if_neg hqe, zero_add]
      exact card_filter_dvd_prod_le (hcol q.1 hq.1 q.2 hq.2 hqe)
  have hdiag : ((Y ×ˢ Y).filter (fun q => q.1 = q.2)).card ≤ T := by
    refine Finset.card_le_card_of_injOn (fun q => q.1) (fun q hq => (Finset.mem_product.mp
      (Finset.mem_filter.mp hq).1).1) ?_
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
    exact Prod.ext hab (by rw [← ha.2, ← hb.2]; exact hab)
  have hsum : (∑ J ∈ P.powersetCard s, c J : ℕ)
      ≤ T * (P.powersetCard s).card + T * T * R.choose s := by
    rw [hswap]
    calc ∑ q ∈ Y ×ˢ Y, ((P.powersetCard s).filter
            (fun J => ((∏ p ∈ J, p : ℕ):ℤ) ∣ (q.1:ℤ) - (q.2:ℤ))).card
        ≤ ∑ q ∈ Y ×ˢ Y, ((if q.1 = q.2 then (P.powersetCard s).card else 0) + R.choose s) :=
          Finset.sum_le_sum hpoint
      _ = ((Y ×ˢ Y).filter (fun q => q.1 = q.2)).card * (P.powersetCard s).card
            + (Y ×ˢ Y).card * R.choose s := by
          rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
            add_zero, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      _ ≤ T * (P.powersetCard s).card + T * T * R.choose s := by
          have hcard : (Y ×ˢ Y).card = T * T := by rw [Finset.card_product]
          rw [hcard]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hdiag) _
  have hsumR : (∑ J ∈ P.powersetCard s, (c J : ℝ))
      ≤ (T:ℝ) * (P.powersetCard s).card + (T:ℝ) * T * R.choose s := by
    have h' := (Nat.cast_le (α := ℝ)).mpr hsum
    push_cast at h'
    exact h'
  calc ∑ J ∈ P.powersetCard s, Mmom Y (∏ p ∈ J, p)
      = (∑ J ∈ P.powersetCard s, (c J : ℝ)) / (T:ℝ)^2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun J _ => hMmom J
    _ ≤ ((T:ℝ) * (P.powersetCard s).card + (T:ℝ) * T * R.choose s) / (T:ℝ)^2 :=
        div_le_div_of_nonneg_right hsumR (by positivity)
    _ = ((P.powersetCard s).card : ℝ) * (1 / (T:ℝ)) + (R.choose s : ℝ) := by
        field_simp


/-! ### Numerical preparation -/

theorem two_thirds_prod_le {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) :
    (x + r) ^ ((2:ℝ)/3) * (y + r) ^ ((1:ℝ)/3)
      ≤ x ^ ((2:ℝ)/3) * y ^ ((1:ℝ)/3) + x ^ ((2:ℝ)/3) * r ^ ((1:ℝ)/3)
        + r ^ ((2:ℝ)/3) * y ^ ((1:ℝ)/3) + r := by
  have h1 : (x + r) ^ ((2:ℝ)/3) ≤ x ^ ((2:ℝ)/3) + r ^ ((2:ℝ)/3) :=
    Real.rpow_add_le_add_rpow hx hr (by norm_num) (by norm_num)
  have h2 : (y + r) ^ ((1:ℝ)/3) ≤ y ^ ((1:ℝ)/3) + r ^ ((1:ℝ)/3) :=
    Real.rpow_add_le_add_rpow hy hr (by norm_num) (by norm_num)
  have hrr : r ^ ((2:ℝ)/3) * r ^ ((1:ℝ)/3) = r := by
    rw [← Real.rpow_add' hr (by norm_num)]
    norm_num
  calc (x + r) ^ ((2:ℝ)/3) * (y + r) ^ ((1:ℝ)/3)
      ≤ (x ^ ((2:ℝ)/3) + r ^ ((2:ℝ)/3)) * (y ^ ((1:ℝ)/3) + r ^ ((1:ℝ)/3)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = x ^ ((2:ℝ)/3) * y ^ ((1:ℝ)/3) + x ^ ((2:ℝ)/3) * r ^ ((1:ℝ)/3)
          + r ^ ((2:ℝ)/3) * y ^ ((1:ℝ)/3) + r ^ ((2:ℝ)/3) * r ^ ((1:ℝ)/3) := by ring
    _ = _ := by rw [hrr]

theorem sum_Icc_choose_pow (t : ℕ) (x : ℝ) :
    ∑ s ∈ Finset.Icc 1 t, (t.choose s : ℝ) * x ^ s = (1 + x) ^ t - 1 := by
  have hbin : (x + 1) ^ t = ∑ s ∈ range (t+1), x ^ s * (t.choose s : ℝ) := by
    rw [add_pow]
    exact Finset.sum_congr rfl fun s _ => by rw [one_pow, mul_one]
  have hsplit : ∑ s ∈ range (t+1), x ^ s * (t.choose s : ℝ)
      = ∑ s ∈ Finset.Icc 1 t, x ^ s * (t.choose s : ℝ) + x ^ 0 * (t.choose 0 : ℝ) := by
    rw [Finset.sum_range_succ']
    congr 1
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]
  have hcomm : ∑ s ∈ Finset.Icc 1 t, (t.choose s : ℝ) * x ^ s
      = ∑ s ∈ Finset.Icc 1 t, x ^ s * (t.choose s : ℝ) :=
    Finset.sum_congr rfl fun s _ => by ring
  have hx1 : (1 + x) ^ t = (x + 1) ^ t := by ring_nf
  rw [hcomm, hx1, hbin, hsplit]
  simp

theorem cube_root_mul {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((2*c*a) * (2*c*a) * (c*b)) ^ ((1:ℝ)/3) ≤ 2 * c * (a ^ ((2:ℝ)/3) * b ^ ((1:ℝ)/3)) := by
  have hdiff : (2*c)^(3:ℕ) * (a^(2:ℕ) * b) - (2*c*a) * (2*c*a) * (c*b) = 4*(c^3*(a^2*b)) := by
    ring
  have hnn : (0:ℝ) ≤ 4*(c^3*(a^2*b)) := by positivity
  have hle : (2*c*a) * (2*c*a) * (c*b) ≤ (2*c)^(3:ℕ) * (a^(2:ℕ) * b) := by linarith
  have h1 : ((2*c*a) * (2*c*a) * (c*b)) ^ ((1:ℝ)/3) ≤ ((2*c)^(3:ℕ) * (a^(2:ℕ) * b)) ^ ((1:ℝ)/3) :=
    Real.rpow_le_rpow (by positivity) hle (by norm_num)
  have h2 : ((2*c)^(3:ℕ) * (a^(2:ℕ) * b)) ^ ((1:ℝ)/3)
      = (2*c) * (a ^ ((2:ℝ)/3) * b ^ ((1:ℝ)/3)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hb]
    congr 1
    · rw [← Real.rpow_natCast (2*c) 3, ← Real.rpow_mul (by positivity)]
      norm_num
    · congr 1
      rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha]
      norm_num
  rw [h2] at h1
  calc ((2*c*a) * (2*c*a) * (c*b)) ^ ((1:ℝ)/3) ≤ (2*c) * (a ^ ((2:ℝ)/3) * b ^ ((1:ℝ)/3)) := h1
    _ = 2 * c * (a ^ ((2:ℝ)/3) * b ^ ((1:ℝ)/3)) := by ring

theorem prod_le_pow_of_le {J : Finset ℕ} {U : ℝ} (hU0 : 0 ≤ U) (hJ : ∀ p ∈ J, (p:ℝ) ≤ U) :
    ((∏ p ∈ J, p : ℕ) : ℝ) ^ ((2:ℝ)/3) ≤ (U ^ ((2:ℝ)/3)) ^ J.card := by
  have hcast : ((∏ p ∈ J, p : ℕ) : ℝ) = ∏ p ∈ J, (p:ℝ) := by push_cast; ring
  have hprod : ∏ p ∈ J, (p:ℝ) ≤ U ^ J.card := by
    calc ∏ p ∈ J, (p:ℝ) ≤ ∏ _p ∈ J, U :=
          Finset.prod_le_prod (fun p _ => by positivity) hJ
      _ = U ^ J.card := by rw [Finset.prod_const]
  have h1 : ((∏ p ∈ J, p : ℕ) : ℝ) ^ ((2:ℝ)/3) ≤ (U ^ J.card) ^ ((2:ℝ)/3) := by
    rw [hcast]
    exact Real.rpow_le_rpow (by positivity) hprod (by norm_num)
  have h2 : (U ^ J.card) ^ ((2:ℝ)/3) = (U ^ ((2:ℝ)/3)) ^ J.card := by
    rw [← Real.rpow_natCast U J.card, ← Real.rpow_mul hU0,
      ← Real.rpow_natCast (U ^ ((2:ℝ)/3)) J.card, ← Real.rpow_mul hU0, mul_comm]
  rw [h2] at h1
  exact h1

/-- The average moment over all `s`-element subsets of `P`. -/
theorem moment_avg_le {P Y : Finset ℕ} (hY : Y.Nonempty) {R s : ℕ} (hR : R ≤ P.card)
    (hN : 0 < P.card)
    (hcol : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y →
      (P.filter (fun p : ℕ => (p:ℤ) ∣ (x:ℤ) - (y:ℤ))).card ≤ R) :
    ∑ J ∈ P.powersetCard s, Mmom Y (∏ p ∈ J, p)
      ≤ (P.card.choose s : ℝ) * (1 / (Y.card:ℝ) + ((R:ℝ)/P.card) ^ s) := by
  have hca := collision_average hY hcol (P := P) (R := R) (s := s)
  rw [Finset.card_powersetCard] at hca
  have hchoose : (R.choose s : ℝ) ≤ (P.card.choose s : ℝ) * ((R:ℝ)/P.card) ^ s := by
    rcases Nat.eq_zero_or_pos (P.card.choose s) with h0 | hpos
    · have hz : R.choose s = 0 := Nat.le_zero.mp (h0 ▸ Nat.choose_le_choose s hR)
      rw [hz, h0]
      simp
    · have hb := binom_ratio hR hN (s := s)
      rw [div_le_iff₀ (by exact_mod_cast hpos)] at hb
      linarith [hb]
  linarith [hca, hchoose]

/-- The average of the full moment product over all `s`-element subsets of `P`. -/
theorem moment_prod_sum_bound {P X₁ X₂ X : Finset ℕ}
    (hX₁ : X₁.Nonempty) (hX₂ : X₂.Nonempty) (hX : X.Nonempty)
    {U a b : ℝ} (hU0 : 0 ≤ U) (hPU : ∀ p ∈ P, (p:ℝ) ≤ U) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hb₁ : 1 / (X₁.card:ℝ) ≤ 2 * a) (hb₂ : 1 / (X₂.card:ℝ) ≤ 2 * a)
    (hbX : 1 / (X.card:ℝ) ≤ b)
    {R s : ℕ} (hR : R ≤ P.card) (hN : 0 < P.card)
    (hcol₁ : ∀ x ∈ X₁, ∀ y ∈ X₁, x ≠ y →
      (P.filter (fun p : ℕ => (p:ℤ) ∣ (x:ℤ) - (y:ℤ))).card ≤ R)
    (hcol₂ : ∀ x ∈ X₂, ∀ y ∈ X₂, x ≠ y →
      (P.filter (fun p : ℕ => (p:ℤ) ∣ (x:ℤ) - (y:ℤ))).card ≤ R)
    (hcolX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      (P.filter (fun p : ℕ => (p:ℤ) ∣ (x:ℤ) - (y:ℤ))).card ≤ R) :
    ∑ J ∈ P.powersetCard s, (((∏ p ∈ J, p : ℕ)):ℝ) ^ ((2:ℝ)/3)
        * (Mmom X₁ (∏ p ∈ J, p) * Mmom X₂ (∏ p ∈ J, p) * Mmom X (∏ p ∈ J, p)) ^ ((1:ℝ)/3)
      ≤ (P.card.choose s : ℝ) * (2 * (U ^ ((2:ℝ)/3)) ^ s
          * ((a + ((R:ℝ)/P.card) ^ s) ^ ((2:ℝ)/3)
            * (b + ((R:ℝ)/P.card) ^ s) ^ ((1:ℝ)/3))) := by
  classical
  set C : ℝ := (P.card.choose s : ℝ) with hC
  set ρ : ℝ := (R:ℝ)/P.card with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hC0 : 0 ≤ C := by positivity
  set w : ℝ := U ^ ((2:ℝ)/3) with hw
  have hw0 : 0 ≤ w := Real.rpow_nonneg hU0 _
  have hstep1 : ∀ J ∈ P.powersetCard s, (((∏ p ∈ J, p : ℕ)):ℝ) ^ ((2:ℝ)/3)
      * (Mmom X₁ (∏ p ∈ J, p) * Mmom X₂ (∏ p ∈ J, p) * Mmom X (∏ p ∈ J, p)) ^ ((1:ℝ)/3)
      ≤ w ^ s
        * (Mmom X₁ (∏ p ∈ J, p) * Mmom X₂ (∏ p ∈ J, p) * Mmom X (∏ p ∈ J, p)) ^ ((1:ℝ)/3) := by
    intro J hJ
    obtain ⟨hJP, hJc⟩ := Finset.mem_powersetCard.mp hJ
    have h1 := prod_le_pow_of_le (J := J) hU0 (fun p hp => hPU p (hJP hp))
    rw [hJc] at h1
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg
      (mul_nonneg (mul_nonneg (Mmom_nonneg _ _) (Mmom_nonneg _ _)) (Mmom_nonneg _ _)) _)
  have hholder := holder3 (P.powersetCard s)
    (f₁ := fun J => Mmom X₁ (∏ p ∈ J, p)) (f₂ := fun J => Mmom X₂ (∏ p ∈ J, p))
    (f₃ := fun J => Mmom X (∏ p ∈ J, p))
    (fun J _ => Mmom_nonneg _ _) (fun J _ => Mmom_nonneg _ _) (fun J _ => Mmom_nonneg _ _)
  have hm₁ : ∑ J ∈ P.powersetCard s, Mmom X₁ (∏ p ∈ J, p) ≤ 2 * C * (a + ρ ^ s) := by
    have hbnd := moment_avg_le hX₁ hR hN hcol₁ (s := s)
    have h2 : C * (1 / (X₁.card:ℝ) + ρ ^ s) ≤ 2 * C * (a + ρ ^ s) := by
      have hsum : 1 / (X₁.card:ℝ) + ρ ^ s ≤ 2 * (a + ρ ^ s) := by
        have : (0:ℝ) ≤ ρ ^ s := by positivity
        linarith
      nlinarith [hC0]
    linarith
  have hm₂ : ∑ J ∈ P.powersetCard s, Mmom X₂ (∏ p ∈ J, p) ≤ 2 * C * (a + ρ ^ s) := by
    have hbnd := moment_avg_le hX₂ hR hN hcol₂ (s := s)
    have h2 : C * (1 / (X₂.card:ℝ) + ρ ^ s) ≤ 2 * C * (a + ρ ^ s) := by
      have hsum : 1 / (X₂.card:ℝ) + ρ ^ s ≤ 2 * (a + ρ ^ s) := by
        have : (0:ℝ) ≤ ρ ^ s := by positivity
        linarith
      nlinarith [hC0]
    linarith
  have hmX : ∑ J ∈ P.powersetCard s, Mmom X (∏ p ∈ J, p) ≤ C * (b + ρ ^ s) := by
    have hbnd := moment_avg_le hX hR hN hcolX (s := s)
    have h2 : C * (1 / (X.card:ℝ) + ρ ^ s) ≤ C * (b + ρ ^ s) := by
      have hsum : 1 / (X.card:ℝ) + ρ ^ s ≤ b + ρ ^ s := by linarith
      nlinarith [hC0]
    linarith
  have hnn₁ : 0 ≤ ∑ J ∈ P.powersetCard s, Mmom X₁ (∏ p ∈ J, p) :=
    Finset.sum_nonneg fun J _ => Mmom_nonneg _ _
  have hnn₂ : 0 ≤ ∑ J ∈ P.powersetCard s, Mmom X₂ (∏ p ∈ J, p) :=
    Finset.sum_nonneg fun J _ => Mmom_nonneg _ _
  have hnnX : 0 ≤ ∑ J ∈ P.powersetCard s, Mmom X (∏ p ∈ J, p) :=
    Finset.sum_nonneg fun J _ => Mmom_nonneg _ _
  have hA0 : 0 ≤ a + ρ ^ s := by positivity
  have hB0 : 0 ≤ b + ρ ^ s := by positivity
  have hprodle : (∑ J ∈ P.powersetCard s, Mmom X₁ (∏ p ∈ J, p))
        * (∑ J ∈ P.powersetCard s, Mmom X₂ (∏ p ∈ J, p))
        * (∑ J ∈ P.powersetCard s, Mmom X (∏ p ∈ J, p))
      ≤ (2 * C * (a + ρ ^ s)) * (2 * C * (a + ρ ^ s)) * (C * (b + ρ ^ s)) := by
    have h12 : (∑ J ∈ P.powersetCard s, Mmom X₁ (∏ p ∈ J, p))
        * (∑ J ∈ P.powersetCard s, Mmom X₂ (∏ p ∈ J, p))
        ≤ (2 * C * (a + ρ ^ s)) * (2 * C * (a + ρ ^ s)) :=
      mul_le_mul hm₁ hm₂ hnn₂ (by positivity)
    exact mul_le_mul h12 hmX hnnX (by positivity)
  have hcube : ((∑ J ∈ P.powersetCard s, Mmom X₁ (∏ p ∈ J, p))
        * (∑ J ∈ P.powersetCard s, Mmom X₂ (∏ p ∈ J, p))
        * (∑ J ∈ P.powersetCard s, Mmom X (∏ p ∈ J, p))) ^ ((1:ℝ)/3)
      ≤ 2 * C * ((a + ρ ^ s) ^ ((2:ℝ)/3) * (b + ρ ^ s) ^ ((1:ℝ)/3)) := by
    refine le_trans (Real.rpow_le_rpow (mul_nonneg (mul_nonneg hnn₁ hnn₂) hnnX)
      hprodle (by norm_num)) ?_
    exact cube_root_mul hC0 hA0 hB0
  calc ∑ J ∈ P.powersetCard s, (((∏ p ∈ J, p : ℕ)):ℝ) ^ ((2:ℝ)/3)
        * (Mmom X₁ (∏ p ∈ J, p) * Mmom X₂ (∏ p ∈ J, p) * Mmom X (∏ p ∈ J, p)) ^ ((1:ℝ)/3)
      ≤ ∑ J ∈ P.powersetCard s, w ^ s
          * (Mmom X₁ (∏ p ∈ J, p) * Mmom X₂ (∏ p ∈ J, p) * Mmom X (∏ p ∈ J, p)) ^ ((1:ℝ)/3) :=
        Finset.sum_le_sum hstep1
    _ = w ^ s * ∑ J ∈ P.powersetCard s,
          (Mmom X₁ (∏ p ∈ J, p) * Mmom X₂ (∏ p ∈ J, p) * Mmom X (∏ p ∈ J, p)) ^ ((1:ℝ)/3) := by
        rw [Finset.mul_sum]
    _ ≤ w ^ s * (2 * C * ((a + ρ ^ s) ^ ((2:ℝ)/3) * (b + ρ ^ s) ^ ((1:ℝ)/3))) :=
        mul_le_mul_of_nonneg_left (le_trans hholder hcube) (by positivity)
    _ = C * (2 * w ^ s * ((a + ρ ^ s) ^ ((2:ℝ)/3) * (b + ρ ^ s) ^ ((1:ℝ)/3))) := by ring


/-! ### The finite selection criterion -/

theorem rpow_npow_comm {x : ℝ} (hx : 0 ≤ x) (c : ℝ) (s : ℕ) : (x ^ s) ^ c = (x ^ c) ^ s := by
  rw [← Real.rpow_natCast x s, ← Real.rpow_mul hx, ← Real.rpow_natCast (x ^ c) s,
    ← Real.rpow_mul hx, mul_comm]

theorem one_div_card_le {X : Finset ℕ} {k : ℕ}
    (h : (2:ℝ) ^ ((k:ℝ)/2 - 1) ≤ X.card) : 1 / (X.card:ℝ) ≤ 2 * (2:ℝ) ^ (-(k:ℝ)/2) := by
  have hpos : (0:ℝ) < (2:ℝ) ^ ((k:ℝ)/2 - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have h1 : 1 / (X.card:ℝ) ≤ 1 / (2:ℝ) ^ ((k:ℝ)/2 - 1) := one_div_le_one_div_of_le hpos h
  have h2 : (1:ℝ) / (2:ℝ)^((k:ℝ)/2 - 1) = 2 * (2:ℝ)^(-(k:ℝ)/2) := by
    have hA : (1:ℝ) / (2:ℝ)^((k:ℝ)/2 - 1) = (2:ℝ)^(-((k:ℝ)/2 - 1)) := by
      rw [Real.rpow_neg (by norm_num), one_div]
    rw [hA, show -((k:ℝ)/2 - 1) = 1 + (-(k:ℝ)/2) by ring, Real.rpow_add (by norm_num),
      Real.rpow_one]
  linarith

theorem one_div_card_le' {X : Finset ℕ} {k : ℕ}
    (h : (2:ℝ) ^ (k:ℝ) ≤ X.card) : 1 / (X.card:ℝ) ≤ (2:ℝ) ^ (-(k:ℝ)) := by
  have hpos : (0:ℝ) < (2:ℝ) ^ (k:ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h1 : 1 / (X.card:ℝ) ≤ 1 / (2:ℝ) ^ (k:ℝ) := one_div_le_one_div_of_le hpos h
  have h2 : (2:ℝ)^(-(k:ℝ)) = 1/(2:ℝ)^(k:ℝ) := by rw [Real.rpow_neg (by norm_num), one_div]
  linarith

/-- **A finite selection criterion.** -/
theorem finite_selection {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {U : ℝ} (hU0 : 0 ≤ U) (hPU : ∀ p ∈ P, (p:ℝ) ≤ U)
    {X₁ X₂ X : Finset ℕ} (hX₁ : X₁.Nonempty) (hX₂ : X₂.Nonempty) (hX : X.Nonempty)
    {k : ℕ}
    (hX₁card : (2:ℝ) ^ ((k:ℝ)/2 - 1) ≤ X₁.card)
    (hX₂card : (2:ℝ) ^ ((k:ℝ)/2 - 1) ≤ X₂.card)
    (hXcard : (2:ℝ) ^ (k:ℝ) ≤ X.card)
    {R t : ℕ} (hR : R ≤ P.card) (ht1 : 1 ≤ t) (htN : t ≤ P.card)
    (hcol₁ : ∀ x ∈ X₁, ∀ y ∈ X₁, x ≠ y →
      (P.filter (fun p : ℕ => (p:ℤ) ∣ (x:ℤ) - (y:ℤ))).card ≤ R)
    (hcol₂ : ∀ x ∈ X₂, ∀ y ∈ X₂, x ≠ y →
      (P.filter (fun p : ℕ => (p:ℤ) ∣ (x:ℤ) - (y:ℤ))).card ≤ R)
    (hcolX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      (P.filter (fun p : ℕ => (p:ℤ) ∣ (x:ℤ) - (y:ℤ))).card ≤ R)
    (hnum : (2:ℝ) ^ (-(2*(k:ℝ))/3) * (1 + U ^ ((2:ℝ)/3)) ^ t
        + (2:ℝ) ^ (-(k:ℝ)/3) * (1 + U ^ ((2:ℝ)/3) * ((R:ℝ)/P.card) ^ ((1:ℝ)/3)) ^ t
        + (2:ℝ) ^ (-(k:ℝ)/3) * (1 + U ^ ((2:ℝ)/3) * ((R:ℝ)/P.card) ^ ((2:ℝ)/3)) ^ t
        + (1 + U ^ ((2:ℝ)/3) * ((R:ℝ)/P.card)) ^ t - 1 < 1/2) :
    ∃ I ∈ P.powersetCard t, ∑ d ∈ (∏ p ∈ I, p).divisors.filter (fun d => 1 < d),
      (d:ℝ) ^ ((2:ℝ)/3) * (Mmom X₁ d * Mmom X₂ d * Mmom X d) ^ ((1:ℝ)/3) < 1 := by
  classical
  have hN : 0 < P.card := lt_of_lt_of_le ht1 htN
  set N := P.card with hNdef
  set g : ℕ → ℝ := fun d => (d:ℝ) ^ ((2:ℝ)/3)
    * (Mmom X₁ d * Mmom X₂ d * Mmom X d) ^ ((1:ℝ)/3) with hg
  set ρ : ℝ := (R:ℝ)/N with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  set w : ℝ := U ^ ((2:ℝ)/3) with hwdef
  have hw0 : 0 ≤ w := Real.rpow_nonneg hU0 _
  set r1 : ℝ := ρ ^ ((1:ℝ)/3) with hr1
  set r2 : ℝ := ρ ^ ((2:ℝ)/3) with hr2
  set a : ℝ := (2:ℝ) ^ (-(k:ℝ)/2) with hadef
  set b : ℝ := (2:ℝ) ^ (-(k:ℝ)) with hbdef
  have ha0 : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have hb0 : 0 ≤ b := Real.rpow_nonneg (by norm_num) _
  set c1 : ℝ := (2:ℝ) ^ (-(2*(k:ℝ))/3) with hc1
  set c2 : ℝ := (2:ℝ) ^ (-(k:ℝ)/3) with hc2
  have hc10 : 0 ≤ c1 := Real.rpow_nonneg (by norm_num) _
  have hc20 : 0 ≤ c2 := Real.rpow_nonneg (by norm_num) _
  have ha23 : a ^ ((2:ℝ)/3) = c2 := by
    rw [hadef, hc2, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    ring_nf
  have hb13 : b ^ ((1:ℝ)/3) = c2 := by
    rw [hbdef, hc2, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    ring_nf
  have hc1eq : c2 * c2 = c1 := by
    rw [hc1, hc2, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    ring_nf
  set D : ℕ → ℝ := fun s => 2 * (c1 * w ^ s + c2 * (w * r1) ^ s + c2 * (w * r2) ^ s
    + (w * ρ) ^ s) with hD
  have hkey : ∀ s : ℕ, ∑ J ∈ P.powersetCard s, g (∏ p ∈ J, p) ≤ (N.choose s : ℝ) * D s := by
    intro s
    have hmain := moment_prod_sum_bound hX₁ hX₂ hX hU0 hPU ha0 hb0
      (one_div_card_le hX₁card) (one_div_card_le hX₂card) (one_div_card_le' hXcard)
      hR hN hcol₁ hcol₂ hcolX (s := s)
    refine le_trans hmain ?_
    have hprod : (a + ρ ^ s) ^ ((2:ℝ)/3) * (b + ρ ^ s) ^ ((1:ℝ)/3)
        ≤ c1 + c2 * r1 ^ s + r2 ^ s * c2 + ρ ^ s := by
      have h := two_thirds_prod_le (x := a) (y := b) (r := ρ ^ s) ha0 hb0 (by positivity)
      rw [ha23, hb13] at h
      have e1 : (ρ ^ s) ^ ((1:ℝ)/3) = r1 ^ s := by rw [hr1, rpow_npow_comm hρ0]
      have e2 : (ρ ^ s) ^ ((2:ℝ)/3) = r2 ^ s := by rw [hr2, rpow_npow_comm hρ0]
      rw [e1, e2, hc1eq] at h
      exact h
    have hws : (0:ℝ) ≤ 2 * w ^ s := by positivity
    have hstep : 2 * w ^ s * ((a + ρ ^ s) ^ ((2:ℝ)/3) * (b + ρ ^ s) ^ ((1:ℝ)/3)) ≤ D s := by
      refine le_trans (mul_le_mul_of_nonneg_left hprod hws) (le_of_eq ?_)
      simp only [hD, mul_pow]
      ring
    exact mul_le_mul_of_nonneg_left hstep (by positivity)
  have hcardpos : 0 < N.choose t := Nat.choose_pos htN
  have htotal : ∑ I ∈ P.powersetCard t,
        (∑ d ∈ (∏ p ∈ I, p).divisors.filter (fun d => 1 < d), g d)
      ≤ (N.choose t : ℝ) * ∑ s ∈ Finset.Icc 1 t, (t.choose s : ℝ) * D s := by
    have hIeq : ∀ I ∈ P.powersetCard t,
        (∑ d ∈ (∏ p ∈ I, p).divisors.filter (fun d => 1 < d), g d)
          = ∑ s ∈ Finset.Icc 1 t, ∑ J ∈ I.powersetCard s, g (∏ p ∈ J, p) := by
      intro I hI'
      obtain ⟨hIP, hIc⟩ := Finset.mem_powersetCard.mp hI'
      have hx := sum_divisors_prod_primes_filter (I := I) (fun p hp => hP p (hIP hp)) g
      rw [hIc] at hx
      exact hx
    rw [Finset.sum_congr rfl hIeq, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro s hs'
    have hst : s ≤ t := (Finset.mem_Icc.mp hs').2
    rw [sum_nested hst (fun J => g (∏ p ∈ J, p))]
    have hnn : (0:ℝ) ≤ ((N - s).choose (t - s) : ℝ) := by positivity
    refine le_trans (mul_le_mul_of_nonneg_left (hkey s) hnn) (le_of_eq ?_)
    have hid : (N.choose t) * (t.choose s) = (N.choose s) * ((N - s).choose (t - s)) :=
      Nat.choose_mul hst
    have heq : ((N - s).choose (t - s) : ℝ) * (N.choose s : ℝ)
        = (N.choose t : ℝ) * (t.choose s : ℝ) := by
      have hcast := congrArg (fun n : ℕ => (n : ℝ)) hid
      push_cast at hcast
      linarith
    linear_combination (D s) * heq
  have hexpand : ∑ s ∈ Finset.Icc 1 t, (t.choose s : ℝ) * D s
      = 2 * (c1 * ((1+w)^t - 1) + c2 * ((1+w*r1)^t - 1) + c2 * ((1+w*r2)^t - 1)
        + ((1+w*ρ)^t - 1)) := by
    have hterm : ∀ s ∈ Finset.Icc 1 t, (t.choose s : ℝ) * D s
        = 2 * (c1 * ((t.choose s:ℝ) * w^s) + c2 * ((t.choose s:ℝ) * (w*r1)^s)
          + c2 * ((t.choose s:ℝ) * (w*r2)^s) + ((t.choose s:ℝ) * (w*ρ)^s)) := by
      intro s _
      simp only [hD]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_Icc_choose_pow, sum_Icc_choose_pow, sum_Icc_choose_pow, sum_Icc_choose_pow]
  have hlt : ∑ s ∈ Finset.Icc 1 t, (t.choose s : ℝ) * D s < 1 := by
    rw [hexpand]
    linarith [hnum, hc10, hc20]
  by_contra hcon
  push_neg at hcon
  have hge : ((P.powersetCard t).card : ℝ)
      ≤ ∑ I ∈ P.powersetCard t, (∑ d ∈ (∏ p ∈ I, p).divisors.filter (fun d => 1 < d), g d) := by
    calc ((P.powersetCard t).card : ℝ) = ∑ _I ∈ P.powersetCard t, (1:ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := Finset.sum_le_sum hcon
  rw [Finset.card_powersetCard] at hge
  have hpos : (0:ℝ) < (N.choose t : ℝ) := by exact_mod_cast hcardpos
  nlinarith [htotal, hlt, hge, hpos]

/-! ## The numerical threshold

For all large `k` the four terms occurring in the finite selection criterion are small,
uniformly for `0 ≤ ρ ≤ 32 k⁻⁵`.
-/

section Numerical

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The package of numerical bounds valid for all large `k`. -/
def NumP (k : ℕ) : Prop :=
  K1P k ∧ 84 ≤ k ∧ 100 ≤ Real.log (Real.log k) ∧
    (Real.log k) ^ ((2:ℝ)/3) * 10 ^ 6 ≤ Real.log k

theorem exp_hundred_large : (10:ℝ)^(18:ℕ) ≤ Real.exp 100 := by
  have h1 : Real.exp 100 = (Real.exp 1) ^ (100:ℕ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h2 : (2:ℝ) ^ (100:ℕ) ≤ (Real.exp 1) ^ (100:ℕ) :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 100
  have h3 : (10:ℝ)^(18:ℕ) ≤ (2:ℝ)^(100:ℕ) := by norm_num
  linarith [h1 ▸ h2]

theorem cube_root_big {u : ℝ} (hu : (10:ℝ)^(18:ℕ) ≤ u) : u ^ ((2:ℝ)/3) * 10 ^ 6 ≤ u := by
  have hu0 : (0:ℝ) < u := lt_of_lt_of_le (by norm_num) hu
  have h1 : ((10:ℝ)^(18:ℕ)) ^ ((1:ℝ)/3) ≤ u ^ ((1:ℝ)/3) :=
    Real.rpow_le_rpow (by norm_num) hu (by norm_num)
  have h2 : ((10:ℝ)^(18:ℕ)) ^ ((1:ℝ)/3) = 10 ^ 6 := by
    rw [← Real.rpow_natCast (10:ℝ) 18, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h2] at h1
  have h3 : u ^ ((2:ℝ)/3) * u ^ ((1:ℝ)/3) = u := by
    rw [← Real.rpow_add hu0]
    norm_num
  calc u ^ ((2:ℝ)/3) * 10 ^ 6 ≤ u ^ ((2:ℝ)/3) * u ^ ((1:ℝ)/3) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hu0.le _)
    _ = u := h3

theorem exists_NumP : ∃ K : ℕ, 3 ≤ K ∧ ∀ k : ℕ, K ≤ k → NumP k := by
  obtain ⟨K₁, hK₁3, hK₁⟩ := exists_K1
  refine ⟨max (max K₁ 84) ⌈Real.exp (Real.exp 100)⌉₊,
    le_trans hK₁3 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro k hk
  have hk1 : K₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk84 : 84 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hkexp : Real.exp (Real.exp 100) ≤ (k:ℝ) := by
    have h1 : ⌈Real.exp (Real.exp 100)⌉₊ ≤ k := le_trans (le_max_right _ _) hk
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hu : Real.exp 100 ≤ Real.log k := by
    have h := Real.log_le_log (Real.exp_pos _) hkexp
    rwa [Real.log_exp] at h
  have hu0 : (0:ℝ) < Real.log k := lt_of_lt_of_le (Real.exp_pos _) hu
  have hloglog : 100 ≤ Real.log (Real.log k) := by
    have h := Real.log_le_log (Real.exp_pos 100) hu
    rwa [Real.log_exp] at h
  exact ⟨hK₁ k hk1, hk84, hloglog, cube_root_big (le_trans exp_hundred_large hu)⟩

theorem exp_neg_four_lam : Real.exp (-(4*lam)) = 1/16 := by
  have h : Real.log ((1:ℝ)/16) = -(4 * Real.log 2) := by
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one,
      show (16:ℝ) = 2^(4:ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  rw [lam, ← h, Real.exp_log (by norm_num)]

theorem two_rpow_eq_exp (x : ℝ) : (2:ℝ) ^ x = Real.exp (lam * x) := by
  rw [Real.rpow_def_of_pos (by norm_num), lam]

/-- If `1 + w X` is at most `exp c`, then its `t`-th power is at most `exp A`. -/
theorem term_bound {w X c A : ℝ} {t : ℕ} (hw : 0 < w) (hX : 0 < X)
    (hlog : Real.log w + Real.log X + lam ≤ c) (hc1 : 1 ≤ c)
    (hA : (t:ℝ) * c ≤ A) :
    (1 + w * X) ^ t ≤ Real.exp A := by
  have hexpc : Real.exp 1 ≤ Real.exp c := Real.exp_le_exp.mpr hc1
  have he2 : (2:ℝ) ≤ Real.exp c := le_trans (by linarith [Real.exp_one_gt_d9]) hexpc
  have hwX : w * X ≤ Real.exp c / 2 := by
    have hlogwX : Real.log (w * X) = Real.log w + Real.log X := Real.log_mul hw.ne' hX.ne'
    have h1 : w * X = Real.exp (Real.log (w * X)) := (Real.exp_log (by positivity)).symm
    rw [h1, hlogwX]
    have h2 : Real.exp c / 2 = Real.exp (c - lam) := by
      rw [Real.exp_sub, lam, Real.exp_log (by norm_num)]
    rw [h2]
    exact Real.exp_le_exp.mpr (by linarith)
  have hstep : 1 + w * X ≤ Real.exp c := by linarith
  calc (1 + w * X) ^ t ≤ (Real.exp c) ^ t := pow_le_pow_left₀ (by positivity) hstep t
    _ = Real.exp ((t:ℝ) * c) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp A := Real.exp_le_exp.mpr hA

/-- **Bounds for the four numerical terms.** -/
theorem numeric_terms {k : ℕ} (hK : NumP k) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 32 / (k:ℝ)^5) :
    (2:ℝ) ^ (-(2*(k:ℝ))/3) * (1 + (4*(Qp k:ℝ)) ^ ((2:ℝ)/3)) ^ (tp k)
      + (2:ℝ) ^ (-(k:ℝ)/3) * (1 + (4*(Qp k:ℝ)) ^ ((2:ℝ)/3) * ρ ^ ((1:ℝ)/3)) ^ (tp k)
      + (2:ℝ) ^ (-(k:ℝ)/3) * (1 + (4*(Qp k:ℝ)) ^ ((2:ℝ)/3) * ρ ^ ((2:ℝ)/3)) ^ (tp k)
      + (1 + (4*(Qp k:ℝ)) ^ ((2:ℝ)/3) * ρ) ^ (tp k) - 1 < 1/2 := by
  obtain ⟨hK1, hk84, hloglog, hcube⟩ := hK
  obtain ⟨hu3, h800, -, -, hQlow, hQhigh, hlog8u, hlogden, hap1, hap2, -, -, ht1, htk⟩ := hK1
  have hlam1 := lam_lt_one
  have hlam0 := lam_pos
  set u := Real.log k with hu
  have hu0 : (0:ℝ) < u := by linarith
  have hlogu0 : (0:ℝ) ≤ Real.log u := Real.log_nonneg (by linarith)
  have hu100 : (100:ℝ) ≤ Real.log u := hloglog
  have hubig : (1000:ℝ) ≤ u := by
    have hexp : Real.exp 100 ≤ u := by
      have h := Real.exp_le_exp.mpr hloglog
      rwa [Real.exp_log hu0] at h
    have h1 : (1000:ℝ) ≤ Real.exp 100 := by
      have h2 : Real.exp 100 = (Real.exp 1) ^ (100:ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      have h3 : (2:ℝ) ^ (100:ℕ) ≤ (Real.exp 1) ^ (100:ℕ) :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 100
      have h4 : (1000:ℝ) ≤ (2:ℝ)^(100:ℕ) := by norm_num
      linarith [h2 ▸ h3]
    linarith
  have hu23 : u ^ ((2:ℝ)/3) ≤ u / 10^6 := by linarith [hcube]
  have hlu : Real.log u ≤ u / 10^5 := by
    have h1 : Real.log (u ^ ((2:ℝ)/3)) ≤ u ^ ((2:ℝ)/3) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 _)
    rw [Real.log_rpow hu0] at h1
    linarith [h1, hu23]
  have hk3 : 3 ≤ k := by omega
  have hkR : (0:ℝ) < (k:ℝ) := by positivity
  have hk84R : (84:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk84
  have hQ0 : (0:ℝ) < (Qp k : ℝ) := by exact_mod_cast Qp_pos k
  have hU0 : (0:ℝ) < 4 * (Qp k : ℝ) := by linarith
  set W : ℝ := (4 * (Qp k:ℝ)) ^ ((2:ℝ)/3) with hWdef
  have hW0 : 0 < W := Real.rpow_pos_of_pos hU0 _
  have hlogW : Real.log W = (2/3) * Real.log (4 * (Qp k:ℝ)) := by
    rw [hWdef, Real.log_rpow hU0]
  have hlog4Q : Real.log (4 * (Qp k:ℝ)) ≤ 3 + 6*u + Real.log u := by
    have h1 : 4 * (Qp k:ℝ) ≤ 8 * (k:ℝ)^6 * u := by linarith
    have h2 : Real.log (4 * (Qp k:ℝ)) ≤ Real.log (8 * (k:ℝ)^6 * u) := Real.log_le_log hU0 h1
    have h3 : Real.log (8 * (k:ℝ)^6 * u) = Real.log 8 + 6*u + Real.log u := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, ← hu]
      push_cast
      ring
    have h4 : Real.log 8 ≤ 3 := log_three_lt_log_eight
    linarith [h3 ▸ h2]
  have hlogW' : Real.log W ≤ 2 + 4*u + (2/3)*Real.log u := by
    rw [hlogW]; linarith
  set t := tp k with htdef
  have htnn : (0:ℝ) ≤ (t:ℝ) := by positivity
  have hden : (0:ℝ) < 7*u + 3*Real.log u := by linarith
  have hapeq : ap k = lam / (7*u + 3*Real.log u) := rfl
  have ht : (t:ℝ) ≤ lam * k / (7*u + 3*Real.log u) := by
    have h1 : (t:ℝ) ≤ ap k * k := tp_le_ap_mul hk3
    rw [hapeq] at h1
    calc (t:ℝ) ≤ lam / (7*u + 3*Real.log u) * k := h1
      _ = lam * k / (7*u + 3*Real.log u) := by ring
  have ht7 : (t:ℝ) ≤ lam * k / (7*u) := by
    have h1 : lam * (k:ℝ) / (7*u + 3*Real.log u) ≤ lam * k / (7*u) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith
  -- the powers of `32 / k^5`
  have hpow0 : (0:ℝ) < 32 / (k:ℝ)^5 := by positivity
  set Y1 : ℝ := (32 / (k:ℝ)^5) ^ ((1:ℝ)/3) with hY1def
  set Y2 : ℝ := (32 / (k:ℝ)^5) ^ ((2:ℝ)/3) with hY2def
  have hY10 : 0 < Y1 := Real.rpow_pos_of_pos hpow0 _
  have hY20 : 0 < Y2 := Real.rpow_pos_of_pos hpow0 _
  have hlog32 : Real.log (32 / (k:ℝ)^5) = 5*lam - 5*u := by
    have e1 : Real.log (32 / (k:ℝ)^5) = Real.log 32 - Real.log ((k:ℝ)^5) :=
      Real.log_div (by norm_num) (by positivity)
    have e2 : Real.log (32:ℝ) = 5 * lam := by
      rw [show (32:ℝ) = 2^(5:ℕ) by norm_num, Real.log_pow, lam]
      push_cast; ring
    have e3 : Real.log ((k:ℝ)^5) = 5 * u := by
      rw [Real.log_pow, ← hu]
      push_cast; ring
    rw [e1, e2, e3]
  have hlogY1 : Real.log Y1 = (1/3) * (5*lam - 5*u) := by
    rw [hY1def, Real.log_rpow hpow0, hlog32]
  have hlogY2 : Real.log Y2 = (2/3) * (5*lam - 5*u) := by
    rw [hY2def, Real.log_rpow hpow0, hlog32]
  -- Term 1
  have hT1 : (2:ℝ) ^ (-(2*(k:ℝ))/3) * (1 + W) ^ t ≤ 1/16 := by
    have hpow : (1 + W) ^ t ≤ Real.exp (13*lam*(k:ℝ)/21) := by
      have hrw : (1:ℝ) + W = 1 + W * 1 := by ring
      rw [hrw]
      refine term_bound (c := 13*u/3) hW0 one_pos ?_ ?_ ?_
      · rw [Real.log_one]
        linarith
      · linarith
      · have h := mul_le_mul_of_nonneg_right ht7 (by positivity : (0:ℝ) ≤ 13*u/3)
        calc (t:ℝ) * (13*u/3) ≤ lam * (k:ℝ) / (7*u) * (13*u/3) := h
          _ = 13*lam*(k:ℝ)/21 := by field_simp; ring
    calc (2:ℝ) ^ (-(2*(k:ℝ))/3) * (1 + W) ^ t
        = Real.exp (lam * (-(2*(k:ℝ))/3)) * (1 + W) ^ t := by rw [two_rpow_eq_exp]
      _ ≤ Real.exp (lam * (-(2*(k:ℝ))/3)) * Real.exp (13*lam*(k:ℝ)/21) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp (lam * (-(2*(k:ℝ))/3) + 13*lam*(k:ℝ)/21) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(4*lam)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = 1/16 := exp_neg_four_lam
  -- Term 2
  have hT2 : (2:ℝ) ^ (-(k:ℝ)/3) * (1 + W * ρ ^ ((1:ℝ)/3)) ^ t ≤ 1/16 := by
    have hmono : (1 + W * ρ ^ ((1:ℝ)/3)) ^ t ≤ (1 + W * Y1) ^ t := by
      refine pow_le_pow_left₀ (by positivity) ?_ t
      have h1 : ρ ^ ((1:ℝ)/3) ≤ Y1 := Real.rpow_le_rpow hρ0 hρ (by norm_num)
      linarith [mul_le_mul_of_nonneg_left h1 hW0.le]
    have hpow : (1 + W * Y1) ^ t ≤ Real.exp (lam * (k:ℝ)/3 - 4*lam) := by
      refine term_bound (c := 5 + (7/3)*u + (2/3)*Real.log u) hW0 hY10 ?_ ?_ ?_
      · rw [hlogY1]; linarith
      · linarith
      · have hc2den : 5 + (7/3)*u + (2/3)*Real.log u
            ≤ (7*u + 3*Real.log u)/3 - (1/6)*Real.log u := by linarith
        have hS : (0:ℝ) ≤ lam * (k:ℝ) / (7*u + 3*Real.log u) := by positivity
        have h1 : (t:ℝ) * (5 + (7/3)*u + (2/3)*Real.log u)
            ≤ (lam * (k:ℝ) / (7*u + 3*Real.log u))
              * ((7*u + 3*Real.log u)/3 - (1/6)*Real.log u) :=
          mul_le_mul ht hc2den (by linarith) hS
        have h2 : (lam * (k:ℝ) / (7*u + 3*Real.log u))
              * ((7*u + 3*Real.log u)/3 - (1/6)*Real.log u)
            = lam * (k:ℝ)/3 - lam * (k:ℝ) * Real.log u / (6*(7*u + 3*Real.log u)) := by
          field_simp
        have h3 : 4*lam ≤ lam * (k:ℝ) * Real.log u / (6*(7*u + 3*Real.log u)) := by
          rw [le_div_iff₀ (by positivity)]
          have hLu : Real.log u ≤ u := by linarith
          have hstep1 : 4*lam * (6*(7*u + 3*Real.log u)) ≤ lam * (240*u) := by
            nlinarith [mul_le_mul_of_nonneg_left hLu hlam0.le]
          have hB : 240*u ≤ (k:ℝ) * Real.log u := by
            have hmul : 800*u^2 * 100 ≤ (k:ℝ) * Real.log u :=
              mul_le_mul h800 hu100 (by norm_num) (by positivity)
            nlinarith [hmul]
          have hstep2 : lam * (240*u) ≤ lam * ((k:ℝ) * Real.log u) :=
            mul_le_mul_of_nonneg_left hB hlam0.le
          nlinarith [hstep1, hstep2]
        linarith
    calc (2:ℝ) ^ (-(k:ℝ)/3) * (1 + W * ρ ^ ((1:ℝ)/3)) ^ t
        = Real.exp (lam * (-(k:ℝ)/3)) * (1 + W * ρ ^ ((1:ℝ)/3)) ^ t := by rw [two_rpow_eq_exp]
      _ ≤ Real.exp (lam * (-(k:ℝ)/3)) * Real.exp (lam * (k:ℝ)/3 - 4*lam) :=
          mul_le_mul_of_nonneg_left (le_trans hmono hpow) (Real.exp_pos _).le
      _ = Real.exp (lam * (-(k:ℝ)/3) + (lam * (k:ℝ)/3 - 4*lam)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(4*lam)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1/16 := exp_neg_four_lam
  -- Term 3
  have hT3 : (2:ℝ) ^ (-(k:ℝ)/3) * (1 + W * ρ ^ ((2:ℝ)/3)) ^ t ≤ 1/16 := by
    have hmono : (1 + W * ρ ^ ((2:ℝ)/3)) ^ t ≤ (1 + W * Y2) ^ t := by
      refine pow_le_pow_left₀ (by positivity) ?_ t
      have h1 : ρ ^ ((2:ℝ)/3) ≤ Y2 := Real.rpow_le_rpow hρ0 hρ (by norm_num)
      linarith [mul_le_mul_of_nonneg_left h1 hW0.le]
    have hpow : (1 + W * Y2) ^ t ≤ Real.exp (2*lam*(k:ℝ)/7) := by
      refine term_bound (c := 2*u) hW0 hY20 ?_ ?_ ?_
      · rw [hlogY2]; linarith
      · linarith
      · have h := mul_le_mul_of_nonneg_right ht7 (by positivity : (0:ℝ) ≤ 2*u)
        calc (t:ℝ) * (2*u) ≤ lam * (k:ℝ) / (7*u) * (2*u) := h
          _ = 2*lam*(k:ℝ)/7 := by field_simp
    calc (2:ℝ) ^ (-(k:ℝ)/3) * (1 + W * ρ ^ ((2:ℝ)/3)) ^ t
        = Real.exp (lam * (-(k:ℝ)/3)) * (1 + W * ρ ^ ((2:ℝ)/3)) ^ t := by rw [two_rpow_eq_exp]
      _ ≤ Real.exp (lam * (-(k:ℝ)/3)) * Real.exp (2*lam*(k:ℝ)/7) :=
          mul_le_mul_of_nonneg_left (le_trans hmono hpow) (Real.exp_pos _).le
      _ = Real.exp (lam * (-(k:ℝ)/3) + 2*lam*(k:ℝ)/7) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(4*lam)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = 1/16 := exp_neg_four_lam
  -- Term 4
  have hT4 : (1 + W * ρ) ^ t ≤ 17/16 := by
    have hWle : W ≤ Real.exp 2 * (k:ℝ)^4 * u ^ ((2:ℝ)/3) := by
      have h1 : W ≤ Real.exp (2 + 4*u + (2/3)*Real.log u) := by
        have h := Real.exp_le_exp.mpr hlogW'
        rwa [Real.exp_log hW0] at h
      have h2 : Real.exp (2 + 4*u + (2/3)*Real.log u)
          = Real.exp 2 * (k:ℝ)^4 * u ^ ((2:ℝ)/3) := by
        rw [Real.exp_add, Real.exp_add]
        congr 1
        · congr 1
          rw [hu, show (4:ℝ)*Real.log (k:ℝ) = ((4:ℕ):ℝ)*Real.log (k:ℝ) by push_cast; ring,
            Real.exp_nat_mul, Real.exp_log hkR]
        · rw [Real.rpow_def_of_pos hu0]
          ring_nf
      linarith [h2 ▸ h1]
    have hsmall : (t:ℝ) * (W * ρ) ≤ 1/100 := by
      have hWρ : W * ρ ≤ (Real.exp 2 * (k:ℝ)^4 * u ^ ((2:ℝ)/3)) * (32 / (k:ℝ)^5) := by
        have h1 : W * ρ ≤ W * (32 / (k:ℝ)^5) := mul_le_mul_of_nonneg_left hρ hW0.le
        have h2 : W * (32 / (k:ℝ)^5) ≤ (Real.exp 2 * (k:ℝ)^4 * u ^ ((2:ℝ)/3)) * (32 / (k:ℝ)^5) :=
          mul_le_mul_of_nonneg_right hWle (by positivity)
        linarith
      have htk7 : (t:ℝ) ≤ (k:ℝ) / (7*u) := by
        have h1 : lam * (k:ℝ) / (7*u) ≤ (k:ℝ) / (7*u) := by
          apply div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith
        linarith
      have he2 : Real.exp 2 ≤ 8 := by
        have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      have hfinal : ((k:ℝ) / (7*u)) * ((Real.exp 2 * (k:ℝ)^4 * u ^ ((2:ℝ)/3)) * (32 / (k:ℝ)^5))
          ≤ 1/100 := by
        have hid : ((k:ℝ) / (7*u)) * ((Real.exp 2 * (k:ℝ)^4 * u ^ ((2:ℝ)/3)) * (32 / (k:ℝ)^5))
            = (32 * Real.exp 2 / 7) * (u ^ ((2:ℝ)/3) / u) := by
          field_simp
        rw [hid]
        have h1 : u ^ ((2:ℝ)/3) / u ≤ 1 / 10^6 := by
          rw [div_le_div_iff₀ hu0 (by norm_num)]
          nlinarith [hu23]
        have h2 : (0:ℝ) ≤ 32 * Real.exp 2 / 7 := by positivity
        nlinarith [h1, h2, he2]
      calc (t:ℝ) * (W * ρ)
          ≤ ((k:ℝ) / (7*u)) * ((Real.exp 2 * (k:ℝ)^4 * u ^ ((2:ℝ)/3)) * (32 / (k:ℝ)^5)) := by
            apply mul_le_mul htk7 hWρ (by positivity) (by positivity)
        _ ≤ 1/100 := hfinal
    have hexp : (1 + W * ρ) ^ t ≤ Real.exp ((t:ℝ) * (W * ρ)) := by
      calc (1 + W * ρ) ^ t ≤ (Real.exp (W * ρ)) ^ t := by
            refine pow_le_pow_left₀ (by positivity) ?_ t
            linarith [Real.add_one_le_exp (W * ρ)]
        _ = Real.exp ((t:ℝ) * (W * ρ)) := by rw [← Real.exp_nat_mul]
    have hup : Real.exp ((t:ℝ) * (W * ρ)) ≤ 17/16 := by
      have h1 : Real.exp ((t:ℝ) * (W * ρ)) ≤ Real.exp (1/100) := Real.exp_le_exp.mpr hsmall
      have h2 : Real.exp (-(1/100:ℝ)) * Real.exp (1/100 : ℝ) = 1 := by
        rw [← Real.exp_add]; norm_num
      have h3 : (99/100 : ℝ) ≤ Real.exp (-(1/100:ℝ)) := by
        linarith [Real.add_one_le_exp (-(1/100:ℝ))]
      have h4 : (0:ℝ) < Real.exp (1/100 : ℝ) := Real.exp_pos _
      nlinarith [h1, h2, h3, h4]
    linarith [hexp, hup]
  linarith [hT1, hT2, hT3, hT4]

end Numerical

/-! ## Selection of the modulus

The analytic core: for all large `k`, every odd squarefree `V` with `ω(V) = k` and prime
factors at most `4Q(k)` admits a modulus `A`, a product of `t(k)` primes from
`(Q(k), 4Q(k)]`, such that every residue class modulo `A` is represented as
`z₀ + 2z₁ + 4z₂ + 8z₃` with divisors `zᵢ` of `V`.
-/

/-- **Available primes**: the interval `(Q(k), 4Q(k)]` contains many primes. -/
theorem exists_K2 : ∃ K₂ : ℕ, 3 ≤ K₂ ∧ ∀ k : ℕ, K₂ ≤ k →
    (k : ℝ) ^ 6 / 8 ≤ (((Finset.Ioc (Qp k) (4 * Qp k)).filter Nat.Prime).card : ℝ) := by
  obtain ⟨q₀, hq₀2, hq₀⟩ := exists_q0
  obtain ⟨K₁, hK₁3, hK₁⟩ := exists_K1
  refine ⟨max K₁ q₀, le_trans hK₁3 (le_max_left _ _), ?_⟩
  intro k hk
  have hk1 : K₁ ≤ k := le_trans (le_max_left _ _) hk
  have hkq : q₀ ≤ k := le_trans (le_max_right _ _) hk
  obtain ⟨hu3, -, -, -, hQlow, -, hvi, -⟩ := hK₁ k hk1
  set u := Real.log k with hu
  have hk3 : 3 ≤ k := le_trans hK₁3 hk1
  have hkR3 : (3:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk3
  have hk0 : (0:ℝ) < (k:ℝ) := by linarith
  have hk6 : (k:ℝ) ≤ (k:ℝ) ^ 6 := by
    have h1 : (1:ℝ) ≤ (k:ℝ) := by linarith
    have h5 : (1:ℝ) ≤ (k:ℝ) ^ 5 := one_le_pow₀ h1
    have hrw : (k:ℝ) ^ 6 = (k:ℝ) ^ 5 * (k:ℝ) := by ring
    rw [hrw]
    calc (k:ℝ) = 1 * (k:ℝ) := by ring
      _ ≤ (k:ℝ) ^ 5 * (k:ℝ) := mul_le_mul_of_nonneg_right h5 (le_of_lt hk0)
  have hQk : (k:ℝ) ≤ (Qp k : ℝ) := by
    have h1 : (k:ℝ) ^ 6 * 1 ≤ (k:ℝ) ^ 6 * u :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hQq₀ : q₀ ≤ Qp k := by
    have h1 : (q₀ : ℝ) ≤ (k:ℝ) := by exact_mod_cast hkq
    have : (q₀ : ℝ) ≤ (Qp k : ℝ) := le_trans h1 hQk
    exact_mod_cast this
  have hcount := hq₀ (Qp k) hQq₀
  have hQ1 : (1:ℝ) ≤ (Qp k : ℝ) := by
    have := Qp_pos k
    exact_mod_cast this
  have hlogpos : 0 < Real.log (4 * (Qp k : ℝ)) := by
    refine Real.log_pos ?_
    linarith
  refine le_trans ?_ hcount
  rw [div_le_div_iff₀ (by norm_num) hlogpos]
  calc (k:ℝ) ^ 6 * Real.log (4 * (Qp k : ℝ)) ≤ (k:ℝ) ^ 6 * (8 * u) := by
        apply mul_le_mul_of_nonneg_left hvi (by positivity)
    _ = 8 * ((k:ℝ) ^ 6 * u) := by ring
    _ ≤ 8 * (Qp k : ℝ) := by linarith
    _ = (Qp k : ℝ) * 8 := by ring

/-- The primes in `(Q(k), 4Q(k)]` that neither divide `V` nor equal `pstar`. -/
theorem available_primes {k : ℕ}
    (hK2 : (k:ℝ)^6/8 ≤ (((Finset.Ioc (Qp k) (4 * Qp k)).filter Nat.Prime).card : ℝ))
    (h16 : 16 * ((k:ℝ) + 1) ≤ (k:ℝ)^6)
    {V : ℕ} (hV0 : V ≠ 0) (hVcard : V.primeFactors.card = k) (pstar : ℕ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ Qp k < p ∧ p ≤ 4 * Qp k ∧ ¬ (p ∣ V) ∧ p ≠ pstar) ∧
      (k:ℝ)^6/16 ≤ (P.card : ℝ) := by
  classical
  set S := (Finset.Ioc (Qp k) (4 * Qp k)).filter Nat.Prime with hS
  set P := S.filter (fun p => ¬ (p ∣ V) ∧ p ≠ pstar) with hP
  have hPS : P ⊆ S := Finset.filter_subset _ _
  have hsub : S \ P ⊆ insert pstar V.primeFactors := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    obtain ⟨hpS, hpP⟩ := hp
    have hpprime : p.Prime := (Finset.mem_filter.mp hpS).2
    rw [hP, Finset.mem_filter] at hpP
    push_neg at hpP
    have hcon := hpP hpS
    rw [Finset.mem_insert]
    by_cases hdvd : p ∣ V
    · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hpprime, hdvd, hV0⟩)
    · exact Or.inl (hcon hdvd)
  have hcard1 : (S \ P).card ≤ k + 1 := by
    calc (S \ P).card ≤ (insert pstar V.primeFactors).card := Finset.card_le_card hsub
      _ ≤ V.primeFactors.card + 1 := Finset.card_insert_le _ _
      _ = k + 1 := by rw [hVcard]
  have hcard2 : S.card = P.card + (S \ P).card := by
    rw [add_comm]
    exact (Finset.card_sdiff_add_card_eq_card hPS).symm
  have hcard3 : (S.card : ℝ) ≤ (P.card : ℝ) + ((k:ℝ) + 1) := by
    have h1 : (S.card : ℝ) = (P.card : ℝ) + ((S \ P).card : ℝ) := by exact_mod_cast hcard2
    have h2 : (((S \ P).card : ℕ) : ℝ) ≤ (k:ℝ) + 1 := by exact_mod_cast hcard1
    linarith
  refine ⟨P, ?_, ?_⟩
  · intro p hp
    have hpS := hPS hp
    have h1 := Finset.mem_filter.mp hpS
    have h2 := (Finset.mem_filter.mp hp).2
    have h3 := Finset.mem_Ioc.mp h1.1
    exact ⟨h1.2, h3.1, h3.2, h2.1, h2.2⟩
  · linarith

/-- **Selection of the modulus.** -/
theorem exists_K4 : ∃ K₄ : ℕ, 3 ≤ K₄ ∧ ∀ k : ℕ, K₄ ≤ k → ∀ pstar : ℕ, pstar.Prime → Odd pstar →
    ∀ V : ℕ, 0 < V → Odd V → Squarefree V → V.primeFactors.card = k →
      (∀ p ∈ V.primeFactors, p ≤ 4 * Qp k) →
      ∃ A : ℕ, 1 < A ∧ Odd A ∧ Squarefree A ∧ Nat.Coprime A V ∧ ¬ (pstar ∣ A) ∧
        A.primeFactors.card = tp k ∧
        (∀ p ∈ A.primeFactors, Qp k < p ∧ p ≤ 4 * Qp k) ∧
        ∀ c : ℕ, c < A → ∃ z₀ ∈ V.divisors, ∃ z₁ ∈ V.divisors, ∃ z₂ ∈ V.divisors,
          ∃ z₃ ∈ V.divisors, (z₀ + 2 * z₁ + 4 * z₂ + 8 * z₃) % A = c % A := by
  classical
  obtain ⟨K₂, hK₂3, hK₂⟩ := exists_K2
  obtain ⟨KN, hKN3, hKN⟩ := exists_NumP
  refine ⟨max K₂ KN, le_trans hK₂3 (le_max_left _ _), ?_⟩
  intro k hk pstar hpstarP hpstarOdd V hV0 hVodd hVsq hVcard hVle
  have hK2k := hK₂ k (le_trans (le_max_left _ _) hk)
  have hNum : NumP k := hKN k (le_trans (le_max_right _ _) hk)
  have hK1 := hNum.1
  have hk84 := hNum.2.1
  obtain ⟨hu3, h800, h16, h32, hQlow, hQhigh, -, -, -, -, -, -, ht1, htk⟩ := hK1
  have hkR : (0:ℝ) < (k:ℝ) := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hk84R : (84:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk84
  have hQ4 : 4 ≤ Qp k := by
    have h1 : (4:ℝ) ≤ (Qp k : ℝ) := by nlinarith
    exact_mod_cast h1
  -- the available primes
  obtain ⟨P, hPprop, hPcard⟩ := available_primes hK2k h16 hV0.ne' hVcard pstar
  have hNpos : (0:ℝ) < (P.card : ℝ) := by nlinarith
  have hkN : k ≤ P.card := by
    have h1 : (k:ℝ) ≤ (P.card : ℝ) := by nlinarith
    exact_mod_cast h1
  have hRN : 2 * k ≤ P.card := by
    have h1 : ((2*k : ℕ) : ℝ) ≤ (P.card : ℝ) := by push_cast; nlinarith
    exact_mod_cast h1
  have htN : tp k ≤ P.card := le_trans htk hkN
  have hρ0 : (0:ℝ) ≤ ((2*k : ℕ) : ℝ) / (P.card : ℝ) := by positivity
  have hρle : ((2*k : ℕ) : ℝ) / (P.card : ℝ) ≤ 32 / (k:ℝ)^5 := by
    rw [div_le_div_iff₀ hNpos (by positivity)]
    push_cast
    nlinarith [hPcard]
  -- splitting the prime factors
  obtain ⟨V₁, V₂, hV₁0, hV₂0, hV12, hcop, hV₁card, hV₂card⟩ := factor_split hVsq hVcard
  have hV₁dvd : V₁ ∣ V := ⟨V₂, hV12.symm⟩
  have hV₂dvd : V₂ ∣ V := ⟨V₁, by rw [← hV12]; ring⟩
  have hsq₁ : Squarefree V₁ := hVsq.squarefree_of_dvd hV₁dvd
  have hsq₂ : Squarefree V₂ := hVsq.squarefree_of_dvd hV₂dvd
  have hX₁ne : (V₁.divisors).Nonempty := ⟨1, Nat.one_mem_divisors.mpr hV₁0.ne'⟩
  have hX₂ne : (V₂.divisors).Nonempty := ⟨1, Nat.one_mem_divisors.mpr hV₂0.ne'⟩
  have hXne : (V.divisors).Nonempty := ⟨1, Nat.one_mem_divisors.mpr hV0.ne'⟩
  have hcard₁ : (V₁.divisors).card = 2 ^ (k/2) := by
    rw [card_divisors_squarefree hV₁0.ne' hsq₁, hV₁card]
  have hcard₂ : (V₂.divisors).card = 2 ^ (k - k/2) := by
    rw [card_divisors_squarefree hV₂0.ne' hsq₂, hV₂card]
  have hcardV : (V.divisors).card = 2 ^ k := by
    rw [card_divisors_squarefree hV0.ne' hVsq, hVcard]
  have hpow : ∀ m : ℕ, ((2:ℝ))^((m:ℕ):ℝ) = ((2^m : ℕ) : ℝ) := by
    intro m; rw [Real.rpow_natCast]; push_cast; ring
  have hX₁bound : (2:ℝ) ^ ((k:ℝ)/2 - 1) ≤ ((V₁.divisors).card : ℝ) := by
    rw [hcard₁, ← hpow (k/2)]
    refine (Real.rpow_le_rpow_left_iff (by norm_num)).mpr ?_
    have h1 : (k:ℝ) ≤ 2 * ((k/2 : ℕ) : ℝ) + 1 := by
      have h2 : k ≤ 2 * (k/2) + 1 := by omega
      exact_mod_cast h2
    linarith
  have hX₂bound : (2:ℝ) ^ ((k:ℝ)/2 - 1) ≤ ((V₂.divisors).card : ℝ) := by
    rw [hcard₂, ← hpow (k - k/2)]
    refine (Real.rpow_le_rpow_left_iff (by norm_num)).mpr ?_
    have h1 : (k:ℝ) ≤ 2 * ((k - k/2 : ℕ) : ℝ) := by
      have h2 : k ≤ 2 * (k - k/2) := by omega
      exact_mod_cast h2
    linarith
  have hXbound : (2:ℝ) ^ (k:ℝ) ≤ ((V.divisors).card : ℝ) := by
    rw [hcardV, ← hpow k]
  -- the collision hypotheses
  have hPprime : ∀ p ∈ P, p.Prime ∧ Qp k < p := fun p hp => ⟨(hPprop p hp).1, (hPprop p hp).2.1⟩
  have hcolV : ∀ x ∈ V.divisors, ∀ y ∈ V.divisors, x ≠ y →
      (P.filter (fun p : ℕ => (p:ℤ) ∣ (x:ℤ) - (y:ℤ))).card ≤ 2 * k :=
    fun x hx y hy hxy => prime_divisors_of_diff hVsq hVcard hVle hQ4 hx hy hxy hPprime
  have hsub₁ : V₁.divisors ⊆ V.divisors := Nat.divisors_subset_of_dvd hV0.ne' hV₁dvd
  have hsub₂ : V₂.divisors ⊆ V.divisors := Nat.divisors_subset_of_dvd hV0.ne' hV₂dvd
  have hcol₁ : ∀ x ∈ V₁.divisors, ∀ y ∈ V₁.divisors, x ≠ y →
      (P.filter (fun p : ℕ => (p:ℤ) ∣ (x:ℤ) - (y:ℤ))).card ≤ 2 * k :=
    fun x hx y hy hxy => hcolV x (hsub₁ hx) y (hsub₁ hy) hxy
  have hcol₂ : ∀ x ∈ V₂.divisors, ∀ y ∈ V₂.divisors, x ≠ y →
      (P.filter (fun p : ℕ => (p:ℤ) ∣ (x:ℤ) - (y:ℤ))).card ≤ 2 * k :=
    fun x hx y hy hxy => hcolV x (hsub₂ hx) y (hsub₂ hy) hxy
  -- the numerical hypothesis
  have hnum := numeric_terms hNum hρ0 hρle
  -- the selection
  obtain ⟨I, hI, hSI⟩ := finite_selection (P := P) (fun p hp => (hPprop p hp).1)
    (U := 4 * (Qp k : ℝ)) (by positivity)
    (fun p hp => by
      have h1 : p ≤ 4 * Qp k := (hPprop p hp).2.2.1
      have h2 : ((p : ℕ) : ℝ) ≤ ((4 * Qp k : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith)
    hX₁ne hX₂ne hXne hX₁bound hX₂bound hXbound (R := 2 * k) (t := tp k) hRN ht1 htN
    hcol₁ hcol₂ hcolV hnum
  obtain ⟨hIP, hIcard⟩ := Finset.mem_powersetCard.mp hI
  have hIprime : ∀ p ∈ I, p.Prime := fun p hp => (hPprop p (hIP hp)).1
  set A := ∏ p ∈ I, p with hAdef
  have hApos : 0 < A := Finset.prod_pos (fun p hp => (hIprime p hp).pos)
  have hApf : A.primeFactors = I := Nat.primeFactors_prod hIprime
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  have hA1 : 1 < A := by
    obtain ⟨p, hp⟩ := hIne
    have h2 : 2 ≤ p := (hIprime p hp).two_le
    have hdvd : p ∣ A := Finset.dvd_prod_of_mem _ hp
    have := Nat.le_of_dvd hApos hdvd
    omega
  have hAsq : Squarefree A := squarefree_prod_primes hIprime
  have hAodd : Odd A := by
    rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
    intro hdvd
    obtain ⟨p, hp, hpd⟩ := Prime.exists_mem_finset_dvd Nat.prime_two.prime hdvd
    have hpe : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hIprime p hp)).mp hpd
    have hQp : Qp k < p := (hPprop p (hIP hp)).2.1
    omega
  have hAcop : Nat.Coprime A V := by
    refine Nat.Coprime.prod_left (fun p hp => ?_)
    exact (Nat.Prime.coprime_iff_not_dvd (hIprime p hp)).mpr (hPprop p (hIP hp)).2.2.2.1
  have hAstar : ¬ (pstar ∣ A) := by
    intro hdvd
    obtain ⟨p, hp, hpd⟩ := Prime.exists_mem_finset_dvd hpstarP.prime hdvd
    have hpe : pstar = p := (Nat.prime_dvd_prime_iff_eq hpstarP (hIprime p hp)).mp hpd
    exact (hPprop p (hIP hp)).2.2.2.2 hpe.symm
  refine ⟨A, hA1, hAodd, hAsq, hAcop, hAstar, by rw [hApf, hIcard], ?_, ?_⟩
  · intro p hp
    rw [hApf] at hp
    exact ⟨(hPprop p (hIP hp)).2.1, (hPprop p (hIP hp)).2.2.1⟩
  · intro c hc
    have hS : ∑ d ∈ A.divisors.filter (fun d => 1 < d),
        (d:ℝ) ^ ((2:ℝ)/3) * (Mmom V₁.divisors d * Mmom V₂.divisors d
          * Mmom (V₁ * V₂).divisors d) ^ ((1:ℝ)/3) < 1 := by
      rw [hV12]
      exact hSI
    have hcov := coverage hV₁0 hV₂0 hcop hA1 hAodd hS c
    rw [hV12] at hcov
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hcov
    rw [Finset.mem_filter] at hz
    obtain ⟨hzmem, hzeq⟩ := hz
    simp only [Finset.mem_product] at hzmem
    exact ⟨z.1, hzmem.1, z.2.1, hzmem.2.1, z.2.2.1, hzmem.2.2.1, z.2.2.2, hzmem.2.2.2, hzeq⟩

/-! ## Divisor representations

`Rep n H` says that every `m < n` is a sum of at most `H` distinct positive divisors
of `n`, together with the basic tools used to build integers with this property.
-/

/-- `Rep n H` means `n ≥ 1` and every natural number `m < n` is the sum of a set of
at most `H` distinct positive divisors of `n`. -/
def Rep (n H : ℕ) : Prop :=
  1 ≤ n ∧ ∀ m < n, ∃ F ⊆ n.divisors, F.card ≤ H ∧ ∑ d ∈ F, d = m

theorem Rep.mono {n H H' : ℕ} (h : Rep n H) (hH : H ≤ H') : Rep n H' :=
  ⟨h.1, fun m hm => by
    obtain ⟨F, hF, hcard, hsum⟩ := h.2 m hm
    exact ⟨F, hF, hcard.trans hH, hsum⟩⟩

/-- Every `1 ≤ m ≤ n` is a sum of at most `T` distinct divisors of `n`, for real `T ≥ H`, `T ≥ 1`. -/
theorem Rep.all_le {n H : ℕ} (h : Rep n H) {T : ℝ} (hT : (H : ℝ) ≤ T) (hT1 : 1 ≤ T)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ∃ F ⊆ n.divisors, (F.card : ℝ) ≤ T ∧ ∑ d ∈ F, d = m := by
  rcases lt_or_eq_of_le hmn with hlt | heq
  · obtain ⟨F, hF, hcard, hsum⟩ := h.2 m hlt
    exact ⟨F, hF, le_trans (by exact_mod_cast hcard) hT, hsum⟩
  · refine ⟨{n}, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_singleton] at hx
      subst hx
      exact Nat.mem_divisors_self _ (by have := h.1; omega)
    · simpa using hT1
    · simpa using heq.symm

/-- Modular lifting. -/
theorem Rep.lift {A B H L : ℕ} (hA : 2 ≤ A) (hRep : Rep B H)
    (hF : ∀ c < A, ∃ F ⊆ B.divisors, F.card ≤ L ∧ (∑ d ∈ F, d) ≤ B ∧
      (∑ d ∈ F, d) % A = c % A ∧ ∀ d ∈ F, ¬ A ∣ d) :
    Rep (A * B) (H + L) := by
  have hB : 1 ≤ B := hRep.1
  refine ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), fun m hm => ?_⟩
  by_cases hmB : m < B
  · obtain ⟨F, hF, hcard, hsum⟩ := hRep.2 m hmB
    refine ⟨F, ?_, by omega, hsum⟩
    intro x hx
    have := Nat.mem_divisors.mp (hF hx)
    exact Nat.mem_divisors.mpr ⟨this.1.trans (Dvd.intro_left A rfl), by positivity⟩
  · push_neg at hmB
    obtain ⟨F, hF, hcardF, hsumB, hsumc, hnd⟩ := hF (m % A) (Nat.mod_lt _ (by omega))
    set s := ∑ d ∈ F, d with hs
    have hsm : s % A = m % A := by rw [hsumc, Nat.mod_mod_of_dvd]; exact dvd_rfl
    have hsle : s ≤ m := le_trans hsumB hmB
    have hdvd : A ∣ m - s := (Nat.modEq_iff_dvd' hsle).mp hsm
    obtain ⟨u, hu⟩ := hdvd
    have hub : u < B := by
      by_contra hcon
      push_neg at hcon
      have : A * B ≤ A * u := Nat.mul_le_mul_left _ hcon
      omega
    obtain ⟨G, hG, hcardG, hsumG⟩ := hRep.2 u hub
    have hinj : Set.InjOn (fun e => A * e) G := fun x _ y _ h => by
      simpa [Nat.mul_left_cancel_iff (show 0 < A by omega)] using h
    have hdisj : Disjoint F (G.image (fun e => A * e)) := by
      rw [Finset.disjoint_right]
      intro x hx hxF
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
      exact hnd _ hxF (Dvd.intro e rfl)
    refine ⟨F ∪ G.image (fun e => A * e), ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · have := Nat.mem_divisors.mp (hF hx)
        exact Nat.mem_divisors.mpr ⟨this.1.trans (Dvd.intro_left A rfl), by positivity⟩
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        have := Nat.mem_divisors.mp (hG he)
        exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left A this.1, by positivity⟩
    · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]
      omega
    · rw [Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.mul_sum, hsumG, ← hs]
      omega

/-- Binary representations. -/
theorem rep_two_pow (E : ℕ) : Rep (2 ^ E) E := by
  induction E with
  | zero => exact ⟨le_refl 1, fun m hm => ⟨∅, by simp, by simp, by simpa using (by omega : (0:ℕ) = m)⟩⟩
  | succ E ih =>
    refine ⟨Nat.one_le_two_pow, fun m hm => ?_⟩
    by_cases hlt : m < 2 ^ E
    · obtain ⟨F, hF, hcard, hsum⟩ := ih.2 m hlt
      refine ⟨F, ?_, by omega, hsum⟩
      intro x hx
      have := hF hx
      rw [Nat.mem_divisors] at this ⊢
      exact ⟨this.1.trans (pow_dvd_pow 2 (Nat.le_succ E)), by positivity⟩
    · have hm' : m - 2 ^ E < 2 ^ E := by
        have : (2:ℕ) ^ (E + 1) = 2 ^ E + 2 ^ E := by ring
        omega
      obtain ⟨F, hF, hcard, hsum⟩ := ih.2 _ hm'
      have hnot : 2 ^ E ∉ F := by
        intro hmem
        have : 2 ^ E ≤ ∑ d ∈ F, d := Finset.single_le_sum (f := fun d => d) (by simp) hmem
        omega
      refine ⟨insert (2 ^ E) F, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Nat.mem_divisors.mpr ⟨pow_dvd_pow 2 (Nat.le_succ E), by positivity⟩
        · have := hF hx
          rw [Nat.mem_divisors] at this ⊢
          exact ⟨this.1.trans (pow_dvd_pow 2 (Nat.le_succ E)), by positivity⟩
      · rw [Finset.card_insert_of_notMem hnot]; omega
      · rw [Finset.sum_insert hnot, hsum]; omega

/-- Adjoining a prime. -/
theorem Rep.adjoin_prime {B H E p : ℕ} (hRep : Rep B H) (h2 : 2 ^ E ∣ B)
    (hp : p.Prime) (hodd : Odd p) (hpE : p < 2 ^ E) : Rep (p * B) (H + E) := by
  have hB : 1 ≤ B := hRep.1
  have h2EB : 2 ^ E ≤ B := Nat.le_of_dvd (by omega) h2
  refine Rep.lift (A := p) hp.two_le hRep ?_
  intro c hc
  obtain ⟨F, hF, hcard, hsum⟩ := (rep_two_pow E).2 c (lt_trans hc hpE)
  have hsub : ∀ d ∈ F, d ∣ 2 ^ E := fun d hd => (Nat.mem_divisors.mp (hF hd)).1
  refine ⟨F, ?_, hcard, ?_, ?_, ?_⟩
  · intro x hx
    exact Nat.mem_divisors.mpr ⟨(hsub x hx).trans h2, by omega⟩
  · omega
  · rw [hsum]
  · intro d hd hdvd
    have : p ∣ 2 ^ E := hdvd.trans (hsub d hd)
    have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow this
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    rw [this] at hodd
    exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr dvd_rfl)) hodd

/-- The initial representation bound. -/
theorem rep_seed {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ Odd p) {E : ℕ}
    (hlt : ∀ p ∈ P, p < 2 ^ E) :
    Rep (2 ^ E * ∏ p ∈ P, p) ((P.card + 1) * E) := by
  classical
  revert hP hlt
  induction P using Finset.induction with
  | empty => intro _ _; simpa using rep_two_pow E
  | insert p P hp ih =>
    intro hP hlt
    have hstep := ih (fun q hq => hP q (Finset.mem_insert_of_mem hq))
      (fun q hq => hlt q (Finset.mem_insert_of_mem hq))
    have hpdata := hP p (Finset.mem_insert_self p P)
    have hdvd : (2:ℕ) ^ E ∣ 2 ^ E * ∏ q ∈ P, q := Dvd.intro _ rfl
    have hres := Rep.adjoin_prime hstep hdvd hpdata.1 hpdata.2
      (hlt p (Finset.mem_insert_self p P))
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp]
    have heq : p * (2 ^ E * ∏ q ∈ P, q) = 2 ^ E * (p * ∏ q ∈ P, q) := by ring
    rw [heq] at hres
    exact hres.mono (le_of_eq (by ring))

/-- Distinct powers of two times odd numbers are distinct. -/
theorem two_pow_mul_odd_ne {i j a b : ℕ} (hij : i < j) (ha : Odd a) :
    2 ^ i * a ≠ 2 ^ j * b := by
  intro h
  have hj : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by rw [← pow_add]; congr 1; omega
  rw [hj, mul_assoc] at h
  have h2 : a = 2 ^ (j - i) * b := Nat.eq_of_mul_eq_mul_left (by positivity) h
  have : (2:ℕ) ∣ a := by
    rw [h2]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) b
  rw [Nat.odd_iff] at ha
  omega

/-- Four residues give one extension. -/
theorem Rep.four_lift {V E H A : ℕ} (hV : 0 < V) (hVodd : Odd V) (hE : 4 ≤ E)
    (hRep : Rep (2 ^ E * V) H) (hA : 1 < A) (hAodd : Odd A) (hcop : Nat.Coprime A V)
    (hres : ∀ c < A, ∃ z₀ ∈ V.divisors, ∃ z₁ ∈ V.divisors, ∃ z₂ ∈ V.divisors, ∃ z₃ ∈ V.divisors,
      (z₀ + 2 * z₁ + 4 * z₂ + 8 * z₃) % A = c % A) :
    Rep (2 ^ E * V * A) (H + 4) := by
  have key : Rep (A * (2 ^ E * V)) (H + 4) := by
    refine Rep.lift hA hRep ?_
    intro c hc
    obtain ⟨z₀, hz₀, z₁, hz₁, z₂, hz₂, z₃, hz₃, hcong⟩ := hres c hc
    have hdvd : ∀ z ∈ V.divisors, z ∣ V := fun z hz => (Nat.mem_divisors.mp hz).1
    have hodd : ∀ z ∈ V.divisors, Odd z := fun z hz => hVodd.of_dvd_nat (hdvd z hz)
    have hle : ∀ z ∈ V.divisors, z ≤ V := fun z hz => Nat.le_of_dvd hV (hdvd z hz)
    have h01 : z₀ ≠ 2 * z₁ := by
      simpa using two_pow_mul_odd_ne (i := 0) (j := 1) (b := z₁) (by norm_num) (hodd _ hz₀)
    have h02 : z₀ ≠ 4 * z₂ := by
      have := two_pow_mul_odd_ne (i := 0) (j := 2) (b := z₂) (by norm_num) (hodd _ hz₀)
      norm_num at this; exact this
    have h03 : z₀ ≠ 8 * z₃ := by
      have := two_pow_mul_odd_ne (i := 0) (j := 3) (b := z₃) (by norm_num) (hodd _ hz₀)
      norm_num at this; exact this
    have h12 : 2 * z₁ ≠ 4 * z₂ := by
      have := two_pow_mul_odd_ne (i := 1) (j := 2) (b := z₂) (by norm_num) (hodd _ hz₁)
      norm_num at this; exact this
    have h13 : 2 * z₁ ≠ 8 * z₃ := by
      have := two_pow_mul_odd_ne (i := 1) (j := 3) (b := z₃) (by norm_num) (hodd _ hz₁)
      norm_num at this; exact this
    have h23 : 4 * z₂ ≠ 8 * z₃ := by
      have := two_pow_mul_odd_ne (i := 2) (j := 3) (b := z₃) (by norm_num) (hodd _ hz₂)
      norm_num at this; exact this
    have hcard : ({z₀, 2 * z₁, 4 * z₂, 8 * z₃} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23])]
      simp
    have hsum : ∑ d ∈ ({z₀, 2 * z₁, 4 * z₂, 8 * z₃} : Finset ℕ), d
        = z₀ + 2 * z₁ + 4 * z₂ + 8 * z₃ := by
      rw [Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_insert (by simp [h23])]
      simp [add_assoc]
    have h16 : (16 : ℕ) ≤ 2 ^ E := by
      calc (16:ℕ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hE
    refine ⟨{z₀, 2 * z₁, 4 * z₂, 8 * z₃}, ?_, by omega, ?_, ?_, ?_⟩
    · intro x hx
      have hVpos : 0 < 2 ^ E * V := by positivity
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
      have hd2 : (2:ℕ) ∣ 2 ^ E := dvd_pow_self 2 (by omega)
      have hd4 : (4:ℕ) ∣ 2 ^ E := by
        rw [show (4:ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 (by omega)
      have hd8 : (8:ℕ) ∣ 2 ^ E := by
        rw [show (8:ℕ) = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 (by omega)
      rcases hx with rfl | rfl | rfl | rfl
      · exact (hdvd _ hz₀).trans (Dvd.intro_left _ rfl)
      · exact mul_dvd_mul hd2 (hdvd _ hz₁)
      · exact mul_dvd_mul hd4 (hdvd _ hz₂)
      · exact mul_dvd_mul hd8 (hdvd _ hz₃)
    · rw [hsum]
      have := hle _ hz₀; have := hle _ hz₁; have := hle _ hz₂; have := hle _ hz₃
      have : 16 * V ≤ 2 ^ E * V := Nat.mul_le_mul_right V h16
      omega
    · rw [hsum]; exact hcong
    · intro d hd hAdvd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      have hA2 : Nat.Coprime A 2 := Nat.coprime_two_right.mpr hAodd
      have hcopd : Nat.Coprime A d := by
        rcases hd with rfl | rfl | rfl | rfl
        · exact hcop.coprime_dvd_right (hdvd _ hz₀)
        · exact Nat.Coprime.mul_right hA2 (hcop.coprime_dvd_right (hdvd _ hz₁))
        · exact Nat.Coprime.mul_right (by simpa using hA2.pow_right 2)
            (hcop.coprime_dvd_right (hdvd _ hz₂))
        · exact Nat.Coprime.mul_right (by
            have : (8:ℕ) = 2 ^ 3 := by norm_num
            rw [this]; exact hA2.pow_right 3) (hcop.coprime_dvd_right (hdvd _ hz₃))
      have := Nat.Coprime.eq_one_of_dvd hcopd hAdvd
      omega
  have heq : A * (2 ^ E * V) = 2 ^ E * V * A := by ring
  rwa [heq] at key

/-! ## The recursive construction

Starting from a seed `2^E V₀` we repeatedly multiply by a modulus supplied by
`exists_K4`, obtaining integers `B_j` with `Rep (B_j) (H₀ + 4j)` whose sizes grow at
most quadratically.  The first `B_j` beyond a given `x` then satisfies the uniform
representation bound.
-/

/-! ### Products of distinct positive integers -/

/-- A product of `k` distinct positive integers is at least `k!`. -/
theorem factorial_le_prod {S : Finset ℕ} (hpos : ∀ p ∈ S, 1 ≤ p) :
    Nat.factorial S.card ≤ ∏ p ∈ S, p := by
  classical
  induction hn : S.card generalizing S with
  | zero =>
    rw [Finset.card_eq_zero] at hn
    subst hn
    simp
  | succ n ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set m := S.max' hne with hm
    have hmS : m ∈ S := S.max'_mem hne
    have hsub : S ⊆ Finset.Icc 1 m := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨hpos x hx, S.le_max' x hx⟩
    have hcard : S.card ≤ m := by
      have := Finset.card_le_card hsub
      simpa [Nat.card_Icc] using this
    have herase : (S.erase m).card = n := by
      rw [Finset.card_erase_of_mem hmS, hn]
      omega
    have hih : Nat.factorial n ≤ ∏ p ∈ S.erase m, p :=
      ih (fun p hp => hpos p (Finset.mem_of_mem_erase hp)) herase
    have hprod : ∏ p ∈ S, p = m * ∏ p ∈ S.erase m, p :=
      (Finset.mul_prod_erase S _ hmS).symm
    rw [hprod, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) hih

/-! ### The selection step -/

/-- The property of `A` produced by `exists_K4` for the integer `V`. -/
def SelSpec (pstar V A : ℕ) : Prop :=
  1 < A ∧ Odd A ∧ Squarefree A ∧ Nat.Coprime A V ∧ ¬ (pstar ∣ A) ∧
    A.primeFactors.card = tp V.primeFactors.card ∧
    (∀ p ∈ A.primeFactors, Qp V.primeFactors.card < p ∧ p ≤ 4 * Qp V.primeFactors.card) ∧
    ∀ c : ℕ, c < A → ∃ z₀ ∈ V.divisors, ∃ z₁ ∈ V.divisors, ∃ z₂ ∈ V.divisors,
      ∃ z₃ ∈ V.divisors, (z₀ + 2 * z₁ + 4 * z₂ + 8 * z₃) % A = c % A

open Classical in
/-- The chosen modulus at one step. -/
noncomputable def stepA (pstar V : ℕ) : ℕ :=
  if h : ∃ A, SelSpec pstar V A then Classical.choose h else 1

theorem stepA_spec {pstar V : ℕ} (h : ∃ A, SelSpec pstar V A) :
    SelSpec pstar V (stepA pstar V) := by
  classical
  rw [stepA, dif_pos h]
  exact Classical.choose_spec h

/-- The sequence of squarefree odd integers. -/
noncomputable def Vseq (pstar V₀ : ℕ) : ℕ → ℕ
  | 0 => V₀
  | (j + 1) => Vseq pstar V₀ j * stepA pstar (Vseq pstar V₀ j)

/-- **The seed.** -/
theorem exists_seed : ∃ k₀ E H₀ : ℕ, 4 ≤ E ∧ 1 ≤ H₀ ∧ 4 * Qp k₀ < 2 ^ E ∧
    (∀ pstar : ℕ, pstar.Prime → Odd pstar →
      ∃ V₀ : ℕ, 0 < V₀ ∧ Odd V₀ ∧ Squarefree V₀ ∧ V₀.primeFactors.card = k₀ ∧
        ¬ (pstar ∣ V₀) ∧ (∀ p ∈ V₀.primeFactors, Qp k₀ < p ∧ p ≤ 4 * Qp k₀) ∧
        Rep (2 ^ E * V₀) H₀ ∧ 2 ^ E * V₀ ≤ 2 ^ E * (4 * Qp k₀) ^ k₀) ∧
    (∀ k : ℕ, k₀ ≤ k → ∀ pstar : ℕ, pstar.Prime → Odd pstar →
      ∀ V : ℕ, 0 < V → Odd V → Squarefree V → V.primeFactors.card = k →
        (∀ p ∈ V.primeFactors, p ≤ 4 * Qp k) → ∃ A, SelSpec pstar V A) ∧
    (∀ k : ℕ, k₀ ≤ k → K1P k) := by
  classical
  obtain ⟨K₄, hK₄3, hK₄⟩ := exists_K4
  obtain ⟨K₂, hK₂3, hK₂⟩ := exists_K2
  obtain ⟨K₁, hK₁3, hK₁⟩ := exists_K1
  set k₀ := max (max K₄ K₂) K₁ with hk₀
  have hk₀K₄ : K₄ ≤ k₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk₀K₂ : K₂ ≤ k₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk₀K₁ : K₁ ≤ k₀ := le_max_right _ _
  have hk₀3 : 3 ≤ k₀ := le_trans hK₄3 hk₀K₄
  set E := max 4 (4 * Qp k₀) with hE
  have hE4 : 4 ≤ E := le_max_left _ _
  have hE2 : 4 * Qp k₀ < 2 ^ E := by
    calc 4 * Qp k₀ < 2 ^ (4 * Qp k₀) := Nat.lt_two_pow_self
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  -- there are at least `k₀ + 1` primes in the interval
  have hmany : k₀ + 1 ≤ ((Finset.Ioc (Qp k₀) (4 * Qp k₀)).filter Nat.Prime).card := by
    have h1 := hK₂ k₀ hk₀K₂
    have hk₀R : (3:ℝ) ≤ (k₀:ℝ) := by exact_mod_cast hk₀3
    have h2 : ((k₀:ℝ) + 1) ≤ (k₀:ℝ) ^ 6 / 8 := by
      have h5 : (3:ℝ) ^ 5 ≤ (k₀:ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hk₀R 5
      have hrw : (k₀:ℝ) ^ 6 = (k₀:ℝ) ^ 5 * (k₀:ℝ) := by ring
      rw [hrw]
      nlinarith
    have h3 : ((k₀:ℝ) + 1) ≤ (((Finset.Ioc (Qp k₀) (4 * Qp k₀)).filter Nat.Prime).card : ℝ) :=
      le_trans h2 h1
    exact_mod_cast h3
  have hH₀ : 1 ≤ (k₀ + 1) * E := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))
  refine ⟨k₀, E, (k₀ + 1) * E, hE4, hH₀, hE2, ?_, ?_, fun k hk => hK₁ k (le_trans hk₀K₁ hk)⟩
  · -- the seed itself
    intro pstar hpstar hpodd
    set S := ((Finset.Ioc (Qp k₀) (4 * Qp k₀)).filter Nat.Prime).erase pstar with hS
    have hScard : k₀ ≤ S.card := by
      have hpc := Finset.pred_card_le_card_erase
        (s := (Finset.Ioc (Qp k₀) (4 * Qp k₀)).filter Nat.Prime) (a := pstar)
      rw [hS]
      omega
    obtain ⟨P, hPS, hPcard⟩ := Finset.exists_subset_card_eq hScard
    have hPprime : ∀ p ∈ P, p.Prime := by
      intro p hp
      have := hPS hp
      rw [hS, Finset.mem_erase, Finset.mem_filter] at this
      exact this.2.2
    have hPmem : ∀ p ∈ P, Qp k₀ < p ∧ p ≤ 4 * Qp k₀ := by
      intro p hp
      have := hPS hp
      rw [hS, Finset.mem_erase, Finset.mem_filter, Finset.mem_Ioc] at this
      exact this.2.1
    have hPne : ∀ p ∈ P, p ≠ pstar := by
      intro p hp
      have := hPS hp
      rw [hS, Finset.mem_erase] at this
      exact this.1
    have hQ3 : 3 ≤ Qp k₀ := by
      by_contra hcon
      push_neg at hcon
      have hQ : (Qp k₀ : ℝ) < 3 := by exact_mod_cast hcon
      have : False := by
        have hk₀R : (3:ℝ) ≤ (k₀:ℝ) := by exact_mod_cast hk₀3
        have h1 := hK₂ k₀ hk₀K₂
        have hcard : (((Finset.Ioc (Qp k₀) (4 * Qp k₀)).filter Nat.Prime).card : ℝ)
            ≤ ((4 * Qp k₀ : ℕ) : ℝ) := by
          have hsub : ((Finset.Ioc (Qp k₀) (4 * Qp k₀)).filter Nat.Prime).card ≤ 4 * Qp k₀ := by
            calc ((Finset.Ioc (Qp k₀) (4 * Qp k₀)).filter Nat.Prime).card
                ≤ (Finset.Ioc (Qp k₀) (4 * Qp k₀)).card := Finset.card_filter_le _ _
              _ ≤ 4 * Qp k₀ := by rw [Nat.card_Ioc]; omega
          exact_mod_cast hsub
        have h5 : (3:ℝ) ^ 6 ≤ (k₀:ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hk₀R 6
        push_cast at hcard
        nlinarith
      exact this
    have hodd : ∀ p ∈ P, Odd p := by
      intro p hp
      have hp2 : 2 < p := lt_of_le_of_lt (by omega) (hPmem p hp).1
      exact (hPprime p hp).odd_of_ne_two (by omega)
    refine ⟨∏ p ∈ P, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.prod_pos (fun p hp => (hPprime p hp).pos)
    · rw [Nat.odd_iff, Finset.prod_nat_mod]
      have : ∀ p ∈ P, p % 2 = 1 := fun p hp => Nat.odd_iff.mp (hodd p hp)
      rw [Finset.prod_congr rfl this]
      simp
    · exact squarefree_prod_primes hPprime
    · rw [Nat.primeFactors_prod hPprime]; exact hPcard
    · intro hdvd
      obtain ⟨p, hp, hpa⟩ := Prime.exists_mem_finset_dvd hpstar.prime hdvd
      have := (Nat.prime_dvd_prime_iff_eq hpstar (hPprime p hp)).mp hpa
      exact hPne p hp this.symm
    · intro p hp
      rw [Nat.primeFactors_prod hPprime] at hp
      exact hPmem p hp
    · refine rep_seed (fun p hp => ⟨hPprime p hp, hodd p hp⟩) ?_ |>.mono ?_
      · intro p hp
        exact lt_of_le_of_lt (hPmem p hp).2 hE2
      · rw [hPcard]
    · have hprodle : ∏ p ∈ P, p ≤ (4 * Qp k₀) ^ k₀ := by
        calc ∏ p ∈ P, p ≤ ∏ _p ∈ P, (4 * Qp k₀) :=
              Finset.prod_le_prod' (fun p hp => (hPmem p hp).2)
          _ = (4 * Qp k₀) ^ k₀ := by rw [Finset.prod_const, hPcard]
      exact Nat.mul_le_mul_left _ hprodle
  · -- the inductive step is available
    intro k hk pstar hpstar hpodd V hV hVodd hVsq hVcard hVprimes
    obtain ⟨A, hA⟩ := hK₄ k (le_trans hk₀K₄ hk) pstar hpstar hpodd V hV hVodd hVsq hVcard hVprimes
    refine ⟨A, ?_⟩
    rw [SelSpec, hVcard]
    exact hA

/-! ### Size bounds for squarefree integers -/

/-- A squarefree integer with `k` prime factors satisfies `log V ≥ k log k / 12`. -/
theorem log_self_lower {V : ℕ} (hsq : Squarefree V) {k : ℕ}
    (hcard : V.primeFactors.card = k) (hu : 3 ≤ Real.log k) :
    (k : ℝ) * Real.log k / 12 ≤ Real.log V := by
  have hk3 : 3 ≤ k := by
    by_contra hcon
    push_neg at hcon
    have hkle : (k:ℝ) ≤ 2 := by
      have : k ≤ 2 := by omega
      exact_mod_cast this
    have hlogle : Real.log k ≤ Real.log 2 := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp [Real.log_nonneg]
      · exact Real.log_le_log (by positivity) hkle
    have h2 : Real.log 2 < 1 := by
      have h := lam_lt_one
      unfold lam at h
      exact h
    linarith
  have hkR : (3:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk3
  -- V is at least k!
  have hfac : Nat.factorial k ≤ V := by
    have h := factorial_le_prod (S := V.primeFactors)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
    rw [hcard, Nat.prod_primeFactors_of_squarefree hsq] at h
    exact h
  -- k! is at least (k/2)^(k/2)
  set h := k / 2 with hh
  have hhk : h ≤ k := by omega
  have hpow : h ^ (k - h) ≤ Nat.factorial k := by
    have := Nat.factorial_mul_pow_sub_le_factorial (n := h) (m := k) hhk
    calc h ^ (k - h) ≤ Nat.factorial h * h ^ (k - h) :=
          Nat.le_mul_of_pos_left _ (Nat.factorial_pos h)
      _ ≤ Nat.factorial k := this
  have hple : h ^ h ≤ h ^ (k - h) := Nat.pow_le_pow_right (by omega) (by omega)
  have hVge : (h : ℝ) ^ h ≤ (V : ℝ) := by
    have : h ^ h ≤ V := le_trans hple (le_trans hpow hfac)
    exact_mod_cast this
  have hh0 : (1:ℝ) ≤ (h:ℝ) := by
    have : 1 ≤ h := by omega
    exact_mod_cast this
  have hlogV : (h:ℝ) * Real.log h ≤ Real.log V := by
    have h1 : Real.log ((h:ℝ) ^ h) ≤ Real.log V :=
      Real.log_le_log (by positivity) hVge
    rwa [Real.log_pow] at h1
  -- and (h : ℝ) ≥ k/3, log h ≥ log k - log 3
  have hhge : (k:ℝ) / 3 ≤ (h:ℝ) := by
    have h3 : k ≤ 3 * h := by omega
    have h4 : (k:ℝ) ≤ 3 * (h:ℝ) := by exact_mod_cast h3
    linarith
  have hlog3 : Real.log 3 ≤ (12:ℝ)/10 := by
    have he : (3:ℝ) ≤ Real.exp (12/10) := by
      have h1 : Real.exp (12/10) = Real.exp 1 * Real.exp (2/10) := by
        rw [← Real.exp_add]; norm_num
      have h2 : (1:ℝ) + 2/10 ≤ Real.exp (2/10) := by
        have := Real.add_one_le_exp (2/10 : ℝ)
        linarith
      have h3 : (2.7182818283:ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      nlinarith [Real.exp_pos (2/10 : ℝ)]
    have := Real.log_le_log (by norm_num : (0:ℝ) < 3) he
    rwa [Real.log_exp] at this
  have hlogh : Real.log k - Real.log 3 ≤ Real.log h := by
    have h1 : Real.log ((k:ℝ)/3) ≤ Real.log h :=
      Real.log_le_log (by positivity) hhge
    rwa [Real.log_div (by positivity) (by norm_num)] at h1
  have hlogh0 : 0 ≤ Real.log h := by
    have : Real.log 1 ≤ Real.log h := Real.log_le_log (by norm_num) hh0
    simpa using this
  have hfinal : (k:ℝ) / 3 * (Real.log k - 12/10) ≤ (h:ℝ) * Real.log h := by
    have h1 : (k:ℝ)/3 * (Real.log k - 12/10) ≤ (k:ℝ)/3 * Real.log h := by
      have : Real.log k - 12/10 ≤ Real.log h := by linarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h2 : (k:ℝ)/3 * Real.log h ≤ (h:ℝ) * Real.log h :=
      mul_le_mul_of_nonneg_right hhge hlogh0
    linarith
  have hlast : (k:ℝ) * Real.log k / 12 ≤ (k:ℝ)/3 * (Real.log k - 12/10) := by
    have hpos : (0:ℝ) ≤ (k:ℝ) := by linarith
    have h1 : (0:ℝ) ≤ 3 * Real.log k - 48/10 := by linarith
    nlinarith [mul_nonneg hpos h1]
  linarith

/-- The invariant maintained along the recursion. -/
def Inv (k₀ pstar V : ℕ) : Prop :=
  0 < V ∧ Odd V ∧ Squarefree V ∧ ¬ pstar ∣ V ∧ k₀ ≤ V.primeFactors.card ∧
    ∀ p ∈ V.primeFactors, p ≤ 4 * Qp V.primeFactors.card

/-- One step of the recursion preserves the invariant and increases the cost by `4`. -/
theorem inv_step {k₀ E H : ℕ} (hE4 : 4 ≤ E) (hk₀3 : 3 ≤ k₀)
    (hstep : ∀ k : ℕ, k₀ ≤ k → ∀ pstar : ℕ, pstar.Prime → Odd pstar →
      ∀ V : ℕ, 0 < V → Odd V → Squarefree V → V.primeFactors.card = k →
        (∀ p ∈ V.primeFactors, p ≤ 4 * Qp k) → ∃ A, SelSpec pstar V A)
    {pstar V : ℕ} (hp : pstar.Prime) (hpodd : Odd pstar) (hInv : Inv k₀ pstar V)
    (hRep : Rep (2 ^ E * V) H) :
    Inv k₀ pstar (V * stepA pstar V) ∧ Rep (2 ^ E * (V * stepA pstar V)) (H + 4) ∧
      (V * stepA pstar V).primeFactors.card
        = V.primeFactors.card + tp V.primeFactors.card ∧
      V * stepA pstar V ≤ V * (4 * Qp V.primeFactors.card) ^ tp V.primeFactors.card ∧
      V < V * stepA pstar V := by
  obtain ⟨hV0, hVodd, hVsq, hVnd, hVcard, hVpf⟩ := hInv
  set k := V.primeFactors.card with hk
  have hkk₀ : k₀ ≤ k := hVcard
  have hk3 : 3 ≤ k := le_trans hk₀3 hkk₀
  have hex := hstep k hkk₀ pstar hp hpodd V hV0 hVodd hVsq rfl hVpf
  obtain ⟨hA1, hAodd, hAsq, hAcop, hAnd, hAcard, hAprimes, hAres⟩ := stepA_spec hex
  set A := stepA pstar V with hA
  have hA0 : 0 < A := by omega
  have hVA0 : 0 < V * A := by positivity
  have hdisj : Disjoint V.primeFactors A.primeFactors :=
    (Nat.Coprime.disjoint_primeFactors (Nat.Coprime.symm hAcop))
  have hpfmul : (V * A).primeFactors = V.primeFactors ∪ A.primeFactors :=
    Nat.primeFactors_mul (by omega) (by omega)
  have hcardmul : (V * A).primeFactors.card = k + tp k := by
    rw [hpfmul, Finset.card_union_of_disjoint hdisj, hAcard, ← hk]
  have hQmono : Qp k ≤ Qp (k + tp k) := Qp_mono hk3 (by omega)
  refine ⟨⟨hVA0, hVodd.mul hAodd, ?_, ?_, ?_, ?_⟩, ?_, hcardmul, ?_, ?_⟩
  · exact (Nat.squarefree_mul_iff).mpr ⟨Nat.Coprime.symm hAcop, hVsq, hAsq⟩
  · intro hdvd
    rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
    · exact hVnd h
    · exact hAnd h
  · rw [hcardmul]; omega
  · intro q hq
    rw [hcardmul]
    rw [hpfmul, Finset.mem_union] at hq
    rcases hq with hq | hq
    · exact le_trans (hVpf q hq) (Nat.mul_le_mul le_rfl hQmono)
    · exact le_trans (hAprimes q hq).2 (Nat.mul_le_mul le_rfl hQmono)
  · have h := Rep.four_lift hV0 hVodd hE4 hRep hA1 hAodd hAcop hAres
    have heq : 2 ^ E * V * A = 2 ^ E * (V * A) := by ring
    rwa [heq] at h
  · have hAle : A ≤ (4 * Qp k) ^ tp k := by
      have h := self_le_pow_of_primeFactors_le (V := A) (M := 4 * Qp k) hAsq
        (fun q hq => (hAprimes q hq).2)
      rwa [hAcard] at h
    exact Nat.mul_le_mul_left V hAle
  · exact (Nat.lt_mul_iff_one_lt_right hV0).mpr hA1

theorem Vseq_succ (pstar V₀ j : ℕ) :
    Vseq pstar V₀ (j + 1) = Vseq pstar V₀ j * stepA pstar (Vseq pstar V₀ j) := rfl

/-- The properties of the recursive sequence `Vseq`. -/
theorem Vseq_props {k₀ E H₀ : ℕ} (hE4 : 4 ≤ E) (hk₀3 : 3 ≤ k₀)
    (hstep : ∀ k : ℕ, k₀ ≤ k → ∀ pstar : ℕ, pstar.Prime → Odd pstar →
      ∀ V : ℕ, 0 < V → Odd V → Squarefree V → V.primeFactors.card = k →
        (∀ p ∈ V.primeFactors, p ≤ 4 * Qp k) → ∃ A, SelSpec pstar V A)
    {pstar V₀ : ℕ} (hp : pstar.Prime) (hpodd : Odd pstar) (hInv₀ : Inv k₀ pstar V₀)
    (hrep₀ : Rep (2 ^ E * V₀) H₀) :
    ∀ j : ℕ, Inv k₀ pstar (Vseq pstar V₀ j) ∧ Rep (2 ^ E * Vseq pstar V₀ j) (H₀ + 4 * j) ∧
      (Vseq pstar V₀ (j + 1)).primeFactors.card
        = (Vseq pstar V₀ j).primeFactors.card + tp (Vseq pstar V₀ j).primeFactors.card ∧
      Vseq pstar V₀ (j + 1) ≤ Vseq pstar V₀ j *
        (4 * Qp (Vseq pstar V₀ j).primeFactors.card) ^ tp (Vseq pstar V₀ j).primeFactors.card ∧
      Vseq pstar V₀ j < Vseq pstar V₀ (j + 1) := by
  intro j
  induction j with
  | zero =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := inv_step hE4 hk₀3 hstep hp hpodd hInv₀ (H := H₀) hrep₀
    refine ⟨hInv₀, by simpa [Vseq] using hrep₀, ?_, ?_, ?_⟩
    · rw [Vseq_succ]; simpa [Vseq] using h3
    · rw [Vseq_succ]; simpa [Vseq] using h4
    · rw [Vseq_succ]; simpa [Vseq] using h5
  | succ j ih =>
    obtain ⟨hInv, hRep, -, -, -⟩ := ih
    obtain ⟨h1, h2, -, -, -⟩ := inv_step hE4 hk₀3 hstep hp hpodd hInv hRep
    have hs : Vseq pstar V₀ (j + 1) = Vseq pstar V₀ j * stepA pstar (Vseq pstar V₀ j) :=
      Vseq_succ _ _ _
    have hInv' : Inv k₀ pstar (Vseq pstar V₀ (j + 1)) := by rw [hs]; exact h1
    have hRep' : Rep (2 ^ E * Vseq pstar V₀ (j + 1)) (H₀ + 4 * (j + 1)) := by
      have he : H₀ + 4 * (j + 1) = H₀ + 4 * j + 4 := by ring
      rw [he, hs]
      exact h2
    obtain ⟨-, -, g3, g4, g5⟩ := inv_step hE4 hk₀3 hstep hp hpodd hInv' hRep'
    refine ⟨hInv', hRep', ?_, ?_, ?_⟩
    · rw [Vseq_succ pstar V₀ (j + 1)]; exact g3
    · rw [Vseq_succ pstar V₀ (j + 1)]; exact g4
    · rw [Vseq_succ pstar V₀ (j + 1)]; exact g5

/-- The modulus adjoined at one step is at most `2 ^ k`. -/
theorem pow_step_le_two_pow {k : ℕ} (hk3 : 3 ≤ k) (hk : K1P k) :
    (4 * Qp k) ^ tp k ≤ 2 ^ k := by
  obtain ⟨-, -, -, -, -, -, -, hvii, -, -, -, -, -, -⟩ := hk
  have hlogk : 1 ≤ Real.log k := one_le_log_of_three_le hk3
  have hloglog : 0 ≤ Real.log (Real.log k) := Real.log_nonneg hlogk
  have hQ1 : 1 ≤ Qp k := Qp_pos k
  have hQ1R : (1:ℝ) ≤ (Qp k : ℝ) := by exact_mod_cast hQ1
  have hbase : (1:ℝ) ≤ 4 * (Qp k : ℝ) := by linarith
  have hlogbase0 : 0 ≤ Real.log (4 * (Qp k : ℝ)) := Real.log_nonneg hbase
  have hk0 : (0:ℝ) ≤ (k:ℝ) := by positivity
  have h1 : (tp k : ℝ) * Real.log (4 * (Qp k : ℝ))
      ≤ (ap k * k) * (7 * Real.log k + 3 * Real.log (Real.log k)) :=
    mul_le_mul (tp_le_ap_mul hk3) hvii hlogbase0 (mul_nonneg (ap_pos hk3).le hk0)
  have h2 : (ap k * k) * (7 * Real.log k + 3 * Real.log (Real.log k)) = (k:ℝ) * lam := by
    rw [mul_comm (ap k) ((k:ℝ)), mul_assoc, ap_mul_den hk3]
  rw [h2] at h1
  have h3 : (tp k : ℝ) * Real.log (4 * (Qp k : ℝ)) ≤ (k:ℝ) * Real.log 2 := by
    simpa [lam] using h1
  have hL : Real.log ((4 * (Qp k : ℝ)) ^ tp k) ≤ Real.log ((2:ℝ) ^ k) := by
    rw [Real.log_pow, Real.log_pow]
    exact_mod_cast h3
  have hp1 : (0:ℝ) < (4 * (Qp k : ℝ)) ^ tp k := by positivity
  have hp2 : (0:ℝ) < (2:ℝ) ^ k := by positivity
  have hfin : (4 * (Qp k : ℝ)) ^ tp k ≤ (2:ℝ) ^ k := (Real.log_le_log_iff hp1 hp2).mp hL
  exact_mod_cast hfin

/-- **A uniform representation bound**, the key analytic input for the three main
theorems: for every large real `x` and every odd prime `p` there is an integer
`B ∈ [x, x²)` not divisible by `p`, exactly divisible by `2 ^ E`, such that every
`m < B` is a sum of at most `H` distinct divisors of `B`, with `H + 1 ≤ c₀ (log log x)²`. -/
theorem uniform_rep :
    ∃ (E : ℕ) (x₀ : ℝ), 4 ≤ E ∧ Real.exp (Real.exp 1) < x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ p : ℕ, p.Prime → Odd p →
        ∃ B H : ℕ, x ≤ (B : ℝ) ∧ (B : ℝ) < x ^ 2 ∧ 2 ^ E ∣ B ∧ ¬ (2 ^ (E + 1) ∣ B) ∧
          ¬ (p ∣ B) ∧ Rep B H ∧ 1 ≤ H ∧
          (H : ℝ) + 1 ≤ c0 * (Real.log (Real.log x)) ^ 2 := by
  classical
  obtain ⟨k₀, E, H₀, hE4, hH₀1, hE2, hseed, hstep, hK1⟩ := exists_seed
  have h2Epos : 0 < 2 ^ E := Nat.two_pow_pos E
  have hk₀3 : 3 ≤ k₀ := by
    by_contra hcon
    push_neg at hcon
    have h := (hK1 k₀ le_rfl).1
    have hkle : (k₀:ℝ) ≤ 2 := by
      have : k₀ ≤ 2 := by omega
      exact_mod_cast this
    have hlogle : Real.log k₀ ≤ Real.log 2 := by
      rcases Nat.eq_zero_or_pos k₀ with rfl | hpos
      · simp [Real.log_nonneg]
      · exact Real.log_le_log (by positivity) hkle
    have h2 : Real.log 2 < 1 := by
      have := lam_lt_one
      unfold lam at this
      exact this
    linarith
  obtain ⟨U, hU1, hUabs⟩ := absorb c0 ((H₀:ℝ) + 8) (Real.log 24) c0_pos
    (Real.log_nonneg (by norm_num))
  set k₁ : ℕ := max k₀ ⌈Real.exp U⌉₊ with hk₁def
  set X1 : ℕ := 2 ^ E * (4 * Qp k₁) ^ k₁ with hX1def
  have hX1nn : (0:ℝ) ≤ (X1:ℝ) := by positivity
  refine ⟨E, Real.exp (Real.exp 1) + (X1:ℝ) + 1, hE4, by linarith, ?_⟩
  intro x hx p hp hpodd
  have hexppos : (0:ℝ) < Real.exp (Real.exp 1) := Real.exp_pos _
  have hexp1 : (1:ℝ) ≤ Real.exp (Real.exp 1) := Real.one_le_exp (Real.exp_pos 1).le
  have hxX1 : (X1:ℝ) < x := by linarith
  have hxe : Real.exp (Real.exp 1) < x := by linarith
  have hx1 : (1:ℝ) < x := by linarith
  obtain ⟨V₀, hV₀0, hV₀odd, hV₀sq, hV₀card, hV₀nd, hV₀primes, hV₀rep, hV₀le⟩ := hseed p hp hpodd
  have hInv₀ : Inv k₀ p V₀ := by
    refine ⟨hV₀0, hV₀odd, hV₀sq, hV₀nd, by rw [hV₀card], ?_⟩
    intro q hq
    rw [hV₀card]
    exact (hV₀primes q hq).2
  have hprops := Vseq_props hE4 hk₀3 hstep hp hpodd hInv₀ hV₀rep
  have hV0j : ∀ j, 0 < Vseq p V₀ j := fun j => (hprops j).1.1
  have hoddj : ∀ j, Odd (Vseq p V₀ j) := fun j => (hprops j).1.2.1
  have hsqj : ∀ j, Squarefree (Vseq p V₀ j) := fun j => (hprops j).1.2.2.1
  have hndj : ∀ j, ¬ p ∣ Vseq p V₀ j := fun j => (hprops j).1.2.2.2.1
  have hkkge : ∀ j, k₀ ≤ (Vseq p V₀ j).primeFactors.card := fun j => (hprops j).1.2.2.2.2.1
  have hpfj : ∀ j, ∀ q ∈ (Vseq p V₀ j).primeFactors,
      q ≤ 4 * Qp (Vseq p V₀ j).primeFactors.card := fun j => (hprops j).1.2.2.2.2.2
  have hcardstep : ∀ j, (Vseq p V₀ (j + 1)).primeFactors.card
      = (Vseq p V₀ j).primeFactors.card + tp (Vseq p V₀ j).primeFactors.card :=
    fun j => (hprops j).2.2.1
  have hsizestep : ∀ j, Vseq p V₀ (j + 1) ≤ Vseq p V₀ j *
      (4 * Qp (Vseq p V₀ j).primeFactors.card) ^ tp (Vseq p V₀ j).primeFactors.card :=
    fun j => (hprops j).2.2.2.1
  have hltj : ∀ j, Vseq p V₀ j < Vseq p V₀ (j + 1) := fun j => (hprops j).2.2.2.2
  have hk3j : ∀ j, 3 ≤ (Vseq p V₀ j).primeFactors.card := fun j => le_trans hk₀3 (hkkge j)
  -- the sequence grows at least linearly
  have hgrow : ∀ j, j + 1 ≤ Vseq p V₀ j := by
    intro j
    induction j with
    | zero => have := hV0j 0; omega
    | succ j ih => have := hltj j; omega
  -- and at most quadratically
  have hquad : ∀ j, 2 ^ E * Vseq p V₀ (j + 1) < (2 ^ E * Vseq p V₀ j) ^ 2 := by
    intro j
    have h1 := hsizestep j
    have h2 := pow_step_le_two_pow (hk3j j) (hK1 _ (hkkge j))
    have h3 : (2:ℕ) ^ (Vseq p V₀ j).primeFactors.card
        < 3 ^ (Vseq p V₀ j).primeFactors.card :=
      Nat.pow_lt_pow_left (by norm_num) (by have := hk3j j; omega)
    have h4 : (3:ℕ) ^ (Vseq p V₀ j).primeFactors.card ≤ Vseq p V₀ j :=
      three_pow_le_self (hoddj j) (hsqj j)
    have hVpos := hV0j j
    have haV : (4 * Qp (Vseq p V₀ j).primeFactors.card)
        ^ tp (Vseq p V₀ j).primeFactors.card < Vseq p V₀ j := by omega
    calc 2 ^ E * Vseq p V₀ (j + 1)
        ≤ 2 ^ E * (Vseq p V₀ j *
            (4 * Qp (Vseq p V₀ j).primeFactors.card) ^ tp (Vseq p V₀ j).primeFactors.card) :=
          Nat.mul_le_mul_left _ h1
      _ < 2 ^ E * (Vseq p V₀ j * Vseq p V₀ j) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left haV hVpos) h2Epos
      _ ≤ (2 ^ E * Vseq p V₀ j) ^ 2 := by
          have hrw : (2 ^ E * Vseq p V₀ j) ^ 2 = 2 ^ E * (2 ^ E * (Vseq p V₀ j * Vseq p V₀ j)) := by
            ring
          rw [hrw]
          exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h2Epos)
  -- the first index beyond `x`
  have hexists : ∃ j, x ≤ ((2 ^ E * Vseq p V₀ j : ℕ) : ℝ) := by
    refine ⟨⌈x⌉₊, ?_⟩
    have h1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have h2 : ⌈x⌉₊ + 1 ≤ Vseq p V₀ ⌈x⌉₊ := hgrow ⌈x⌉₊
    have h3 : Vseq p V₀ ⌈x⌉₊ ≤ 2 ^ E * Vseq p V₀ ⌈x⌉₊ := Nat.le_mul_of_pos_left _ h2Epos
    have h4 : (⌈x⌉₊ : ℝ) ≤ ((2 ^ E * Vseq p V₀ ⌈x⌉₊ : ℕ) : ℝ) := by
      have : ⌈x⌉₊ ≤ 2 ^ E * Vseq p V₀ ⌈x⌉₊ := by omega
      exact_mod_cast this
    linarith
  set j := Nat.find hexists with hjdef
  have hxB : x ≤ ((2 ^ E * Vseq p V₀ j : ℕ) : ℝ) := Nat.find_spec hexists
  -- the seed is small
  have hQ4mono : ∀ m : ℕ, 3 ≤ m → m ≤ k₁ → (4 * Qp m) ^ m ≤ (4 * Qp k₁) ^ k₁ := by
    intro m hm3 hmk₁
    have hQ : Qp m ≤ Qp k₁ := Qp_mono hm3 hmk₁
    have hQ1 : 1 ≤ Qp k₁ := Qp_pos k₁
    calc (4 * Qp m) ^ m ≤ (4 * Qp k₁) ^ m := Nat.pow_le_pow_left (by omega) _
      _ ≤ (4 * Qp k₁) ^ k₁ := Nat.pow_le_pow_right (by omega) hmk₁
  -- at the chosen index the number of prime factors is large
  have hkkbig : k₁ < (Vseq p V₀ j).primeFactors.card := by
    by_contra hcon
    push_neg at hcon
    have h1 : Vseq p V₀ j ≤ (4 * Qp (Vseq p V₀ j).primeFactors.card)
        ^ (Vseq p V₀ j).primeFactors.card :=
      self_le_pow_of_primeFactors_le (hsqj j) (hpfj j)
    have h2 := hQ4mono _ (hk3j j) hcon
    have h3 : 2 ^ E * Vseq p V₀ j ≤ X1 := by
      rw [hX1def]
      exact Nat.mul_le_mul_left _ (le_trans h1 h2)
    have h4 : ((2 ^ E * Vseq p V₀ j : ℕ) : ℝ) ≤ (X1:ℝ) := by exact_mod_cast h3
    linarith
  -- the chosen `B` is below `x ^ 2`
  have hBx2 : ((2 ^ E * Vseq p V₀ j : ℕ) : ℝ) < x ^ 2 := by
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · have hle : 2 ^ E * Vseq p V₀ 0 ≤ X1 := by
        have h1 : (4 * Qp k₀) ^ k₀ ≤ (4 * Qp k₁) ^ k₁ := hQ4mono _ hk₀3 (le_max_left _ _)
        have h2 : 2 ^ E * V₀ ≤ X1 := by
          rw [hX1def]
          exact le_trans hV₀le (Nat.mul_le_mul_left _ h1)
        simpa [Vseq] using h2
      have h5 : ((2 ^ E * Vseq p V₀ 0 : ℕ) : ℝ) ≤ (X1:ℝ) := by exact_mod_cast hle
      rw [hj0]
      nlinarith
    · obtain ⟨m, hm⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have hmin : ¬ (x ≤ ((2 ^ E * Vseq p V₀ m : ℕ) : ℝ)) := Nat.find_min hexists (by omega)
      push_neg at hmin
      have hq := hquad m
      have hqR : ((2 ^ E * Vseq p V₀ (m + 1) : ℕ) : ℝ)
          < ((2 ^ E * Vseq p V₀ m : ℕ) : ℝ) ^ 2 := by exact_mod_cast hq
      have hnn : (0:ℝ) ≤ ((2 ^ E * Vseq p V₀ m : ℕ) : ℝ) := by positivity
      have hlt2 : ((2 ^ E * Vseq p V₀ m : ℕ) : ℝ) ^ 2 < x ^ 2 := by nlinarith
      rw [hm]
      linarith
  -- the analytic estimates
  have hU_le_u : U ≤ Real.log ((Vseq p V₀ j).primeFactors.card) := by
    have h1 : Real.exp U ≤ (⌈Real.exp U⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈Real.exp U⌉₊ ≤ k₁ := le_max_right _ _
    have h2R : ((⌈Real.exp U⌉₊ : ℕ) : ℝ) ≤ (k₁:ℝ) := by exact_mod_cast h2
    have h3 : (k₁:ℝ) < (((Vseq p V₀ j).primeFactors.card : ℕ) : ℝ) := by exact_mod_cast hkkbig
    have h4 : Real.exp U < (((Vseq p V₀ j).primeFactors.card : ℕ) : ℝ) := by linarith
    have h5 := Real.log_lt_log (Real.exp_pos U) h4
    rw [Real.log_exp] at h5
    linarith
  have hu1 : 1 ≤ Real.log ((Vseq p V₀ j).primeFactors.card) := le_trans hU1 hU_le_u
  have hu3 : 3 ≤ Real.log ((Vseq p V₀ j).primeFactors.card) := (hK1 _ (hkkge j)).1
  have hjle : (j:ℝ) ≤ Fpot (Real.log ((Vseq p V₀ j).primeFactors.card))
      + 2 * Real.log ((Vseq p V₀ j).primeFactors.card) :=
    step_count hK1 (fun i => (Vseq p V₀ i).primeFactors.card) (hkkge 0) hcardstep j
  have hkjpos : (0:ℝ) < (((Vseq p V₀ j).primeFactors.card : ℕ) : ℝ) := by
    have := hk3j j
    have : (0:ℕ) < (Vseq p V₀ j).primeFactors.card := by omega
    exact_mod_cast this
  have hlogVlow : (((Vseq p V₀ j).primeFactors.card : ℕ) : ℝ)
      * Real.log ((Vseq p V₀ j).primeFactors.card) / 12 ≤ Real.log (Vseq p V₀ j) :=
    log_self_lower (hsqj j) rfl hu3
  have hlogB : Real.log (Vseq p V₀ j) ≤ Real.log ((2 ^ E * Vseq p V₀ j : ℕ) : ℝ) := by
    have hle : (Vseq p V₀ j : ℝ) ≤ ((2 ^ E * Vseq p V₀ j : ℕ) : ℝ) := by
      have : Vseq p V₀ j ≤ 2 ^ E * Vseq p V₀ j := Nat.le_mul_of_pos_left _ h2Epos
      exact_mod_cast this
    exact Real.log_le_log (by exact_mod_cast hV0j j) hle
  have hBlog : Real.log ((2 ^ E * Vseq p V₀ j : ℕ) : ℝ) < 2 * Real.log x := by
    have hBpos : (0:ℝ) < ((2 ^ E * Vseq p V₀ j : ℕ) : ℝ) := by
      have : 0 < 2 ^ E * Vseq p V₀ j := by have := hV0j j; positivity
      exact_mod_cast this
    have h1 := Real.log_lt_log hBpos hBx2
    rwa [Real.log_pow] at h1
  have hlogx : (((Vseq p V₀ j).primeFactors.card : ℕ) : ℝ)
      * Real.log ((Vseq p V₀ j).primeFactors.card) / 24 < Real.log x := by linarith
  have hT : Real.log ((Vseq p V₀ j).primeFactors.card)
      + Real.log (Real.log ((Vseq p V₀ j).primeFactors.card)) - Real.log 24
      ≤ Real.log (Real.log x) := by
    have hpos : (0:ℝ) < (((Vseq p V₀ j).primeFactors.card : ℕ) : ℝ)
        * Real.log ((Vseq p V₀ j).primeFactors.card) / 24 := by positivity
    have h1 := Real.log_le_log hpos hlogx.le
    have h2 : Real.log ((((Vseq p V₀ j).primeFactors.card : ℕ) : ℝ)
        * Real.log ((Vseq p V₀ j).primeFactors.card) / 24)
        = Real.log ((Vseq p V₀ j).primeFactors.card)
          + Real.log (Real.log ((Vseq p V₀ j).primeFactors.card)) - Real.log 24 := by
      rw [Real.log_div (by positivity) (by norm_num),
        Real.log_mul (by positivity) (by positivity)]
    linarith [h2 ▸ h1]
  refine ⟨2 ^ E * Vseq p V₀ j, H₀ + 4 * j, hxB, hBx2, ⟨Vseq p V₀ j, rfl⟩, ?_, ?_,
    (hprops j).2.1, by omega, ?_⟩
  · intro hdvd
    rw [pow_succ] at hdvd
    have h2 : 2 ∣ Vseq p V₀ j := (Nat.mul_dvd_mul_iff_left h2Epos).mp hdvd
    have hV := hoddj j
    rw [Nat.odd_iff] at hV
    omega
  · intro hdvd
    rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
    · have hp2 : p ∣ 2 := Nat.Prime.dvd_of_dvd_pow hp h
      have hpe : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
      rw [hpe] at hpodd
      exact (by decide : ¬ Odd 2) hpodd
    · exact hndj j h
  · have habs := hUabs (Real.log ((Vseq p V₀ j).primeFactors.card)) (Real.log (Real.log x))
      hU_le_u hT
    have hlam : 0 < lam := lam_pos
    have hc0 : c0 = 14 / lam := rfl
    have hFpot : 4 * Fpot (Real.log ((Vseq p V₀ j).primeFactors.card))
        = c0 * (Real.log ((Vseq p V₀ j).primeFactors.card)) ^ 2
          + (6 * c0 / 7) * (Real.log ((Vseq p V₀ j).primeFactors.card)
            * Real.log (Real.log ((Vseq p V₀ j).primeFactors.card))
            - Real.log ((Vseq p V₀ j).primeFactors.card)) := by
      unfold Fpot
      rw [hc0]
      field_simp
      ring
    have hH₀nn : (0:ℝ) ≤ (H₀:ℝ) := by positivity
    push_cast
    nlinarith [mul_nonneg hH₀nn
        (show (0:ℝ) ≤ Real.log ((Vseq p V₀ j).primeFactors.card) - 1 by linarith),
      mul_pos c0_pos (show (0:ℝ) < Real.log ((Vseq p V₀ j).primeFactors.card) by linarith)]

/-! ## Unit fractions and prescribed denominators -/

/-- Dividing by a divisor: `1 / (M / d) = d / M`. -/
theorem one_div_div_eq {M d : ℕ} (hM : 0 < M) (hd : d ∣ M) :
    (1 : ℚ) / ((M / d : ℕ) : ℚ) = (d : ℚ) / (M : ℚ) := by
  obtain ⟨q, rfl⟩ := hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hM
  have hq0 : q ≠ 0 := by rintro rfl; simp at hM
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
  push_cast
  field_simp

/-- The map `d ↦ M / d` is injective on divisors of `M`. -/
theorem div_injOn {M : ℕ} (hM : 0 < M) :
    Set.InjOn (fun d => M / d) {d : ℕ | d ∣ M} := by
  intro x hx y hy h
  simp only [Set.mem_setOf_eq] at hx hy
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have hx0 : 0 < x := Nat.pos_of_dvd_of_pos ⟨a, ha⟩ hM
  have hy0 : 0 < y := Nat.pos_of_dvd_of_pos ⟨b, hb⟩ hM
  simp only at h
  have h1 : M / x * x = M := Nat.div_mul_cancel ⟨a, ha⟩
  have h2 : M / y * y = M := Nat.div_mul_cancel ⟨b, hb⟩
  have hM0 : 0 < M / x := Nat.div_pos (Nat.le_of_dvd hM ⟨a, ha⟩) hx0
  rw [h] at h1
  nlinarith [h1, h2]

/-- Quotient and remainder: a short unit-fraction expansion of `a / b`. -/
theorem quotient_remainder {B H a b : ℕ} (hb : 2 ≤ b) (hbB : b ≤ B) (hab : a < b)
    (hRep : Rep B H) :
    ∃ F₁ F₂ : Finset ℕ, Disjoint F₁ F₂ ∧ (∀ d ∈ F₁, 1 < d ∧ d ∣ B ∧ d ≤ B) ∧
      (∀ e ∈ F₂, B < e) ∧ F₁.card ≤ H ∧ F₂.card ≤ H ∧
      (∑ d ∈ F₁, (1:ℚ)/d) + (∑ e ∈ F₂, (1:ℚ)/e) = (a:ℚ)/(b:ℚ) ∧
      (a = b - 1 → ¬ (b ∣ B) → b ∉ F₁ ∧ b ∉ F₂ ∧ F₂.Nonempty) := by
  classical
  have hB : 1 ≤ B := hRep.1
  have hb0 : 0 < b := by omega
  set q := a * B / b with hqdef
  set r := a * B % b with hrdef
  have hqr : b * q + r = a * B := Nat.div_add_mod (a * B) b
  have hrb : r < b := Nat.mod_lt _ hb0
  have hqB : q < B := by
    by_contra hcon
    push_neg at hcon
    have h1 : b * B ≤ b * q := Nat.mul_le_mul_left b hcon
    have h2 : a * B < b * B := by
      exact Nat.mul_lt_mul_of_lt_of_le hab (le_refl B) (by omega)
    omega
  obtain ⟨D₁, hD₁, hcard₁, hsum₁⟩ := hRep.2 q hqB
  obtain ⟨D₂, hD₂, hcard₂, hsum₂⟩ := hRep.2 r (lt_of_lt_of_le hrb hbB)
  have hd₁dvd : ∀ d ∈ D₁, d ∣ B ∧ 0 < d := fun d hd => by
    have := Nat.mem_divisors.mp (hD₁ hd); exact ⟨this.1, Nat.pos_of_mem_divisors (hD₁ hd)⟩
  have hd₂dvd : ∀ e ∈ D₂, e ∣ B ∧ 0 < e := fun e he => by
    have := Nat.mem_divisors.mp (hD₂ he); exact ⟨this.1, Nat.pos_of_mem_divisors (hD₂ he)⟩
  have hd₁le : ∀ d ∈ D₁, d ≤ q := fun d hd => by
    rw [← hsum₁]; exact Finset.single_le_sum (f := fun x => x) (by simp) hd
  have hd₂le : ∀ e ∈ D₂, e ≤ r := fun e he => by
    rw [← hsum₂]; exact Finset.single_le_sum (f := fun x => x) (by simp) he
  have hinj₁ : Set.InjOn (fun d => B / d) ↑D₁ := by
    intro x hx y hy h
    exact div_injOn (show 0 < B by omega) (hd₁dvd x (by simpa using hx)).1
      (hd₁dvd y (by simpa using hy)).1 h
  have hinj₂ : Set.InjOn (fun e => b * B / e) ↑D₂ := by
    intro x hx y hy h
    refine div_injOn (M := b * B) (by positivity) ?_ ?_ h
    · exact Dvd.dvd.mul_left (hd₂dvd x (by simpa using hx)).1 b
    · exact Dvd.dvd.mul_left (hd₂dvd y (by simpa using hy)).1 b
  refine ⟨D₁.image (fun d => B / d), D₂.image (fun e => b * B / e), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- disjointness
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hx'
    have h1 : B / d ≤ B := Nat.div_le_self B d
    have h2 : B < b * B / e := by
      obtain ⟨hedvd, hepos⟩ := hd₂dvd e he
      have hBe : e * (B / e) = B := Nat.mul_div_cancel' hedvd
      have hBe' : 0 < B / e := Nat.div_pos (Nat.le_of_dvd (by omega) hedvd) hepos
      have : b * B / e = b * (B / e) := by
        rw [Nat.mul_div_assoc b hedvd]
      rw [this]
      calc B = e * (B / e) := hBe.symm
        _ < b * (B / e) := by
            apply Nat.mul_lt_mul_of_lt_of_le _ (le_refl _) hBe'
            exact lt_of_le_of_lt (hd₂le e he) hrb
    omega
  · -- members of F₁
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hdvd, hpos⟩ := hd₁dvd d hd
    refine ⟨?_, Nat.div_dvd_of_dvd hdvd, Nat.div_le_self B d⟩
    have hdq : d ≤ q := hd₁le d hd
    have hdB : d < B := by omega
    have hcancel : d * (B / d) = B := Nat.mul_div_cancel' hdvd
    have hstep : d * 1 < d * (B / d) := by omega
    exact lt_of_mul_lt_mul_left hstep (Nat.zero_le d)
  · -- members of F₂
    intro y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hedvd, hepos⟩ := hd₂dvd e he
    have hBe : e * (B / e) = B := Nat.mul_div_cancel' hedvd
    have hBe' : 0 < B / e := Nat.div_pos (Nat.le_of_dvd (by omega) hedvd) hepos
    have heq : b * B / e = b * (B / e) := Nat.mul_div_assoc b hedvd
    rw [heq]
    calc B = e * (B / e) := hBe.symm
      _ < b * (B / e) := by
          apply Nat.mul_lt_mul_of_lt_of_le _ (le_refl _) hBe'
          exact lt_of_le_of_lt (hd₂le e he) hrb
  · exact le_trans (Finset.card_image_le) hcard₁
  · exact le_trans (Finset.card_image_le) hcard₂
  · -- the sum identity
    rw [Finset.sum_image hinj₁, Finset.sum_image hinj₂]
    have e₁ : ∀ d ∈ D₁, (1:ℚ)/((B / d : ℕ) : ℚ) = (d : ℚ)/(B : ℚ) := by
      intro d hd
      exact one_div_div_eq (by omega) (hd₁dvd d hd).1
    have e₂ : ∀ e ∈ D₂, (1:ℚ)/((b * B / e : ℕ) : ℚ) = (e : ℚ)/((b * B : ℕ) : ℚ) := by
      intro e he
      exact one_div_div_eq (by positivity) (Dvd.dvd.mul_left (hd₂dvd e he).1 b)
    rw [Finset.sum_congr rfl e₁, Finset.sum_congr rfl e₂, ← Finset.sum_div, ← Finset.sum_div]
    have c₁ : ((∑ d ∈ D₁, d : ℕ) : ℚ) = (q : ℚ) := by exact_mod_cast hsum₁
    have c₂ : ((∑ e ∈ D₂, e : ℕ) : ℚ) = (r : ℚ) := by exact_mod_cast hsum₂
    push_cast at c₁ c₂ ⊢
    rw [c₁, c₂]
    have hB0 : (B:ℚ) ≠ 0 := by positivity
    have hb0' : (b:ℚ) ≠ 0 := by positivity
    have hcast : (b:ℚ) * (q:ℚ) + (r:ℚ) = (a:ℚ) * (B:ℚ) := by exact_mod_cast hqr
    field_simp
    nlinarith [hcast]
  · -- the final assertions
    intro hab' hbB'
    refine ⟨?_, ?_, ?_⟩
    · intro hmem
      obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hmem
      exact hbB' (heq ▸ Nat.div_dvd_of_dvd (hd₁dvd d hd).1)
    · intro hmem
      obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hmem
      obtain ⟨hedvd, hepos⟩ := hd₂dvd e he
      have hBe : e * (B / e) = B := Nat.mul_div_cancel' hedvd
      have hBe' : 0 < B / e := Nat.div_pos (Nat.le_of_dvd (by omega) hedvd) hepos
      have heq2 : b * B / e = b * (B / e) := Nat.mul_div_assoc b hedvd
      have : B < b * B / e := by
        rw [heq2]
        calc B = e * (B / e) := hBe.symm
          _ < b * (B / e) := by
              apply Nat.mul_lt_mul_of_lt_of_le _ (le_refl _) hBe'
              exact lt_of_le_of_lt (hd₂le e he) hrb
      omega
    · have hrpos : 0 < r := by
        rcases Nat.eq_zero_or_pos r with h0 | h; swap
        · exact h
        exfalso
        have hdvd : b ∣ a * B := by
          have : a * B = b * q := by omega
          exact ⟨q, this⟩
        have : b ∣ B := by
          have h1 : b ∣ b * B := Dvd.intro B rfl
          have h2 : a * B + B = b * B := by
            have : a + 1 = b := by omega
            calc a * B + B = (a + 1) * B := by ring
              _ = b * B := by rw [this]
          have : b ∣ a * B + B := h2 ▸ h1
          exact (Nat.dvd_add_right hdvd).mp this
        exact hbB' this
      have hne : D₂.Nonempty := by
        rcases Finset.eq_empty_or_nonempty D₂ with rfl | h
        · simp at hsum₂; omega
        · exact h
      exact hne.image _

/-- If `b ≥ 2` has no odd prime divisor then it is a power of two. -/
theorem eq_two_pow_of_no_odd_prime {b : ℕ} (hb : 2 ≤ b)
    (h : ∀ p : ℕ, p.Prime → Odd p → ¬ p ∣ b) : ∃ r : ℕ, 1 ≤ r ∧ b = 2 ^ r := by
  have hb0 : b ≠ 0 := by omega
  have key : ∀ {d : ℕ}, Nat.Prime d → d ∣ b → d = 2 := by
    intro d hd hdvd
    by_contra hne
    exact h d hd (hd.odd_of_ne_two hne) hdvd
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hb0 key
  refine ⟨b.primeFactorsList.length, ?_, hpow⟩
  by_contra hcon
  have : b.primeFactorsList.length = 0 := by omega
  rw [this] at hpow
  simp at hpow
  omega

/-- Avoiding a prescribed integer `b`. -/
theorem avoid_b : ∃ b₁ : ℕ, Real.exp (Real.exp 1) < b₁ ∧ 2 ≤ b₁ ∧
    ∀ b : ℕ, b₁ ≤ b → ∃ B H : ℕ, b ≤ B ∧ 1 ≤ H ∧ ¬ (b ∣ B) ∧ Rep B H ∧
      (H : ℝ) + 1 ≤ c0 * (Real.log (Real.log b)) ^ 2 := by
  obtain ⟨E, x₀, hE, hx₀, hmain⟩ := uniform_rep
  obtain ⟨b₁, hb₁x, hb₁E⟩ : ∃ n : ℕ, x₀ < (n : ℝ) ∧ (2:ℕ) ^ E < n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (max x₀ ((2 : ℝ) ^ E))
    refine ⟨n, lt_of_le_of_lt (le_max_left _ _) hn, ?_⟩
    have := lt_of_le_of_lt (le_max_right x₀ ((2:ℝ)^E)) hn
    exact_mod_cast this
  have h2E : (16:ℕ) ≤ 2 ^ E := by
    calc (16:ℕ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hE
  refine ⟨b₁, lt_trans hx₀ hb₁x, by omega, ?_⟩
  intro b hb
  have hbx : x₀ ≤ (b : ℝ) := le_of_lt (lt_of_lt_of_le hb₁x (by exact_mod_cast hb))
  by_cases hodd : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ b
  · obtain ⟨p, hp, hpodd, hpb⟩ := hodd
    obtain ⟨B, H, hxB, hBx2, hdvdE, hndvdE, hnp, hRep, hH1, hcost⟩ :=
      hmain (b : ℝ) hbx p hp hpodd
    refine ⟨B, H, by exact_mod_cast hxB, hH1, ?_, hRep, hcost⟩
    intro hcon
    exact hnp (dvd_trans hpb hcon)
  · push_neg at hodd
    have hb2 : 2 ≤ b := by omega
    obtain ⟨r, hr1, hrb⟩ := eq_two_pow_of_no_odd_prime hb2 (fun p hp hpo => hodd p hp hpo)
    have hrE : E + 1 ≤ r := by
      by_contra hcon
      push_neg at hcon
      have : b ≤ 2 ^ E := by
        rw [hrb]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨B, H, hxB, hBx2, hdvdE, hndvdE, hnp, hRep, hH1, hcost⟩ :=
      hmain (b : ℝ) hbx 3 (by norm_num) (by decide)
    refine ⟨B, H, by exact_mod_cast hxB, hH1, ?_, hRep, hcost⟩
    intro hcon
    apply hndvdE
    refine dvd_trans ?_ hcon
    rw [hrb]
    exact pow_dvd_pow 2 hrE

/-- A short representation of `1` containing a prescribed large denominator. -/
theorem large_denominator {b₁ : ℕ} (hb₁2 : 2 ≤ b₁)
    (H₁ : ∀ b : ℕ, b₁ ≤ b → ∃ B H : ℕ, b ≤ B ∧ 1 ≤ H ∧ ¬ (b ∣ B) ∧ Rep B H ∧
      (H : ℝ) + 1 ≤ c0 * (Real.log (Real.log b)) ^ 2)
    {b : ℕ} (hb : b₁ ≤ b) :
    ∃ F : Finset ℕ, (∀ d ∈ F, 0 < d) ∧ (∑ d ∈ F, (1:ℚ)/d) = 1 ∧ b ∈ F ∧
      (∃ d ∈ F, b < d) ∧ (F.card : ℝ) ≤ 2 * c0 * (Real.log (Real.log b)) ^ 2 := by
  classical
  obtain ⟨B, H, hbB, hH1, hnd, hRep, hcost⟩ := H₁ b hb
  have hb2 : 2 ≤ b := le_trans hb₁2 hb
  obtain ⟨F₁, F₂, hdisj, hF₁, hF₂, hc₁, hc₂, hsum, hextra⟩ :=
    quotient_remainder hb2 hbB (show b - 1 < b by omega) hRep
  obtain ⟨hnb₁, hnb₂, hne₂⟩ := hextra rfl hnd
  have hbnot : b ∉ F₁ ∪ F₂ := by
    simp only [Finset.mem_union, not_or]
    exact ⟨hnb₁, hnb₂⟩
  refine ⟨insert b (F₁ ∪ F₂), ?_, ?_, Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · omega
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact lt_trans Nat.zero_lt_one (hF₁ x hx).1
      · have := hF₂ x hx
        omega
  · rw [Finset.sum_insert hbnot, Finset.sum_union hdisj, hsum]
    have hb0 : (b:ℚ) ≠ 0 := by
      have : 0 < b := by omega
      positivity
    have hcast : ((b - 1 : ℕ) : ℚ) = (b : ℚ) - 1 := by
      have h1 : (1:ℕ) ≤ b := by omega
      push_cast [Nat.cast_sub h1]
      ring
    rw [hcast]
    field_simp
    ring
  · obtain ⟨e, he⟩ := hne₂
    exact ⟨e, Finset.mem_insert_of_mem (Finset.mem_union_right _ he),
      lt_of_le_of_lt hbB (hF₂ e he)⟩
  · have hcard : (insert b (F₁ ∪ F₂)).card ≤ 2 * H + 1 := by
      rw [Finset.card_insert_of_notMem hbnot]
      have := Finset.card_union_le F₁ F₂
      omega
    have h1 : ((insert b (F₁ ∪ F₂)).card : ℝ) ≤ 2 * (H : ℝ) + 1 := by
      exact_mod_cast hcard
    have h2 : 2 * (H : ℝ) + 1 ≤ 2 * ((H : ℝ) + 1) := by linarith
    calc ((insert b (F₁ ∪ F₂)).card : ℝ) ≤ 2 * ((H : ℝ) + 1) := le_trans h1 h2
      _ ≤ 2 * (c0 * (Real.log (Real.log b)) ^ 2) := by linarith
      _ = 2 * c0 * (Real.log (Real.log b)) ^ 2 := by ring

/-- Increasing the number of terms by one. -/
theorem split_one {F : Finset ℕ} {b : ℕ} (hb : 2 ≤ b) (hpos : ∀ d ∈ F, 0 < d)
    (hsum : (∑ d ∈ F, (1:ℚ)/d) = 1) (hbF : b ∈ F) (hbig : ∃ d ∈ F, b < d) :
    ∃ F' : Finset ℕ, (∀ d ∈ F', 0 < d) ∧ (∑ d ∈ F', (1:ℚ)/d) = 1 ∧
      F'.card = F.card + 1 ∧ b ∈ F' ∧ (∃ d ∈ F', b < d) := by
  classical
  obtain ⟨e, heF, hbe⟩ := hbig
  have hne : F.Nonempty := ⟨b, hbF⟩
  set d := F.max' hne with hd
  have hdF : d ∈ F := F.max'_mem hne
  have hbd : b < d := lt_of_lt_of_le hbe (F.le_max' e heF)
  have hd2 : 2 ≤ d := by omega
  have hdmax : ∀ x ∈ F, x ≤ d := fun x hx => F.le_max' x hx
  have hlt1 : d < d + 1 := by omega
  have hlt2 : d + 1 < d * (d + 1) := by nlinarith
  have hnotmem1 : d + 1 ∉ insert (d * (d + 1)) (F.erase d) := by
    simp only [Finset.mem_insert, Finset.mem_erase, not_or]
    refine ⟨by omega, ?_⟩
    rintro ⟨-, hmem⟩
    exact absurd (hdmax _ hmem) (by omega)
  have hnotmem2 : d * (d + 1) ∉ F.erase d := by
    intro hmem
    exact absurd (hdmax _ (Finset.mem_of_mem_erase hmem)) (by nlinarith)
  refine ⟨insert (d + 1) (insert (d * (d + 1)) (F.erase d)), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_erase] at hx
    rcases hx with rfl | rfl | ⟨-, hx⟩
    · omega
    · positivity
    · exact hpos x hx
  · rw [Finset.sum_insert hnotmem1, Finset.sum_insert hnotmem2]
    have hd0 : (d:ℚ) ≠ 0 := by
      have : 0 < d := by omega
      positivity
    have hFsum : (∑ x ∈ F.erase d, (1:ℚ)/x) = 1 - 1/(d:ℚ) := by
      have h := Finset.sum_erase_add F (fun x => (1:ℚ)/(x:ℚ)) hdF
      rw [hsum] at h
      linarith
    push_cast
    rw [hFsum]
    field_simp
    ring
  · rw [Finset.card_insert_of_notMem hnotmem1, Finset.card_insert_of_notMem hnotmem2,
      Finset.card_erase_of_mem hdF]
    have : 1 ≤ F.card := Finset.card_pos.mpr hne
    omega
  · simp only [Finset.mem_insert, Finset.mem_erase]
    exact Or.inr (Or.inr ⟨by omega, hbF⟩)
  · exact ⟨d + 1, by simp, by omega⟩

/-- Every larger length is attainable. -/
theorem padding {F : Finset ℕ} {b : ℕ} (hb : 2 ≤ b) (hpos : ∀ d ∈ F, 0 < d)
    (hsum : (∑ d ∈ F, (1:ℚ)/d) = 1) (hbF : b ∈ F) (hbig : ∃ d ∈ F, b < d)
    {k : ℕ} (hk : F.card ≤ k) :
    ∃ G : Finset ℕ, (∀ d ∈ G, 0 < d) ∧ (∑ d ∈ G, (1:ℚ)/d) = 1 ∧ G.card = k ∧ b ∈ G ∧
      (∃ d ∈ G, b < d) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, k = F.card + j := ⟨k - F.card, by omega⟩
  subst hj
  clear hk
  induction j generalizing F with
  | zero => exact ⟨F, hpos, hsum, rfl, hbF, hbig⟩
  | succ j ih =>
    obtain ⟨F', hpos', hsum', hcard', hbF', hbig'⟩ := split_one hb hpos hsum hbF hbig
    obtain ⟨G, hG1, hG2, hG3, hG4, hG5⟩ := ih hpos' hsum' hbF' hbig'
    exact ⟨G, hG1, hG2, by omega, hG4, hG5⟩

/-- The telescoping identity `∑_{r=1}^{n} 1/(r(r+1)) = 1 - 1/(n+1)`. -/
theorem sum_telescope (n : ℕ) :
    ∑ r ∈ Finset.Icc 1 n, (1:ℚ)/((r:ℚ)*((r:ℚ)+1)) = 1 - 1/((n:ℚ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have h1 : ((n:ℚ) + 1) ≠ 0 := by positivity
    have h2 : ((n:ℚ) + 1 + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- A representation of `1` containing any fixed denominator `b ≥ 2`, of length at most `b+1`. -/
theorem fixed_denominator {b : ℕ} (hb : 2 ≤ b) :
    ∃ F : Finset ℕ, (∀ d ∈ F, 0 < d) ∧ (∑ d ∈ F, (1:ℚ)/d) = 1 ∧ b ∈ F ∧
      (∃ d ∈ F, b < d) ∧ F.card ≤ b + 1 := by
  classical
  set G : Finset ℕ := (Finset.Icc 1 (b-1)).image (fun r => r * (r+1)) with hGdef
  have hinj : Set.InjOn (fun r => r * (r+1)) ↑(Finset.Icc 1 (b-1)) := by
    intro x _ y _ h
    simp only at h
    nlinarith
  have hcardG : G.card = b - 1 := by
    rw [hGdef, Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have hmemG : ∀ d ∈ G, ∃ r, 1 ≤ r ∧ r ≤ b - 1 ∧ d = r * (r+1) := by
    intro d hd
    rw [hGdef, Finset.mem_image] at hd
    obtain ⟨r, hr, rfl⟩ := hd
    rw [Finset.mem_Icc] at hr
    exact ⟨r, hr.1, hr.2, rfl⟩
  have hposG : ∀ d ∈ G, 0 < d := by
    intro d hd
    obtain ⟨r, hr1, -, rfl⟩ := hmemG d hd
    positivity
  have hleG : ∀ d ∈ G, d ≤ (b-1) * b := by
    intro d hd
    obtain ⟨r, hr1, hr2, rfl⟩ := hmemG d hd
    have : r + 1 ≤ b := by omega
    exact Nat.mul_le_mul hr2 this
  have hevenG : ∀ d ∈ G, Even d := by
    intro d hd
    obtain ⟨r, -, -, rfl⟩ := hmemG d hd
    exact Nat.even_mul_succ_self r
  have hsumG : (∑ d ∈ G, (1:ℚ)/d) = 1 - 1/(b:ℚ) := by
    rw [hGdef, Finset.sum_image hinj]
    have := sum_telescope (b-1)
    have hcast : ∀ r ∈ Finset.Icc 1 (b-1), (1:ℚ)/((r * (r+1) : ℕ) : ℚ)
        = (1:ℚ)/((r:ℚ)*((r:ℚ)+1)) := by
      intro r _
      push_cast
      ring
    rw [Finset.sum_congr rfl hcast, this]
    have : ((b - 1 : ℕ) : ℚ) + 1 = (b : ℚ) := by
      have : ((b - 1 : ℕ) : ℚ) = (b : ℚ) - 1 := by
        have : (1:ℕ) ≤ b := by omega
        push_cast [Nat.cast_sub this]
        ring
      rw [this]; ring
    rw [this]
  by_cases hbG : b ∈ G
  · -- `b` already occurs; adjoin `b+1` and `b(b+1)`
    have hb1 : b + 1 ∉ G := by
      intro hmem
      have h1 := hevenG _ hmem
      have h2 := hevenG _ hbG
      rw [Nat.even_add_one] at h1
      exact h1 h2
    have hb2 : b * (b+1) ∉ insert (b+1) G := by
      simp only [Finset.mem_insert, not_or]
      constructor
      · nlinarith
      · intro hmem
        have h1 := hleG _ hmem
        have h2 : (b-1) * b ≤ b * b := Nat.mul_le_mul_right b (Nat.sub_le b 1)
        have h3 : b * b < b * (b+1) := by nlinarith [show 0 < b by omega]
        omega
    refine ⟨insert (b * (b+1)) (insert (b+1) G), ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · positivity
      · omega
      · exact hposG x hx
    · rw [Finset.sum_insert hb2, Finset.sum_insert hb1, hsumG]
      have hb0 : (b:ℚ) ≠ 0 := by
        have : 0 < b := by omega
        positivity
      have hb10 : ((b:ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · simp only [Finset.mem_insert]
      exact Or.inr (Or.inr hbG)
    · exact ⟨b * (b+1), by simp, by nlinarith⟩
    · rw [Finset.card_insert_of_notMem hb2, Finset.card_insert_of_notMem hb1, hcardG]
      omega
  · -- `b` does not occur; adjoin it
    have hb3 : 3 ≤ b := by
      rcases Nat.lt_or_ge b 3 with h | h
      · exfalso
        have hb2' : b = 2 := by omega
        apply hbG
        rw [hGdef, Finset.mem_image]
        exact ⟨1, by simp [hb2'], by omega⟩
      · exact h
    refine ⟨insert b G, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · omega
      · exact hposG x hx
    · rw [Finset.sum_insert hbG, hsumG]
      ring
    · simp
    · refine ⟨(b-1) * b, ?_, ?_⟩
      · simp only [Finset.mem_insert]
        refine Or.inr ?_
        rw [hGdef, Finset.mem_image]
        refine ⟨b - 1, by simp [Finset.mem_Icc]; omega, ?_⟩
        congr 1
        omega
      · nlinarith [Nat.sub_add_cancel (show 1 ≤ b by omega)]
    · rw [Finset.card_insert_of_notMem hbG, hcardG]
      omega

/-! ## The three main theorems -/

/-- **First main theorem.** There are infinitely many natural numbers `n` such that every integer
`1 ≤ m ≤ n` is a sum of at most `c₀ (log log n)^2` distinct positive divisors of `n`. -/
theorem infinitely_many_divisor_representable :
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ m : ℕ, 1 ≤ m → m ≤ n →
      ∃ F ⊆ n.divisors, (F.card : ℝ) ≤ c0 * (Real.log (Real.log n)) ^ 2 ∧
        ∑ d ∈ F, d = m := by
  intro N
  obtain ⟨E, x₀, hE, hx₀, hmain⟩ := uniform_rep
  obtain ⟨x, hxN, hxx₀⟩ : ∃ x : ℝ, (N : ℝ) < x ∧ x₀ ≤ x := by
    obtain ⟨n, hn⟩ := exists_nat_gt (max (N : ℝ) x₀)
    exact ⟨n, lt_of_le_of_lt (le_max_left _ _) hn,
      le_of_lt (lt_of_le_of_lt (le_max_right _ _) hn)⟩
  obtain ⟨B, H, hxB, hBx2, hdvdE, hndvdE, hnp, hRep, hH1, hcost⟩ :=
    hmain x hxx₀ 3 (by norm_num) (by decide)
  have hxe : Real.exp (Real.exp 1) < x := lt_of_lt_of_le hx₀ hxx₀
  have hNB : N < B := by
    have : (N : ℝ) < (B : ℝ) := lt_of_lt_of_le hxN hxB
    exact_mod_cast this
  refine ⟨B, hNB, ?_⟩
  intro m hm1 hmB
  have hmono : Real.log (Real.log x) ≤ Real.log (Real.log B) := loglog_le_loglog hxe hxB
  have hloglog1 : 1 < Real.log (Real.log x) := one_lt_loglog hxe
  have hsq : c0 * (Real.log (Real.log x)) ^ 2 ≤ c0 * (Real.log (Real.log B)) ^ 2 := by
    have h0 : (0:ℝ) ≤ Real.log (Real.log x) := le_of_lt (lt_trans zero_lt_one hloglog1)
    have := pow_le_pow_left₀ h0 hmono 2
    nlinarith [c0_pos, this]
  have hT : (H : ℝ) ≤ c0 * (Real.log (Real.log B)) ^ 2 := by linarith
  have hT1 : (1:ℝ) ≤ c0 * (Real.log (Real.log B)) ^ 2 := by
    have : (1:ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
    linarith
  exact hRep.all_le hT hT1 hm1 hmB

/-- **Second main theorem.** There is a `b₀` such that every rational `a / b ∈ (0,1)` with `b ≥ b₀`
is a sum of at most `2 c₀ (log log b)^2` distinct unit fractions. -/
theorem exists_short_egyptian_fraction :
    ∃ b₀ : ℕ, ∀ b a : ℕ, b₀ ≤ b → 0 < a → a < b →
      ∃ A : Finset ℕ, (∀ d ∈ A, 0 < d) ∧
        (A.card : ℝ) ≤ 2 * c0 * (Real.log (Real.log b)) ^ 2 ∧
        ∑ d ∈ A, (1 : ℚ) / d = (a : ℚ) / (b : ℚ) := by
  classical
  obtain ⟨E, x₀, hE, hx₀, hmain⟩ := uniform_rep
  obtain ⟨b₀, hb₀⟩ := exists_nat_gt (max x₀ 2)
  refine ⟨b₀, ?_⟩
  intro b a hb ha hab
  have hb₀x : x₀ < (b₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hb₀
  have hb₀2 : (2:ℝ) < (b₀ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hb₀
  have hb2 : 2 ≤ b := by
    have : (2:ℝ) < (b:ℝ) := lt_of_lt_of_le hb₀2 (by exact_mod_cast hb)
    exact_mod_cast le_of_lt this
  have hbx : x₀ ≤ (b : ℝ) := le_of_lt (lt_of_lt_of_le hb₀x (by exact_mod_cast hb))
  obtain ⟨B, H, hxB, hBx2, hdvdE, hndvdE, hnp, hRep, hH1, hcost⟩ :=
    hmain (b : ℝ) hbx 3 (by norm_num) (by decide)
  have hbB : b ≤ B := by exact_mod_cast hxB
  obtain ⟨F₁, F₂, hdisj, hF₁, hF₂, hc₁, hc₂, hsum, -⟩ :=
    quotient_remainder hb2 hbB hab hRep
  refine ⟨F₁ ∪ F₂, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact lt_trans Nat.zero_lt_one (hF₁ x hx).1
    · have := hF₂ x hx
      have : 1 ≤ B := hRep.1
      omega
  · have hcard : (F₁ ∪ F₂).card ≤ 2 * H := by
      have := Finset.card_union_le F₁ F₂
      omega
    have h1 : ((F₁ ∪ F₂).card : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast hcard
    calc ((F₁ ∪ F₂).card : ℝ) ≤ 2 * (H : ℝ) := h1
      _ ≤ 2 * (c0 * (Real.log (Real.log b)) ^ 2) := by linarith
      _ = 2 * c0 * (Real.log (Real.log b)) ^ 2 := by ring
  · rw [Finset.sum_union hdisj]
    exact hsum

/-- **Third main theorem.** There is a `k₀` such that for every `k ≥ k₀` and every integer
`2 ≤ b ≤ exp (exp (sqrt (k / (2 c₀))))` there is a set `A` of exactly `k` positive integers
with `b ∈ A` and `∑_{n ∈ A} 1/n = 1`. -/
theorem exists_egyptian_with_prescribed_denominator :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ b : ℕ, 2 ≤ b →
      (b : ℝ) ≤ Real.exp (Real.exp (Real.sqrt ((k : ℝ) / (2 * c0)))) →
      ∃ A : Finset ℕ, A.card = k ∧ (∀ d ∈ A, 0 < d) ∧ b ∈ A ∧
        ∑ d ∈ A, (1 : ℚ) / d = 1 := by
  classical
  obtain ⟨b₁, hb₁e, hb₁2, hb₁main⟩ := avoid_b
  refine ⟨b₁, ?_⟩
  intro k hk b hb2 hbound
  have hc0 : 0 < c0 := c0_pos
  -- produce a representation of `1` containing `b` and some larger integer
  have key : ∃ F : Finset ℕ, (∀ d ∈ F, 0 < d) ∧ (∑ d ∈ F, (1:ℚ)/d) = 1 ∧ b ∈ F ∧
      (∃ d ∈ F, b < d) ∧ F.card ≤ k := by
    by_cases hbig : b₁ ≤ b
    · obtain ⟨F, hpos, hsum, hbF, hbig', hcard⟩ := large_denominator hb₁2 hb₁main hbig
      refine ⟨F, hpos, hsum, hbF, hbig', ?_⟩
      -- the size bound
      have hbe : Real.exp (Real.exp 1) < (b : ℝ) :=
        lt_of_lt_of_le hb₁e (by exact_mod_cast hbig)
      have hll1 : 1 < Real.log (Real.log b) := one_lt_loglog hbe
      have hsqrt : Real.log (Real.log b) ≤ Real.sqrt ((k : ℝ) / (2 * c0)) := by
        have hb0 : (0:ℝ) < b := by positivity
        have h1 : Real.log b ≤ Real.exp (Real.sqrt ((k : ℝ) / (2 * c0))) := by
          have := Real.log_le_log hb0 hbound
          rwa [Real.log_exp] at this
        have hlogb0 : 0 < Real.log b := by
          have : (1:ℝ) < (b:ℝ) := by exact_mod_cast hb2.trans_lt' one_lt_two
          exact Real.log_pos this
        have := Real.log_le_log hlogb0 h1
        rwa [Real.log_exp] at this
      have hnn : (0:ℝ) ≤ (k : ℝ) / (2 * c0) := by positivity
      have hsq : (Real.log (Real.log b)) ^ 2 ≤ (k : ℝ) / (2 * c0) := by
        have h0 : (0:ℝ) ≤ Real.log (Real.log b) := le_of_lt (lt_trans zero_lt_one hll1)
        have := pow_le_pow_left₀ h0 hsqrt 2
        rwa [Real.sq_sqrt hnn] at this
      have hfinal : (F.card : ℝ) ≤ (k : ℝ) := by
        calc (F.card : ℝ) ≤ 2 * c0 * (Real.log (Real.log b)) ^ 2 := hcard
          _ ≤ 2 * c0 * ((k : ℝ) / (2 * c0)) := by
              have : (0:ℝ) < 2 * c0 := by linarith
              exact mul_le_mul_of_nonneg_left hsq (le_of_lt this)
          _ = (k : ℝ) := by field_simp
      exact_mod_cast hfinal
    · push_neg at hbig
      obtain ⟨F, hpos, hsum, hbF, hbig', hcard⟩ := fixed_denominator hb2
      exact ⟨F, hpos, hsum, hbF, hbig', by omega⟩
  obtain ⟨F, hpos, hsum, hbF, hbig', hcard⟩ := key
  obtain ⟨G, hG1, hG2, hG3, hG4, -⟩ := padding hb2 hpos hsum hbF hbig' hcard
  exact ⟨G, hG3, hG1, hG4, hG2⟩

#print axioms infinitely_many_divisor_representable
#print axioms exists_short_egyptian_fraction
#print axioms exists_egyptian_with_prescribed_denominator

end SDS
