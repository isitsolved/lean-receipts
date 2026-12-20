import Mathlib
import ATGBreakthroughs.ATGInputs

/-!
# Path 1 (Part 3): Local Root Bounds (Bezout, Hensel Lifting, CRT) & Divisor Bounds

Completely self-contained elementary algebraic number theory supporting the end-to-end
power-saving squarefree asymptotic in `Path1_SieveBridge.lean`:
1. `isCoprime_derivative_of_squarefree_Q` & `exists_bezout_deriv`:
   Any `ℚ`-squarefree `f ∈ ℤ[X]` satisfies `A · f + B · f' = R` in `ℤ[X]` for some `R ≥ 1`.
2. `eval_add_mod_sq`, `eval_sub_dvd`, & `hensel_lift_card_le`:
   Exact Taylor expansion mod `c²` and Hensel lifting fiber bound modulo `p^t` for ALL primes
   (good or bad) and ALL exponents `t ≥ 1`.
3. `rho_prime_pow_le_good` (`≤ deg f` for `p ∤ R · lc(f)`) and
   `rho_prime_pow_le_all` (`≤ p^{2 v_p(R) + 1}` for all primes `p`).
4. `rho_mul_of_coprime` (via `ZMod.chineseRemainder`) and `rho_sq_le_rpow`
   (`ρ_f(m²) ≤ C_ε · m^ε` for all `m ≥ 1`).
5. `divisor_count_le_rpow` (`τ(s) ≤ C_δ · s^δ` for all `s ≥ 1`).
-/

open scoped BigOperators
open Polynomial

namespace ATGBreakthroughs.Path1

/-- Solutions `a ∈ {0, ..., m - 1}` to `f(a) ≡ 0 (mod m)`. -/
def localRoots (f : Polynomial ℤ) (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter fun a => (m : ℤ) ∣ f.eval (a : ℤ)

/-- Local root count `ρ_f(m) = #{a mod m : m ∣ f(a)}`. -/
def rho (f : Polynomial ℤ) (m : ℕ) : ℕ :=
  (localRoots f m).card

/-! ## Elementary Nonnegative-Real Finset Product Helpers -/

lemma finset_prod_le_prod_real {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have ht_nonneg : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ht_le : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga ht_le ht_nonneg (le_trans hfa hga)

lemma finset_prod_le_of_subset_ge_one {ι : Type*} [DecidableEq ι] {s t : Finset ι} {g : ι → ℝ}
    (hst : s ⊆ t) (hg : ∀ x ∈ t, 1 ≤ g x) :
    ∏ x ∈ s, g x ≤ ∏ x ∈ t, g x := by
  have hsplit : (∏ x ∈ t \ s, g x) * ∏ x ∈ s, g x = ∏ x ∈ t, g x := Finset.prod_sdiff hst
  have hs_nonneg : 0 ≤ ∏ x ∈ s, g x :=
    Finset.prod_nonneg fun x hx => le_trans (by norm_num) (hg x (hst hx))
  have hdiff_ge1 : 1 ≤ ∏ x ∈ t \ s, g x := by
    simpa using finset_prod_le_prod_real (s := t \ s) (f := fun _ => (1 : ℝ)) (g := g)
      (fun _ _ => by norm_num) (fun x hx => hg x (Finset.mem_sdiff.mp hx).1)
  rw [← hsplit]
  exact le_mul_of_one_le_left hs_nonneg hdiff_ge1

/-! ## Step 1: Bezout Identity `A · f + B · f' = R` over `ℤ[X]` -/

/-- Over `ℚ` (characteristic 0), every squarefree polynomial is coprime to its derivative. -/
lemma isCoprime_derivative_of_squarefree_Q {p : Polynomial ℚ} (hsqf : Squarefree p) :
    IsCoprime p (derivative p) := by
  set g := EuclideanDomain.gcd p (derivative p)
  have hg_dvd_p : g ∣ p := EuclideanDomain.gcd_dvd_left p (derivative p)
  have hg_dvd_dp : g ∣ derivative p := EuclideanDomain.gcd_dvd_right p (derivative p)
  have hg_ne : g ≠ 0 := fun h0 => hsqf.ne_zero (zero_dvd_iff.mp (h0 ▸ hg_dvd_p))
  have hg_unit : IsUnit g := by
    by_contra hnu
    obtain ⟨u, hu_irr, hu_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg_ne
    have hu_prime : Prime u := UniqueFactorizationMonoid.irreducible_iff_prime.mp hu_irr
    have hup : u ∣ p := dvd_trans hu_dvd hg_dvd_p
    have hudp : u ∣ derivative p := dvd_trans hu_dvd hg_dvd_dp
    rcases hup with ⟨q, hq⟩
    have hder : derivative p = derivative u * q + u * derivative q := by
      rw [hq, derivative_mul]
    have hu_mul : u ∣ derivative u * q := by
      have h1 : u ∣ derivative u * q + u * derivative q := hder ▸ hudp
      have h2 : u ∣ u * derivative q := dvd_mul_right u _
      have hsub := dvd_sub h1 h2
      simpa using hsub
    rcases hu_prime.dvd_or_dvd hu_mul with hudu | huq
    · have hu_deg1 : 1 ≤ u.natDegree := by
        by_contra hlt
        have hd0 : u.natDegree = 0 := by omega
        have huC : u = C (u.coeff 0) := eq_C_of_natDegree_eq_zero hd0
        have hc0 : u.coeff 0 ≠ 0 := fun h0 => hu_irr.ne_zero (by rw [huC, h0, C_0])
        exact hu_irr.not_isUnit (huC ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
      have hdu_ne : derivative u ≠ 0 := by
        intro h0
        have hcoeff := congrArg (fun r => r.coeff (u.natDegree - 1)) h0
        rw [coeff_derivative, coeff_zero] at hcoeff
        have hsub : u.natDegree - 1 + 1 = u.natDegree := by omega
        have hcast : ((u.natDegree - 1 : ℕ) : ℚ) + 1 = (u.natDegree : ℚ) := by
          rw [Nat.cast_sub hu_deg1]; norm_num
        rw [hsub, hcast] at hcoeff
        have hlc_ne : u.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hu_irr.ne_zero
        have hdeg_ne : (u.natDegree : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hzero : u.leadingCoeff * (u.natDegree : ℚ) = 0 := hcoeff
        exact mul_ne_zero hlc_ne hdeg_ne hzero
      have hle : u.natDegree ≤ (derivative u).natDegree := natDegree_le_of_dvd hudu hdu_ne
      have hlt : (derivative u).natDegree < u.natDegree :=
        lt_of_le_of_lt (natDegree_derivative_le u) (by omega)
      omega
    · exact hu_irr.not_isUnit (hsqf u (hq ▸ mul_dvd_mul_left u huq))
  rcases hg_unit with ⟨e, he⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab p (derivative p)
  refine ⟨(e⁻¹ : (Polynomial ℚ)ˣ) * EuclideanDomain.gcdA p (derivative p),
    (e⁻¹ : (Polynomial ℚ)ˣ) * EuclideanDomain.gcdB p (derivative p), ?_⟩
  have h1 : (e⁻¹ : (Polynomial ℚ)ˣ) * (e : Polynomial ℚ) = 1 := Units.inv_mul e
  calc
    ((e⁻¹ : (Polynomial ℚ)ˣ) * EuclideanDomain.gcdA p (derivative p)) * p +
        ((e⁻¹ : (Polynomial ℚ)ˣ) * EuclideanDomain.gcdB p (derivative p)) * derivative p
        = (e⁻¹ : (Polynomial ℚ)ˣ) * (p * EuclideanDomain.gcdA p (derivative p) +
            derivative p * EuclideanDomain.gcdB p (derivative p)) := by ring
    _ = (e⁻¹ : (Polynomial ℚ)ˣ) * g := by rw [← hbez]
    _ = (e⁻¹ : (Polynomial ℚ)ˣ) * (e : Polynomial ℚ) := by rw [he]
    _ = 1 := h1

/-- Clearing denominators of a polynomial in `ℚ[X]` yields an integer polynomial
whose cast to `ℚ[X]` equals `C (D : ℚ) * U`. -/
lemma exists_clear_denoms (U : Polynomial ℚ) :
    ∃ (D : ℕ) (A : Polynomial ℤ), 1 ≤ D ∧ A.map (Int.castRingHom ℚ) = C (D : ℚ) * U := by
  set D : ℕ := U.support.prod (fun i => (U.coeff i).den)
  have hD_pos : 1 ≤ D := Finset.prod_pos fun i _ => (U.coeff i).den_pos
  set A : Polynomial ℤ :=
    ∑ i ∈ U.support, C (((D / (U.coeff i).den : ℕ) : ℤ) * (U.coeff i).num) * X ^ i
  refine ⟨D, A, hD_pos, ?_⟩
  ext k
  rw [coeff_map, coeff_C_mul, Int.coe_castRingHom]
  have hcoeffA : A.coeff k =
      if k ∈ U.support then (((D / (U.coeff k).den : ℕ) : ℤ) * (U.coeff k).num) else 0 := by
    unfold A
    rw [finsetSum_coeff]
    have hterm : ∀ i ∈ U.support,
        (C (((D / (U.coeff i).den : ℕ) : ℤ) * (U.coeff i).num) * X ^ i).coeff k =
          if i = k then (((D / (U.coeff i).den : ℕ) : ℤ) * (U.coeff i).num) else 0 := by
      intro i _
      rw [coeff_C_mul, coeff_X_pow]
      by_cases hik : i = k
      · subst hik; simp
      · have hki : k ≠ i := Ne.symm hik
        simp [hik, hki]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' U.support k]
  rw [hcoeffA]
  by_cases hk : k ∈ U.support
  · simp only [hk, ↓reduceIte]
    push_cast
    have hdvd : (U.coeff k).den ∣ D := Finset.dvd_prod_of_mem _ hk
    have hmul : ((D / (U.coeff k).den : ℕ) : ℚ) * ((U.coeff k).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hrat : (U.coeff k) * ((U.coeff k).den : ℚ) = ((U.coeff k).num : ℚ) :=
      Rat.mul_den_eq_num (U.coeff k)
    calc
      ((D / (U.coeff k).den : ℕ) : ℚ) * ((U.coeff k).num : ℚ)
          = ((D / (U.coeff k).den : ℕ) : ℚ) * ((U.coeff k) * ((U.coeff k).den : ℚ)) := by
              rw [hrat]
      _ = (((D / (U.coeff k).den : ℕ) : ℚ) * ((U.coeff k).den : ℚ)) * U.coeff k := by ring
      _ = (D : ℚ) * U.coeff k := by rw [hmul]
  · simp only [hk, ↓reduceIte, Int.cast_zero]
    have h0 : U.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    simp [h0]

/-- **Lemma L1 (Integral Bezout Resultant Identity)**:
For any `f ∈ ℤ[X]` squarefree over `ℚ`, there exist `R ≥ 1` and `A, B ∈ ℤ[X]` with
`A · f + B · f' = C (R : ℤ)`. -/
theorem exists_bezout_deriv {f : Polynomial ℤ}
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ))) :
    ∃ (R : ℕ) (A B : Polynomial ℤ), 1 ≤ R ∧ A * f + B * derivative f = C (R : ℤ) := by
  obtain ⟨U, V, hUV⟩ := isCoprime_derivative_of_squarefree_Q hsqf
  obtain ⟨D₁, A₁, hD₁, hA₁⟩ := exists_clear_denoms U
  obtain ⟨D₂, B₁, hD₂, hB₁⟩ := exists_clear_denoms V
  refine ⟨D₁ * D₂, C (D₂ : ℤ) * A₁, C (D₁ : ℤ) * B₁, Nat.mul_pos hD₁ hD₂, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have hmap_der : (derivative f).map (Int.castRingHom ℚ) = derivative (f.map (Int.castRingHom ℚ)) :=
    (derivative_map f (Int.castRingHom ℚ)).symm
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, hmap_der,
    hA₁, hB₁]
  calc
    C (D₂ : ℚ) * (C (D₁ : ℚ) * U) * f.map (Int.castRingHom ℚ) +
        C (D₁ : ℚ) * (C (D₂ : ℚ) * V) * derivative (f.map (Int.castRingHom ℚ))
        = C (D₁ : ℚ) * C (D₂ : ℚ) *
            (U * f.map (Int.castRingHom ℚ) + V * derivative (f.map (Int.castRingHom ℚ))) := by ring
    _ = C (D₁ : ℚ) * C (D₂ : ℚ) * 1 := by rw [hUV]
    _ = C (((D₁ * D₂ : ℕ) : ℤ) : ℚ) := by rw [mul_one, ← C_mul]; push_cast; rfl

/-! ## Step 2: Exact Taylor Expansion & Universal Hensel Prime-Power Bound -/

/-- Exact Taylor identity mod `c²`: `c² ∣ f(a + c) - f(a) - c · f'(a)` for all `f ∈ ℤ[X]`. -/
lemma eval_add_mod_sq (f : Polynomial ℤ) (a c : ℤ) :
    c ^ 2 ∣ f.eval (a + c) - f.eval a - c * (derivative f).eval a := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [eval_add, derivative_add]
    have hrearr :
        p.eval (a + c) + q.eval (a + c) - (p.eval a + q.eval a) -
          c * ((derivative p).eval a + (derivative q).eval a) =
        (p.eval (a + c) - p.eval a - c * (derivative p).eval a) +
        (q.eval (a + c) - q.eval a - c * (derivative q).eval a) := by ring
    rw [hrearr]
    exact dvd_add ihp ihq
  | monomial n r =>
    have hpow : ∀ k : ℕ, c ^ 2 ∣ (a + c) ^ k - a ^ k - c * ((k : ℤ) * a ^ (k - 1)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        cases k with
        | zero => simp
        | succ m =>
          have hid :
              (a + c) ^ (m + 1 + 1) - a ^ (m + 1 + 1) -
                c * (((m + 1 + 1 : ℕ) : ℤ) * a ^ (m + 1)) =
              (a + c) * ((a + c) ^ (m + 1) - a ^ (m + 1) -
                c * (((m + 1 : ℕ) : ℤ) * a ^ m)) +
              c ^ 2 * (((m + 1 : ℕ) : ℤ) * a ^ m) := by
            push_cast
            ring
          have hsub : m + 1 + 1 - 1 = m + 1 := rfl
          rw [hsub, hid]
          exact dvd_add (dvd_mul_of_dvd_right ih (a + c)) (dvd_mul_right (c ^ 2) _)
    simp only [eval_monomial, derivative_monomial]
    have hrearr :
        r * (a + c) ^ n - r * a ^ n - c * (r * (n : ℤ) * a ^ (n - 1)) =
        r * ((a + c) ^ n - a ^ n - c * ((n : ℤ) * a ^ (n - 1))) := by ring
    rw [hrearr]
    exact dvd_mul_of_dvd_right (hpow n) r

/-- Immediate congruence consequence: `(a - b) ∣ f(a) - f(b)` for all `f ∈ ℤ[X]`. -/
lemma eval_sub_dvd (f : Polynomial ℤ) (a b : ℤ) :
    (a - b) ∣ (f.eval a - f.eval b) := by
  have h1 := eval_add_mod_sq f b (a - b)
  have hba : b + (a - b) = a := by ring
  rw [hba] at h1
  have h2 : (a - b) ∣ f.eval a - f.eval b - (a - b) * (derivative f).eval b :=
    dvd_trans (dvd_pow_self (a - b) (by norm_num : 2 ≠ 0)) h1
  have h3 := dvd_add h2 (dvd_mul_right (a - b) ((derivative f).eval b))
  simpa using h3

/-- **Universal Hensel Fiber Bound**:
If `A · f + B · f' = C (R : ℤ)` with `p` prime and `¬ p^{e+1} ∣ R`, then for every `t : ℕ`
and every residue class `r`, at most `p^e` roots of `f` mod `p^t` satisfy `a ≡ r (mod p^{e+1})`. -/
lemma hensel_lift_card_le {f A B : Polynomial ℤ} {R p e t : ℕ}
    (hbez : A * f + B * derivative f = C (R : ℤ))
    (hp : p.Prime) (hR : ¬ p ^ (e + 1) ∣ R) (r : ℕ) :
    ((localRoots f (p ^ t)).filter (fun a => a % p ^ (e + 1) = r)).card ≤ p ^ e := by
  set F := (localRoots f (p ^ t)).filter (fun a => a % p ^ (e + 1) = r)
  by_cases hte : t ≤ e + 1
  · have hcard_le1 : F.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      have ha_lt : a < p ^ t := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      have hb_lt : b < p ^ t := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
      have hpow_le : p ^ t ≤ p ^ (e + 1) := Nat.pow_le_pow_right hp.pos hte
      have ha_mod : a % p ^ (e + 1) = r := (Finset.mem_filter.mp ha).2
      have hb_mod : b % p ^ (e + 1) = r := (Finset.mem_filter.mp hb).2
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le ha_lt hpow_le)] at ha_mod
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hb_lt hpow_le)] at hb_mod
      omega
    exact le_trans hcard_le1 (Nat.one_le_pow e p hp.pos)
  · by_cases hFempty : F = ∅
    · simp [hFempty]
    obtain ⟨a₀, ha₀F⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
    have hcongr : ∀ b ∈ F, b % p ^ (t - e) = a₀ % p ^ (t - e) := by
      intro b hbF
      have hpair : ∀ x y : ℕ, x ∈ F → y ∈ F → x ≤ y → p ^ (t - e) ∣ y - x := by
        intro x y hxF hyF hxy
        by_contra hnotdvd
        set diff := y - x
        have hdiff_ne : diff ≠ 0 := fun h0 => hnotdvd (by simp [diff, h0])
        have hx_mod : x % p ^ (e + 1) = r := (Finset.mem_filter.mp hxF).2
        have hy_mod : y % p ^ (e + 1) = r := (Finset.mem_filter.mp hyF).2
        have hpe1_dvd_diff : p ^ (e + 1) ∣ diff := by
          have h1 : x % p ^ (e + 1) = y % p ^ (e + 1) := hx_mod.trans hy_mod.symm
          exact (Nat.modEq_iff_dvd' hxy).mp h1
        set s := diff.factorization p
        have hs_ge : e + 1 ≤ s :=
          (hp.pow_dvd_iff_le_factorization hdiff_ne).mp hpe1_dvd_diff
        have hs_lt : s < t - e := by
          by_contra hge
          apply hnotdvd
          exact (hp.pow_dvd_iff_le_factorization hdiff_ne).mpr (by omega)
        have hps_dvd : p ^ s ∣ diff := Nat.ordProj_dvd diff p
        set u := diff / p ^ s
        have hdiff_eq : p ^ s * u = diff := Nat.mul_div_cancel' hps_dvd
        have hnot_pu : ¬ p ∣ u := by
          intro hpu
          have hps1 : p ^ (s + 1) ∣ diff := by
            rw [← hdiff_eq, pow_succ]
            exact Nat.mul_dvd_mul_left (p ^ s) hpu
          have := (hp.pow_dvd_iff_le_factorization hdiff_ne).mp hps1
          omega
        have htay := eval_add_mod_sq f (x : ℤ) (diff : ℤ)
        have hy_eq_Z : (x : ℤ) + (diff : ℤ) = (y : ℤ) := by
          have : x + diff = y := Nat.add_sub_of_le hxy
          exact_mod_cast this
        rw [hy_eq_Z] at htay
        have hse1_le_t : s + e + 1 ≤ t := by omega
        have hse1_le_2s : s + e + 1 ≤ 2 * s := by omega
        have hpx : ((p ^ t : ℕ) : ℤ) ∣ f.eval (x : ℤ) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hxF).1).2
        have hpy : ((p ^ t : ℕ) : ℤ) ∣ f.eval (y : ℤ) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hyF).1).2
        have hdvd_x : ((p ^ (s + e + 1) : ℕ) : ℤ) ∣ f.eval (x : ℤ) :=
          dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hse1_le_t)) hpx
        have hdvd_y : ((p ^ (s + e + 1) : ℕ) : ℤ) ∣ f.eval (y : ℤ) :=
          dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hse1_le_t)) hpy
        have hdvd_c2 : ((p ^ (s + e + 1) : ℕ) : ℤ) ∣ (diff : ℤ) ^ 2 := by
          have h1 : p ^ (s + e + 1) ∣ p ^ (2 * s) := Nat.pow_dvd_pow p hse1_le_2s
          have h2 : p ^ (2 * s) ∣ diff ^ 2 := by
            rw [two_mul, pow_add, sq]
            exact Nat.mul_dvd_mul hps_dvd hps_dvd
          have h3 : ((p ^ (s + e + 1) : ℕ) : ℤ) ∣ ((diff ^ 2 : ℕ) : ℤ) :=
            Int.natCast_dvd_natCast.mpr (dvd_trans h1 h2)
          simpa using h3
        have hdvd_rem : ((p ^ (s + e + 1) : ℕ) : ℤ) ∣
            f.eval (y : ℤ) - f.eval (x : ℤ) - (diff : ℤ) * (derivative f).eval (x : ℤ) :=
          dvd_trans hdvd_c2 htay
        have hdvd_term : ((p ^ (s + e + 1) : ℕ) : ℤ) ∣ (diff : ℤ) * (derivative f).eval (x : ℤ) := by
          have h1 := dvd_sub (dvd_sub hdvd_y hdvd_x) hdvd_rem
          have hrearr :
              f.eval (y : ℤ) - f.eval (x : ℤ) -
                (f.eval (y : ℤ) - f.eval (x : ℤ) - (diff : ℤ) * (derivative f).eval (x : ℤ)) =
              (diff : ℤ) * (derivative f).eval (x : ℤ) := by ring
          rwa [hrearr] at h1
        have hmul_eq : ((p ^ (s + e + 1) : ℕ) : ℤ) =
            ((p ^ s : ℕ) : ℤ) * ((p ^ (e + 1) : ℕ) : ℤ) := by
          have : s + e + 1 = s + (e + 1) := by omega
          rw [this, pow_add]; push_cast; rfl
        have hdiff_Z : (diff : ℤ) = ((p ^ s : ℕ) : ℤ) * (u : ℤ) := by
          exact_mod_cast hdiff_eq.symm
        rw [hmul_eq, hdiff_Z, mul_assoc] at hdvd_term
        have hps_ne_Z : ((p ^ s : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero s hp.ne_zero)
        have hpe1_mul : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (u : ℤ) * (derivative f).eval (x : ℤ) :=
          (mul_dvd_mul_iff_left hps_ne_Z).mp hdvd_term
        have hpe1_der : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (derivative f).eval (x : ℤ) := by
          have hcop : Nat.Coprime (p ^ (e + 1)) u :=
            (hp.coprime_iff_not_dvd.mpr hnot_pu).pow_left (e + 1)
          have hnat_dvd : p ^ (e + 1) ∣ u * ((derivative f).eval (x : ℤ)).natAbs := by
            have h1 := Int.dvd_natAbs.mpr hpe1_mul
            rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
            exact Int.natCast_dvd_natCast.mp h1
          have h2 : p ^ (e + 1) ∣ ((derivative f).eval (x : ℤ)).natAbs :=
            hcop.dvd_of_dvd_mul_left hnat_dvd
          exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h2)
        have hpe1_f : ((p ^ (e + 1) : ℕ) : ℤ) ∣ f.eval (x : ℤ) :=
          dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p (by omega))) hpx
        have hbez_eval : A.eval (x : ℤ) * f.eval (x : ℤ) +
            B.eval (x : ℤ) * (derivative f).eval (x : ℤ) = (R : ℤ) := by
          have := congrArg (fun g => g.eval (x : ℤ)) hbez
          simpa [eval_add, eval_mul, eval_C] using this
        have hpe1_R_Z : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (R : ℤ) := by
          rw [← hbez_eval]
          exact dvd_add (dvd_mul_of_dvd_right hpe1_f _) (dvd_mul_of_dvd_right hpe1_der _)
        exact hR (Int.natCast_dvd_natCast.mp hpe1_R_Z)
      rcases le_total a₀ b with hle | hle
      · exact ((Nat.modEq_iff_dvd' hle).mpr (hpair a₀ b ha₀F hbF hle)).symm
      · exact (Nat.modEq_iff_dvd' hle).mpr (hpair b a₀ hbF ha₀F hle)
    have hmaps : ∀ b ∈ F, b / p ^ (t - e) ∈ Finset.range (p ^ e) := by
      intro b hb
      rw [Finset.mem_range]
      have hb_lt : b < p ^ t := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
      have hsplit : p ^ t = p ^ (t - e) * p ^ e := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hsplit] at hb_lt
      exact Nat.div_lt_of_lt_mul hb_lt
    have hinj : Set.InjOn (fun b => b / p ^ (t - e)) (F : Set ℕ) := by
      intro x hx y hy hdiv
      have hmx := hcongr x hx
      have hmy := hcongr y hy
      have hx_eq := Nat.div_add_mod x (p ^ (t - e))
      have hy_eq := Nat.div_add_mod y (p ^ (t - e))
      have hdiv' : x / p ^ (t - e) = y / p ^ (t - e) := hdiv
      rw [← hx_eq, ← hy_eq, hdiv', hmx, hmy]
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn _ hmaps hinj

/-- Helper: evaluation of `f.map (Int.castRingHom R)` at `(n : R)` equals `(f.eval n : R)`. -/
lemma eval_map_intCast_nat {R : Type*} [CommRing R] (f : Polynomial ℤ) (n : ℕ) :
    (f.map (Int.castRingHom R)).eval (n : R) = ((f.eval (n : ℤ) : ℤ) : R) := by
  have h := Polynomial.hom_eval₂ f (RingHom.id ℤ) (Int.castRingHom R) (n : ℤ)
  rw [eval_map]
  simp only [RingHom.comp_id, map_natCast, Polynomial.eval₂_id, Int.coe_castRingHom] at h
  exact h.symm

/-- Bound on roots of `f` modulo a good prime `p` (`p ∤ lc(f)`): `rho f p ≤ f.natDegree`. -/
lemma rho_prime_le_deg {f : Polynomial ℤ} {p : ℕ} (hp : p.Prime)
    (hlc : ¬ p ∣ f.leadingCoeff.natAbs) :
    rho f p ≤ f.natDegree := by
  have : Fact p.Prime := ⟨hp⟩
  set fp : Polynomial (ZMod p) := f.map (Int.castRingHom (ZMod p))
  have hfp_ne : fp ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun g => g.coeff f.natDegree) h0
    rw [coeff_map, coeff_zero, Int.coe_castRingHom] at hcoeff
    have hdvd : (p : ℤ) ∣ f.leadingCoeff :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd f.leadingCoeff p).mp hcoeff
    exact hlc (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd))
  have hfp_deg : fp.natDegree ≤ f.natDegree := natDegree_map_le
  have hmaps : ∀ a ∈ localRoots f p, ((a : ℕ) : ZMod p) ∈ fp.roots.toFinset := by
    intro a ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hfp_ne, Polynomial.IsRoot.def]
    have hdvd : (p : ℤ) ∣ f.eval (a : ℤ) := (Finset.mem_filter.mp ha).2
    rw [eval_map_intCast_nat]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  have hinj : Set.InjOn (fun a : ℕ => (a : ZMod p)) (localRoots f p : Set ℕ) := by
    intro a ha b hb heq
    have ha_lt : a < p := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb_lt : b < p := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval
    exact hval
  have hcard1 : rho f p ≤ fp.roots.toFinset.card :=
    Finset.card_le_card_of_injOn _ hmaps hinj
  have hcard2 : fp.roots.toFinset.card ≤ fp.roots.card := Multiset.toFinset_card_le _
  exact le_trans hcard1 (le_trans hcard2 (le_trans (Polynomial.card_roots' fp) hfp_deg))

/-- **Good-Prime Hensel Bound**: if `p ∤ R` and `p ∤ lc(f)`, then `rho f (p^t) ≤ f.natDegree`
for ALL `t ≥ 1`. -/
theorem rho_prime_pow_le_good {f A B : Polynomial ℤ} {R p t : ℕ}
    (hbez : A * f + B * derivative f = C (R : ℤ))
    (hp : p.Prime) (hR : ¬ p ∣ R) (hlc : ¬ p ∣ f.leadingCoeff.natAbs) (ht : 1 ≤ t) :
    rho f (p ^ t) ≤ f.natDegree := by
  have hmaps : ∀ a ∈ localRoots f (p ^ t), a % p ∈ localRoots f p := by
    intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hp.pos), ?_⟩
    have hdvd_pt : ((p ^ t : ℕ) : ℤ) ∣ f.eval (a : ℤ) := (Finset.mem_filter.mp ha).2
    have hdvd_p : (p : ℤ) ∣ f.eval (a : ℤ) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))) hdvd_pt
    have hdiv_step : (p : ℤ) ∣ ((a : ℤ) - ((a % p : ℕ) : ℤ)) := by
      refine ⟨(a / p : ℕ), ?_⟩
      have h := Nat.div_add_mod a p
      have hZ : (p : ℤ) * ((a / p : ℕ) : ℤ) + ((a % p : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast h
      linarith
    have hsub : (p : ℤ) ∣ f.eval (a : ℤ) - f.eval ((a % p : ℕ) : ℤ) :=
      dvd_trans hdiv_step (eval_sub_dvd f (a : ℤ) ((a % p : ℕ) : ℤ))
    have h1 := dvd_sub hdvd_p hsub
    simpa using h1
  have hinj : Set.InjOn (fun a => a % p) (localRoots f (p ^ t) : Set ℕ) := by
    intro a ha b hb heq
    have hfib := hensel_lift_card_le (e := 0) (t := t) hbez hp (by simpa using hR) (a % p)
    rw [pow_zero] at hfib
    have ha' : a ∈ (localRoots f (p ^ t)).filter (fun x => x % p ^ 1 = a % p) := by
      rw [pow_one]; exact Finset.mem_filter.mpr ⟨ha, rfl⟩
    have hb' : b ∈ (localRoots f (p ^ t)).filter (fun x => x % p ^ 1 = a % p) := by
      rw [pow_one]; exact Finset.mem_filter.mpr ⟨hb, heq.symm⟩
    exact Finset.card_le_one.mp hfib a ha' b hb'
  exact le_trans (Finset.card_le_card_of_injOn _ hmaps hinj) (rho_prime_le_deg hp hlc)

/-- **Universal Prime-Power Bound (Good OR Bad Primes)**:
For EVERY prime `p` and EVERY `t : ℕ`, `rho f (p^t) ≤ p^(2 * R.factorization p + 1)`. -/
theorem rho_prime_pow_le_all {f A B : Polynomial ℤ} {R p t : ℕ}
    (hbez : A * f + B * derivative f = C (R : ℤ)) (hRpos : 1 ≤ R) (hp : p.Prime) :
    rho f (p ^ t) ≤ p ^ (2 * R.factorization p + 1) := by
  set e := R.factorization p
  have hnotdvd : ¬ p ^ (e + 1) ∣ R := Nat.pow_succ_factorization_not_dvd (by omega) hp
  have hpart : (localRoots f (p ^ t)).card =
      ∑ r ∈ Finset.range (p ^ (e + 1)),
        ((localRoots f (p ^ t)).filter (fun a => a % p ^ (e + 1) = r)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro ha
        exact ⟨a % p ^ (e + 1), Nat.mod_lt a (pow_pos hp.pos _), ha, rfl⟩
      · rintro ⟨_, _, ha, _⟩; exact ha
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro a _ h1 h2
      exact hne (h1.symm.trans h2)
  unfold rho
  rw [hpart]
  calc
    ∑ r ∈ Finset.range (p ^ (e + 1)),
        ((localRoots f (p ^ t)).filter (fun a => a % p ^ (e + 1) = r)).card
        ≤ ∑ _r ∈ Finset.range (p ^ (e + 1)), p ^ e :=
          Finset.sum_le_sum fun r _ => hensel_lift_card_le hbez hp hnotdvd r
    _ = p ^ (e + 1) * p ^ e := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = p ^ (2 * e + 1) := by rw [← pow_add]; congr 1; omega

/-! ## Step 3: CRT Multiplicativity of `rho f` -/

lemma rho_eq_card_zmod (f : Polynomial ℤ) {m : ℕ} [NeZero m] :
    rho f m = (Finset.univ.filter fun x : ZMod m =>
      (f.map (Int.castRingHom (ZMod m))).eval x = 0).card := by
  unfold rho
  refine Finset.card_bij (fun a _ => (a : ZMod m)) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hdvd : (m : ℤ) ∣ f.eval (a : ℤ) := (Finset.mem_filter.mp ha).2
    rw [eval_map_intCast_nat]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hdvd
  · intro a ha b hb heq
    have ha_lt : a < m := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb_lt : b < m := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval
    exact hval
  · intro x hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    rw [localRoots, Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt x, ?_⟩
    have hx0 : (f.map (Int.castRingHom (ZMod m))).eval x = 0 := (Finset.mem_filter.mp hx).2
    have heval := eval_map_intCast_nat (R := ZMod m) f x.val
    rw [ZMod.natCast_zmod_val] at heval
    rw [heval] at hx0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hx0

/-- **Lemma L2 (CRT Multiplicativity)**:
For coprime `m, n ≥ 1`, `rho f (m * n) = rho f m * rho f n`. -/
theorem rho_mul_of_coprime (f : Polynomial ℤ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m n) :
    rho f (m * n) = rho f m * rho f n := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  rw [rho_eq_card_zmod f, rho_eq_card_zmod f, rho_eq_card_zmod f]
  rw [← Finset.card_product]
  set e := ZMod.chineseRemainder hcop
  have heval_iff : ∀ x : ZMod (m * n),
      (f.map (Int.castRingHom (ZMod (m * n)))).eval x = 0 ↔
        (f.map (Int.castRingHom (ZMod m))).eval (e x).1 = 0 ∧
        (f.map (Int.castRingHom (ZMod n))).eval (e x).2 = 0 := by
    intro x
    have hmap1 : (e ((f.map (Int.castRingHom (ZMod (m * n)))).eval x)).1 =
        (f.map (Int.castRingHom (ZMod m))).eval (e x).1 := by
      have h1 := Polynomial.hom_eval₂ f (Int.castRingHom (ZMod (m * n)))
        ((RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom) x
      have hhom : ((RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom).comp
          (Int.castRingHom (ZMod (m * n))) = Int.castRingHom (ZMod m) := by
        ext z; simp
      rw [eval_map, eval_map, ← hhom]
      exact h1
    have hmap2 : (e ((f.map (Int.castRingHom (ZMod (m * n)))).eval x)).2 =
        (f.map (Int.castRingHom (ZMod n))).eval (e x).2 := by
      have h1 := Polynomial.hom_eval₂ f (Int.castRingHom (ZMod (m * n)))
        ((RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom) x
      have hhom : ((RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom).comp
          (Int.castRingHom (ZMod (m * n))) = Int.castRingHom (ZMod n) := by
        ext z; simp
      rw [eval_map, eval_map, ← hhom]
      exact h1
    constructor
    · intro h0
      rw [← hmap1, ← hmap2, h0, map_zero]
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      apply e.injective
      rw [map_zero]
      exact Prod.ext (hmap1.trans h1) (hmap2.trans h2)
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    have h0 := (heval_iff x).mp (Finset.mem_filter.mp hx).2
    exact ⟨⟨Finset.mem_univ _, h0.1⟩, ⟨Finset.mem_univ _, h0.2⟩⟩
  · intro x _ y _ heq
    exact e.injective heq
  · intro p hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (heval_iff (e.symm p)).mpr ?_⟩
    rw [e.apply_symm_apply]
    exact ⟨hp.1.2, hp.2.2⟩

/-- Factorization formula: `rho f (m^2) = ∏ p ∈ m.primeFactors, rho f (p^(2 * m.factorization p))`. -/
lemma rho_sq_eq_prod_primeFactors (f : Polynomial ℤ) {m : ℕ} (hm : 1 ≤ m) :
    rho f (m ^ 2) = ∏ p ∈ m.primeFactors, rho f (p ^ (2 * m.factorization p)) := by
  have hm0 : m ≠ 0 := by omega
  have hgen : ∀ (s : Finset ℕ) (k : ℕ → ℕ),
      (∀ p ∈ s, p.Prime) →
      rho f (∏ p ∈ s, p ^ k p) = ∏ p ∈ s, rho f (p ^ k p) := by
    classical
    intro s k hprime
    induction s using Finset.induction_on with
    | empty =>
      simp [rho, localRoots]
    | @insert p t hp_not ih =>
      rw [Finset.prod_insert hp_not, Finset.prod_insert hp_not]
      have hp : p.Prime := hprime p (Finset.mem_insert_self p t)
      have ht_prime : ∀ q ∈ t, q.Prime := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime (p ^ k p) (∏ q ∈ t, q ^ k q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq' := ht_prime q hq
        have hne : p ≠ q := fun h => hp_not (h ▸ hq)
        exact ((hp.coprime_iff_not_dvd).mpr fun h =>
          hne ((Nat.prime_dvd_prime_iff_eq hp hq').mp h)).pow _ _
      have hpos1 : 1 ≤ p ^ k p := pow_pos hp.pos _
      have hpos2 : 1 ≤ ∏ q ∈ t, q ^ k q := Finset.prod_pos fun q hq => pow_pos (ht_prime q hq).pos _
      rw [rho_mul_of_coprime f hpos1 hpos2 hcop, ih ht_prime]
  have hprod_m : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
    (Nat.prod_primeFactors_pow_factorization hm0).symm
  have hprod_m2 : ∏ p ∈ m.primeFactors, p ^ (2 * m.factorization p) = m ^ 2 := by
    calc
      ∏ p ∈ m.primeFactors, p ^ (2 * m.factorization p)
          = ∏ p ∈ m.primeFactors, (p ^ m.factorization p) ^ 2 := by
              refine Finset.prod_congr rfl fun p _ => by rw [mul_comm, pow_mul]
      _ = (∏ p ∈ m.primeFactors, p ^ m.factorization p) ^ 2 := Finset.prod_pow _ _ _
      _ = m ^ 2 := by rw [hprod_m]
  rw [← hprod_m2]
  exact hgen m.primeFactors (fun p => 2 * m.factorization p)
    (fun p hp => Nat.prime_of_mem_primeFactors hp)

/-! ## Step 4: Global `m^ε` Bounds on `ρ_f(m²)` and Divisor Function `τ(s)` -/

/-- **Lemma L3 (Global Sub-Polynomial Bound on `ρ_f(m²)`)**:
For any `ℚ`-squarefree `f ∈ ℤ[X]` and any `ε > 0`, there exists `C > 0` such that
`rho f (m^2) ≤ C · m^ε` for ALL `m ≥ 1` (squarefree or not!). -/
theorem rho_sq_le_rpow {f : Polynomial ℤ}
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → (rho f (m ^ 2) : ℝ) ≤ C * (m : ℝ) ^ ε := by
  classical
  obtain ⟨R, A, B, hRpos, hbez⟩ := exists_bezout_deriv hsqf
  have hf_ne : f ≠ 0 := fun h0 => hsqf.ne_zero (by simp [h0])
  have hlc_pos : 1 ≤ f.leadingCoeff.natAbs := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hf_ne)
  set d := max 1 f.natDegree
  set P_bad : Finset ℕ := (R * f.leadingCoeff.natAbs).primeFactors
  set P_small : Finset ℕ := (Finset.range (⌈((d : ℝ) ^ (1 / ε))⌉₊ + 1)).filter Nat.Prime
  set C_bad : ℝ := ∏ p ∈ P_bad, ((p : ℝ) ^ (2 * R.factorization p + 1))
  set C_small : ℝ := ((d : ℝ) ^ P_small.card)
  have hCbad_pos : 0 < C_bad := Finset.prod_pos fun p hp =>
    pow_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos) _
  have hCsmall_pos : 0 < C_small := pow_pos (Nat.cast_pos.mpr (by omega : 0 < d)) _
  refine ⟨C_bad * C_small, mul_pos hCbad_pos hCsmall_pos, fun m hm => ?_⟩
  rw [rho_sq_eq_prod_primeFactors f hm]
  have hm0 : m ≠ 0 := by omega
  have hm_prod : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm0
  have hm_rpow : (m : ℝ) ^ ε = ∏ p ∈ m.primeFactors, ((p : ℝ) ^ m.factorization p) ^ ε := by
    rw [hm_prod, Real.finsetProd_rpow]
    intro p _; exact pow_nonneg (Nat.cast_nonneg p) _
  let w : ℕ → ℝ := fun p =>
    if p ∈ P_bad then (p : ℝ) ^ (2 * R.factorization p + 1)
    else if p ∈ P_small then (d : ℝ)
    else 1
  have hterm : ∀ p ∈ m.primeFactors,
      (rho f (p ^ (2 * m.factorization p)) : ℝ) ≤ w p * ((p : ℝ) ^ m.factorization p) ^ ε := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hv_pos : 1 ≤ m.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp))
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hpv_ge1 : (1 : ℝ) ≤ ((p : ℝ) ^ m.factorization p) ^ ε :=
      Real.one_le_rpow (one_le_pow₀ hp_ge1) hε.le
    by_cases hbad : p ∈ P_bad
    · have h1 : (rho f (p ^ (2 * m.factorization p)) : ℝ) ≤ (p : ℝ) ^ (2 * R.factorization p + 1) := by
        exact_mod_cast rho_prime_pow_le_all hbez hRpos hp_prime
      have hw_eq : w p = (p : ℝ) ^ (2 * R.factorization p + 1) := by simp [w, hbad]
      rw [hw_eq]
      exact le_trans h1 (le_mul_of_one_le_right (pow_nonneg hp_pos.le _) hpv_ge1)
    · have hnot_mul : ¬ p ∣ R * f.leadingCoeff.natAbs := fun hdvd =>
        hbad (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, Nat.mul_ne_zero (by omega) (by omega)⟩)
      have hnotR : ¬ p ∣ R := fun h => hnot_mul (dvd_mul_of_dvd_left h _)
      have hnotlc : ¬ p ∣ f.leadingCoeff.natAbs := fun h => hnot_mul (dvd_mul_of_dvd_right h _)
      have hgood : (rho f (p ^ (2 * m.factorization p)) : ℝ) ≤ (d : ℝ) := by
        have h1 : rho f (p ^ (2 * m.factorization p)) ≤ f.natDegree :=
          rho_prime_pow_le_good hbez hp_prime hnotR hnotlc (by omega)
        have h2 : rho f (p ^ (2 * m.factorization p)) ≤ d := le_trans h1 (le_max_right 1 f.natDegree)
        exact_mod_cast h2
      by_cases hsm : p ∈ P_small
      · have hw_eq : w p = (d : ℝ) := by simp [w, hbad, hsm]
        rw [hw_eq]
        exact le_trans hgood (le_mul_of_one_le_right (Nat.cast_nonneg d) hpv_ge1)
      · have hw_eq : w p = 1 := by simp [w, hbad, hsm]
        rw [hw_eq, one_mul]
        have hp_gt : ((d : ℝ) ^ (1 / ε)) ≤ (p : ℝ) := by
          have hnot_lt : ¬ p < ⌈((d : ℝ) ^ (1 / ε))⌉₊ + 1 := fun hlt =>
            hsm (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp_prime⟩)
          have h1 : (⌈((d : ℝ) ^ (1 / ε))⌉₊ : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (by omega : ⌈((d : ℝ) ^ (1 / ε))⌉₊ ≤ p)
          exact le_trans (Nat.le_ceil _) h1
        have hd_le_pε : (d : ℝ) ≤ (p : ℝ) ^ ε := by
          have h1 := Real.rpow_le_rpow (by positivity) hp_gt hε.le
          rw [← Real.rpow_mul (Nat.cast_nonneg d), one_div_mul_cancel hε.ne', Real.rpow_one] at h1
          exact h1
        have hp_le_pv : (p : ℝ) ≤ (p : ℝ) ^ m.factorization p := by
          simpa using pow_le_pow_right₀ hp_ge1 hv_pos
        exact le_trans hgood (le_trans hd_le_pε (Real.rpow_le_rpow hp_pos.le hp_le_pv hε.le))
  have hw_prod_le : (∏ p ∈ m.primeFactors, w p) ≤ C_bad * C_small := by
    have hsplit : ∏ p ∈ m.primeFactors, w p =
        (∏ p ∈ m.primeFactors.filter (· ∈ P_bad), (p : ℝ) ^ (2 * R.factorization p + 1)) *
        (∏ p ∈ m.primeFactors.filter (fun p => p ∉ P_bad ∧ p ∈ P_small), (d : ℝ)) := by
      have h1 : ∀ p ∈ m.primeFactors, w p =
          (if p ∈ P_bad then (p : ℝ) ^ (2 * R.factorization p + 1) else 1) *
          (if p ∉ P_bad ∧ p ∈ P_small then (d : ℝ) else 1) := by
        intro p _
        dsimp only [w]
        by_cases h1 : p ∈ P_bad <;> by_cases h2 : p ∈ P_small <;> simp [h1, h2]
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib,
        Finset.prod_filter, Finset.prod_filter]
    have hpart1 : ∏ p ∈ m.primeFactors.filter (· ∈ P_bad), (p : ℝ) ^ (2 * R.factorization p + 1) ≤ C_bad := by
      unfold C_bad
      refine finset_prod_le_of_subset_ge_one (fun p hp => (Finset.mem_filter.mp hp).2) fun p hp => ?_
      exact one_le_pow₀ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
    have hpart2 : ∏ p ∈ m.primeFactors.filter (fun p => p ∉ P_bad ∧ p ∈ P_small), (d : ℝ) ≤ C_small := by
      rw [Finset.prod_const]
      have hsub : m.primeFactors.filter (fun p => p ∉ P_bad ∧ p ∈ P_small) ⊆ P_small :=
        fun p hp => (Finset.mem_filter.mp hp).2.2
      exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ d by omega)) (Finset.card_le_card hsub)
    rw [hsplit]
    exact mul_le_mul hpart1 hpart2 (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg d) hCbad_pos.le
  calc
    ((∏ p ∈ m.primeFactors, rho f (p ^ (2 * m.factorization p)) : ℕ) : ℝ)
        = ∏ p ∈ m.primeFactors, (rho f (p ^ (2 * m.factorization p)) : ℝ) := by push_cast; rfl
    _ ≤ ∏ p ∈ m.primeFactors, (w p * ((p : ℝ) ^ m.factorization p) ^ ε) :=
          finset_prod_le_prod_real (fun _ _ => Nat.cast_nonneg _) hterm
    _ = (∏ p ∈ m.primeFactors, w p) * ∏ p ∈ m.primeFactors, ((p : ℝ) ^ m.factorization p) ^ ε :=
          Finset.prod_mul_distrib
    _ = (∏ p ∈ m.primeFactors, w p) * (m : ℝ) ^ ε := by rw [← hm_rpow]
    _ ≤ (C_bad * C_small) * (m : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_right hw_prod_le (Real.rpow_nonneg (Nat.cast_nonneg m) _)

/-- Elementary inequality `k + 1 ≤ 2^k` for all `k : ℕ`. -/
lemma succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

/-- **Lemma L4 (Elementary Sub-Polynomial Divisor Bound `τ(s) ≤ C_δ · s^δ`)**:
For any `δ > 0`, there exists `C > 0` such that for every `s ≥ 1`,
`(s.divisors.card : ℝ) ≤ C · s^δ`. -/
theorem divisor_count_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s → (s.divisors.card : ℝ) ≤ C * (s : ℝ) ^ δ := by
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M : ℝ := max 1 ((δ * Real.log 2)⁻¹)
  have hM_ge1 : 1 ≤ M := le_max_left 1 _
  set P_small : Finset ℕ := (Finset.range (⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 1)).filter Nat.Prime
  refine ⟨M ^ P_small.card, pow_pos (by linarith) _, fun s hs => ?_⟩
  have hs0 : s ≠ 0 := by omega
  have htau : s.divisors.card = ∏ p ∈ s.primeFactors, (s.factorization p + 1) :=
    Nat.card_divisors hs0
  have hs_prod : (s : ℝ) = ∏ p ∈ s.primeFactors, (p : ℝ) ^ s.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hs0
  have hs_rpow : (s : ℝ) ^ δ = ∏ p ∈ s.primeFactors, ((p : ℝ) ^ s.factorization p) ^ δ := by
    rw [hs_prod, Real.finsetProd_rpow]
    intro p _; exact pow_nonneg (Nat.cast_nonneg p) _
  have hterm : ∀ p ∈ s.primeFactors,
      ((s.factorization p + 1 : ℕ) : ℝ) ≤
        (if p ∈ P_small then M else 1) * ((p : ℝ) ^ s.factorization p) ^ δ := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    set k := s.factorization p
    by_cases hsm : p ∈ P_small
    · simp only [hsm, ↓reduceIte]
      have hexp : 1 + (k : ℝ) * (δ * Real.log 2) ≤ Real.exp ((k : ℝ) * (δ * Real.log 2)) := by
        have := Real.add_one_le_exp ((k : ℝ) * (δ * Real.log 2))
        linarith
      have h2_eq : Real.exp ((k : ℝ) * (δ * Real.log 2)) = ((2 : ℝ) ^ k) ^ δ := by
        rw [Real.rpow_def_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) k), Real.log_pow]
        congr 1; ring
      have h2_le_p : ((2 : ℝ) ^ k) ^ δ ≤ ((p : ℝ) ^ k) ^ δ :=
        Real.rpow_le_rpow (pow_nonneg (by norm_num) k) (pow_le_pow_left₀ (by norm_num) hp_ge2 k) hδ.le
      have hM_mul : ((k + 1 : ℕ) : ℝ) ≤ M * (1 + (k : ℝ) * (δ * Real.log 2)) := by
        push_cast
        have hM_inv : (δ * Real.log 2)⁻¹ ≤ M := le_max_right 1 _
        have h1 : (k : ℝ) ≤ M * ((k : ℝ) * (δ * Real.log 2)) := by
          have := mul_le_mul_of_nonneg_right hM_inv
            (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg hδ.le hlog2_pos.le))
          have hcancel : (δ * Real.log 2)⁻¹ * ((k : ℝ) * (δ * Real.log 2)) = (k : ℝ) := by
            field_simp
          linarith
        linarith
      exact le_trans hM_mul (mul_le_mul_of_nonneg_left (le_trans hexp (h2_eq ▸ h2_le_p)) (by linarith))
    · simp only [hsm, ↓reduceIte, one_mul]
      have hp_gt : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
        have hnot_lt : ¬ p < ⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 1 := fun hlt =>
          hsm (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp_prime⟩)
        have h1 : (⌈(2 : ℝ) ^ (1 / δ)⌉₊ : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (by omega : ⌈(2 : ℝ) ^ (1 / δ)⌉₊ ≤ p)
        exact le_trans (Nat.le_ceil _) h1
      have h2_le_pδ : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        have h1 := Real.rpow_le_rpow (by positivity) hp_gt hδ.le
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one] at h1
        exact h1
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast succ_le_two_pow k
      have h2k : (2 : ℝ) ^ k ≤ ((p : ℝ) ^ δ) ^ k := pow_le_pow_left₀ (by norm_num) h2_le_pδ k
      have hpow_comm : ((p : ℝ) ^ δ) ^ k = ((p : ℝ) ^ k) ^ δ := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
          ← Real.rpow_mul hp_pos.le, mul_comm]
      exact le_trans hk1 (hpow_comm ▸ h2k)
  have hM_prod : (∏ p ∈ s.primeFactors, if p ∈ P_small then M else 1) ≤ M ^ P_small.card := by
    rw [← Finset.prod_filter]
    rw [Finset.prod_const]
    have hsub : s.primeFactors.filter (· ∈ P_small) ⊆ P_small :=
      fun p hp => (Finset.mem_filter.mp hp).2
    exact pow_le_pow_right₀ hM_ge1 (Finset.card_le_card hsub)
  rw [htau]
  calc
    ((∏ p ∈ s.primeFactors, (s.factorization p + 1) : ℕ) : ℝ)
        = ∏ p ∈ s.primeFactors, ((s.factorization p + 1 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∏ p ∈ s.primeFactors, ((if p ∈ P_small then M else 1) * ((p : ℝ) ^ s.factorization p) ^ δ) :=
          finset_prod_le_prod_real (fun _ _ => Nat.cast_nonneg _) hterm
    _ = (∏ p ∈ s.primeFactors, if p ∈ P_small then M else 1) *
          ∏ p ∈ s.primeFactors, ((p : ℝ) ^ s.factorization p) ^ δ := Finset.prod_mul_distrib
    _ = (∏ p ∈ s.primeFactors, if p ∈ P_small then M else 1) * (s : ℝ) ^ δ := by rw [← hs_rpow]
    _ ≤ M ^ P_small.card * (s : ℝ) ^ δ :=
          mul_le_mul_of_nonneg_right hM_prod (Real.rpow_nonneg (Nat.cast_nonneg s) _)

end ATGBreakthroughs.Path1
