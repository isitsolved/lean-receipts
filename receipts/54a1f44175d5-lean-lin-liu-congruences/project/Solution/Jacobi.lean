import Solution.Hypotheses

/-!
# The three classical identities, proved

We prove a finite form of the Jacobi triple product from Rothe's `q`-binomial
theorem, and pass to the limit coefficientwise.
-/

open Finset

namespace Solution

/-! ## Gaussian binomial coefficients and Rothe's identity (any commutative ring) -/

section Generic

variable {S : Type*} [CommRing S]

/-- Gaussian binomial coefficient `[n, k]_q`, via `[n+1,k+1] = [n,k+1] + q^(n-k) [n,k]`. -/
def gauss (q : S) : ℕ → ℕ → S
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => gauss q n (k + 1) + q ^ (n - k) * gauss q n k

@[simp] theorem gauss_zero_right (q : S) (n : ℕ) : gauss q n 0 = 1 := by
  cases n <;> rfl
@[simp] theorem gauss_zero_succ (q : S) (k : ℕ) : gauss q 0 (k + 1) = 0 := rfl
theorem gauss_succ_succ (q : S) (n k : ℕ) :
    gauss q (n + 1) (k + 1) = gauss q n (k + 1) + q ^ (n - k) * gauss q n k := rfl

theorem gauss_eq_zero (q : S) : ∀ n k, n < k → gauss q n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [gauss_succ_succ, gauss_eq_zero q n (k + 1) (by omega), gauss_eq_zero q n k (by omega)]
    ring

theorem gauss_self (q : S) : ∀ n, gauss q n n = 1
  | 0 => rfl
  | n + 1 => by rw [gauss_succ_succ, gauss_eq_zero q n (n + 1) (by omega), gauss_self q n]; simp

theorem map_gauss {T : Type*} [CommRing T] (f : S →+* T) (q : S) :
    ∀ n k, f (gauss q n k) = gauss (f q) n k
  | n, 0 => by simp
  | 0, k + 1 => by simp
  | n + 1, k + 1 => by
    rw [gauss_succ_succ, gauss_succ_succ, map_add, map_mul, map_pow, map_gauss f q n (k + 1),
      map_gauss f q n k]

/-- `(q;q)_n`. -/
def qp (q : S) (n : ℕ) : S := ∏ i ∈ range n, (1 - q ^ (i + 1))

@[simp] theorem qp_zero (q : S) : qp q 0 = 1 := by simp [qp]
theorem qp_succ (q : S) (n : ℕ) : qp q (n + 1) = qp q n * (1 - q ^ (n + 1)) := by
  simp [qp, prod_range_succ]

theorem gauss_mul (q : S) : ∀ n k, k ≤ n → gauss q n k * qp q k * qp q (n - k) = qp q n
  | n, 0, _ => by simp
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    rcases Nat.lt_or_ge k n with hk | hk
    · obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
      have h1 := gauss_mul q (k + 1 + m) (k + 1) (by omega)
      have h0 := gauss_mul q (k + 1 + m) k (by omega)
      rw [show k + 1 + m - (k + 1) = m by omega] at h1
      rw [show k + 1 + m - k = m + 1 by omega] at h0
      rw [show k + 1 + m + 1 - (k + 1) = m + 1 by omega, gauss_succ_succ,
        show k + 1 + m - k = m + 1 by omega, qp_succ q (k + 1 + m), qp_succ q k, qp_succ q m]
      rw [qp_succ q m] at h0
      rw [qp_succ q k] at h1
      linear_combination (1 - q ^ (m + 1)) * h1 + q ^ (m + 1) * (1 - q ^ (k + 1)) * h0
    · have : k = n := by omega
      subst this
      rw [gauss_self]; simp

/-- `tri (k - 1) + k = tri k` in the form used below. -/
theorem tri_pred (k : ℕ) : tri k = tri (k - 1) + k := by
  rcases k with _ | k
  · simp [tri]
  · simp only [Nat.add_sub_cancel]; rw [tri_succ]

/-- Rothe's identity (homogeneous form). -/
theorem rothe (q x y : S) (n : ℕ) :
    ∏ s ∈ range n, (x + y * q ^ s) =
      ∑ k ∈ range (n + 1), gauss q n k * q ^ tri (k - 1) * y ^ k * x ^ (n - k) := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [prod_range_succ, ih]
    have hR : ∑ k ∈ range (n + 1 + 1), gauss q (n + 1) k * q ^ tri (k - 1) * y ^ k *
        x ^ (n + 1 - k) =
        (∑ k ∈ range (n + 1), gauss q n (k + 1) * q ^ tri k * y ^ (k + 1) * x ^ (n - k)) +
        (∑ k ∈ range (n + 1), q ^ (n - k) * gauss q n k * q ^ tri k * y ^ (k + 1) *
          x ^ (n - k)) + x ^ (n + 1) := by
      rw [sum_range_succ', ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun k _ => ?_
        rw [gauss_succ_succ, Nat.add_sub_cancel, show n + 1 - (k + 1) = n - k by omega]
        ring
      · simp [tri]
    have hA : (∑ k ∈ range (n + 1), gauss q n (k + 1) * q ^ tri k * y ^ (k + 1) * x ^ (n - k))
        + x ^ (n + 1) =
        (∑ k ∈ range (n + 1), gauss q n k * q ^ tri (k - 1) * y ^ k * x ^ (n - k)) * x := by
      rw [sum_mul, sum_range_succ' (fun k => gauss q n k * q ^ tri (k - 1) * y ^ k *
        x ^ (n - k) * x), sum_range_succ, gauss_eq_zero q n (n + 1) (by omega)]
      have : ∀ k ∈ range n, gauss q n (k + 1) * q ^ tri k * y ^ (k + 1) * x ^ (n - k) =
          gauss q n (k + 1) * q ^ tri (k + 1 - 1) * y ^ (k + 1) * x ^ (n - (k + 1)) * x := by
        intro k hk
        rw [mem_range] at hk
        rw [Nat.add_sub_cancel, show n - k = n - (k + 1) + 1 by omega, pow_succ]; ring
      rw [sum_congr rfl this]
      simp [tri, pow_succ]
    have hB : ∑ k ∈ range (n + 1), q ^ (n - k) * gauss q n k * q ^ tri k * y ^ (k + 1) *
        x ^ (n - k) =
        (∑ k ∈ range (n + 1), gauss q n k * q ^ tri (k - 1) * y ^ k * x ^ (n - k)) *
          (y * q ^ n) := by
      rw [sum_mul]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      have e : n - k + tri k = tri (k - 1) + n := by have := tri_pred k; omega
      calc q ^ (n - k) * gauss q n k * q ^ tri k * y ^ (k + 1) * x ^ (n - k)
          = gauss q n k * q ^ (n - k + tri k) * y ^ (k + 1) * x ^ (n - k) := by ring
        _ = _ := by rw [e]; ring
    rw [hR, mul_add, ← hA, hB]
    ring

/-- The exponent `T(i - N - 1)`, as a natural number. -/
def eN (N i : ℕ) : ℕ := if N ≤ i then tri (i - N - 1) else tri (N - i)

theorem two_tri_pred (i : ℕ) : 2 * tri (i - 1) + i = i * i := by
  rcases i with _ | i
  · simp [tri]
  · rw [Nat.add_sub_cancel, two_mul_tri]; ring

theorem exp_id (N i : ℕ) (h : i ≤ 2 * N) :
    tri (i - 1) + N * (2 * N - i) = N * N + tri (N - 1) + eN N i := by
  unfold eN
  split_ifs with hi
  · obtain ⟨j, rfl⟩ : ∃ j, i = N + j := ⟨i - N, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, N = j + r := ⟨N - j, by omega⟩
    rw [show 2 * (j + r) - (j + r + j) = r by omega, show j + r + j - (j + r) - 1 = j - 1 by omega]
    have h1 := two_tri_pred (j + r + j); have h2 := two_tri_pred (j + r)
    have h3 := two_tri_pred j
    nlinarith
  · obtain ⟨m, rfl⟩ : ∃ m, N = i + m + 1 := ⟨N - i - 1, by omega⟩
    rw [show 2 * (i + m + 1) - i = i + 2 * m + 2 by omega, show i + m + 1 - i = m + 1 by omega,
      show i + m + 1 - 1 = i + m by omega]
    have h1 := two_tri_pred i; have h2 := two_mul_tri (m + 1); have h3 := two_mul_tri (i + m)
    nlinarith

theorem sum_range_id' (N : ℕ) : ∑ k ∈ range N, k = tri (N - 1) := by
  have h := Finset.sum_range_id_mul_two N
  have h2 := two_tri_pred N
  rcases N with _ | N
  · simp [tri]
  · have : (N + 1) * (N + 1 - 1) = (N + 1) * (N + 1) - (N + 1) := by
      rw [Nat.add_sub_cancel]; ring_nf; omega
    omega

/-- The finite Jacobi triple product. -/
theorem finite_jtp [IsDomain S] (q ζ : S) (hq : q ≠ 0) (N : ℕ) :
    ∏ k ∈ range N, ((1 + ζ * q ^ k) * (ζ + q ^ (k + 1))) =
      ∑ i ∈ range (2 * N + 1), gauss q (2 * N) i * ζ ^ i * q ^ eN N i := by
  have R := rothe q (q ^ N) ζ (2 * N)
  rw [show 2 * N = N + N by ring, prod_range_add] at R
  have h2 : ∏ s ∈ range N, (q ^ N + ζ * q ^ (N + s)) =
      q ^ (N * N) * ∏ k ∈ range N, (1 + ζ * q ^ k) := by
    rw [show ∏ s ∈ range N, (q ^ N + ζ * q ^ (N + s)) =
        ∏ s ∈ range N, (q ^ N * (1 + ζ * q ^ s)) from prod_congr rfl fun s _ => by ring,
      prod_mul_distrib, prod_const, card_range, ← pow_mul]
  have h1 : ∏ s ∈ range N, (q ^ N + ζ * q ^ s) =
      q ^ tri (N - 1) * ∏ k ∈ range N, (ζ + q ^ (k + 1)) := by
    rw [← prod_range_reflect]
    rw [show ∏ k ∈ range N, (q ^ N + ζ * q ^ (N - 1 - k)) =
        ∏ k ∈ range N, (q ^ (N - 1 - k) * (ζ + q ^ (k + 1))) from
        prod_congr rfl fun k hk => by
          rw [mem_range] at hk
          rw [show q ^ N = q ^ (N - 1 - k) * q ^ (k + 1) by rw [← pow_add]; congr 1; omega]
          ring,
      prod_mul_distrib, prod_pow_eq_pow_sum]
    have hs := sum_range_reflect (fun i => i) N
    rw [hs, sum_range_id']
  rw [h1, h2] at R
  have hR : ∑ k ∈ range (N + N + 1), gauss q (N + N) k * q ^ tri (k - 1) * ζ ^ k *
      (q ^ N) ^ (N + N - k) =
      q ^ (N * N + tri (N - 1)) *
        ∑ i ∈ range (2 * N + 1), gauss q (2 * N) i * ζ ^ i * q ^ eN N i := by
    rw [mul_sum, show N + N = 2 * N by ring]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [← pow_mul, show q ^ (N * N + tri (N - 1)) * (gauss q (2 * N) i * ζ ^ i * q ^ eN N i) =
      gauss q (2 * N) i * ζ ^ i * q ^ (N * N + tri (N - 1) + eN N i) by ring,
      ← exp_id N i (by omega)]
    ring
  rw [hR] at R
  apply mul_left_cancel₀ (pow_ne_zero (N * N + tri (N - 1)) hq)
  rw [← R, prod_mul_distrib]
  ring

theorem qp_dvd (q : S) (n k : ℕ) : q ^ (n + 1) ∣ qp q (n + k) - qp q n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, qp_succ]
    have : qp q (n + k) * (1 - q ^ (n + k + 1)) - qp q n =
        (qp q (n + k) - qp q n) - q ^ (n + 1) * (q ^ k * qp q (n + k)) := by ring
    rw [this]; exact dvd_sub ih (dvd_mul_right _ _)

theorem qp_congr (q : S) {m a b : ℕ} (ha : m ≤ a) (hb : m ≤ b) :
    q ^ (m + 1) ∣ qp q a - qp q b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hb
  have := dvd_sub (qp_dvd q m k) (qp_dvd q m l)
  rwa [sub_sub_sub_cancel_right] at this

theorem gauss_approx (q : S) {n i a b m : ℕ} (hi : i ≤ n) (ha : m ≤ a) (hb : m ≤ b)
    (hmi : m ≤ i) (hmn : m ≤ n - i) :
    q ^ (m + 1) ∣ gauss q n i * qp q a * qp q b - qp q n := by
  rw [← gauss_mul q n i hi]
  have h1 := qp_congr q ha hmi
  have h2 := qp_congr q hb hmn
  have : gauss q n i * qp q a * qp q b - gauss q n i * qp q i * qp q (n - i) =
      gauss q n i * ((qp q a - qp q i) * qp q b + qp q i * (qp q b - qp q (n - i))) := by ring
  rw [this]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)) _

theorem dvd_mul_sub_mul' {M : S} {a a' b b' : S} (ha : M ∣ a - a') (hb : M ∣ b - b') :
    M ∣ a * b - a' * b' := by
  have : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [this]; exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)

theorem split_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ i ∈ range (2 * N + 1), f i =
      ∑ n ∈ range N, f (N - 1 - n) + f N + ∑ n ∈ range N, f (N + 1 + n) := by
  rw [show 2 * N + 1 = N + (N + 1) by ring, sum_range_add, sum_range_succ', ← sum_range_reflect]
  simp only [add_zero]
  rw [show ∑ n ∈ range N, f (N + (n + 1)) = ∑ n ∈ range N, f (N + 1 + n) from
    sum_congr rfl fun n _ => by rw [show N + (n + 1) = N + 1 + n by ring]]
  abel

theorem eN_left (N n : ℕ) (h : n < N) : eN N (N - 1 - n) = tri (n + 1) := by
  unfold eN; rw [if_neg (by omega)]; congr 1; omega
theorem eN_mid (N : ℕ) : eN N N = 0 := by simp [eN, tri]
theorem eN_right (N n : ℕ) : eN N (N + 1 + n) = tri n := by
  unfold eN; rw [if_pos (by omega)]; congr 1; omega

theorem eN_bound (N i : ℕ) (hi : i ≤ 2 * N) : N ≤ eN N i + min i (2 * N - i) + 1 := by
  unfold eN
  split_ifs with h
  · have := le_tri (i - N - 1); omega
  · have := le_tri (N - i); omega

end Generic

/-! ## Approximation in `ℤ⟦X⟧` -/

open PowerSeries

theorem X_ne_zero' : (X : ℤ⟦X⟧) ≠ 0 := X_ne_zero

theorem eq_of_dvd_all {A B : ℤ⟦X⟧} (h : ∀ N, X ^ N ∣ A - B) : A = B := by
  rw [← sub_eq_zero]
  ext d
  have := (X_pow_dvd_iff.1 (h (d + 1))) d (by omega)
  simpa using this

theorem F_approx (n : ℕ) : X ^ (n + 1) ∣ F - qp (X : ℤ⟦X⟧) n := by
  rw [X_pow_dvd_iff]
  intro d hd
  have h := Filter.tendsto_finset_range.eventually (coeff_prod_one_sub_X_pow_eventually_eq ℤ d)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 h
  have h1 := ha (max a n) (le_max_left _ _)
  have h2 := X_pow_dvd_iff.1 (qp_congr (X : ℤ⟦X⟧) (le_refl n) (le_max_right a n)) d hd
  rw [map_sub, sub_eq_zero] at h2
  rw [map_sub, sub_eq_zero, h2]
  exact h1.symm

theorem e2_qp (n : ℕ) : e2 (qp (X : ℤ⟦X⟧) n) = qp (X ^ 2) n := by
  simp only [qp, map_prod, map_sub, map_one, map_pow, expand_X]

theorem e2F_approx (n : ℕ) : X ^ (2 * (n + 1)) ∣ e2 F - qp ((X : ℤ⟦X⟧) ^ 2) n := by
  have := map_dvd e2 (F_approx n)
  rwa [map_sub, e2_qp, map_pow, expand_X, ← pow_mul] at this

/-- Truncation of a theta-type series. -/
theorem ser_trunc (e : ℕ → ℕ) (he : StrictMono e) (g : ℕ → ℤ) (N : ℕ) :
    X ^ e N ∣ ser e g - ∑ j ∈ range N, C (g j) * X ^ e j := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [map_sub, map_sum, sub_eq_zero]
  simp only [ser, coeff_mk, coeff_C_mul_X_pow]
  have hA : ∑ j ∈ range (d + 1), (if d = e j then g j else 0) =
      ∑ j ∈ range (d + 1 + N), (if d = e j then g j else 0) := by
    apply sum_subset (by intro j; simp only [mem_range]; omega)
    intro j _ hj
    simp only [mem_range, not_lt] at hj
    have : j ≤ e j := he.id_le j
    rw [if_neg]; omega
  have hB : ∑ j ∈ range N, (if d = e j then g j else 0) =
      ∑ j ∈ range (d + 1 + N), (if d = e j then g j else 0) := by
    apply sum_subset (by intro j; simp only [mem_range]; omega)
    intro j _ hj
    simp only [mem_range, not_lt] at hj
    have := he.monotone hj
    rw [if_neg]; omega
  rw [hA, hB]

theorem term_dvd {A : ℤ⟦X⟧} {M a b : ℕ} (h : X ^ a ∣ A) (hab : M ≤ a + b) :
    X ^ M ∣ A * X ^ b :=
  (pow_dvd_pow X hab).trans (by rw [pow_add]; exact mul_dvd_mul_right h _)

theorem two_ne_zero'' : (2 : ℤ⟦X⟧) ≠ 0 := by
  intro h; have := congrArg constantCoeff h; rw [map_ofNat, map_zero] at this; norm_num at this

/-- `g(2N, i) · (q;q)_a (q;q)_b ≈ (q;q)_∞` with `q = X^c`, times `X^s`. -/
theorem gauss_term {N i a b c s M : ℕ} (hi : i ≤ 2 * N) (ha : min i (2 * N - i) - 1 ≤ a)
    (hb : min i (2 * N - i) - 1 ≤ b) (_hc : 1 ≤ c)
    (hM : M ≤ s + c * (min i (2 * N - i) - 1 + 1)) (hM2 : M ≤ s + c * (2 * N + 1))
    {L : ℤ⟦X⟧} (hL : X ^ (c * (2 * N + 1)) ∣ qp ((X : ℤ⟦X⟧) ^ c) (2 * N) - L) :
    X ^ M ∣ gauss (X ^ c) (2 * N) i * qp (X ^ c) a * qp (X ^ c) b * X ^ s - L * X ^ s := by
  have h1 := gauss_approx ((X : ℤ⟦X⟧) ^ c) (n := 2 * N) (m := min i (2 * N - i) - 1) hi ha hb
    (by omega) (by omega)
  rw [← pow_mul] at h1
  have : gauss (X ^ c) (2 * N) i * qp (X ^ c) a * qp (X ^ c) b * X ^ s - L * X ^ s =
      (gauss (X ^ c) (2 * N) i * qp (X ^ c) a * qp (X ^ c) b - qp (X ^ c) (2 * N)) * X ^ s +
      (qp (X ^ c) (2 * N) - L) * X ^ s := by ring
  rw [this]
  exact dvd_add (term_dvd h1 (by omega)) (term_dvd hL (by omega))

/-! ## (G2) Gauss: `ψ(q) (q;q)_∞ = (q²;q²)_∞²` -/

theorem prod_one_add_qp (n : ℕ) :
    (∏ k ∈ range n, (1 + (X : ℤ⟦X⟧) ^ (k + 1))) * qp X n = qp (X ^ 2) n := by
  rw [qp, qp, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  rw [← pow_mul, mul_comm, pow_mul]; ring

theorem sum_eN (N : ℕ) : ∑ i ∈ range (2 * N + 1), (X : ℤ⟦X⟧) ^ eN N i =
    ∑ n ∈ range (N + 1), X ^ tri n + ∑ n ∈ range N, X ^ tri n := by
  have h1 : ∑ n ∈ range N, (X : ℤ⟦X⟧) ^ eN N (N - 1 - n) = ∑ n ∈ range N, X ^ tri (n + 1) :=
    sum_congr rfl fun n hn => by rw [eN_left N n (mem_range.1 hn)]
  have h3 : ∑ n ∈ range N, (X : ℤ⟦X⟧) ^ eN N (N + 1 + n) = ∑ n ∈ range N, X ^ tri n :=
    sum_congr rfl fun n _ => by rw [eN_right]
  rw [split_sum, h1, eN_mid, h3, sum_range_succ' (fun n => (X : ℤ⟦X⟧) ^ tri n),
    show tri 0 = 0 from rfl]

theorem psi_trunc (N : ℕ) : X ^ tri N ∣ psi - ∑ n ∈ range N, (X : ℤ⟦X⟧) ^ tri n := by
  have := ser_trunc tri tri_strictMono (fun _ => 1) N
  simp only [map_one, one_mul] at this
  exact this

theorem gauss_psi : psi * F = e2 F ^ 2 := by
  apply mul_left_cancel₀ two_ne_zero''
  apply eq_of_dvd_all
  intro M
  have hfi := finite_jtp (X : ℤ⟦X⟧) 1 X_ne_zero' (M + 1)
  simp only [one_mul, one_pow, mul_one] at hfi
  have hL : (∏ k ∈ range (M + 1), ((1 + (X : ℤ⟦X⟧) ^ k) * (1 + X ^ (k + 1)))) *
      (qp X (M + 1) * qp (X : ℤ⟦X⟧) M) = 2 * (qp (X ^ 2) M * qp (X ^ 2) (M + 1)) := by
    rw [prod_mul_distrib, prod_range_succ' (fun k => 1 + (X : ℤ⟦X⟧) ^ k), ← prod_one_add_qp,
      ← prod_one_add_qp]
    simp only [pow_zero]; ring
  set N := M + 1 with hN
  set E := ∑ i ∈ range (2 * N + 1), (X : ℤ⟦X⟧) ^ eN N i
  have hR : ∑ i ∈ range (2 * N + 1), gauss (X : ℤ⟦X⟧) (2 * N) i * qp (X : ℤ⟦X⟧) N * qp (X : ℤ⟦X⟧) M * X ^ eN N i =
      2 * (qp (X ^ 2) M * qp (X ^ 2) N) := by
    rw [← hL, hfi, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have a1 : X ^ M ∣ 2 * (qp (X ^ 2) M * qp (X ^ 2) N) - 2 * e2 F ^ 2 := by
    have h1 := (pow_dvd_pow X (show M ≤ 2 * (M + 1) by omega)).trans
      (dvd_sub_comm.1 (e2F_approx M))
    have h2 := (pow_dvd_pow X (show M ≤ 2 * (N + 1) by omega)).trans
      (dvd_sub_comm.1 (e2F_approx N))
    have := dvd_mul_sub_mul' h1 h2
    rw [← sq] at this
    rw [← mul_sub]; exact dvd_mul_of_dvd_right this _
  have a2 : X ^ M ∣ ∑ i ∈ range (2 * N + 1), gauss (X : ℤ⟦X⟧) (2 * N) i * qp (X : ℤ⟦X⟧) N * qp (X : ℤ⟦X⟧) M * X ^ eN N i
      - F * E := by
    rw [mul_sum, ← sum_sub_distrib]
    refine dvd_sum fun i hi => ?_
    rw [mem_range] at hi
    have hb := eN_bound N i (by omega)
    have := gauss_term (N := N) (i := i) (a := N) (b := M) (c := 1) (s := eN N i) (M := M)
      (L := F) (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
      (by simpa using dvd_sub_comm.1 (F_approx (2 * N)))
    simp only [pow_one] at this
    exact this
  have a3 : X ^ M ∣ F * E - 2 * (psi * F) := by
    rw [show E = _ from sum_eN N]
    have h1 := (pow_dvd_pow X (show M ≤ tri (N + 1) by have := le_tri (N + 1); omega)).trans
      (dvd_sub_comm.1 (psi_trunc (N + 1)))
    have h2 := (pow_dvd_pow X (show M ≤ tri N by have := le_tri N; omega)).trans
      (dvd_sub_comm.1 (psi_trunc N))
    have : F * (∑ n ∈ range (N + 1), (X : ℤ⟦X⟧) ^ tri n + ∑ n ∈ range N, X ^ tri n) -
        2 * (psi * F) = F * ((∑ n ∈ range (N + 1), (X : ℤ⟦X⟧) ^ tri n - psi) +
          (∑ n ∈ range N, X ^ tri n - psi)) := by ring
    rw [this]; exact dvd_mul_of_dvd_right (dvd_add h1 h2) _
  have : 2 * (psi * F) - 2 * e2 F ^ 2 =
      -(F * E - 2 * (psi * F)) -
        (∑ i ∈ range (2 * N + 1), gauss (X : ℤ⟦X⟧) (2 * N) i * qp (X : ℤ⟦X⟧) N * qp (X : ℤ⟦X⟧) M * X ^ eN N i - F * E) +
        (2 * (qp (X ^ 2) M * qp (X ^ 2) N) - 2 * e2 F ^ 2) := by rw [hR]; ring
  rw [this]
  exact dvd_add (dvd_sub (dvd_neg.2 a3) a2) a1

/-! ## (G1) Gauss: `φ(-q) (q²;q²)_∞ = (q;q)_∞²` -/

/-- `|i - N|`. -/
def dN (N i : ℕ) : ℕ := if N ≤ i then i - N else N - i

theorem eN_sq (N i : ℕ) : i + 2 * eN N i = N + dN N i ^ 2 := by
  unfold eN dN
  split_ifs with h
  · obtain ⟨j, rfl⟩ : ∃ j, i = N + j := ⟨i - N, by omega⟩
    rw [show N + j - N - 1 = j - 1 by omega, show N + j - N = j by omega]
    have := two_tri_pred j; nlinarith
  · obtain ⟨j, rfl⟩ : ∃ j, N = i + j := ⟨N - i, by omega⟩
    rw [show i + j - i = j by omega]
    have := two_mul_tri j; nlinarith

theorem neg_one_pow_left (N n : ℕ) (h : n < N) :
    (-1 : ℤ⟦X⟧) ^ (N - 1 - n) = (-1) ^ N * (-1) ^ (n + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, N = r + n + 1 := ⟨N - n - 1, by omega⟩
  rw [show r + n + 1 - 1 - n = r by omega, ← pow_add, show r + n + 1 + (n + 1) = r + 2 * (n + 1)
    by ring, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

theorem neg_one_pow_right (N n : ℕ) :
    (-1 : ℤ⟦X⟧) ^ (N + 1 + n) = (-1) ^ N * (-1) ^ (n + 1) := by
  rw [← pow_add]; congr 1; ring

theorem qp_two_mul (N : ℕ) :
    qp (X : ℤ⟦X⟧) (2 * N) = (∏ k ∈ range N, (1 - X ^ (2 * k + 1))) * qp (X ^ 2) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, qp_succ, qp_succ, ih, prod_range_succ,
      qp_succ, ← pow_mul]
    ring_nf

theorem sqe_strictMono : StrictMono sqe := fun a b h => by
  unfold sqe; exact Nat.pow_lt_pow_left (by omega) (by norm_num)

theorem VM_trunc (N : ℕ) :
    X ^ sqe N ∣ VM - ∑ n ∈ range N, (-1 : ℤ⟦X⟧) ^ (n + 1) * X ^ ((n + 1) ^ 2) := by
  have := ser_trunc sqe sqe_strictMono (fun k => (-1) ^ (k + 1)) N
  simp only [map_pow, map_neg, map_one] at this
  exact this

theorem finite_phi (N : ℕ) :
    (-1 : ℤ⟦X⟧) ^ N * (∏ k ∈ range N, (1 - X ^ (2 * k + 1))) ^ 2 =
      ∑ i ∈ range (2 * N + 1), (-1) ^ i * gauss ((X : ℤ⟦X⟧) ^ 2) (2 * N) i * X ^ (dN N i ^ 2) := by
  have hfi := finite_jtp ((X : ℤ⟦X⟧) ^ 2) (-X) (pow_ne_zero 2 X_ne_zero') N
  have hL : ∏ k ∈ range N, ((1 + -X * ((X : ℤ⟦X⟧) ^ 2) ^ k) * (-X + (X ^ 2) ^ (k + 1))) =
      X ^ N * ((-1) ^ N * (∏ k ∈ range N, (1 - X ^ (2 * k + 1))) ^ 2) := by
    rw [show ∏ k ∈ range N, ((1 + -X * ((X : ℤ⟦X⟧) ^ 2) ^ k) * (-X + (X ^ 2) ^ (k + 1))) =
        ∏ k ∈ range N, ((X * -1) * (1 - X ^ (2 * k + 1)) ^ 2) from
        prod_congr rfl fun k _ => by ring,
      prod_mul_distrib, prod_const, card_range, prod_pow, mul_pow]
    ring
  have hR : ∑ i ∈ range (2 * N + 1), gauss ((X : ℤ⟦X⟧) ^ 2) (2 * N) i * (-X) ^ i *
      (X ^ 2) ^ eN N i = X ^ N * ∑ i ∈ range (2 * N + 1),
        (-1) ^ i * gauss ((X : ℤ⟦X⟧) ^ 2) (2 * N) i * X ^ (dN N i ^ 2) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [neg_pow, ← pow_mul,
      show (X : ℤ⟦X⟧) ^ N * ((-1) ^ i * gauss (X ^ 2) (2 * N) i * X ^ (dN N i ^ 2)) =
        (-1) ^ i * gauss (X ^ 2) (2 * N) i * X ^ (N + dN N i ^ 2) by ring,
      ← eN_sq]
    ring
  rw [hL, hR] at hfi
  exact mul_left_cancel₀ (pow_ne_zero N X_ne_zero') hfi

theorem sum_dN (N : ℕ) : ∑ i ∈ range (2 * N + 1), (-1 : ℤ⟦X⟧) ^ i * X ^ (dN N i ^ 2) =
    (-1) ^ N * (1 + 2 * ∑ n ∈ range N, (-1 : ℤ⟦X⟧) ^ (n + 1) * X ^ ((n + 1) ^ 2)) := by
  have h1 : ∑ n ∈ range N, (-1 : ℤ⟦X⟧) ^ (N - 1 - n) * X ^ (dN N (N - 1 - n) ^ 2) =
      ∑ n ∈ range N, (-1) ^ N * ((-1 : ℤ⟦X⟧) ^ (n + 1) * X ^ ((n + 1) ^ 2)) :=
    sum_congr rfl fun n hn => by
      rw [mem_range] at hn
      rw [neg_one_pow_left N n hn, show dN N (N - 1 - n) = n + 1 by unfold dN; split_ifs <;> omega]
      ring
  have h3 : ∑ n ∈ range N, (-1 : ℤ⟦X⟧) ^ (N + 1 + n) * X ^ (dN N (N + 1 + n) ^ 2) =
      ∑ n ∈ range N, (-1) ^ N * ((-1 : ℤ⟦X⟧) ^ (n + 1) * X ^ ((n + 1) ^ 2)) :=
    sum_congr rfl fun n _ => by
      rw [neg_one_pow_right, show dN N (N + 1 + n) = n + 1 by unfold dN; split_ifs <;> omega]
      ring
  rw [split_sum, h1, h3, show dN N N = 0 by simp [dN], ← mul_sum]
  ring

theorem gauss_phi : phiM * e2 F = F ^ 2 := by
  apply eq_of_dvd_all
  intro M
  set N := M with hN
  have hfp := finite_phi N
  set Q := ∏ k ∈ range N, (1 - (X : ℤ⟦X⟧) ^ (2 * k + 1))
  set E := ∑ i ∈ range (2 * N + 1), (-1 : ℤ⟦X⟧) ^ i * X ^ (dN N i ^ 2)
  set Z := ∑ i ∈ range (2 * N + 1), (-1 : ℤ⟦X⟧) ^ i * gauss ((X : ℤ⟦X⟧) ^ 2) (2 * N) i *
    qp (X ^ 2) N * qp (X ^ 2) N * X ^ (dN N i ^ 2)
  have hZ : Z = (-1) ^ N * qp X (2 * N) ^ 2 := by
    rw [qp_two_mul, mul_pow, ← mul_assoc, hfp, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have a1 : X ^ M ∣ (-1) ^ N * qp X (2 * N) ^ 2 - (-1) ^ N * F ^ 2 := by
    have h := (pow_dvd_pow X (show M ≤ 2 * N + 1 by omega)).trans (dvd_sub_comm.1 (F_approx (2 * N)))
    have := dvd_mul_sub_mul' h h
    rw [← sq, ← sq] at this
    rw [← mul_sub]; exact dvd_mul_of_dvd_right this _
  have a2 : X ^ M ∣ Z - e2 F * E := by
    rw [mul_sum, ← sum_sub_distrib]
    refine dvd_sum fun i hi => ?_
    rw [mem_range] at hi
    have hd : dN N i + min i (2 * N - i) = N := by unfold dN; split_ifs <;> omega
    have := gauss_term (N := N) (i := i) (a := N) (b := N) (c := 2) (s := dN N i ^ 2) (M := M)
      (L := e2 F) (by omega) (by omega) (by omega) (by norm_num)
      (by have : dN N i ≤ dN N i ^ 2 := Nat.le_self_pow two_ne_zero _
          omega)
      (by omega) (by simpa [← pow_mul] using dvd_sub_comm.1 (e2F_approx (2 * N)))
    have := dvd_mul_of_dvd_right this ((-1 : ℤ⟦X⟧) ^ i)
    convert this using 1; ring
  have a3 : X ^ M ∣ e2 F * E - (-1) ^ N * (phiM * e2 F) := by
    rw [show E = _ from sum_dN N]
    have h := (pow_dvd_pow X (show M ≤ sqe N by have := le_sqe N; omega)).trans
      (dvd_sub_comm.1 (VM_trunc N))
    have : e2 F * ((-1) ^ N * (1 + 2 * ∑ n ∈ range N, (-1 : ℤ⟦X⟧) ^ (n + 1) * X ^ ((n + 1) ^ 2)))
        - (-1) ^ N * (phiM * e2 F) = (2 * e2 F * (-1) ^ N) *
          (∑ n ∈ range N, (-1 : ℤ⟦X⟧) ^ (n + 1) * X ^ ((n + 1) ^ 2) - VM) := by
      rw [phiM]; ring
    rw [this]; exact dvd_mul_of_dvd_right h _
  have hs : ((-1 : ℤ⟦X⟧) ^ N) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have key : phiM * e2 F - F ^ 2 = (-1) ^ N *
      ((Z - e2 F * E) + (e2 F * E - (-1) ^ N * (phiM * e2 F)) -
        ((-1) ^ N * qp X (2 * N) ^ 2 - (-1) ^ N * F ^ 2)) * (-1) := by
    rw [hZ]; linear_combination (F ^ 2 - phiM * e2 F) * hs
  rw [key]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_sub (dvd_add a2 a3) a1) _) _

/-! ## (G3) Jacobi: `(q;q)_∞³ = ∑ (-1)^j (2j+1) q^{T_j}` -/

section Cube

/-- Differentiate the finite triple product at `ζ = -1`. -/
theorem finite_cube (n : ℕ) :
    -(qp (X : ℤ⟦X⟧) n * ((-1) ^ (n + 1) * qp X (n + 1))) =
      ∑ i ∈ range (2 * (n + 1) + 1),
        gauss (X : ℤ⟦X⟧) (2 * (n + 1)) i * X ^ eN (n + 1) i * (-1) ^ i * (i : ℤ⟦X⟧) := by
  set N := n + 1
  have hq : (Polynomial.C (X : ℤ⟦X⟧)) ≠ 0 := Polynomial.C_ne_zero.2 X_ne_zero'
  have hfi := finite_jtp (Polynomial.C (X : ℤ⟦X⟧)) (-Polynomial.X) hq N
  set P : Polynomial ℤ⟦X⟧ := (∏ k ∈ range n, (1 + -Polynomial.X * Polynomial.C (X : ℤ⟦X⟧) ^ (k + 1))) *
    ∏ k ∈ range N, (-Polynomial.X + Polynomial.C (X : ℤ⟦X⟧) ^ (k + 1)) with hP
  have hL : ∏ k ∈ range N, ((1 + -Polynomial.X * Polynomial.C (X : ℤ⟦X⟧) ^ k) *
      (-Polynomial.X + Polynomial.C (X : ℤ⟦X⟧) ^ (k + 1))) = P * (1 - Polynomial.X) := by
    rw [prod_mul_distrib, prod_range_succ']; simp only [pow_zero, mul_one, hP]; ring
  have hR : ∑ i ∈ range (2 * N + 1), gauss (Polynomial.C (X : ℤ⟦X⟧)) (2 * N) i *
      (-Polynomial.X) ^ i * Polynomial.C (X : ℤ⟦X⟧) ^ eN N i =
      ∑ i ∈ range (2 * N + 1), Polynomial.C (gauss (X : ℤ⟦X⟧) (2 * N) i * X ^ eN N i *
        (-1) ^ i) * Polynomial.X ^ i := by
    refine sum_congr rfl fun i _ => ?_
    rw [← map_gauss Polynomial.C, neg_pow]
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  rw [hL, hR] at hfi
  have hd := congrArg (fun p : Polynomial ℤ⟦X⟧ => (Polynomial.derivative p).eval 1) hfi
  simp only [map_sum, Polynomial.derivative_C_mul_X_pow] at hd
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_self, mul_zero, zero_add,
    zero_sub, Polynomial.eval_finsetSum,
    Polynomial.eval_C, Polynomial.eval_pow, one_pow, mul_one] at hd
  rw [← hd, hP, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_pow, neg_mul, one_mul]
  have e2 : ∏ x ∈ range N, (-1 + (X : ℤ⟦X⟧) ^ (x + 1)) = (-1) ^ N * qp X N := by
    have : (-1 : ℤ⟦X⟧) ^ N = ∏ _x ∈ range N, (-1 : ℤ⟦X⟧) := by rw [prod_const, card_range]
    rw [qp, this, ← prod_mul_distrib]
    exact prod_congr rfl fun k _ => by ring
  have e1 : ∏ x ∈ range n, (1 + -(X : ℤ⟦X⟧) ^ (x + 1)) = qp X n :=
    prod_congr rfl fun k _ => by ring
  rw [e1, e2]
  ring

theorem sum_cube (N : ℕ) :
    ∑ i ∈ range (2 * N + 1), (X : ℤ⟦X⟧) ^ eN N i * (-1) ^ i * (i : ℤ⟦X⟧) =
      -((-1) ^ N * ∑ m ∈ range N, (-1 : ℤ⟦X⟧) ^ m * (2 * (m : ℤ⟦X⟧) + 1) * X ^ tri m) := by
  set f : ℕ → ℤ⟦X⟧ := fun m => (-1) ^ m * ((N : ℤ⟦X⟧) - (m : ℤ⟦X⟧)) * X ^ tri m with hfdef
  have hl : ∑ n ∈ range N, (X : ℤ⟦X⟧) ^ eN N (N - 1 - n) * (-1) ^ (N - 1 - n) *
      ((N - 1 - n : ℕ) : ℤ⟦X⟧) = (-1) ^ N * ∑ n ∈ range N, f (n + 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    rw [eN_left N n hn, neg_one_pow_left N n hn, show N - 1 - n = N - (n + 1) by omega,
      Nat.cast_sub (by omega), hfdef]
    push_cast; ring
  have hf : ∑ n ∈ range N, f (n + 1) = ∑ m ∈ range N, f m - N := by
    have h1 := sum_range_succ' f N
    have h2 := sum_range_succ f N
    have h3 : f N = 0 := by simp [hfdef]
    have h4 : f 0 = N := by simp [hfdef, tri]
    rw [h2, h3, h4] at h1
    linear_combination -h1
  have hr : ∑ n ∈ range N, (X : ℤ⟦X⟧) ^ eN N (N + 1 + n) * (-1) ^ (N + 1 + n) *
      ((N + 1 + n : ℕ) : ℤ⟦X⟧) =
      (-1) ^ N * ∑ m ∈ range N, -((-1) ^ m * ((N : ℤ⟦X⟧) + 1 + (m : ℤ⟦X⟧)) * X ^ tri m) := by
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [eN_right, neg_one_pow_right]
    push_cast; ring
  have hc : ∑ m ∈ range N, f m + ∑ m ∈ range N, -((-1) ^ m * ((N : ℤ⟦X⟧) + 1 + (m : ℤ⟦X⟧)) * X ^ tri m) =
      -∑ m ∈ range N, (-1 : ℤ⟦X⟧) ^ m * (2 * (m : ℤ⟦X⟧) + 1) * X ^ tri m := by
    rw [← sum_add_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun m _ => by rw [hfdef]; ring
  rw [split_sum, hl, hf, hr, eN_mid]
  linear_combination (-1 : ℤ⟦X⟧) ^ N * hc

theorem jac_trunc (N : ℕ) :
    X ^ tri N ∣ jac - ∑ m ∈ range N, (-1 : ℤ⟦X⟧) ^ m * (2 * (m : ℤ⟦X⟧) + 1) * X ^ tri m := by
  have := ser_trunc tri tri_strictMono (fun j => (-1) ^ j * (2 * (j : ℤ) + 1)) N
  simp only [map_mul, map_pow, map_neg, map_one, map_add, map_ofNat, map_natCast] at this
  exact this

theorem F_ne_zero : F ≠ 0 := by
  intro h
  have := X_pow_dvd_iff.1 (F_approx 0) 0 (by omega)
  rw [h] at this
  simp at this

theorem gauss_cube : F ^ 3 = jac := by
  apply mul_left_cancel₀ F_ne_zero
  apply eq_of_dvd_all
  intro M
  set n := M with hn
  set N := n + 1 with hN
  have fc := finite_cube n
  set s : ℤ⟦X⟧ := (-1) ^ N with hs
  set J := ∑ m ∈ range N, (-1 : ℤ⟦X⟧) ^ m * (2 * (m : ℤ⟦X⟧) + 1) * X ^ tri m
  set E := ∑ i ∈ range (2 * N + 1), (X : ℤ⟦X⟧) ^ eN N i * (-1) ^ i * (i : ℤ⟦X⟧)
  set Z := ∑ i ∈ range (2 * N + 1), gauss (X : ℤ⟦X⟧) (2 * N) i * qp X N * qp X n *
    X ^ eN N i * ((-1) ^ i * (i : ℤ⟦X⟧))
  have hZ : Z = -(s * (qp X n * qp X N) ^ 2) := by
    have : Z = (∑ i ∈ range (2 * N + 1),
        gauss (X : ℤ⟦X⟧) (2 * N) i * X ^ eN N i * (-1) ^ i * (i : ℤ⟦X⟧)) * (qp X N * qp X n) := by
      rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
    rw [this, ← fc]; ring
  have a1 : X ^ M ∣ Z - F * E := by
    rw [mul_sum, ← sum_sub_distrib]
    refine dvd_sum fun i hi => ?_
    rw [mem_range] at hi
    have hb := eN_bound N i (by omega)
    have := gauss_term (N := N) (i := i) (a := N) (b := n) (c := 1) (s := eN N i) (M := M)
      (L := F) (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
      (by simpa using dvd_sub_comm.1 (F_approx (2 * N)))
    simp only [pow_one] at this
    have := dvd_mul_of_dvd_left this ((-1 : ℤ⟦X⟧) ^ i * (i : ℤ⟦X⟧))
    convert this using 1; ring
  have a3 : X ^ M ∣ jac - J :=
    (pow_dvd_pow X (show M ≤ tri N by have := le_tri N; omega)).trans (jac_trunc N)
  have a4 : X ^ M ∣ (qp X n * qp X N) ^ 2 - F ^ 4 := by
    have h1 := (pow_dvd_pow X (show M ≤ n + 1 by omega)).trans (dvd_sub_comm.1 (F_approx n))
    have h2 := (pow_dvd_pow X (show M ≤ N + 1 by omega)).trans (dvd_sub_comm.1 (F_approx N))
    have h12 := dvd_mul_sub_mul' h1 h2
    have := dvd_mul_sub_mul' h12 h12
    convert this using 1; ring
  have hE : E = -(s * J) := sum_cube N
  have hs2 : s ^ 2 = 1 := by rw [hs, ← pow_mul, mul_comm, pow_mul]; simp
  have key : F * F ^ 3 - F * jac =
      -s * (s * ((qp X n * qp X N) ^ 2 - F ^ 4) + (Z - F * E) + s * F * (jac - J)) := by
    rw [hZ, hE]; linear_combination (F * jac - F ^ 4) * hs2
  rw [key]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_add (dvd_mul_of_dvd_right a4 _) a1)
    (dvd_mul_of_dvd_right a3 _)) _

end Cube

/-! ## The identities in the `tsum`/`tprod` form of `Solution.Hypotheses` -/

theorem gaussPhi_holds : GaussPhi := by
  unfold GaussPhi; rw [tsum_VM, tprod_e2F, tprod_F, ← phiM]; exact gauss_phi

theorem gaussPsi_holds : GaussPsi := by
  unfold GaussPsi; rw [tsum_psi, tprod_e2F, tprod_F]; exact gauss_psi

theorem jacobiCube_holds : JacobiCube := by
  unfold JacobiCube; rw [tsum_jac, tprod_F]; exact gauss_cube

/-- All three classical identities hold (no hypotheses). -/
theorem classical_holds : Classical := ⟨gaussPhi_holds, gaussPsi_holds, jacobiCube_holds⟩

end Solution
