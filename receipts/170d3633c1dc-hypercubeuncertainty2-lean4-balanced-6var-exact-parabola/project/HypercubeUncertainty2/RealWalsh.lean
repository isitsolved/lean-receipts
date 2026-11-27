import HypercubeUncertainty2.Walsh

/-!
# Real-Valued Walsh–Hadamard Analysis, LP Duality, and Piecewise-Quadratic Bounds

This module develops the real-valued Fourier/Walsh toolkit on `Vec m = Fin m → ZMod 2`
needed for the universal hypercube uncertainty theorems:
- `walshR`: real-valued unnormalized Walsh–Hadamard transform, orthogonality, inversion,
  Plancherel, Parseval, and affine/linear equivariance.
- `dual_l1_bound` & `bounded_dual_l1_bound`: universal LP-duality / majorant inequalities
  bounding `∑ z, s z * w z` via an arbitrary real dual function `h : Vec m → ℝ`.
- `InPolytope` & `HasSign`: the balanced bounded-spectrum polytope `𝒫_d(K, Δ)` and sign
  compatibility `sgn(g z) * w z ≥ 0`, with full equivariance under invertible linear maps,
  translations, and complementation.
- `sum_sq_le_piecewise` & `sum_deficit_ge_piecewise`: exact piecewise-quadratic bounds for
  bounded vectors on finite sets (powering both Theorem 2b and Theorem 4).
-/

open Finset BigOperators

namespace HypercubeUncertainty2

/-! ### Real-Valued Walsh–Hadamard Transform -/

/-- Character sign as a real number `(-1)^b ∈ {+1, -1}`. -/
def sgnR (b : ZMod 2) : ℝ := (sgn b : ℝ)

lemma sgnR_zero : sgnR 0 = 1 := by simp [sgnR, sgn_zero]
lemma sgnR_one : sgnR 1 = -1 := by simp [sgnR, sgn_one]
lemma sgnR_add (a b : ZMod 2) : sgnR (a + b) = sgnR a * sgnR b := by
  simp only [sgnR, sgn_add, Int.cast_mul]
lemma sgnR_sq (a : ZMod 2) : (sgnR a) ^ 2 = 1 := by
  rw [sgnR, ← Int.cast_pow, sgn_sq]; simp
lemma sgnR_mul_self (a : ZMod 2) : sgnR a * sgnR a = 1 := by
  rw [sgnR, ← Int.cast_mul, sgn_mul_self]; simp
lemma abs_sgnR (a : ZMod 2) : |sgnR a| = 1 := by
  rw [sgnR, ← Int.cast_abs, abs_sgn]; simp

lemma sum_sgnR_dotProduct {m : ℕ} (x : Vec m) :
    (∑ ω : Vec m, sgnR (dotProduct ω x)) = if x = 0 then (2 : ℝ) ^ m else 0 := by
  have h : (∑ ω : Vec m, (sgn (dotProduct ω x) : ℝ)) =
      ((∑ ω : Vec m, sgn (dotProduct ω x) : ℤ) : ℝ) := by simp
  change (∑ ω : Vec m, (sgn (dotProduct ω x) : ℝ)) = _
  rw [h, sum_sgn_dotProduct]
  split_ifs <;> simp

lemma sum_sgnR_dotProduct_right {m : ℕ} (ω : Vec m) :
    (∑ x : Vec m, sgnR (dotProduct ω x)) = if ω = 0 then (2 : ℝ) ^ m else 0 := by
  simp_rw [dotProduct_comm_vec ω]
  exact sum_sgnR_dotProduct ω

/-- Unnormalized real-valued Walsh–Hadamard transform on `𝔽₂ᵐ`. -/
def walshR {m : ℕ} (f : Vec m → ℝ) (ω : Vec m) : ℝ :=
  ∑ x : Vec m, f x * sgnR (dotProduct ω x)

lemma walshR_zero {m : ℕ} (f : Vec m → ℝ) :
    walshR f 0 = ∑ x : Vec m, f x := by
  simp [walshR, sgnR_zero]

lemma walshR_int {m : ℕ} (F : Vec m → ℤ) (ω : Vec m) :
    walshR (fun x => (F x : ℝ)) ω = (walsh F ω : ℝ) := by
  simp [walshR, walsh, sgnR]

lemma walshR_sgn {m : ℕ} (f : Vec m → ZMod 2) (ω : Vec m) :
    walshR (fun x => sgnR (f x)) ω = (W f ω : ℝ) := by
  simpa [W, sgnR] using walshR_int (fun x => sgn (f x)) ω

lemma walshR_add {m : ℕ} (f g : Vec m → ℝ) (ω : Vec m) :
    walshR (fun x => f x + g x) ω = walshR f ω + walshR g ω := by
  simp only [walshR, add_mul, Finset.sum_add_distrib]

lemma walshR_sub {m : ℕ} (f g : Vec m → ℝ) (ω : Vec m) :
    walshR (fun x => f x - g x) ω = walshR f ω - walshR g ω := by
  simp only [walshR, sub_mul, Finset.sum_sub_distrib]

lemma walshR_smul {m : ℕ} (c : ℝ) (f : Vec m → ℝ) (ω : Vec m) :
    walshR (fun x => c * f x) ω = c * walshR f ω := by
  simp only [walshR, mul_assoc, ← Finset.mul_sum]

lemma walshR_const {m : ℕ} (c : ℝ) (ω : Vec m) :
    walshR (fun _ => c) ω = if ω = 0 then c * (2 : ℝ) ^ m else 0 := by
  simp only [walshR, ← Finset.mul_sum, sum_sgnR_dotProduct_right]
  split_ifs <;> ring

lemma walshR_inner {m : ℕ} (f g : Vec m → ℝ) :
    (∑ ω : Vec m, f ω * walshR g ω) = ∑ x : Vec m, walshR f x * g x := by
  simp only [walshR, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ω _ => ?_
  rw [dotProduct_comm_vec ω x]
  ring

lemma walshR_walshR {m : ℕ} (f : Vec m → ℝ) (x : Vec m) :
    walshR (walshR f) x = (2 : ℝ) ^ m * f x := by
  simp only [walshR, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ y : Vec m,
      (∑ ω : Vec m, f y * sgnR (dotProduct ω y) * sgnR (dotProduct x ω)) =
      f y * ∑ ω : Vec m, sgnR (dotProduct ω (y + x)) := by
    intro y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_assoc, ← sgnR_add, dotProduct_comm_vec x ω, ← dotProduct_add]
  simp_rw [h1, sum_sgnR_dotProduct]
  have h2 : ∀ y : Vec m, (y + x = 0) ↔ (y = x) := by
    intro y
    constructor
    · intro h
      calc y = y + (x + x) := by rw [vec_add_self, add_zero]
        _ = (y + x) + x := by rw [add_assoc]
        _ = x := by rw [h, zero_add]
    · intro h; rw [h, vec_add_self]
  simp_rw [h2]
  simp [mul_comm]

lemma sum_walshR_mul {m : ℕ} (f g : Vec m → ℝ) :
    (∑ ω : Vec m, walshR f ω * walshR g ω) = (2 : ℝ) ^ m * ∑ x : Vec m, f x * g x := by
  rw [walshR_inner]
  simp_rw [walshR_walshR, mul_assoc, ← Finset.mul_sum]

lemma parsevalR {m : ℕ} (f : Vec m → ℝ) :
    (∑ ω : Vec m, (walshR f ω) ^ 2) = (2 : ℝ) ^ m * ∑ x : Vec m, (f x) ^ 2 := by
  simp_rw [sq]
  exact sum_walshR_mul f f

lemma walshR_translate {m : ℕ} (f : Vec m → ℝ) (u ω : Vec m) :
    walshR (fun x => f (x + u)) ω = sgnR (dotProduct ω u) * walshR f ω := by
  simp only [walshR, Finset.mul_sum]
  let e : Vec m ≃ Vec m := Equiv.addRight u
  rw [← Equiv.sum_comp e (fun y => sgnR (dotProduct ω u) * (f y * sgnR (dotProduct ω y)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  change f (x + u) * sgnR (dotProduct ω x) =
    sgnR (dotProduct ω u) * (f (x + u) * sgnR (dotProduct ω (x + u)))
  rw [dotProduct_add, sgnR_add]
  have hsq : sgnR (dotProduct ω u) * sgnR (dotProduct ω u) = 1 := sgnR_mul_self _
  linear_combination -(f (x + u) * sgnR (dotProduct ω x)) * hsq

lemma walshR_comp_linearEquiv {m : ℕ} (f : Vec m → ℝ)
    (e : Vec m ≃ₗ[ZMod 2] Vec m) (ω : Vec m) :
    walshR (fun x => f (e x)) ω = walshR f ((linearEquivTranspose e).symm ω) := by
  simp only [walshR]
  rw [← Equiv.sum_comp e.toEquiv (fun y => f y * sgnR (dotProduct ((linearEquivTranspose e).symm ω) y))]
  refine Finset.sum_congr rfl fun x _ => ?_
  change f (e x) * sgnR (dotProduct ω x) =
    f (e x) * sgnR (dotProduct ((linearEquivTranspose e).symm ω) (e.toLinearMap x))
  congr 2
  rw [← dotProduct_linearTranspose]
  have happ : linearTranspose e.toLinearMap ((linearEquivTranspose e).symm ω) = ω :=
    (linearEquivTranspose e).apply_symm_apply ω
  rw [happ]

/-! ### Universal LP-Duality / Majorant Inequalities -/

/-- Universal LP-duality bound on `𝔽₂ᵐ`: for ANY real dual function `h : Vec m → ℝ`,
    every zero-mean `w` with `|w| ≤ K` and `|walshR w ω| ≤ M` (`ω ≠ 0`) satisfies
      `∑ z, s z * w z ≤ K * ∑ z, |s z - h z| + (M / 2^m) * ∑_{ω ≠ 0} |walshR h ω|`. -/
theorem dual_l1_bound {m : ℕ} (s h w : Vec m → ℝ) (K M : ℝ)
    (_hK : 0 ≤ K) (_hM : 0 ≤ M)
    (hw_bd : ∀ z : Vec m, |w z| ≤ K)
    (hw_zero : ∑ z : Vec m, w z = 0)
    (hw_spec : ∀ ω : Vec m, ω ≠ 0 → |walshR w ω| ≤ M) :
    ∑ z : Vec m, s z * w z ≤
      K * (∑ z : Vec m, |s z - h z|) +
        (M / (2 : ℝ) ^ m) * (∑ ω ∈ Finset.univ.erase 0, |walshR h ω|) := by
  have hsplit : ∑ z : Vec m, s z * w z =
      (∑ z : Vec m, (s z - h z) * w z) + (∑ z : Vec m, h z * w z) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  have h1 : ∑ z : Vec m, (s z - h z) * w z ≤ K * ∑ z : Vec m, |s z - h z| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    calc (s z - h z) * w z ≤ |(s z - h z) * w z| := le_abs_self _
      _ = |s z - h z| * |w z| := abs_mul _ _
      _ ≤ |s z - h z| * K := mul_le_mul_of_nonneg_left (hw_bd z) (abs_nonneg _)
      _ = K * |s z - h z| := mul_comm _ _
  have h2 : ∑ z : Vec m, h z * w z ≤
      (M / (2 : ℝ) ^ m) * ∑ ω ∈ Finset.univ.erase 0, |walshR h ω| := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hpl := sum_walshR_mul h w
    have hsum0 : ∑ ω : Vec m, walshR h ω * walshR w ω =
        ∑ ω ∈ Finset.univ.erase 0, walshR h ω * walshR w ω := by
      rw [← Finset.add_sum_erase Finset.univ (fun ω => walshR h ω * walshR w ω) (Finset.mem_univ 0)]
      rw [walshR_zero w, hw_zero, mul_zero, zero_add]
    have hle : ∑ ω ∈ Finset.univ.erase 0, walshR h ω * walshR w ω ≤
        M * ∑ ω ∈ Finset.univ.erase 0, |walshR h ω| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω hω => ?_
      have hω0 : ω ≠ 0 := Finset.ne_of_mem_erase hω
      calc walshR h ω * walshR w ω ≤ |walshR h ω * walshR w ω| := le_abs_self _
        _ = |walshR h ω| * |walshR w ω| := abs_mul _ _
        _ ≤ |walshR h ω| * M := mul_le_mul_of_nonneg_left (hw_spec ω hω0) (abs_nonneg _)
        _ = M * |walshR h ω| := mul_comm _ _
    have hmul : (2 : ℝ) ^ m * ∑ z : Vec m, h z * w z ≤
        M * ∑ ω ∈ Finset.univ.erase 0, |walshR h ω| := by
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith
  linarith

/-- Bounded-dual specialization: when `h : Vec m → [-1, 1]` and `s z = sgnR (g z)`,
    `|s z - h z| = 1 - s z * h z` holds identically, so `∑ |s - h|` evaluates directly in
    the Walsh domain via Plancherel! -/
theorem bounded_dual_l1_bound {m : ℕ} (g : Vec m → ZMod 2) (h w : Vec m → ℝ) (K M : ℝ)
    (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hh_bd : ∀ z : Vec m, |h z| ≤ 1)
    (hw_bd : ∀ z : Vec m, |w z| ≤ K)
    (hw_zero : ∑ z : Vec m, w z = 0)
    (hw_spec : ∀ ω : Vec m, ω ≠ 0 → |walshR w ω| ≤ M) :
    ∑ z : Vec m, sgnR (g z) * w z ≤
      ((2 : ℝ) ^ m - (∑ ω : Vec m, walshR h ω * (W g ω : ℝ)) / (2 : ℝ) ^ m) * K +
        (M / (2 : ℝ) ^ m) * (∑ ω ∈ Finset.univ.erase 0, |walshR h ω|) := by
  have hmain := dual_l1_bound (fun z => sgnR (g z)) h w K M hK hM hw_bd hw_zero hw_spec
  have habs : ∀ z : Vec m, |sgnR (g z) - h z| = 1 - sgnR (g z) * h z := by
    intro z
    have hhz := abs_le.mp (hh_bd z)
    rcases zmod2_cases (g z) with hg | hg
    · rw [hg, sgnR_zero, one_mul, abs_of_nonneg (by linarith)]
    · rw [hg, sgnR_one, abs_of_nonpos (by linarith)]; ring
  have hsum_abs : ∑ z : Vec m, |sgnR (g z) - h z| =
      (2 : ℝ) ^ m - (∑ ω : Vec m, walshR h ω * (W g ω : ℝ)) / (2 : ℝ) ^ m := by
    simp_rw [habs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hpl := sum_walshR_mul h (fun z => sgnR (g z))
    simp_rw [walshR_sgn] at hpl
    have hcomm : ∑ z : Vec m, h z * sgnR (g z) = ∑ z : Vec m, sgnR (g z) * h z :=
      Finset.sum_congr rfl fun z _ => mul_comm _ _
    rw [hcomm] at hpl
    have hdiv : (∑ ω : Vec m, walshR h ω * (W g ω : ℝ)) / (2 : ℝ) ^ m =
        ∑ z : Vec m, sgnR (g z) * h z := by
      rw [hpl, mul_div_cancel_left₀ _ (ne_of_gt hpos)]
    linarith
  rw [hsum_abs] at hmain
  linarith

/-! ### The Balanced Bounded-Spectrum Polytope `𝒫_d(K, Δ)` and Sign Compatibility -/

/-- Membership in the balanced bounded-spectrum polytope `𝒫_d(K, Δ)` on `𝔽₂^{2d}`. -/
def InPolytope (d : ℕ) (K Δ : ℝ) (w : Vec (2 * d) → ℝ) : Prop :=
  (∀ z : Vec (2 * d), |w z| ≤ K) ∧
  (∑ z : Vec (2 * d), w z = 0) ∧
  (∀ ω : Vec (2 * d), ω ≠ 0 → |walshR w ω| ≤ (2 : ℝ) ^ d * K + Δ)

/-- `w` is sign-compatible with Boolean function `g : 𝔽₂^m → 𝔽₂` iff `(-1)^{g(z)} w(z) ≥ 0`
    at every point `z` (allowing `w z = 0` on any coordinate). -/
def HasSign {m : ℕ} (g : Vec m → ZMod 2) (w : Vec m → ℝ) : Prop :=
  ∀ z : Vec m, 0 ≤ sgnR (g z) * w z

lemma abs_eq_sgnR_mul_of_hasSign {m : ℕ} {g : Vec m → ZMod 2} {w : Vec m → ℝ}
    (hs : HasSign g w) (z : Vec m) :
    |w z| = sgnR (g z) * w z := by
  have h0 := hs z
  rcases zmod2_cases (g z) with hg | hg
  · rw [hg, sgnR_zero, one_mul] at h0 ⊢
    exact abs_of_nonneg h0
  · rw [hg, sgnR_one] at h0 ⊢
    have hle : w z ≤ 0 := by linarith
    rw [abs_of_nonpos hle]; ring

lemma l2_le_K_mul_l1 {m : ℕ} (w : Vec m → ℝ) (K : ℝ)
    (hw : ∀ z : Vec m, |w z| ≤ K) :
    ∑ z : Vec m, (w z) ^ 2 ≤ K * ∑ z : Vec m, |w z| := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have h1 : (w z) ^ 2 = |w z| * |w z| := by rw [← sq_abs, sq]
  rw [h1]
  calc |w z| * |w z| ≤ K * |w z| := mul_le_mul_of_nonneg_right (hw z) (abs_nonneg _)

/-! ### Exact Piecewise-Quadratic Bounds on `[0, K]` -/

/-- Exact piecewise-quadratic upper bound on `∑_{z ∈ E} a(z)^2` for `a(z) ∈ [0, K]` with fixed
    sum `q * K + θ` (`0 ≤ θ ≤ K`): achieved when `q` entries equal `K`, one equals `θ`, and
    the rest equal `0`. Proved by strong induction on the number of strictly interior entries. -/
theorem sum_sq_le_piecewise {α : Type*} [DecidableEq α] (E : Finset α)
    (K : ℝ) (hK : 0 ≤ K) (q : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθK : θ ≤ K) :
    ∀ (a : α → ℝ), (∀ z ∈ E, 0 ≤ a z ∧ a z ≤ K) →
      (∑ z ∈ E, a z = (q : ℝ) * K + θ) →
      ∑ z ∈ E, (a z) ^ 2 ≤ (q : ℝ) * K ^ 2 + θ ^ 2 := by
  by_cases hK0 : K = 0
  · intro a ha _
    subst hK0
    have hθz : θ = 0 := by linarith
    subst hθz
    have haz : ∀ z ∈ E, a z = 0 := fun z hz => by linarith [(ha z hz).1, (ha z hz).2]
    calc ∑ z ∈ E, (a z) ^ 2 = ∑ _z ∈ E, (0 : ℝ) :=
          Finset.sum_congr rfl fun z hz => by rw [haz z hz]; norm_num
      _ = 0 := by simp
      _ ≤ _ := by norm_num
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    -- Strong induction on the number of strictly interior points `k = #{z ∈ E | 0 < a z < K}`!
    suffices h : ∀ k : ℕ, ∀ a : α → ℝ,
        (E.filter (fun z => 0 < a z ∧ a z < K)).card ≤ k →
        (∀ z ∈ E, 0 ≤ a z ∧ a z ≤ K) →
        (∑ z ∈ E, a z = (q : ℝ) * K + θ) →
        ∑ z ∈ E, (a z) ^ 2 ≤ (q : ℝ) * K ^ 2 + θ ^ 2 by
      intro a ha hsum
      exact h E.card a (Finset.card_filter_le _ _) ha hsum
    intro k
    induction k with
    | zero =>
      intro a hcard ha hsum
      -- Every element of `E` is `0` or `K`!
      have h0K : ∀ z ∈ E, a z = 0 ∨ a z = K := by
        intro z hz
        have hnot : z ∉ E.filter (fun z => 0 < a z ∧ a z < K) := by
          have hempty : E.filter (fun z => 0 < a z ∧ a z < K) = ∅ :=
            Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
          rw [hempty]; exact Finset.notMem_empty z
        simp only [Finset.mem_filter, hz, true_and, not_and_or, not_lt] at hnot
        rcases hnot with hle | hge
        · left; linarith [(ha z hz).1]
        · right; linarith [(ha z hz).2]
      let c := (E.filter (fun z => a z = K)).card
      have hsum_c : ∑ z ∈ E, a z = (c : ℝ) * K := by
        have hpt : ∀ z ∈ E, a z = if a z = K then K else 0 := by
          intro z hz
          rcases h0K z hz with h0 | hK'
          · rw [if_neg (by linarith), h0]
          · rw [if_pos hK', hK']
        rw [Finset.sum_congr rfl hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
      have hsq_c : ∑ z ∈ E, (a z) ^ 2 = (c : ℝ) * K ^ 2 := by
        have hpt : ∀ z ∈ E, (a z) ^ 2 = if a z = K then K ^ 2 else 0 := by
          intro z hz
          rcases h0K z hz with h0 | hK'
          · rw [if_neg (by linarith), h0]; norm_num
          · rw [if_pos hK', hK']
        rw [Finset.sum_congr rfl hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
      rw [hsq_c]
      have hcq : ((c : ℝ) - (q : ℝ)) * K = θ := by linarith
      have hdiff_ge : (0 : ℝ) ≤ (c : ℝ) - (q : ℝ) := by nlinarith
      have hdiff_le : (c : ℝ) - (q : ℝ) ≤ 1 := by nlinarith
      have hcq_int : c = q ∨ c = q + 1 := by
        have h1 : q ≤ c := by exact_mod_cast (sub_nonneg.mp hdiff_ge)
        have h2 : c ≤ q + 1 := by
          have : (c : ℝ) ≤ (q + 1 : ℕ) := by push_cast; linarith
          exact_mod_cast this
        omega
      rcases hcq_int with hc1 | hc2
      · rw [hc1] at hcq ⊢
        have hθ0' : θ = 0 := by linarith
        rw [hθ0']; norm_num
      · rw [hc2] at hcq ⊢
        have hθK' : θ = K := by push_cast at hcq; linarith
        rw [hθK']; push_cast; ring_nf; exact le_rfl
    | succ k ih =>
      intro a hcard ha hsum
      set I := E.filter (fun z => 0 < a z ∧ a z < K) with hI_def
      by_cases hI1 : I.card ≤ 1
      · by_cases hI0 : I.card = 0
        · exact ih a (by rw [← hI_def, hI0]; omega) ha hsum
        · -- Exactly one interior point `z₀`!
          have hcard1 : I.card = 1 := by omega
          rcases Finset.card_eq_one.mp hcard1 with ⟨z₀, hz₀_eq⟩
          have hz₀_mem : z₀ ∈ I := by rw [hz₀_eq]; simp
          have hz₀_E : z₀ ∈ E := (Finset.mem_filter.mp hz₀_mem).1
          have hz₀_int : 0 < a z₀ ∧ a z₀ < K := (Finset.mem_filter.mp hz₀_mem).2
          have h0K : ∀ z ∈ E.erase z₀, a z = 0 ∨ a z = K := by
            intro z hz
            have hne : z ≠ z₀ := Finset.ne_of_mem_erase hz
            have hzE : z ∈ E := Finset.mem_of_mem_erase hz
            have hnot : z ∉ I := by rw [hz₀_eq]; simp [hne]
            simp only [I, Finset.mem_filter, hzE, true_and, not_and_or, not_lt] at hnot
            rcases hnot with hle | hge
            · left; linarith [(ha z hzE).1]
            · right; linarith [(ha z hzE).2]
          let c := ((E.erase z₀).filter (fun z => a z = K)).card
          have hsum_er : ∑ z ∈ E.erase z₀, a z = (c : ℝ) * K := by
            have hpt : ∀ z ∈ E.erase z₀, a z = if a z = K then K else 0 := by
              intro z hz
              rcases h0K z hz with h0 | hK'
              · rw [if_neg (by linarith), h0]
              · rw [if_pos hK', hK']
            rw [Finset.sum_congr rfl hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, nsmul_eq_mul]
          have hsq_er : ∑ z ∈ E.erase z₀, (a z) ^ 2 = (c : ℝ) * K ^ 2 := by
            have hpt : ∀ z ∈ E.erase z₀, (a z) ^ 2 = if a z = K then K ^ 2 else 0 := by
              intro z hz
              rcases h0K z hz with h0 | hK'
              · rw [if_neg (by linarith), h0]; norm_num
              · rw [if_pos hK', hK']
            rw [Finset.sum_congr rfl hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, nsmul_eq_mul]
          have hsum_tot : (c : ℝ) * K + a z₀ = (q : ℝ) * K + θ := by
            rw [← hsum_er, add_comm, Finset.add_sum_erase E a hz₀_E, hsum]
          have hsq_tot : ∑ z ∈ E, (a z) ^ 2 = (c : ℝ) * K ^ 2 + (a z₀) ^ 2 := by
            rw [← hsq_er, add_comm, Finset.add_sum_erase E (fun z => (a z) ^ 2) hz₀_E]
          have hcq : c = q := by
            have h1 : ((c : ℝ) - (q : ℝ)) * K = θ - a z₀ := by linarith
            have hlt1 : (c : ℝ) - (q : ℝ) < 1 := by nlinarith
            have hgt : -1 < (c : ℝ) - (q : ℝ) := by nlinarith
            have hle1 : c ≤ q := by
              have : (c : ℝ) < (q + 1 : ℕ) := by push_cast; linarith
              have : c < q + 1 := by exact_mod_cast this
              omega
            have hge1 : q ≤ c := by
              have : (q : ℝ) < (c + 1 : ℕ) := by push_cast; linarith
              have : q < c + 1 := by exact_mod_cast this
              omega
            omega
          rw [hcq] at hsum_tot hsq_tot
          have ha_eq : a z₀ = θ := by linarith
          rw [hsq_tot, ha_eq]
      · -- At least two distinct interior points `x, y ∈ I`! Push them apart toward `{0, K}`!
        have h2 : 1 < I.card := by omega
        rcases Finset.one_lt_card.mp h2 with ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩
        -- Order `(x, y)` so `a x ≤ a y`
        obtain ⟨x, hx, y, hy, hxy, hax_le⟩ :
            ∃ x ∈ I, ∃ y ∈ I, x ≠ y ∧ a x ≤ a y := by
          by_cases hle : a x₀ ≤ a y₀
          · exact ⟨x₀, hx₀, y₀, hy₀, hxy₀, hle⟩
          · exact ⟨y₀, hy₀, x₀, hx₀, hxy₀.symm, le_of_not_ge hle⟩
        have hxE : x ∈ E := (Finset.mem_filter.mp hx).1
        have hyE : y ∈ E := (Finset.mem_filter.mp hy).1
        have hxint : 0 < a x ∧ a x < K := (Finset.mem_filter.mp hx).2
        have hyint : 0 < a y ∧ a y < K := (Finset.mem_filter.mp hy).2
        let δ : ℝ := min (a x) (K - a y)
        have hδ_pos : 0 < δ := lt_min hxint.1 (by linarith)
        let a' : α → ℝ := fun z =>
          if z = x then a x - δ else if z = y then a y + δ else a z
        have ha'_bd : ∀ z ∈ E, 0 ≤ a' z ∧ a' z ≤ K := by
          intro z hz
          simp only [a']
          split_ifs with hzx hzy
          · exact ⟨by have := min_le_left (a x) (K - a y); linarith, by linarith⟩
          · exact ⟨by linarith, by have := min_le_right (a x) (K - a y); linarith⟩
          · exact ha z hz
        have ha'_sum : ∑ z ∈ E, a' z = ∑ z ∈ E, a z := by
          have hsub : ∑ z ∈ E, (a' z - a z) = 0 := by
            have hpt : ∀ z ∈ E, a' z - a z =
                (if z = x then -δ else 0) + (if z = y then δ else 0) := by
              intro z _
              by_cases hzx : z = x
              · subst hzx; simp [a', hxy]
              · by_cases hzy : z = y
                · subst hzy; simp [a', hzx]
                · simp [a', hzx, hzy]
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
            simp [hxE, hyE]
          linarith [Finset.sum_sub_distrib (s := E) (f := a') (g := a)]
        have ha'_sq : ∑ z ∈ E, (a z) ^ 2 ≤ ∑ z ∈ E, (a' z) ^ 2 := by
          have hdiff : ∑ z ∈ E, ((a' z) ^ 2 - (a z) ^ 2) =
              ((a x - δ) ^ 2 - (a x) ^ 2) + ((a y + δ) ^ 2 - (a y) ^ 2) := by
            have hpt : ∀ z ∈ E, (a' z) ^ 2 - (a z) ^ 2 =
                (if z = x then (a x - δ) ^ 2 - (a x) ^ 2 else 0) +
                (if z = y then (a y + δ) ^ 2 - (a y) ^ 2 else 0) := by
              intro z _
              by_cases hzx : z = x
              · subst hzx; simp [a', hxy]
              · by_cases hzy : z = y
                · subst hzy; simp [a', hzx]
                · simp [a', hzx, hzy]
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
            simp [hxE, hyE]
          have hpos : 0 ≤ ((a x - δ) ^ 2 - (a x) ^ 2) + ((a y + δ) ^ 2 - (a y) ^ 2) := by
            nlinarith
          linarith [Finset.sum_sub_distrib (s := E) (f := fun z => (a' z) ^ 2) (g := fun z => (a z) ^ 2)]
        -- Interior set strictly shrinks: `I' ⊂ I` because at least one of `x, y` hits `0` or `K`!
        set I' := E.filter (fun z => 0 < a' z ∧ a' z < K)
        have hI'_ssub : I' ⊂ I := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro z hz
            have hzE := (Finset.mem_filter.mp hz).1
            have hzint := (Finset.mem_filter.mp hz).2
            refine Finset.mem_filter.mpr ⟨hzE, ?_⟩
            by_cases hzx : z = x
            · subst hzx; exact hxint
            · by_cases hzy : z = y
              · subst hzy; exact hyint
              · simpa [a', hzx, hzy] using hzint
          · intro heq
            rcases min_choice (a x) (K - a y) with hδ1 | hδ2
            · have hx_in : x ∈ I' := by rw [heq]; exact hx
              have hx_pos := (Finset.mem_filter.mp hx_in).2.1
              simp only [a', if_pos rfl, δ, hδ1, sub_self] at hx_pos
              exact lt_irrefl 0 hx_pos
            · have hy_in : y ∈ I' := by rw [heq]; exact hy
              have hy_lt := (Finset.mem_filter.mp hy_in).2.2
              simp [a', hxy.symm, δ, hδ2] at hy_lt
        have hI'_card : I'.card ≤ k := by
          have hlt := Finset.card_lt_card hI'_ssub
          omega
        have hrec := ih a' hI'_card ha'_bd (by linarith)
        linarith

/-- Exact piecewise-quadratic lower bound on the deficit `∑_{z ∈ E} (2*K*r(z) - r(z)^2)` when
    `r(z) ∈ [0, K]` and `∑_{z ∈ E} r(z) ≥ m*K - η` (`m ≥ 1`, `0 ≤ η ≤ K`). -/
theorem sum_deficit_ge_piecewise {α : Type*} [DecidableEq α] (E : Finset α) (r : α → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hr : ∀ z ∈ E, 0 ≤ r z ∧ r z ≤ K)
    (m : ℕ) (η : ℝ) (hη0 : 0 ≤ η) (hηK : η ≤ K) (hm : 1 ≤ m)
    (hsum : (m : ℝ) * K - η ≤ ∑ z ∈ E, r z) :
    (m : ℝ) * K ^ 2 - η ^ 2 ≤ ∑ z ∈ E, (2 * K * r z - (r z) ^ 2) := by
  by_cases hge : (m : ℝ) * K ≤ ∑ z ∈ E, r z
  · have hlin : K * ∑ z ∈ E, r z ≤ ∑ z ∈ E, (2 * K * r z - (r z) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      have h0 := (hr z hz).1
      have h1 := (hr z hz).2
      nlinarith
    nlinarith
  · push Not at hge
    set θ : ℝ := (∑ z ∈ E, r z) - ((m - 1 : ℕ) : ℝ) * K
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm]; simp
    have hθ_ge : K - η ≤ θ := by
      simp only [θ, hm1]; linarith
    have hθ0 : 0 ≤ θ := by linarith
    have hθK : θ ≤ K := by
      simp only [θ, hm1]; linarith
    have hsum_eq : ∑ z ∈ E, r z = ((m - 1 : ℕ) : ℝ) * K + θ := by
      simp only [θ]; ring
    have hsq := sum_sq_le_piecewise E K hK (m - 1) θ hθ0 hθK r hr hsum_eq
    have hexp : ∑ z ∈ E, (2 * K * r z - (r z) ^ 2) =
        2 * K * (∑ z ∈ E, r z) - ∑ z ∈ E, (r z) ^ 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hsum_eq]
    rw [hm1] at hsq ⊢
    nlinarith

end HypercubeUncertainty2
