import HypercubeUncertainty2.RealWalsh
import HypercubeUncertainty2.Rigidity
import HypercubeUncertainty2.Balanced2nMain

/-!
# Universal Hypercube Uncertainty Theorems (All Dimensions `d ≥ 1`)

Machine-verified proofs of Theorems 1–4 and their finite-`n` Dobbertin corollaries:
- **Theorem 1a (`continuous_dobbertin_recursion`)**: For every `d ≥ 1`, every normal bent
  function `B` on `𝔽₂^{2d}` vanishing on an affine `d`-flat `F`, and every zero-mean
  `u : 𝔽₂^d → [-K, K]` with `‖û‖_∞ ≤ Δ`, inserting `u` on `F` yields `w ∈ 𝒫_d(K, Δ)` with
  `∑ w² = (2^{2d} - 2^d) K² + ∑ u²`.
- **Theorem 1b (`wide_parabola_witness`)**: For even `d = 2k ≥ 2`, taking `u` from a bent
  function on `𝔽₂^d` achieves exact parabola equality `(2^{2d} - 2^d) K² + (1 - 2^{-d}) Δ²`
  across the exponentially wider regime `0 ≤ Δ ≤ (2^d / (2^{d/2} + 1)) K`.
- **Theorem 2a (`universal_bent_ball_l1`)**: For every `d ≥ 1`, every bent function `B`
  (normal or non-normal, arbitrary degree) with `W B 0 = 2^d`, and every `g = B ⊕ 1_{S₀} ⊕ 1_{S₁}`
  (`S₀ ⊆ B⁻¹(0)`, `S₁ ⊆ B⁻¹(1)`) in the Hamming ball `|S₀| + |S₁| ≤ 2^{d-1}`,
    `∑ |w| ≤ (2^{2d} - 2^d - 4|S₁|/2^d) K + (2(|S₀|+|S₁|)(1 - 2^{-d}) - 4|S₁|/2^{2d}) Δ`.
- **Corollary 2a (`near_bent_l2_delta_zero`)**: Combining Theorem 2a with `near_bent_rigidity`,
  every near-bent sign pattern (`‖W g‖_∞ ≤ 2^d + 2`) in `2d ≥ 6` variables satisfies
  Conjecture 1 at `Δ = 0`: `∑ w² ≤ (2^{2d} - 2^d) K²`.
- **Theorem 2b (`bent_single_flip_l2`)**: For every `d ≥ 2`, every bent `B` with `W B 0 = 2^d`,
  every `x₀ ∈ B⁻¹(0)`, every `K ≥ 0`, and **every** `Δ ≥ 0`,
    `∑ w² ≤ (2^{2d} - 2^d) K² + 2 min(K², (1 - 2^{-d})² Δ²)`.
- **Theorem 3 (`universal_normal_flat_l1`)**: For every `d ≥ 1`, every normal bent `B` with
  affine `d`-flat `F ⊆ B⁻¹(0)`, and every subset `S ⊆ F` of **arbitrary size** `0 ≤ |S| ≤ 2^d`,
    `∑ |w| ≤ (2^{2d} - 2^d) K + (1 - 2^{-d}) M_F(S) Δ`.
- **Theorem 4 (`signed_quadrant_l2`)**: For every `d ≥ 1`, every `g : 𝔽₂^{2d} → 𝔽₂` with
  `|W g u*| = 2^d + G` (`u* ≠ 0`, `G ≥ |W g 0|`), and every `0 ≤ Δ ≤ 2K`,
    `∑ (K² - w²) ≥ G K² - (1/2) Δ²`.
- **Corollaries 4a & 4b (`e2n_minus_3_balanced_elimination`, `e2n_minus_3_normal_flat_elimination`)**:
  Unconditional elimination of all balanced sign patterns and all normal-flat sign patterns for
  `E_{2n-3}` (`K = 8`, `Δ = 8`) across all `n ≥ 7` (`d = n - 3 ≥ 4`).
-/

open Finset BigOperators

namespace HypercubeUncertainty2

/-! ### Affine `d`-Flats Inside Normal Bent Functions -/

/-- The adjoint `Lᵀ : Vec (2*d) →ₗ Vec d` of a linear map `L : Vec d →ₗ Vec (2*d)` with respect
    to `dotProduct`. -/
def linAdjoint {m n : ℕ} (L : Vec m →ₗ[ZMod 2] Vec n) : Vec n →ₗ[ZMod 2] Vec m where
  toFun ω i := dotProduct ω (L (Pi.single i 1))
  map_add' ω₁ ω₂ := by ext i; simp [add_dotProduct]
  map_smul' c ω := by ext i; simp [smul_dotProduct]

lemma dotProduct_linAdjoint {m n : ℕ} (L : Vec m →ₗ[ZMod 2] Vec n) (ω : Vec n) (v : Vec m) :
    dotProduct (linAdjoint L ω) v = dotProduct ω (L v) := by
  have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ZMod 2) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum, dotProduct_sum]
  simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, linAdjoint, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `IsNormalFlat d B x₀ L` means `B` is bent on `𝔽₂^{2d}` and vanishes identically on the
    affine `d`-flat `F = {x₀ + L v | v ∈ 𝔽₂^d}` (`L` injective). -/
def IsNormalFlat (d : ℕ) (B : Vec (2 * d) → ZMod 2) (x₀ : Vec (2 * d))
    (L : Vec d →ₗ[ZMod 2] Vec (2 * d)) : Prop :=
  IsBent B ∧ Function.Injective L ∧ ∀ v : Vec d, B (x₀ + L v) = 0

lemma card_ker_linAdjoint {d : ℕ} (L : Vec d →ₗ[ZMod 2] Vec (2 * d))
    (hL : Function.Injective L) :
    (Finset.univ.filter (fun ω : Vec (2 * d) => linAdjoint L ω = 0)).card = 2 ^ d := by
  -- Double count `∑ ω, ∑ v, sgn (dotProduct ω (L v))`!
  have hlhs : ∑ ω : Vec (2 * d), ∑ v : Vec d, sgn (dotProduct ω (L v)) =
      (2 : ℤ) ^ d * ((Finset.univ.filter (fun ω : Vec (2 * d) => linAdjoint L ω = 0)).card : ℤ) := by
    have hinner : ∀ ω : Vec (2 * d),
        (∑ v : Vec d, sgn (dotProduct ω (L v))) =
          if linAdjoint L ω = 0 then (2 : ℤ) ^ d else 0 := by
      intro ω
      simp_rw [← dotProduct_linAdjoint]
      exact sum_sgn_dotProduct_right (linAdjoint L ω)
    simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  have hrhs : ∑ ω : Vec (2 * d), ∑ v : Vec d, sgn (dotProduct ω (L v)) = (2 : ℤ) ^ (2 * d) := by
    rw [Finset.sum_comm]
    simp_rw [sum_sgn_dotProduct]
    have hinj : ∀ v : Vec d, (L v = 0) ↔ (v = 0) := fun v => by
      constructor
      · intro h; exact hL (by rw [h, map_zero])
      · intro h; rw [h, map_zero]
    simp_rw [hinj]
    simp
  have h2d_eq : (2 : ℤ) ^ (2 * d) = (2 : ℤ) ^ d * (2 : ℤ) ^ d := by
    rw [← pow_add, two_mul]
  have hpos : (0 : ℤ) < (2 : ℤ) ^ d := by positivity
  have hcard : ((Finset.univ.filter (fun ω : Vec (2 * d) => linAdjoint L ω = 0)).card : ℤ) =
      (2 : ℤ) ^ d := by
    nlinarith
  exact_mod_cast hcard

/-- Key structural identity for a normal bent function on an affine `d`-flat `F = x₀ + im(L)`:
    every frequency `ω ∈ (im L)⊥` satisfies `W B ω = (-1)^{ω · x₀} * 2^d` (and in particular
    `W B 0 = +2^d`). -/
lemma normalFlat_W_eq {d : ℕ} {B : Vec (2 * d) → ZMod 2} {x₀ : Vec (2 * d)}
    {L : Vec d →ₗ[ZMod 2] Vec (2 * d)} (hF : IsNormalFlat d B x₀ L)
    (ω : Vec (2 * d)) (hω : linAdjoint L ω = 0) :
    W B ω = sgn (dotProduct ω x₀) * (2 : ℤ) ^ d := by
  rcases hF with ⟨hB, hL, hvan⟩
  set K := Finset.univ.filter (fun u : Vec (2 * d) => linAdjoint L u = 0)
  have hKcard : K.card = 2 ^ d := card_ker_linAdjoint L hL
  -- Multiply `∑_{u ∈ K} sgn(u·x₀) * W B u` by `2^d` and evaluate via Walsh inversion!
  have hsum_K : (2 : ℤ) ^ d * ∑ u ∈ K, sgn (dotProduct u x₀) * W B u =
      (2 : ℤ) ^ d * (2 : ℤ) ^ (2 * d) := by
    have h1 : (2 : ℤ) ^ d * ∑ u ∈ K, sgn (dotProduct u x₀) * W B u =
        ∑ u : Vec (2 * d), (∑ v : Vec d, sgn (dotProduct u (L v))) *
          (sgn (dotProduct u x₀) * W B u) := by
      have hfilt : ∀ u : Vec (2 * d),
          (∑ v : Vec d, sgn (dotProduct u (L v))) =
            if u ∈ K then (2 : ℤ) ^ d else 0 := by
        intro u
        simp_rw [← dotProduct_linAdjoint, sum_sgn_dotProduct_right]
        simp [K]
      simp_rw [hfilt, ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        ← Finset.mul_sum]
      have hKeq : Finset.univ.filter (fun u : Vec (2 * d) => u ∈ K) = K := by ext u; simp
      rw [hKeq]
    rw [h1]
    have h2 : ∑ u : Vec (2 * d), (∑ v : Vec d, sgn (dotProduct u (L v))) *
          (sgn (dotProduct u x₀) * W B u) =
        ∑ v : Vec d, walsh (walsh (fun z => sgn (B z))) (x₀ + L v) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [walsh, W]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [dotProduct_comm_vec (x₀ + L v) u, dotProduct_add, sgn_add]
      ring
    rw [h2]
    simp_rw [walsh_walsh, hvan, sgn_zero, mul_one, Finset.sum_const, Finset.card_univ, card_vec,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (0 : ℤ) < (2 : ℤ) ^ d := by positivity
  have hsum_eq : ∑ u ∈ K, sgn (dotProduct u x₀) * W B u = (2 : ℤ) ^ (2 * d) := by
    nlinarith
  have hdiff_zero : ∑ u ∈ K, ((2 : ℤ) ^ d - sgn (dotProduct u x₀) * W B u) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hKcard, nsmul_eq_mul, hsum_eq]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add, two_mul, sub_self]
  have hnonneg : ∀ u ∈ K, 0 ≤ (2 : ℤ) ^ d - sgn (dotProduct u x₀) * W B u := by
    intro u _
    have habs : |sgn (dotProduct u x₀) * W B u| = (2 : ℤ) ^ d := by
      rw [abs_mul, abs_sgn, one_mul, hB u]
    linarith [le_abs_self (sgn (dotProduct u x₀) * W B u)]
  have hω_mem : ω ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero ω hω_mem
  have hprod : sgn (dotProduct ω x₀) * W B ω = (2 : ℤ) ^ d := by linarith
  calc W B ω = sgn (dotProduct ω x₀) * (sgn (dotProduct ω x₀) * W B ω) := by
        rw [← mul_assoc, sgn_mul_self, one_mul]
    _ = sgn (dotProduct ω x₀) * (2 : ℤ) ^ d := by rw [hprod]

lemma normalFlat_W_zero {d : ℕ} {B : Vec (2 * d) → ZMod 2} {x₀ : Vec (2 * d)}
    {L : Vec d →ₗ[ZMod 2] Vec (2 * d)} (hF : IsNormalFlat d B x₀ L) :
    W B 0 = (2 : ℤ) ^ d := by
  have h := normalFlat_W_eq hF 0 (map_zero _)
  simpa [zero_dotProduct, sgn_zero] using h

/-- Coset cancellation: for any `v₀ ≠ 0`, the signed Walsh sum of `B` over the coset
    `{ω | Lᵀ ω = v₀}` vanishes identically, so `sgn(ω·x₀) * W B ω` takes both signs `±2^d`. -/
lemma normalFlat_coset_both_signs {d : ℕ} {B : Vec (2 * d) → ZMod 2} {x₀ : Vec (2 * d)}
    {L : Vec d →ₗ[ZMod 2] Vec (2 * d)} (hF : IsNormalFlat d B x₀ L)
    (v₀ : Vec d) (hv₀ : v₀ ≠ 0) :
    (∃ ω : Vec (2 * d), linAdjoint L ω = v₀ ∧ sgn (dotProduct ω x₀) * W B ω = (2 : ℤ) ^ d) ∧
    (∃ ω : Vec (2 * d), linAdjoint L ω = v₀ ∧ sgn (dotProduct ω x₀) * W B ω = -((2 : ℤ) ^ d)) := by
  rcases hF with ⟨hB, hL, hvan⟩
  set C := Finset.univ.filter (fun u : Vec (2 * d) => linAdjoint L u = v₀)
  -- First show `∑_{u ∈ C} sgn(u·x₀) * W B u = 0`!
  have hsum_C : (2 : ℤ) ^ d * ∑ u ∈ C, sgn (dotProduct u x₀) * W B u = 0 := by
    have hfilt : ∀ u : Vec (2 * d),
        (∑ v : Vec d, sgn (dotProduct (linAdjoint L u + v₀) v)) =
          if u ∈ C then (2 : ℤ) ^ d else 0 := by
      intro u
      rw [sum_sgn_dotProduct_right]
      have hiff : (linAdjoint L u + v₀ = 0) ↔ (u ∈ C) := by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          calc linAdjoint L u = (linAdjoint L u + v₀) + v₀ := by rw [add_assoc, vec_add_self, add_zero]
            _ = v₀ := by rw [h, zero_add]
        · intro h; rw [h, vec_add_self]
      simp_rw [hiff]
    have h1 : (2 : ℤ) ^ d * ∑ u ∈ C, sgn (dotProduct u x₀) * W B u =
        ∑ u : Vec (2 * d), (∑ v : Vec d, sgn (dotProduct (linAdjoint L u + v₀) v)) *
          (sgn (dotProduct u x₀) * W B u) := by
      simp_rw [hfilt, ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        ← Finset.mul_sum]
      have hCeq : Finset.univ.filter (fun u : Vec (2 * d) => u ∈ C) = C := by ext u; simp
      rw [hCeq]
    rw [h1]
    have h2 : ∑ u : Vec (2 * d), (∑ v : Vec d, sgn (dotProduct (linAdjoint L u + v₀) v)) *
          (sgn (dotProduct u x₀) * W B u) =
        ∑ v : Vec d, sgn (dotProduct v₀ v) * walsh (walsh (fun z => sgn (B z))) (x₀ + L v) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [walsh, W, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [add_dotProduct, dotProduct_linAdjoint, sgn_add, dotProduct_comm_vec (x₀ + L v) u,
        dotProduct_add, sgn_add]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [h2]
    simp_rw [walsh_walsh, hvan, sgn_zero, mul_one, ← Finset.sum_mul, sum_sgn_dotProduct_right,
      if_neg hv₀, zero_mul]
  -- Also `C` is nonempty (`C.card = 2^d` by the exact same double count)!
  have hCcard : C.card = 2 ^ d := by
    have hlhs : ∑ u : Vec (2 * d), ∑ v : Vec d, sgn (dotProduct (linAdjoint L u + v₀) v) =
        (2 : ℤ) ^ d * (C.card : ℤ) := by
      have hinner : ∀ u : Vec (2 * d),
          (∑ v : Vec d, sgn (dotProduct (linAdjoint L u + v₀) v)) =
            if u ∈ C then (2 : ℤ) ^ d else 0 := by
        intro u
        rw [sum_sgn_dotProduct_right]
        have hiff : (linAdjoint L u + v₀ = 0) ↔ (u ∈ C) := by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h
            calc linAdjoint L u = (linAdjoint L u + v₀) + v₀ := by rw [add_assoc, vec_add_self, add_zero]
              _ = v₀ := by rw [h, zero_add]
          · intro h; rw [h, vec_add_self]
        simp_rw [hiff]
      simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hCeq : Finset.univ.filter (fun u : Vec (2 * d) => u ∈ C) = C := by ext u; simp
      rw [hCeq]; ring
    have hrhs : ∑ u : Vec (2 * d), ∑ v : Vec d, sgn (dotProduct (linAdjoint L u + v₀) v) =
        (2 : ℤ) ^ (2 * d) := by
      rw [Finset.sum_comm]
      have hinner : ∀ v : Vec d,
          (∑ u : Vec (2 * d), sgn (dotProduct (linAdjoint L u + v₀) v)) =
            sgn (dotProduct v₀ v) * (if v = 0 then (2 : ℤ) ^ (2 * d) else 0) := by
        intro v
        have hterm : ∀ u : Vec (2 * d),
            sgn (dotProduct (linAdjoint L u + v₀) v) =
              sgn (dotProduct v₀ v) * sgn (dotProduct u (L v)) := by
          intro u; rw [add_dotProduct, dotProduct_linAdjoint, sgn_add]; ring
        simp_rw [hterm, ← Finset.mul_sum, sum_sgn_dotProduct]
        have hinj : (L v = 0) ↔ (v = 0) :=
          ⟨fun h => hL (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩
        simp_rw [hinj]
      simp_rw [hinner, mul_ite, mul_zero]
      simp [dotProduct_zero, sgn_zero]
    have h2d_eq : (2 : ℤ) ^ (2 * d) = (2 : ℤ) ^ d * (2 : ℤ) ^ d := by rw [← pow_add, two_mul]
    have hpos : (0 : ℤ) < (2 : ℤ) ^ d := by positivity
    have hcard : (C.card : ℤ) = (2 : ℤ) ^ d := by nlinarith
    exact_mod_cast hcard
  have hCne : C.Nonempty := Finset.card_pos.mp (by rw [hCcard]; positivity)
  have hpos : (0 : ℤ) < (2 : ℤ) ^ d := by positivity
  have hsum0 : ∑ u ∈ C, sgn (dotProduct u x₀) * W B u = 0 := by nlinarith
  have hpm : ∀ u ∈ C, sgn (dotProduct u x₀) * W B u = (2 : ℤ) ^ d ∨
      sgn (dotProduct u x₀) * W B u = -((2 : ℤ) ^ d) := by
    intro u _
    have habs : |sgn (dotProduct u x₀) * W B u| = (2 : ℤ) ^ d := by
      rw [abs_mul, abs_sgn, one_mul, hB u]
    exact eq_or_eq_neg_of_abs_eq habs
  constructor
  · by_contra hall
    push Not at hall
    have hall_neg : ∀ u ∈ C, sgn (dotProduct u x₀) * W B u = -((2 : ℤ) ^ d) := by
      intro u hu
      have huL : linAdjoint L u = v₀ := (Finset.mem_filter.mp hu).2
      rcases hpm u hu with hp | hn
      · exact absurd hp (hall u huL)
      · exact hn
    have hneg_sum : ∑ u ∈ C, sgn (dotProduct u x₀) * W B u = -(C.card : ℤ) * (2 : ℤ) ^ d := by
      rw [Finset.sum_congr rfl hall_neg, Finset.sum_const, nsmul_eq_mul]; ring
    have hCpos : (0 : ℤ) < (C.card : ℤ) := by rw [hCcard]; positivity
    nlinarith
  · by_contra hall
    push Not at hall
    have hall_pos : ∀ u ∈ C, sgn (dotProduct u x₀) * W B u = (2 : ℤ) ^ d := by
      intro u hu
      have huL : linAdjoint L u = v₀ := (Finset.mem_filter.mp hu).2
      rcases hpm u hu with hp | hn
      · exact hp
      · exact absurd hn (hall u huL)
    have hpos_sum : ∑ u ∈ C, sgn (dotProduct u x₀) * W B u = (C.card : ℤ) * (2 : ℤ) ^ d := by
      rw [Finset.sum_congr rfl hall_pos, Finset.sum_const, nsmul_eq_mul]
    have hCpos : (0 : ℤ) < (C.card : ℤ) := by rw [hCcard]; positivity
    nlinarith

/-! ### Theorem 1: Continuous Dobbertin Recursion & Wide-Parabola Optimality -/

/-- **Theorem 1a (Continuous Dobbertin Recursion)**:
    For every `d ≥ 1`, every normal bent `B` on `𝔽₂^{2d}` vanishing on an affine `d`-flat
    `F = x₀ + im(L)`, and every zero-mean `u : 𝔽₂^d → [-K, K]` with `‖û‖_∞ ≤ Δ`, replacing
    `K (-1)^B` by `u` on `F` produces `w ∈ 𝒫_d(K, Δ)` with
      `∑_{z ∈ 𝔽₂^{2d}} w(z)² = (2^{2d} - 2^d) K² + ∑_{v ∈ 𝔽₂^d} u(v)²`. -/
theorem continuous_dobbertin_recursion {d : ℕ}
    (B : Vec (2 * d) → ZMod 2) (x₀ : Vec (2 * d)) (L : Vec d →ₗ[ZMod 2] Vec (2 * d))
    (hF : IsNormalFlat d B x₀ L)
    (K Δ : ℝ) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ)
    (u : Vec d → ℝ)
    (hu_bd : ∀ v : Vec d, |u v| ≤ K)
    (hu_zero : ∑ v : Vec d, u v = 0)
    (hu_spec : ∀ α : Vec d, α ≠ 0 → |walshR u α| ≤ Δ) :
    ∃ w : Vec (2 * d) → ℝ,
      InPolytope d K Δ w ∧
      ∑ z : Vec (2 * d), (w z) ^ 2 =
        ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * K ^ 2 + ∑ v : Vec d, (u v) ^ 2 := by
  classical
  rcases hF with ⟨hB, hL, hvan⟩
  have hF' : IsNormalFlat d B x₀ L := ⟨hB, hL, hvan⟩
  let fMap : Vec d ↪ Vec (2 * d) :=
    ⟨fun v => x₀ + L v, fun v₁ v₂ h => hL (add_left_cancel h)⟩
  let Fset : Finset (Vec (2 * d)) := Finset.univ.map fMap
  let w : Vec (2 * d) → ℝ := fun z =>
    if h : ∃ v : Vec d, z = x₀ + L v then u (Classical.choose h) else K * sgnR (B z)
  have hw_onF : ∀ v : Vec d, w (x₀ + L v) = u v := by
    intro v
    have hex : ∃ v' : Vec d, x₀ + L v = x₀ + L v' := ⟨v, rfl⟩
    simp only [w, dif_pos hex]
    have hch : x₀ + L v = x₀ + L (Classical.choose hex) := Classical.choose_spec hex
    have hveq : Classical.choose hex = v := (hL (add_left_cancel hch)).symm
    rw [hveq]
  have hw_offF : ∀ z : Vec (2 * d), z ∉ Fset → w z = K * sgnR (B z) := by
    intro z hz
    have hnot : ¬∃ v : Vec d, z = x₀ + L v := by
      rintro ⟨v, rfl⟩
      exact hz (Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩)
    simp only [w, dif_neg hnot]
  have hwalsh_w : ∀ ω : Vec (2 * d),
      walshR w ω = K * (W B ω : ℝ) +
        sgnR (dotProduct ω x₀) * (walshR u (linAdjoint L ω) -
          K * (if linAdjoint L ω = 0 then (2 : ℝ) ^ d else 0)) := by
    intro ω
    have hdecomp : ∀ z : Vec (2 * d), w z = K * sgnR (B z) +
        (if z ∈ Fset then w z - K * sgnR (B z) else 0) := by
      intro z
      by_cases hz : z ∈ Fset
      · simp [hz]
      · simp [hz, hw_offF z hz]
    have hsum1 : walshR w ω = K * (W B ω : ℝ) +
        ∑ z ∈ Fset, (w z - K * sgnR (B z)) * sgnR (dotProduct ω z) := by
      simp only [walshR]
      calc ∑ z : Vec (2 * d), w z * sgnR (dotProduct ω z)
          = ∑ z : Vec (2 * d), (K * sgnR (B z) * sgnR (dotProduct ω z) +
              (if z ∈ Fset then (w z - K * sgnR (B z)) * sgnR (dotProduct ω z) else 0)) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hz : z ∈ Fset
            · rw [if_pos hz]; ring
            · rw [if_neg hz, hw_offF z hz]; ring
        _ = K * (W B ω : ℝ) + ∑ z ∈ Fset, (w z - K * sgnR (B z)) * sgnR (dotProduct ω z) := by
            rw [Finset.sum_add_distrib]
            congr 1
            · rw [← walshR_sgn]; simp only [walshR, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
            · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
              congr 1; ext z; simp
    rw [hsum1]
    congr 1
    rw [Finset.sum_map]
    have hfMap : ∀ v : Vec d, fMap v = x₀ + L v := fun _ => rfl
    simp_rw [hfMap]
    have hterm : ∀ v : Vec d,
        (w (x₀ + L v) - K * sgnR (B (x₀ + L v))) * sgnR (dotProduct ω (x₀ + L v)) =
          sgnR (dotProduct ω x₀) * (u v * sgnR (dotProduct (linAdjoint L ω) v) -
            K * sgnR (dotProduct (linAdjoint L ω) v)) := by
      intro v
      rw [hw_onF v, hvan v, sgnR_zero, mul_one, dotProduct_add, sgnR_add, ← dotProduct_linAdjoint]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_sgnR_dotProduct_right]
    rfl
  refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- `|w z| ≤ K`
    intro z
    by_cases hz : z ∈ Fset
    · rcases Finset.mem_map.mp hz with ⟨v, _, rfl⟩
      change |w (x₀ + L v)| ≤ K
      rw [hw_onF]
      exact hu_bd v
    · rw [hw_offF z hz, abs_mul, abs_sgnR, mul_one, abs_of_nonneg hK]
  · -- `∑ w = 0`
    rw [← walshR_zero, hwalsh_w 0]
    have hW0 : W B 0 = (2 : ℤ) ^ d := normalFlat_W_zero hF'
    rw [hW0, map_zero, if_pos rfl, walshR_zero, hu_zero, zero_dotProduct, sgnR_zero]
    push_cast; ring
  · -- `∀ ω ≠ 0, |walshR w ω| ≤ 2^d * K + Δ`
    intro ω _
    rw [hwalsh_w ω]
    by_cases hker : linAdjoint L ω = 0
    · have hWω := normalFlat_W_eq hF' ω hker
      rw [hker, if_pos rfl, walshR_zero, hu_zero, hWω]
      push_cast
      have hzero : K * (sgnR (dotProduct ω x₀) * (2 : ℝ) ^ d) +
          sgnR (dotProduct ω x₀) * (0 - K * (2 : ℝ) ^ d) = 0 := by ring
      change |K * ((sgn (dotProduct ω x₀) : ℝ) * (2 : ℝ) ^ d) +
        sgnR (dotProduct ω x₀) * (0 - K * (2 : ℝ) ^ d)| ≤ _
      have h0' : K * ((sgn (dotProduct ω x₀) : ℝ) * (2 : ℝ) ^ d) +
          sgnR (dotProduct ω x₀) * (0 - K * (2 : ℝ) ^ d) = 0 := by simp only [sgnR]; ring
      rw [h0', abs_zero]
      positivity
    · rw [if_neg hker, mul_zero, sub_zero]
      calc |K * (W B ω : ℝ) + sgnR (dotProduct ω x₀) * walshR u (linAdjoint L ω)|
          ≤ |K * (W B ω : ℝ)| + |sgnR (dotProduct ω x₀) * walshR u (linAdjoint L ω)| := abs_add_le _ _
        _ = K * |(W B ω : ℝ)| + |walshR u (linAdjoint L ω)| := by
            rw [abs_mul, abs_of_nonneg hK, abs_mul, abs_sgnR, one_mul]
        _ = (2 : ℝ) ^ d * K + |walshR u (linAdjoint L ω)| := by
            have hBω : |(W B ω : ℝ)| = (2 : ℝ) ^ d := by
              rw [← Int.cast_abs, hB ω]; simp
            rw [hBω]; ring
        _ ≤ (2 : ℝ) ^ d * K + Δ := by linarith [hu_spec (linAdjoint L ω) hker]
  · -- Exact `L²` norm: `∑ (w z)^2 = (2^(2*d) - 2^d) * K^2 + ∑ (u v)^2`
    have hsplit : ∑ z : Vec (2 * d), (w z) ^ 2 =
        ∑ z : Vec (2 * d), (K ^ 2 + if z ∈ Fset then (w z) ^ 2 - K ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z ∈ Fset
      · simp [hz]
      · rw [if_neg hz, add_zero, hw_offF z hz, mul_pow, sgnR_sq, mul_one]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_vec,
      nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hFsub : Finset.univ.filter (fun z : Vec (2 * d) => z ∈ Fset) = Fset := by
      ext z; simp
    rw [hFsub, Finset.sum_map]
    have hfMap : ∀ v : Vec d, fMap v = x₀ + L v := fun _ => rfl
    simp_rw [hfMap, hw_onF]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    ring

/-- **Theorem 1b (Exponentially Wider Exact Parabola Optimality for Even `d = 2k`)**:
    For every `k ≥ 1`, every normal bent `B` on `𝔽₂^{4k}` with `2k`-flat `F`, every bent `h`
    on `𝔽₂^{2k}` with `W h 0 = 2^k`, and every `0 ≤ Δ ≤ (2^{2k} / (2^k + 1)) K`, there exists
    `w ∈ 𝒫_{2k}(K, Δ)` attaining exact parabola equality
      `∑ w² = (2^{4k} - 2^{2k}) K² + (1 - 2^{-2k}) Δ²`. -/
theorem wide_parabola_witness {k : ℕ}
    (B : Vec (2 * (2 * k)) → ZMod 2) (x₀ : Vec (2 * (2 * k)))
    (L : Vec (2 * k) →ₗ[ZMod 2] Vec (2 * (2 * k)))
    (hF : IsNormalFlat (2 * k) B x₀ L)
    (h : Vec (2 * k) → ZMod 2) (hh_bent : IsBent h) (hh0 : W h 0 = (2 : ℤ) ^ k)
    (K Δ : ℝ) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ)
    (hΔ_bd : Δ * ((2 : ℝ) ^ k + 1) ≤ (2 : ℝ) ^ (2 * k) * K) :
    ∃ w : Vec (2 * (2 * k)) → ℝ,
      InPolytope (2 * k) K Δ w ∧
      ∑ z : Vec (2 * (2 * k)), (w z) ^ 2 =
        ((2 : ℝ) ^ (2 * (2 * k)) - (2 : ℝ) ^ (2 * k)) * K ^ 2 +
          (1 - 1 / (2 : ℝ) ^ (2 * k)) * Δ ^ 2 := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h22k_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k) := by positivity
  have h22k_eq : (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← pow_add, two_mul]
  let u : Vec (2 * k) → ℝ := fun v => (Δ / (2 : ℝ) ^ k) * (sgnR (h v) - 1 / (2 : ℝ) ^ k)
  have hu_bd : ∀ v : Vec (2 * k), |u v| ≤ K := by
    intro v
    simp only [u, abs_mul, abs_of_nonneg (div_nonneg hΔ (le_of_lt h2k_pos))]
    have h1 : |sgnR (h v) - 1 / (2 : ℝ) ^ k| ≤ 1 + 1 / (2 : ℝ) ^ k := by
      calc |sgnR (h v) - 1 / (2 : ℝ) ^ k|
          ≤ |sgnR (h v)| + |1 / (2 : ℝ) ^ k| := abs_sub _ _
        _ = 1 + 1 / (2 : ℝ) ^ k := by
            rw [abs_sgnR, abs_of_nonneg (by positivity)]
    have h2 : Δ / (2 : ℝ) ^ k * |sgnR (h v) - 1 / (2 : ℝ) ^ k| ≤
        Δ / (2 : ℝ) ^ k * (1 + 1 / (2 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left h1 (div_nonneg hΔ (le_of_lt h2k_pos))
    have h3 : Δ / (2 : ℝ) ^ k * (1 + 1 / (2 : ℝ) ^ k) =
        Δ * ((2 : ℝ) ^ k + 1) / (2 : ℝ) ^ (2 * k) := by
      rw [h22k_eq]; field_simp
    have h4 : Δ * ((2 : ℝ) ^ k + 1) / (2 : ℝ) ^ (2 * k) ≤ K := by
      rw [div_le_iff₀ h22k_pos]; linarith
    linarith
  have hu_zero : ∑ v : Vec (2 * k), u v = 0 := by
    simp only [u, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      card_vec, nsmul_eq_mul]
    have hsum_sgn : ∑ v : Vec (2 * k), sgnR (h v) = (2 : ℝ) ^ k := by
      rw [← walshR_zero, walshR_sgn, hh0]; simp
    rw [hsum_sgn]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [h22k_eq]; field_simp; ring
  have hu_spec : ∀ α : Vec (2 * k), α ≠ 0 → |walshR u α| ≤ Δ := by
    intro α hα
    have hw_eq : walshR u α = (Δ / (2 : ℝ) ^ k) * (W h α : ℝ) := by
      simp only [u]
      rw [walshR_smul, walshR_sub, walshR_sgn, walshR_const, if_neg hα, sub_zero]
    rw [hw_eq, abs_mul, abs_of_nonneg (div_nonneg hΔ (le_of_lt h2k_pos))]
    have habs : |(W h α : ℝ)| = (2 : ℝ) ^ k := by
      rw [← Int.cast_abs, hh_bent α]; simp
    rw [habs, div_mul_cancel₀ _ (ne_of_gt h2k_pos)]
  have hu_l2 : ∑ v : Vec (2 * k), (u v) ^ 2 = (1 - 1 / (2 : ℝ) ^ (2 * k)) * Δ ^ 2 := by
    have hterm : ∀ v : Vec (2 * k), (u v) ^ 2 =
        (Δ ^ 2 / (2 : ℝ) ^ (2 * k)) *
          (1 - (2 / (2 : ℝ) ^ k) * sgnR (h v) + 1 / (2 : ℝ) ^ (2 * k)) := by
      intro v
      simp only [u, mul_pow, div_pow, sub_sq, sgnR_sq]
      rw [h22k_eq]; field_simp
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul]
    have hsum_sgn : ∑ v : Vec (2 * k), sgnR (h v) = (2 : ℝ) ^ k := by
      rw [← walshR_zero, walshR_sgn, hh0]; simp
    rw [hsum_sgn]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [h22k_eq]; field_simp; ring
  rcases continuous_dobbertin_recursion B x₀ L hF K Δ hK hΔ u hu_bd hu_zero hu_spec with ⟨w, hwP, hwL2⟩
  exact ⟨w, hwP, by rw [hwL2, hu_l2]⟩

/-! ### Theorem 2: Universal Bent-Ball `L¹` and All-`Δ` Near-Bent `L²` Uncertainty Theorems -/

/-- Boolean function obtained from `B` by flipping `S₀ ⊆ B⁻¹(0)` and `S₁ ⊆ B⁻¹(1)`. -/
def bentFlip {m : ℕ} (B : Vec m → ZMod 2) (S₀ S₁ : Finset (Vec m)) : Vec m → ZMod 2 :=
  fun z => B z + if (z ∈ S₀ ∨ z ∈ S₁) then 1 else 0

/-- **Theorem 2a (Universal Bent-Ball `L¹` Uncertainty Theorem)**:
    For every `d ≥ 1`, every bent function `B` on `𝔽₂^{2d}` (normal or non-normal, arbitrary
    degree) with `W B 0 = 2^d`, every `S₀ ⊆ B⁻¹(0)` and `S₁ ⊆ B⁻¹(1)` inside the Hamming ball
    `|S₀| + |S₁| ≤ 2^{d-1}`, every `K ≥ 0, Δ ≥ 0`, and every `w ∈ 𝒫_d(K, Δ)` sign-compatible
    with `g = B ⊕ 1_{S₀} ⊕ 1_{S₁}`,
      `∑ |w| ≤ (2^{2d} - 2^d - 4|S₁|/2^d) K + (2(|S₀|+|S₁|)(1 - 2^{-d}) - 4|S₁|/2^{2d}) Δ`. -/
theorem universal_bent_ball_l1 {d : ℕ} (hd : 1 ≤ d)
    (B : Vec (2 * d) → ZMod 2) (hB : IsBent B) (hB0 : W B 0 = (2 : ℤ) ^ d)
    (S₀ S₁ : Finset (Vec (2 * d)))
    (hS₀ : ∀ z ∈ S₀, B z = 0) (hS₁ : ∀ z ∈ S₁, B z = 1)
    (hk : S₀.card + S₁.card ≤ 2 ^ (d - 1))
    (K Δ : ℝ) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ)
    (w : Vec (2 * d) → ℝ)
    (hwP : InPolytope d K Δ w)
    (hwS : HasSign (bentFlip B S₀ S₁) w) :
    ∑ z : Vec (2 * d), |w z| ≤
      ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d - 4 * (S₁.card : ℝ) / (2 : ℝ) ^ d) * K +
        (2 * ((S₀.card + S₁.card : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ d) -
          4 * (S₁.card : ℝ) / (2 : ℝ) ^ (2 * d)) * Δ := by
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h22d_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * d) := by positivity
  have h22d_eq : (2 : ℝ) ^ (2 * d) = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by rw [← pow_add, two_mul]
  have hdisj : ∀ z : Vec (2 * d), ¬(z ∈ S₀ ∧ z ∈ S₁) := by
    rintro z ⟨h0, h1⟩
    have := (hS₀ z h0).symm.trans (hS₁ z h1)
    exact (by decide : (0 : ZMod 2) ≠ 1) this
  set k : ℝ := ((S₀.card + S₁.card : ℕ) : ℝ) with hk_def
  have hk_le : 2 * k ≤ (2 : ℝ) ^ d := by
    have h1 : (S₀.card + S₁.card : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by exact_mod_cast hk
    have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
      conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    rw [hk_def]; push_cast; linarith
  set c₁ : ℝ := 2 * k / (2 : ℝ) ^ d with hc₁_def
  have hc₁_le : c₁ ≤ 1 := by rw [hc₁_def, div_le_one h2d_pos]; exact hk_le
  let ind₀ : Vec (2 * d) → ℝ := fun z => if z ∈ S₀ then 1 else 0
  let ind₁ : Vec (2 * d) → ℝ := fun z => if z ∈ S₁ then 1 else 0
  let h : Vec (2 * d) → ℝ := fun z => (1 - c₁) + c₁ * sgnR (B z) - 2 * ind₀ z + 2 * ind₁ z
  let g := bentFlip B S₀ S₁
  -- Step 1: Pointwise `|sgnR (g z) - h z| = (1 - c₁) * (1 - sgnR (B z))`!
  have habs_diff : ∀ z : Vec (2 * d), |sgnR (g z) - h z| = (1 - c₁) * (1 - sgnR (B z)) := by
    intro z
    by_cases h0 : z ∈ S₀
    · have h1 : z ∉ S₁ := fun h1 => hdisj z ⟨h0, h1⟩
      have hBz : B z = 0 := hS₀ z h0
      have hgz : g z = 1 := by simp [g, bentFlip, hBz, h0]
      simp [h, ind₀, ind₁, h0, h1, hBz, hgz, sgnR_zero, sgnR_one]; norm_num
    · by_cases h1 : z ∈ S₁
      · have hBz : B z = 1 := hS₁ z h1
        have hgz : g z = 0 := by simp [g, bentFlip, hBz, h1]; decide
        have hval : sgnR (g z) - h z = -2 * (1 - c₁) := by
          simp only [h, ind₀, ind₁, if_neg h0, if_pos h1, hBz, hgz, sgnR_zero, sgnR_one]; ring
        rw [hval, hBz, sgnR_one, abs_of_nonpos (by linarith)]; ring
      · have hgz : g z = B z := by simp [g, bentFlip, h0, h1]
        rcases zmod2_cases (B z) with hBz | hBz
        · simp [h, ind₀, ind₁, h0, h1, hBz, hgz, sgnR_zero]
        · have hval : sgnR (g z) - h z = -2 * (1 - c₁) := by
            simp only [h, ind₀, ind₁, if_neg h0, if_neg h1, hBz, hgz, sgnR_one]; ring
          rw [hval, hBz, sgnR_one, abs_of_nonpos (by linarith)]; ring
  have hsum_diff : ∑ z : Vec (2 * d), |sgnR (g z) - h z| =
      ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * (1 - c₁) := by
    simp_rw [habs_diff, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, card_vec, nsmul_eq_mul, mul_one]
    have hsumB : ∑ z : Vec (2 * d), sgnR (B z) = (2 : ℝ) ^ d := by
      rw [← walshR_zero, walshR_sgn, hB0]; simp
    rw [hsumB]; push_cast; ring
  -- Step 2: Exact Fourier `L¹` norm of `h` (zero absolute-value splits!)
  have hwalsh_h : ∀ ω : Vec (2 * d), ω ≠ 0 →
      walshR h ω = ((W B ω : ℝ) / (2 : ℝ) ^ d) *
        (2 * k - 2 * ((W B ω : ℝ) / (2 : ℝ) ^ d) * (walshR ind₀ ω - walshR ind₁ ω)) := by
    intro ω hω
    have hWsq : ((W B ω : ℝ) / (2 : ℝ) ^ d) * ((W B ω : ℝ) / (2 : ℝ) ^ d) = 1 := by
      have habs : |(W B ω : ℝ)| = (2 : ℝ) ^ d := by rw [← Int.cast_abs, hB ω]; simp
      have hsq : ((W B ω : ℝ)) ^ 2 = ((2 : ℝ) ^ d) ^ 2 := by rw [← sq_abs, habs]
      field_simp; linarith
    have heval : walshR h ω = c₁ * (W B ω : ℝ) - 2 * walshR ind₀ ω + 2 * walshR ind₁ ω := by
      have hfun : h = fun z => ((1 - c₁) + c₁ * sgnR (B z) - 2 * ind₀ z) + 2 * ind₁ z := rfl
      rw [hfun, walshR_add, walshR_sub, walshR_add, walshR_const, if_neg hω, zero_add,
        walshR_smul, walshR_sgn, walshR_smul, walshR_smul]
    rw [heval, hc₁_def]
    calc 2 * k / (2 : ℝ) ^ d * (W B ω : ℝ) - 2 * walshR ind₀ ω + 2 * walshR ind₁ ω
        = ((W B ω : ℝ) / (2 : ℝ) ^ d) * (2 * k) -
            1 * (2 * (walshR ind₀ ω - walshR ind₁ ω)) := by ring
      _ = ((W B ω : ℝ) / (2 : ℝ) ^ d) * (2 * k) -
            (((W B ω : ℝ) / (2 : ℝ) ^ d) * ((W B ω : ℝ) / (2 : ℝ) ^ d)) *
              (2 * (walshR ind₀ ω - walshR ind₁ ω)) := by rw [hWsq]
      _ = _ := by ring
  have habs_walsh_h : ∀ ω : Vec (2 * d), ω ≠ 0 →
      |walshR h ω| = 2 * k - 2 * ((W B ω : ℝ) / (2 : ℝ) ^ d) * (walshR ind₀ ω - walshR ind₁ ω) := by
    intro ω hω
    rw [hwalsh_h ω hω, abs_mul]
    have hsign_abs : |(W B ω : ℝ) / (2 : ℝ) ^ d| = 1 := by
      rw [abs_div, abs_of_pos h2d_pos, ← Int.cast_abs, hB ω]; simp
    have hbd_ind : |walshR ind₀ ω - walshR ind₁ ω| ≤ k := by
      have h0 : |walshR ind₀ ω| ≤ (S₀.card : ℝ) := by
        calc |walshR ind₀ ω| ≤ ∑ z : Vec (2 * d), |ind₀ z * sgnR (dotProduct ω z)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ z : Vec (2 * d), ind₀ z := Finset.sum_congr rfl fun z _ => by
              rw [abs_mul, abs_sgnR, mul_one]
              simp only [ind₀]; split_ifs <;> norm_num
          _ = (S₀.card : ℝ) := by simp [ind₀]
      have h1 : |walshR ind₁ ω| ≤ (S₁.card : ℝ) := by
        calc |walshR ind₁ ω| ≤ ∑ z : Vec (2 * d), |ind₁ z * sgnR (dotProduct ω z)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ z : Vec (2 * d), ind₁ z := Finset.sum_congr rfl fun z _ => by
              rw [abs_mul, abs_sgnR, mul_one]
              simp only [ind₁]; split_ifs <;> norm_num
          _ = (S₁.card : ℝ) := by simp [ind₁]
      have := abs_sub (walshR ind₀ ω) (walshR ind₁ ω)
      rw [hk_def]; push_cast; linarith
    have hinner_nonneg : 0 ≤ 2 * k - 2 * ((W B ω : ℝ) / (2 : ℝ) ^ d) *
        (walshR ind₀ ω - walshR ind₁ ω) := by
      have hmul : |((W B ω : ℝ) / (2 : ℝ) ^ d) * (walshR ind₀ ω - walshR ind₁ ω)| ≤ k := by
        rw [abs_mul, hsign_abs, one_mul]; exact hbd_ind
      linarith [le_abs_self (((W B ω : ℝ) / (2 : ℝ) ^ d) * (walshR ind₀ ω - walshR ind₁ ω))]
    rw [hsign_abs, one_mul, abs_of_nonneg hinner_nonneg]
  -- Evaluate `∑_{ω ≠ 0} (W B ω / 2^d) * (walshR ind₀ ω - walshR ind₁ ω)` via Plancherel!
  have hpl_ind : ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)),
      ((W B ω : ℝ) / (2 : ℝ) ^ d) * (walshR ind₀ ω - walshR ind₁ ω) =
      ((2 : ℝ) ^ d - 1) * (S₀.card : ℝ) + ((2 : ℝ) ^ d + 1) * (S₁.card : ℝ) := by
    have hfull : ∑ ω : Vec (2 * d), ((W B ω : ℝ) / (2 : ℝ) ^ d) *
        (walshR ind₀ ω - walshR ind₁ ω) = (2 : ℝ) ^ d * ((S₀.card : ℝ) + (S₁.card : ℝ)) := by
      have hpl := sum_walshR_mul (fun z => sgnR (B z)) (fun z => ind₀ z - ind₁ z)
      simp_rw [walshR_sgn, walshR_sub] at hpl
      have hrhs : ∑ z : Vec (2 * d), sgnR (B z) * (ind₀ z - ind₁ z) =
          (S₀.card : ℝ) + (S₁.card : ℝ) := by
        have hpt : ∀ z : Vec (2 * d), sgnR (B z) * (ind₀ z - ind₁ z) = ind₀ z + ind₁ z := by
          intro z
          by_cases h0 : z ∈ S₀
          · have h1 : z ∉ S₁ := fun h1 => hdisj z ⟨h0, h1⟩
            simp [ind₀, ind₁, h0, h1, hS₀ z h0, sgnR_zero]
          · by_cases h1 : z ∈ S₁
            · simp [ind₀, ind₁, h0, h1, hS₁ z h1, sgnR_one]
            · simp [ind₀, ind₁, h0, h1]
        simp_rw [hpt, Finset.sum_add_distrib]
        simp [ind₀, ind₁]
      rw [hrhs] at hpl
      calc ∑ ω : Vec (2 * d), ((W B ω : ℝ) / (2 : ℝ) ^ d) * (walshR ind₀ ω - walshR ind₁ ω)
          = (1 / (2 : ℝ) ^ d) * ∑ ω : Vec (2 * d), (W B ω : ℝ) * (walshR ind₀ ω - walshR ind₁ ω) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
        _ = (1 / (2 : ℝ) ^ d) * ((2 : ℝ) ^ (2 * d) * ((S₀.card : ℝ) + (S₁.card : ℝ))) := by rw [hpl]
        _ = (2 : ℝ) ^ d * ((S₀.card : ℝ) + (S₁.card : ℝ)) := by rw [h22d_eq]; field_simp
    have h0term : ((W B 0 : ℝ) / (2 : ℝ) ^ d) * (walshR ind₀ 0 - walshR ind₁ 0) =
        (S₀.card : ℝ) - (S₁.card : ℝ) := by
      rw [hB0, walshR_zero, walshR_zero]
      have h0 : ∑ x : Vec (2 * d), ind₀ x = (S₀.card : ℝ) := by simp [ind₀]
      have h1 : ∑ x : Vec (2 * d), ind₁ x = (S₁.card : ℝ) := by simp [ind₁]
      rw [h0, h1]; push_cast; field_simp
    rw [← Finset.add_sum_erase Finset.univ
      (fun ω => ((W B ω : ℝ) / (2 : ℝ) ^ d) * (walshR ind₀ ω - walshR ind₁ ω))
      (Finset.mem_univ 0)] at hfull
    linarith
  have hsum_walsh_h : ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |walshR h ω| =
      2 * k * ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) - 4 * (S₁.card : ℝ) := by
    have hcongr : ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |walshR h ω| =
        ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)),
          (2 * k - 2 * ((W B ω : ℝ) / (2 : ℝ) ^ d) * (walshR ind₀ ω - walshR ind₁ ω)) :=
      Finset.sum_congr rfl fun ω hω => habs_walsh_h ω (Finset.ne_of_mem_erase hω)
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, card_vec, nsmul_eq_mul]
    have hmul2 : ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)),
        2 * ((W B ω : ℝ) / (2 : ℝ) ^ d) * (walshR ind₀ ω - walshR ind₁ ω) =
        2 * ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)),
          ((W B ω : ℝ) / (2 : ℝ) ^ d) * (walshR ind₀ ω - walshR ind₁ ω) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
    rw [hmul2, hpl_ind]
    have h1 : 1 ≤ 2 ^ (2 * d) := Nat.one_le_pow _ _ (by decide)
    rw [Nat.cast_sub h1]; push_cast [hk_def]; ring
  -- Step 3: Apply `dual_l1_bound`!
  have hdual := dual_l1_bound (fun z => sgnR (g z)) h w K ((2 : ℝ) ^ d * K + Δ)
    hK (by positivity) hwP.1 hwP.2.1 hwP.2.2
  have hl1 : ∑ z : Vec (2 * d), |w z| = ∑ z : Vec (2 * d), sgnR (g z) * w z :=
    Finset.sum_congr rfl fun z _ => abs_eq_sgnR_mul_of_hasSign hwS z
  rw [hl1]
  rw [hsum_diff, hsum_walsh_h, hc₁_def] at hdual
  have hsimp : K * (((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * (1 - 2 * k / (2 : ℝ) ^ d)) +
      ((2 : ℝ) ^ d * K + Δ) / (2 : ℝ) ^ (2 * d) *
        (2 * k * ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) - 4 * (S₁.card : ℝ)) =
      ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d - 4 * (S₁.card : ℝ) / (2 : ℝ) ^ d) * K +
        (2 * k * (1 - 1 / (2 : ℝ) ^ d) - 4 * (S₁.card : ℝ) / (2 : ℝ) ^ (2 * d)) * Δ := by
    rw [h22d_eq]; field_simp; ring
  rw [hsimp] at hdual
  exact hdual

/-- **Corollary 2a (Near-Bent `L²` Uncertainty at `Δ = 0` for all `d ≥ 3`)**:
    Combining `near_bent_rigidity` with `universal_bent_ball_l1`, every near-bent sign pattern
    (`‖W g‖_∞ ≤ 2^d + 2`) in `2d ≥ 6` variables satisfies Conjecture 1 at `Δ = 0`. -/
theorem near_bent_l2_delta_zero {d : ℕ} (hd : 3 ≤ d)
    (g : Vec (2 * d) → ZMod 2) (hg : ∀ ω : Vec (2 * d), |W g ω| ≤ (2 : ℤ) ^ d + 2)
    (K : ℝ) (hK : 0 ≤ K)
    (w : Vec (2 * d) → ℝ) (hwP : InPolytope d K 0 w) (hwS : HasSign g w) :
    ∑ z : Vec (2 * d), (w z) ^ 2 ≤ ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * K ^ 2 := by
  classical
  rcases near_bent_rigidity hd g hg with ⟨B₀, hB₀_bent, hdist⟩
  -- Normalize `B` (either `B₀` or `B₀ + 1`) so `W B 0 = +2^d`, flipping `w` accordingly!
  obtain ⟨B, c, hB_bent, hB0, hdist'⟩ :
      ∃ (B : Vec (2 * d) → ZMod 2) (c : ZMod 2),
        IsBent B ∧ W B 0 = (2 : ℤ) ^ d ∧ distH (fun z => g z + c) B ≤ 1 := by
    rcases eq_or_eq_neg_of_abs_eq (hB₀_bent 0) with hp | hn
    · exact ⟨B₀, 0, hB₀_bent, hp, by simpa using hdist⟩
    · refine ⟨fun z => B₀ z + 1, 1, ?_, ?_, ?_⟩
      · intro ω; rw [W_add_const, sgn_one, abs_mul]; simpa using hB₀_bent ω
      · rw [W_add_const, sgn_one, hn]; ring
      · have heq : Finset.univ.filter (fun z : Vec (2 * d) => g z + 1 ≠ B₀ z + 1) =
            Finset.univ.filter (fun z : Vec (2 * d) => g z ≠ B₀ z) := by
          ext z; simp
        simpa [distH, heq] using hdist
  let g' : Vec (2 * d) → ZMod 2 := fun z => g z + c
  let w' : Vec (2 * d) → ℝ := fun z => sgnR c * w z
  let S₀ : Finset (Vec (2 * d)) := Finset.univ.filter (fun z => g' z ≠ B z ∧ B z = 0)
  let S₁ : Finset (Vec (2 * d)) := Finset.univ.filter (fun z => g' z ≠ B z ∧ B z = 1)
  have hcard_le : S₀.card + S₁.card ≤ 2 ^ (d - 1) := by
    have hunion : S₀ ∪ S₁ = Finset.univ.filter (fun z => g' z ≠ B z) := by
      ext z; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_cases (B z) with hBz | hBz <;> simp [hBz]
    have hdisj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun z _ h0 h1 =>
      (by decide : (0 : ZMod 2) ≠ 1) (h0.2.symm.trans h1.2)
    have hsum : S₀.card + S₁.card = distH g' B := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]; rfl
    have hdist'' : distH g' B ≤ 1 := hdist'
    have hpow : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  have hg'_eq : g' = bentFlip B S₀ S₁ := by
    ext z
    simp only [bentFlip, S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_cases (B z) with hBz | hBz <;> rcases zmod2_cases (g' z) with hgz | hgz
    · simp [hBz, hgz]
    · simp [hBz, hgz]
    · simp [hBz, hgz]; decide
    · simp [hBz, hgz]
  have hw'P : InPolytope d K 0 w' := by
    refine ⟨fun z => ?_, ?_, fun ω hω => ?_⟩
    · simp only [w', abs_mul, abs_sgnR, one_mul]; exact hwP.1 z
    · simp only [w', ← Finset.mul_sum, hwP.2.1, mul_zero]
    · simp only [w', walshR_smul, abs_mul, abs_sgnR, one_mul]; exact hwP.2.2 ω hω
  have hw'S : HasSign (bentFlip B S₀ S₁) w' := by
    rw [← hg'_eq]; intro z
    simp only [g', w', sgnR_add]
    have : sgnR (g z) * sgnR c * (sgnR c * w z) = sgnR (g z) * w z := by
      have hsq := sgnR_mul_self c
      linear_combination (sgnR (g z) * w z) * hsq
    rw [this]; exact hwS z
  have hl1 := universal_bent_ball_l1 (by omega) B hB_bent hB0 S₀ S₁
    (fun z hz => (Finset.mem_filter.mp hz).2.2) (fun z hz => (Finset.mem_filter.mp hz).2.2)
    hcard_le K 0 hK le_rfl w' hw'P hw'S
  have hl1_simp : ∑ z : Vec (2 * d), |w z| ≤ ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * K := by
    have heq : ∑ z : Vec (2 * d), |w' z| = ∑ z : Vec (2 * d), |w z| :=
      Finset.sum_congr rfl fun z _ => by simp [w', abs_mul, abs_sgnR]
    rw [heq, mul_zero, add_zero] at hl1
    have hnonneg : (0 : ℝ) ≤ 4 * (S₁.card : ℝ) / (2 : ℝ) ^ d := by positivity
    nlinarith
  have hl2 := l2_le_K_mul_l1 w K hwP.1
  nlinarith

/-- **Theorem 2b (All-`Δ` Near-Bent Single-Flip `L²` Uncertainty Theorem)**:
    For every `d ≥ 2`, every bent function `B` on `𝔽₂^{2d}` (normal or non-normal) with
    `W B 0 = 2^d`, every `x₀ ∈ B⁻¹(0)`, every `K ≥ 0`, and **every** `Δ ≥ 0`,
      `∑ w² ≤ (2^{2d} - 2^d) K² + 2 min(K², (1 - 2^{-d})² Δ²)`. -/
theorem bent_single_flip_l2 {d : ℕ} (hd : 2 ≤ d)
    (B : Vec (2 * d) → ZMod 2) (hB : IsBent B) (hB0 : W B 0 = (2 : ℤ) ^ d)
    (x₀ : Vec (2 * d)) (hx₀ : B x₀ = 0)
    (K Δ : ℝ) (hK : 0 ≤ K) (_hΔ : 0 ≤ Δ)
    (w : Vec (2 * d) → ℝ)
    (hwP : InPolytope d K Δ w)
    (hwS : HasSign (bentFlip B {x₀} ∅) w) :
    ∑ z : Vec (2 * d), (w z) ^ 2 ≤
      ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * K ^ 2 +
        2 * min (K ^ 2) (((1 - 1 / (2 : ℝ) ^ d) * Δ) ^ 2) := by
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h22d_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * d) := by positivity
  have h22d_eq : (2 : ℝ) ^ (2 * d) = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by rw [← pow_add, two_mul]
  have h2d_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ d := by
    have : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    exact_mod_cast this
  set α : ℝ := 2 / (2 : ℝ) ^ d with hα_def
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 2 := by rw [hα_def, div_le_div_iff₀ h2d_pos (by norm_num)]; linarith
  -- Partition `Vec (2*d)` into `E₀ = B⁻¹(0) \ {x₀}`, `{x₀}`, and `E₁ = B⁻¹(1)`!
  let E₁ : Finset (Vec (2 * d)) := Finset.univ.filter (fun z => B z = 1)
  let E₀ : Finset (Vec (2 * d)) := (Finset.univ.filter (fun z => B z = 0)).erase x₀
  have hE₁_card : (E₁.card : ℝ) = ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) / 2 := by
    have hwt := W_zero_eq B
    rw [hB0] at hwt
    have hcard_eq : (E₁.card : ℤ) = (wt B : ℤ) := rfl
    have h2 : (2 : ℝ) * (E₁.card : ℝ) = (2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d := by
      have : (2 : ℤ) * (E₁.card : ℤ) = (2 : ℤ) ^ (2 * d) - (2 : ℤ) ^ d := by linarith
      exact_mod_cast this
    linarith
  let a : Vec (2 * d) → ℝ := fun z => |w z|
  have ha_bd : ∀ z : Vec (2 * d), 0 ≤ a z ∧ a z ≤ K := fun z => ⟨abs_nonneg _, hwP.1 z⟩
  let A₀ : ℝ := ∑ z ∈ E₀, a z
  let A₁ : ℝ := ∑ z ∈ E₁, a z
  let A_S : ℝ := a x₀
  let R₁ : ℝ := ∑ z ∈ E₁, (K - a z)
  have hR₁_nonneg : 0 ≤ R₁ := Finset.sum_nonneg fun z _ => by linarith [(ha_bd z).2]
  have hR₁_eq : A₁ = (E₁.card : ℝ) * K - R₁ := by
    simp only [R₁, A₁, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  -- Step 1: Partition identity for any `f : Vec (2*d) → ℝ`
  have hpart : ∀ f : Vec (2 * d) → ℝ,
      ∑ z : Vec (2 * d), f z = (∑ z ∈ E₀, f z) + f x₀ + (∑ z ∈ E₁, f z) := by
    intro f
    have h01 : ∑ z : Vec (2 * d), f z =
        (∑ z ∈ Finset.univ.filter (fun z => B z = 0), f z) + (∑ z ∈ E₁, f z) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => B z = 0) f]
      congr 2; ext z; simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_cases (B z) with hBz | hBz <;> simp [hBz]
    have hx0_mem : x₀ ∈ Finset.univ.filter (fun z => B z = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩
    rw [h01, ← Finset.add_sum_erase _ f hx0_mem]; ring
  -- Express `w z` in terms of `a z` on each piece:
  have hw_E₀ : ∀ z ∈ E₀, w z = a z := by
    intro z hz
    have hne : z ≠ x₀ := Finset.ne_of_mem_erase hz
    have hBz : B z = 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2
    have hgz : bentFlip B {x₀} ∅ z = 0 := by simp [bentFlip, hBz, hne]
    have hs := abs_eq_sgnR_mul_of_hasSign hwS z
    rw [hgz, sgnR_zero, one_mul] at hs; exact hs.symm
  have hw_x₀ : w x₀ = -A_S := by
    have hgz : bentFlip B {x₀} ∅ x₀ = 1 := by simp [bentFlip, hx₀]
    have hs := abs_eq_sgnR_mul_of_hasSign hwS x₀
    rw [hgz, sgnR_one] at hs; simp only [A_S, a]; linarith
  have hw_E₁ : ∀ z ∈ E₁, w z = -a z := by
    intro z hz
    have hBz : B z = 1 := (Finset.mem_filter.mp hz).2
    have hne : z ≠ x₀ := fun h => by rw [h, hx₀] at hBz; exact (by decide : (0 : ZMod 2) ≠ 1) hBz
    have hgz : bentFlip B {x₀} ∅ z = 1 := by simp [bentFlip, hBz, hne]
    have hs := abs_eq_sgnR_mul_of_hasSign hwS z
    rw [hgz, sgnR_one] at hs; linarith
  -- Zero-sum gives `A₀ = A₁ + A_S`!
  have hzero_eq : A₀ = A₁ + A_S := by
    have h0 := hwP.2.1
    rw [hpart w, Finset.sum_congr rfl hw_E₀, hw_x₀, Finset.sum_congr rfl hw_E₁,
      Finset.sum_neg_distrib] at h0
    linarith
  -- Step 2: Apply the explicit dual `h` (`S₀ = {x₀}, S₁ = ∅`) to get `A_S - α * R₁ ≤ D`!
  set D : ℝ := (1 - 1 / (2 : ℝ) ^ d) * Δ with hD_def
  have hkey : A_S - α * R₁ ≤ D := by
    let ind₀ : Vec (2 * d) → ℝ := fun z => if z = x₀ then 1 else 0
    let h : Vec (2 * d) → ℝ := fun z => (1 - α) + α * sgnR (B z) - 2 * ind₀ z
    -- Evaluate `∑ z, h z * w z` directly on `E₀`, `{x₀}`, `E₁`!
    have hhw : ∑ z : Vec (2 * d), h z * w z = 2 * α * A₁ + 2 * A_S := by
      rw [hpart (fun z => h z * w z)]
      have h1 : ∑ z ∈ E₀, h z * w z = A₀ := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have hne : z ≠ x₀ := Finset.ne_of_mem_erase hz
        have hBz : B z = 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2
        rw [hw_E₀ z hz]; simp only [h, ind₀, if_neg hne, hBz, sgnR_zero]; ring
      have h2 : h x₀ * w x₀ = A_S := by
        rw [hw_x₀]; simp [h, ind₀, hx₀, sgnR_zero]; ring
      have h3 : ∑ z ∈ E₁, h z * w z = (2 * α - 1) * A₁ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hBz : B z = 1 := (Finset.mem_filter.mp hz).2
        have hne : z ≠ x₀ := fun h => by rw [h, hx₀] at hBz; exact (by decide : (0 : ZMod 2) ≠ 1) hBz
        rw [hw_E₁ z hz]; simp only [h, ind₀, if_neg hne, hBz, sgnR_one]; ring
      rw [h1, h2, h3, hzero_eq]; ring
    -- Bound `∑ z, h z * w z ≤ ((2^d * K + Δ) / 2^(2*d)) * (2 * (2^(2*d) - 2^d))` via Plancherel!
    have hwalsh_h : ∀ ω : Vec (2 * d), ω ≠ 0 →
        |walshR h ω| = 2 - 2 * ((W B ω : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct ω x₀) := by
      intro ω hω
      have hWsq : ((W B ω : ℝ) / (2 : ℝ) ^ d) * ((W B ω : ℝ) / (2 : ℝ) ^ d) = 1 := by
        have habs : |(W B ω : ℝ)| = (2 : ℝ) ^ d := by rw [← Int.cast_abs, hB ω]; simp
        have hsq : ((W B ω : ℝ)) ^ 2 = ((2 : ℝ) ^ d) ^ 2 := by rw [← sq_abs, habs]
        field_simp; linarith
      have hsign_abs : |(W B ω : ℝ) / (2 : ℝ) ^ d| = 1 := by
        rw [abs_div, abs_of_pos h2d_pos, ← Int.cast_abs, hB ω]; simp
      have hind : walshR ind₀ ω = sgnR (dotProduct ω x₀) := by
        simp [walshR, ind₀]
      have heval : walshR h ω = ((W B ω : ℝ) / (2 : ℝ) ^ d) *
          (2 - 2 * ((W B ω : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct ω x₀)) := by
        have hfun : h = fun z => ((1 - α) + α * sgnR (B z)) - 2 * ind₀ z := rfl
        rw [hfun, walshR_sub, walshR_add, walshR_const, if_neg hω, zero_add,
          walshR_smul, walshR_sgn, walshR_smul, hind, hα_def]
        calc 2 / (2 : ℝ) ^ d * (W B ω : ℝ) - 2 * sgnR (dotProduct ω x₀)
            = ((W B ω : ℝ) / (2 : ℝ) ^ d) * 2 - 1 * (2 * sgnR (dotProduct ω x₀)) := by ring
          _ = ((W B ω : ℝ) / (2 : ℝ) ^ d) * 2 -
                (((W B ω : ℝ) / (2 : ℝ) ^ d) * ((W B ω : ℝ) / (2 : ℝ) ^ d)) *
                  (2 * sgnR (dotProduct ω x₀)) := by rw [hWsq]
          _ = _ := by ring
      rw [heval, abs_mul, hsign_abs, one_mul]
      have hbd : |((W B ω : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct ω x₀)| = 1 := by
        rw [abs_mul, hsign_abs, abs_sgnR, mul_one]
      have hnn : 0 ≤ 2 - 2 * ((W B ω : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct ω x₀) := by
        linarith [le_abs_self (((W B ω : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct ω x₀))]
      exact abs_of_nonneg hnn
    have hsum_h : ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |walshR h ω| =
        2 * ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) := by
      rw [Finset.sum_congr rfl fun ω hω => hwalsh_h ω (Finset.ne_of_mem_erase hω),
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, card_vec, nsmul_eq_mul]
      have hinv : ∑ ω : Vec (2 * d), ((W B ω : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct ω x₀) =
          (2 : ℝ) ^ d := by
        have hww := walshR_walshR (fun z => sgnR (B z)) x₀
        have hfunW : walshR (fun z => sgnR (B z)) = fun ω => (W B ω : ℝ) := funext (walshR_sgn B)
        rw [hfunW] at hww
        have hsum_eq : ∑ ω : Vec (2 * d), (W B ω : ℝ) * sgnR (dotProduct ω x₀) =
            (2 : ℝ) ^ (2 * d) := by
          have : ∑ ω : Vec (2 * d), (W B ω : ℝ) * sgnR (dotProduct ω x₀) =
              walshR (fun ω => (W B ω : ℝ)) x₀ := by
            simp only [walshR]; refine Finset.sum_congr rfl fun ω _ => by rw [dotProduct_comm_vec]
          rw [this, hww, hx₀, sgnR_zero, mul_one]
        calc ∑ ω : Vec (2 * d), ((W B ω : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct ω x₀)
            = (1 / (2 : ℝ) ^ d) * ∑ ω : Vec (2 * d), (W B ω : ℝ) * sgnR (dotProduct ω x₀) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
          _ = (1 / (2 : ℝ) ^ d) * (2 : ℝ) ^ (2 * d) := by rw [hsum_eq]
          _ = (2 : ℝ) ^ d := by rw [h22d_eq]; field_simp
      have h0term : ((W B 0 : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct 0 x₀) = 1 := by
        rw [hB0, zero_dotProduct, sgnR_zero, mul_one]; push_cast; field_simp
      have hinv_er : ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)),
          ((W B ω : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct ω x₀) = (2 : ℝ) ^ d - 1 := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun ω => ((W B ω : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct ω x₀))
          (Finset.mem_univ 0)] at hinv
        linarith
      have hmul2 : ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)),
          2 * ((W B ω : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct ω x₀) =
          2 * ((2 : ℝ) ^ d - 1) := by
        rw [← hinv_er, Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
      rw [hmul2]
      have h1 : 1 ≤ 2 ^ (2 * d) := Nat.one_le_pow _ _ (by decide)
      rw [Nat.cast_sub h1]; push_cast; ring
    have hhw_le : ∑ z : Vec (2 * d), h z * w z ≤
        (((2 : ℝ) ^ d * K + Δ) / (2 : ℝ) ^ (2 * d)) *
          (∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |walshR h ω|) := by
      have hpl := sum_walshR_mul h w
      have hsum0 : ∑ ω : Vec (2 * d), walshR h ω * walshR w ω =
          ∑ ω ∈ Finset.univ.erase 0, walshR h ω * walshR w ω := by
        rw [← Finset.add_sum_erase Finset.univ (fun ω => walshR h ω * walshR w ω) (Finset.mem_univ 0),
          walshR_zero w, hwP.2.1, mul_zero, zero_add]
      have hle : ∑ ω ∈ Finset.univ.erase 0, walshR h ω * walshR w ω ≤
          ((2 : ℝ) ^ d * K + Δ) * ∑ ω ∈ Finset.univ.erase 0, |walshR h ω| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ω hω => ?_
        calc walshR h ω * walshR w ω ≤ |walshR h ω * walshR w ω| := le_abs_self _
          _ = |walshR h ω| * |walshR w ω| := abs_mul _ _
          _ ≤ |walshR h ω| * ((2 : ℝ) ^ d * K + Δ) :=
              mul_le_mul_of_nonneg_left (hwP.2.2 ω (Finset.ne_of_mem_erase hω)) (abs_nonneg _)
          _ = ((2 : ℝ) ^ d * K + Δ) * |walshR h ω| := mul_comm _ _
      rw [div_mul_eq_mul_div, le_div_iff₀ h22d_pos]
      linarith
    rw [hhw, hsum_h, hR₁_eq, hE₁_card, hα_def] at hhw_le
    have hsimp : (((2 : ℝ) ^ d * K + Δ) / (2 : ℝ) ^ (2 * d)) *
        (2 * ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d)) =
        2 * (2 / (2 : ℝ) ^ d) * (((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) / 2 * K) +
          2 * (1 - 1 / (2 : ℝ) ^ d) * Δ := by
      rw [h22d_eq]; field_simp
    rw [hsimp] at hhw_le
    rw [hα_def, hD_def]
    linarith
  -- Step 3: Split `L²` sum across `E₀`, `{x₀}`, `E₁`!
  have hl2_part : ∑ z : Vec (2 * d), (w z) ^ 2 =
      (∑ z ∈ E₀, (a z) ^ 2) + A_S ^ 2 + (∑ z ∈ E₁, (a z) ^ 2) := by
    have hsq : ∀ z : Vec (2 * d), (w z) ^ 2 = (a z) ^ 2 := fun z => (sq_abs (w z)).symm
    simp_rw [hsq]
    exact hpart (fun z => (a z) ^ 2)
  have hl2_E₁ : ∑ z ∈ E₁, (a z) ^ 2 ≤ (E₁.card : ℝ) * K ^ 2 - K * R₁ := by
    have h1 : ∑ z ∈ E₁, (a z) ^ 2 ≤ K * A₁ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => by nlinarith only [(ha_bd z).1, (ha_bd z).2]
    rw [hR₁_eq] at h1; linarith
  rw [hl2_part]
  by_cases hcase : A_S ≤ R₁
  · -- Case 1: `A_S ≤ R₁` ⇒ `A₀ ≤ E₁.card * K` ⇒ excess `≤ 0`!
    have hl2_E₀ : ∑ z ∈ E₀, (a z) ^ 2 ≤ K * A₀ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => by nlinarith only [(ha_bd z).1, (ha_bd z).2]
    have hmin_nn : 0 ≤ 2 * min (K ^ 2) (D ^ 2) := by
      apply mul_nonneg (by norm_num)
      exact le_min (sq_nonneg _) (sq_nonneg _)
    rw [hzero_eq, hR₁_eq] at hl2_E₀
    have hAS0 : 0 ≤ A_S := (ha_bd x₀).1
    have hASK : A_S ≤ K := (ha_bd x₀).2
    nlinarith only [hl2_E₀, hl2_E₁, hE₁_card, hcase, hAS0, hASK, hK, hmin_nn]
  · -- Case 2: `R₁ < A_S ≤ K` ⇒ apply `sum_sq_le_piecewise` on `E₀`!
    push Not at hcase
    have hθ0 : 0 ≤ A_S - R₁ := by linarith
    have hθK : A_S - R₁ ≤ K := by linarith [(ha_bd x₀).2, hR₁_nonneg]
    have hA₀_eq : ∑ z ∈ E₀, a z = (E₁.card : ℝ) * K + (A_S - R₁) := by
      change A₀ = _; rw [hzero_eq, hR₁_eq]; ring
    have hl2_E₀ := sum_sq_le_piecewise E₀ K hK E₁.card (A_S - R₁) hθ0 hθK a
      (fun z _ => ha_bd z) hA₀_eq
    -- Two-line algebraic miracle: `(A_S - R₁)^2 + A_S^2 - K * R₁ ≤ 2 * min (K^2) (D^2)`!
    have hexcess : (A_S - R₁) ^ 2 + A_S ^ 2 - K * R₁ ≤ 2 * min (K ^ 2) (D ^ 2) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), le_min_iff]
      have hAS0 : 0 ≤ A_S := (ha_bd x₀).1
      have hASK : A_S ≤ K := (ha_bd x₀).2
      constructor
      · nlinarith only [hAS0, hASK, hR₁_nonneg, hcase, hK]
      · -- Since `α ≤ 1/2` and `R₁ ≥ 0`: `0 ≤ A_S - (1/2) R₁ ≤ A_S - α R₁ ≤ D`!
        have hD_ge : A_S - (1 / 2 : ℝ) * R₁ ≤ D := by nlinarith only [hkey, hα_le, hR₁_nonneg]
        have hmid_nn : 0 ≤ A_S - (1 / 2 : ℝ) * R₁ := by linarith only [hcase, hR₁_nonneg]
        have hsq_le : (A_S - (1 / 2 : ℝ) * R₁) ^ 2 ≤ D ^ 2 := by nlinarith only [hD_ge, hmid_nn]
        nlinarith only [hsq_le, hR₁_nonneg, hcase, hASK]
    have hE₁_sq : 2 * ((E₁.card : ℝ) * K ^ 2) = ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * K ^ 2 := by
      rw [hE₁_card]; ring
    linarith only [hl2_E₀, hl2_E₁, hexcess, hE₁_sq]

/-! ### Theorem 3: Universal Normal-Flat Modification `L¹` Uncertainty Theorem -/

/-- Flipping `B` on an arbitrary subset `S ⊆ 𝔽₂^d` of an affine `d`-flat `F = x₀ + im(L)`. -/
def normalFlatFlip {d : ℕ} (B : Vec (2 * d) → ZMod 2) (x₀ : Vec (2 * d))
    (L : Vec d →ₗ[ZMod 2] Vec (2 * d)) (S : Finset (Vec d)) : Vec (2 * d) → ZMod 2 :=
  fun z => B z + if z ∈ S.image (fun v => x₀ + L v) then 1 else 0

/-- Boolean indicator `1_S : Vec d → ZMod 2` of a subset `S ⊆ 𝔽₂^d`. -/
def flatInd {d : ℕ} (S : Finset (Vec d)) : Vec d → ZMod 2 :=
  fun v => if v ∈ S then 1 else 0

/-- Exact Walsh transform of `normalFlatFlip B x₀ L S` at any frequency `ω`. -/
lemma W_normalFlatFlip {d : ℕ} {B : Vec (2 * d) → ZMod 2} {x₀ : Vec (2 * d)}
    {L : Vec d →ₗ[ZMod 2] Vec (2 * d)} (hF : IsNormalFlat d B x₀ L)
    (S : Finset (Vec d)) (ω : Vec (2 * d)) :
    W (normalFlatFlip B x₀ L S) ω =
      W B ω + sgn (dotProduct ω x₀) *
        (W (flatInd S) (linAdjoint L ω) - if linAdjoint L ω = 0 then (2 : ℤ) ^ d else 0) := by
  rcases hF with ⟨_, hL, hvan⟩
  let fMap : Vec d ↪ Vec (2 * d) :=
    ⟨fun v => x₀ + L v, fun v₁ v₂ h => hL (add_left_cancel h)⟩
  let Fset : Finset (Vec (2 * d)) := Finset.univ.map fMap
  have hmem_img : ∀ v : Vec d, (x₀ + L v ∈ S.image (fun u => x₀ + L u)) ↔ (v ∈ S) := by
    intro v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, heq⟩
      have : u = v := hL (add_left_cancel heq)
      rwa [← this]
    · intro hv; exact ⟨v, hv, rfl⟩
  have hdiff_pt : ∀ z : Vec (2 * d),
      sgn (normalFlatFlip B x₀ L S z) - sgn (B z) =
        if z ∈ Fset then sgn (normalFlatFlip B x₀ L S z) - sgn (B z) else 0 := by
    intro z
    by_cases hz : z ∈ Fset
    · simp [hz]
    · rw [if_neg hz]
      have hnot : z ∉ S.image (fun u => x₀ + L u) := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨u, _, rfl⟩
        exact hz (Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩)
      simp [normalFlatFlip, hnot]
  have hdiff : W (normalFlatFlip B x₀ L S) ω - W B ω =
      ∑ z ∈ Fset, (sgn (normalFlatFlip B x₀ L S z) - sgn (B z)) * sgn (dotProduct ω z) := by
    simp only [W, walsh, ← Finset.sum_sub_distrib, ← sub_mul]
    calc ∑ z : Vec (2 * d), (sgn (normalFlatFlip B x₀ L S z) - sgn (B z)) * sgn (dotProduct ω z)
        = ∑ z : Vec (2 * d),
            if z ∈ Fset then (sgn (normalFlatFlip B x₀ L S z) - sgn (B z)) * sgn (dotProduct ω z) else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : z ∈ Fset
          · simp [hz]
          · rw [if_neg hz, hdiff_pt z, if_neg hz, zero_mul]
      _ = ∑ z ∈ Fset, (sgn (normalFlatFlip B x₀ L S z) - sgn (B z)) * sgn (dotProduct ω z) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          congr 1; ext z; simp
  rw [show W (normalFlatFlip B x₀ L S) ω = W B ω + (W (normalFlatFlip B x₀ L S) ω - W B ω) by ring,
    hdiff, Finset.sum_map]
  congr 1
  have hfMap : ∀ v : Vec d, fMap v = x₀ + L v := fun _ => rfl
  simp_rw [hfMap]
  have hterm : ∀ v : Vec d,
      (sgn (normalFlatFlip B x₀ L S (x₀ + L v)) - sgn (B (x₀ + L v))) *
        sgn (dotProduct ω (x₀ + L v)) =
      sgn (dotProduct ω x₀) * (sgn (flatInd S v) * sgn (dotProduct (linAdjoint L ω) v) -
        sgn (dotProduct (linAdjoint L ω) v)) := by
    intro v
    have hflip : normalFlatFlip B x₀ L S (x₀ + L v) = flatInd S v := by
      simp only [normalFlatFlip, flatInd, hvan v, zero_add, hmem_img v]
    rw [hflip, hvan v, sgn_zero, dotProduct_add, sgn_add, ← dotProduct_linAdjoint]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_sgn_dotProduct_right]
  rfl

/-- **Theorem 3 (Universal Normal-Flat Modification `L¹` Uncertainty Theorem)**:
    For every `d ≥ 1`, every normal bent `B` vanishing on an affine `d`-flat `F = x₀ + im(L)`,
    every subset `S ⊆ 𝔽₂^d` of **arbitrary size** `0 ≤ |S| ≤ 2^d`, any spectral upper bound
    `M_F ≥ 0` with `∀ v ≠ 0, |W (flatInd S) v| ≤ M_F` and `|2^d - 2|S|| + M_F ≤ 2^d`
    (note: the optimal choice `M_F = max_{v ≠ 0} |W (flatInd S) v|` automatically satisfies
    this inequality for EVERY subset `S`!), every `K ≥ 0, Δ ≥ 0`, and every `w ∈ 𝒫_d(K, Δ)`
    sign-compatible with `g = normalFlatFlip B x₀ L S`,
      `∑ |w| ≤ (2^{2d} - 2^d) K + (1 - 2^{-d}) M_F Δ`. -/
theorem universal_normal_flat_l1 {d : ℕ}
    (B : Vec (2 * d) → ZMod 2) (x₀ : Vec (2 * d)) (L : Vec d →ₗ[ZMod 2] Vec (2 * d))
    (hF : IsNormalFlat d B x₀ L)
    (S : Finset (Vec d))
    (M_F : ℝ) (hMF_nn : 0 ≤ M_F)
    (hMF_spec : ∀ v : Vec d, v ≠ 0 → |(W (flatInd S) v : ℝ)| ≤ M_F)
    (hMF_bd : |(W (flatInd S) 0 : ℝ)| + M_F ≤ (2 : ℝ) ^ d)
    (K Δ : ℝ) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ)
    (w : Vec (2 * d) → ℝ)
    (hwP : InPolytope d K Δ w)
    (hwS : HasSign (normalFlatFlip B x₀ L S) w) :
    ∑ z : Vec (2 * d), |w z| ≤
      ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * K + (1 - 1 / (2 : ℝ) ^ d) * M_F * Δ := by
  classical
  rcases hF with ⟨hB, hL, hvan⟩
  have hF' : IsNormalFlat d B x₀ L := ⟨hB, hL, hvan⟩
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h22d_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * d) := by positivity
  have h22d_eq : (2 : ℝ) ^ (2 * d) = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by rw [← pow_add, two_mul]
  let fMap : Vec d ↪ Vec (2 * d) :=
    ⟨fun v => x₀ + L v, fun v₁ v₂ h => hL (add_left_cancel h)⟩
  let Fset : Finset (Vec (2 * d)) := Finset.univ.map fMap
  set μ : ℝ := (W (flatInd S) 0 : ℝ) / (2 : ℝ) ^ d with hμ_def
  set β : ℝ := M_F / (2 : ℝ) ^ d with hβ_def
  have hμβ_le : |μ| + β ≤ 1 := by
    rw [hμ_def, hβ_def, abs_div, abs_of_pos h2d_pos, ← add_div, div_le_one h2d_pos]
    exact hMF_bd
  have hμ_abs : |μ| ≤ 1 := by linarith [div_nonneg hMF_nn (le_of_lt h2d_pos)]
  have hβ_nn : 0 ≤ β := div_nonneg hMF_nn (le_of_lt h2d_pos)
  have hβ_le : β ≤ 1 := by linarith [abs_nonneg μ]
  let g := normalFlatFlip B x₀ L S
  let H : Vec (2 * d) → ℝ := fun z =>
    if z ∈ Fset then sgnR (g z) else μ + β * sgnR (B z)
  have hH_onF : ∀ v : Vec d, H (x₀ + L v) = sgnR (flatInd S v) := by
    intro v
    have hmem : x₀ + L v ∈ Fset := Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩
    have hmem_img : (x₀ + L v ∈ S.image (fun u => x₀ + L u)) ↔ (v ∈ S) := by
      simp only [Finset.mem_image]
      exact ⟨fun ⟨u, hu, heq⟩ => by rwa [← hL (add_left_cancel heq)], fun hv => ⟨v, hv, rfl⟩⟩
    simp only [H, if_pos hmem, g, normalFlatFlip, flatInd, hvan v, zero_add, hmem_img]
  -- Step 1: Exact `∑ z, |sgnR (g z) - H z| = (2^(2*d) - 2^d) * (1 - β)`!
  have hsum_diff : ∑ z : Vec (2 * d), |sgnR (g z) - H z| =
      ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * (1 - β) := by
    have hpt : ∀ z : Vec (2 * d),
        |sgnR (g z) - H z| =
          if z ∈ Fset then 0 else (1 - β) - μ * sgnR (B z) := by
      intro z
      by_cases hz : z ∈ Fset
      · simp [H, hz]
      · rw [if_neg hz]
        have hnot : z ∉ S.image (fun u => x₀ + L u) := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨u, _, rfl⟩
          exact hz (Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩)
        have hgz : g z = B z := by simp [g, normalFlatFlip, hnot]
        simp only [H, if_neg hz, hgz]
        have h1 : μ + β ≤ 1 := by linarith [hμβ_le, le_abs_self μ]
        have h2 : -1 ≤ μ - β := by linarith [hμβ_le, neg_le_abs μ]
        rcases zmod2_cases (B z) with hBz | hBz
        · rw [hBz, sgnR_zero, mul_one, mul_one, abs_of_nonneg (by linarith)]; ring
        · rw [hBz, sgnR_one, abs_of_nonpos (by linarith)]; ring
    simp_rw [hpt]
    have h1 : ∑ z : Vec (2 * d), (if z ∈ Fset then (0 : ℝ) else (1 - β) - μ * sgnR (B z)) =
        (∑ z : Vec (2 * d), ((1 - β) - μ * sgnR (B z))) -
          (∑ z ∈ Fset, ((1 - β) - μ * sgnR (B z))) := by
      have hadd : ∑ z : Vec (2 * d), ((1 - β) - μ * sgnR (B z)) =
          (∑ z ∈ Fset, ((1 - β) - μ * sgnR (B z))) +
            (∑ z : Vec (2 * d), if z ∈ Fset then (0 : ℝ) else (1 - β) - μ * sgnR (B z)) := by
        have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Vec (2 * d) => z ∈ Fset)
          (fun z => (1 - β) - μ * sgnR (B z))
        have hsub : Finset.univ.filter (fun z : Vec (2 * d) => z ∈ Fset) = Fset := by ext z; simp
        have hcompl : ∑ z : Vec (2 * d), (if z ∈ Fset then (0 : ℝ) else (1 - β) - μ * sgnR (B z)) =
            ∑ z ∈ Finset.univ.filter (fun z : Vec (2 * d) => z ∉ Fset), ((1 - β) - μ * sgnR (B z)) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        rw [hsub] at hpart; linarith
      linarith
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_map]
    have hsumB : ∑ z : Vec (2 * d), sgnR (B z) = (2 : ℝ) ^ d := by
      rw [← walshR_zero, walshR_sgn, normalFlat_W_zero hF']; simp
    have hsumF : ∑ v : Vec d, ((1 - β) - μ * sgnR (B (fMap v))) = (2 : ℝ) ^ d * ((1 - β) - μ) := by
      have hptF : ∀ v : Vec d, (1 - β) - μ * sgnR (B (fMap v)) = (1 - β) - μ := fun v => by
        change (1 - β) - μ * sgnR (B (x₀ + L v)) = _
        rw [hvan v, sgnR_zero, mul_one]
      simp_rw [hptF, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
    rw [hsumB, hsumF]
    push_cast; ring
  -- Step 2: Exact Walsh transform of `H`!
  have hwalsh_H : ∀ ω : Vec (2 * d), ω ≠ 0 →
      walshR H ω =
        if linAdjoint L ω = 0 then 0
        else β * (W B ω : ℝ) + sgnR (dotProduct ω x₀) * (W (flatInd S) (linAdjoint L ω) : ℝ) := by
    intro ω hω
    have hsum1 : walshR H ω = β * (W B ω : ℝ) +
        ∑ z ∈ Fset, (H z - (μ + β * sgnR (B z))) * sgnR (dotProduct ω z) := by
      simp only [walshR]
      calc ∑ z : Vec (2 * d), H z * sgnR (dotProduct ω z)
          = ∑ z : Vec (2 * d), ((μ + β * sgnR (B z)) * sgnR (dotProduct ω z) +
              (if z ∈ Fset then (H z - (μ + β * sgnR (B z))) * sgnR (dotProduct ω z) else 0)) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hz : z ∈ Fset
            · rw [if_pos hz]; ring
            · rw [if_neg hz]; simp only [H, if_neg hz, add_zero]
        _ = β * (W B ω : ℝ) + ∑ z ∈ Fset, (H z - (μ + β * sgnR (B z))) * sgnR (dotProduct ω z) := by
            rw [Finset.sum_add_distrib]
            congr 1
            · have : ∑ z : Vec (2 * d), (μ + β * sgnR (B z)) * sgnR (dotProduct ω z) =
                  walshR (fun z => μ + β * sgnR (B z)) ω := rfl
              rw [this, walshR_add, walshR_const, if_neg hω, zero_add, walshR_smul, walshR_sgn]
            · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
              congr 1; ext z; simp
    rw [hsum1, Finset.sum_map]
    have hfMap : ∀ v : Vec d, fMap v = x₀ + L v := fun _ => rfl
    simp_rw [hfMap]
    have hterm : ∀ v : Vec d,
        (H (x₀ + L v) - (μ + β * sgnR (B (x₀ + L v)))) * sgnR (dotProduct ω (x₀ + L v)) =
          sgnR (dotProduct ω x₀) * (sgnR (flatInd S v) * sgnR (dotProduct (linAdjoint L ω) v) -
            (μ + β) * sgnR (dotProduct (linAdjoint L ω) v)) := by
      intro v
      rw [hH_onF v, hvan v, sgnR_zero, mul_one, dotProduct_add, sgnR_add, ← dotProduct_linAdjoint]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_sgnR_dotProduct_right]
    have hwF : ∑ v : Vec d, sgnR (flatInd S v) * sgnR (dotProduct (linAdjoint L ω) v) =
        (W (flatInd S) (linAdjoint L ω) : ℝ) := by
      simpa [walshR] using walshR_sgn (flatInd S) (linAdjoint L ω)
    rw [hwF]
    split_ifs with hker
    · rw [normalFlat_W_eq hF' ω hker, hker, hμ_def]
      push_cast; simp only [sgnR]; field_simp; ring
    · ring
  -- Step 3: Exact Fourier `L¹` norm `∑_{ω ≠ 0} |walshR H ω| = (2^(2*d) - 2^d) * M_F`!
  set Kker : Finset (Vec (2 * d)) := Finset.univ.filter (fun ω => linAdjoint L ω = 0)
  have hKker_card : Kker.card = 2 ^ d := card_ker_linAdjoint L hL
  have habs_H : ∀ ω : Vec (2 * d), ω ≠ 0 →
      |walshR H ω| = if ω ∈ Kker then 0
        else M_F + ((W B ω : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct ω x₀) *
          (W (flatInd S) (linAdjoint L ω) : ℝ) := by
    intro ω hω
    rw [hwalsh_H ω hω]
    by_cases hker : linAdjoint L ω = 0
    · have hmem : ω ∈ Kker := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hker⟩
      rw [if_pos hker, if_pos hmem, abs_zero]
    · have hnmem : ω ∉ Kker := fun h => hker (Finset.mem_filter.mp h).2
      rw [if_neg hker, if_neg hnmem]
      have hsign_abs : |(W B ω : ℝ) / (2 : ℝ) ^ d| = 1 := by
        rw [abs_div, abs_of_pos h2d_pos, ← Int.cast_abs, hB ω]; simp
      have hWsq : ((W B ω : ℝ) / (2 : ℝ) ^ d) * ((W B ω : ℝ) / (2 : ℝ) ^ d) = 1 := by
        have habs : |(W B ω : ℝ)| = (2 : ℝ) ^ d := by rw [← Int.cast_abs, hB ω]; simp
        have hsq : ((W B ω : ℝ)) ^ 2 = ((2 : ℝ) ^ d) ^ 2 := by rw [← sq_abs, habs]
        field_simp; linarith
      have hfac : β * (W B ω : ℝ) + sgnR (dotProduct ω x₀) * (W (flatInd S) (linAdjoint L ω) : ℝ) =
          ((W B ω : ℝ) / (2 : ℝ) ^ d) *
            (M_F + ((W B ω : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct ω x₀) *
              (W (flatInd S) (linAdjoint L ω) : ℝ)) := by
        rw [hβ_def]
        calc M_F / (2 : ℝ) ^ d * (W B ω : ℝ) +
              sgnR (dotProduct ω x₀) * (W (flatInd S) (linAdjoint L ω) : ℝ)
            = ((W B ω : ℝ) / (2 : ℝ) ^ d) * M_F +
                1 * (sgnR (dotProduct ω x₀) * (W (flatInd S) (linAdjoint L ω) : ℝ)) := by ring
          _ = ((W B ω : ℝ) / (2 : ℝ) ^ d) * M_F +
                (((W B ω : ℝ) / (2 : ℝ) ^ d) * ((W B ω : ℝ) / (2 : ℝ) ^ d)) *
                  (sgnR (dotProduct ω x₀) * (W (flatInd S) (linAdjoint L ω) : ℝ)) := by rw [hWsq]
          _ = _ := by ring
      rw [hfac, abs_mul, hsign_abs, one_mul]
      have hbd := hMF_spec (linAdjoint L ω) hker
      have hprod_bd : |((W B ω : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct ω x₀) *
          (W (flatInd S) (linAdjoint L ω) : ℝ)| ≤ M_F := by
        rw [abs_mul, abs_mul, hsign_abs, abs_sgnR, one_mul, one_mul]; exact hbd
      have hnn : 0 ≤ M_F + ((W B ω : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct ω x₀) *
          (W (flatInd S) (linAdjoint L ω) : ℝ) := by
        linarith [neg_le_abs (((W B ω : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct ω x₀) *
          (W (flatInd S) (linAdjoint L ω) : ℝ))]
      exact abs_of_nonneg hnn
  -- Prove the cross-sum over `ω ∉ Kker` vanishes identically!
  have hcross_zero : ∑ ω ∈ Finset.univ.filter (fun ω => ω ∉ Kker),
      ((W B ω : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct ω x₀) *
        (W (flatInd S) (linAdjoint L ω) : ℝ) = 0 := by
    let indF : Vec (2 * d) → ℝ := fun z => if z ∈ Fset then sgnR (g z) else 0
    have hindF_W : ∀ ω : Vec (2 * d),
        walshR indF ω = sgnR (dotProduct ω x₀) * (W (flatInd S) (linAdjoint L ω) : ℝ) := by
      intro ω
      simp only [walshR, indF, ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hsub : Finset.univ.filter (fun z : Vec (2 * d) => z ∈ Fset) = Fset := by ext z; simp
      rw [hsub, Finset.sum_map]
      have hfMap : ∀ v : Vec d, fMap v = x₀ + L v := fun _ => rfl
      simp_rw [hfMap]
      have hpt : ∀ v : Vec d,
          sgnR (g (x₀ + L v)) * sgnR (dotProduct ω (x₀ + L v)) =
            sgnR (dotProduct ω x₀) * (sgnR (flatInd S v) * sgnR (dotProduct (linAdjoint L ω) v)) := by
        intro v
        have hmem_img : (x₀ + L v ∈ S.image (fun u => x₀ + L u)) ↔ (v ∈ S) := by
          simp only [Finset.mem_image]
          exact ⟨fun ⟨u, hu, heq⟩ => by rwa [← hL (add_left_cancel heq)], fun hv => ⟨v, hv, rfl⟩⟩
        have hgv : g (x₀ + L v) = flatInd S v := by
          simp only [g, normalFlatFlip, flatInd, hvan v, zero_add, hmem_img]
        rw [hgv, dotProduct_add, sgnR_add, ← dotProduct_linAdjoint]; ring
      simp_rw [hpt, ← Finset.mul_sum]
      congr 1; simpa [walshR] using walshR_sgn (flatInd S) (linAdjoint L ω)
    have htotal : ∑ ω : Vec (2 * d), ((W B ω : ℝ) / (2 : ℝ) ^ d) * walshR indF ω =
        (2 : ℝ) ^ d * (W (flatInd S) 0 : ℝ) := by
      have hpl := sum_walshR_mul (fun z => sgnR (B z)) indF
      simp_rw [walshR_sgn] at hpl
      have hrhs : ∑ z : Vec (2 * d), sgnR (B z) * indF z = (W (flatInd S) 0 : ℝ) := by
        simp only [indF, mul_ite, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hsub : Finset.univ.filter (fun z : Vec (2 * d) => z ∈ Fset) = Fset := by ext z; simp
        rw [hsub, Finset.sum_map]
        have hfMap : ∀ v : Vec d, fMap v = x₀ + L v := fun _ => rfl
        simp_rw [hfMap]
        have hpt : ∀ v : Vec d, sgnR (B (x₀ + L v)) * sgnR (g (x₀ + L v)) = sgnR (flatInd S v) := by
          intro v
          have hmem_img : (x₀ + L v ∈ S.image (fun u => x₀ + L u)) ↔ (v ∈ S) := by
            simp only [Finset.mem_image]
            exact ⟨fun ⟨u, hu, heq⟩ => by rwa [← hL (add_left_cancel heq)], fun hv => ⟨v, hv, rfl⟩⟩
          simp [g, normalFlatFlip, flatInd, hvan v, sgnR_zero, hmem_img]
        simp_rw [hpt]
        simpa [walshR_zero] using walshR_sgn (flatInd S) 0
      rw [hrhs] at hpl
      calc ∑ ω : Vec (2 * d), ((W B ω : ℝ) / (2 : ℝ) ^ d) * walshR indF ω
          = (1 / (2 : ℝ) ^ d) * ∑ ω : Vec (2 * d), (W B ω : ℝ) * walshR indF ω := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
        _ = (1 / (2 : ℝ) ^ d) * ((2 : ℝ) ^ (2 * d) * (W (flatInd S) 0 : ℝ)) := by rw [hpl]
        _ = (2 : ℝ) ^ d * (W (flatInd S) 0 : ℝ) := by rw [h22d_eq]; field_simp
    have hker_sum : ∑ ω ∈ Kker, ((W B ω : ℝ) / (2 : ℝ) ^ d) * walshR indF ω =
        (2 : ℝ) ^ d * (W (flatInd S) 0 : ℝ) := by
      have hpt : ∀ ω ∈ Kker, ((W B ω : ℝ) / (2 : ℝ) ^ d) * walshR indF ω = (W (flatInd S) 0 : ℝ) := by
        intro ω hω
        have hLω : linAdjoint L ω = 0 := (Finset.mem_filter.mp hω).2
        rw [hindF_W ω, normalFlat_W_eq hF' ω hLω, hLω]
        push_cast; simp only [sgnR]
        have hsq := sgn_mul_self (dotProduct ω x₀)
        have hsqR : (sgn (dotProduct ω x₀) : ℝ) * (sgn (dotProduct ω x₀) : ℝ) = 1 := by
          exact_mod_cast hsq
        field_simp
        linear_combination (W (flatInd S) 0 : ℝ) * hsqR
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, hKker_card, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
    have hpart_sum := Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : Vec (2 * d) => ω ∈ Kker)
      (fun ω => ((W B ω : ℝ) / (2 : ℝ) ^ d) * walshR indF ω)
    have hsub : Finset.univ.filter (fun ω : Vec (2 * d) => ω ∈ Kker) = Kker := by ext ω; simp
    rw [hsub, htotal, hker_sum] at hpart_sum
    have hzero : ∑ ω ∈ Finset.univ.filter (fun ω => ω ∉ Kker),
        ((W B ω : ℝ) / (2 : ℝ) ^ d) * walshR indF ω = 0 := by linarith
    calc ∑ ω ∈ Finset.univ.filter (fun ω => ω ∉ Kker),
          ((W B ω : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct ω x₀) *
            (W (flatInd S) (linAdjoint L ω) : ℝ)
        = ∑ ω ∈ Finset.univ.filter (fun ω => ω ∉ Kker),
          ((W B ω : ℝ) / (2 : ℝ) ^ d) * walshR indF ω :=
          Finset.sum_congr rfl fun ω _ => by rw [hindF_W ω]; ring
      _ = 0 := hzero
  have hsum_walsh_H : ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |walshR H ω| =
      ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * M_F := by
    have h0ker : (0 : Vec (2 * d)) ∈ Kker :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_zero _⟩
    have heq_all : ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |walshR H ω| =
        ∑ ω : Vec (2 * d), if ω ∈ Kker then (0 : ℝ)
          else M_F + ((W B ω : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct ω x₀) *
            (W (flatInd S) (linAdjoint L ω) : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Vec (2 * d))),
        if_pos h0ker, zero_add]
      exact Finset.sum_congr rfl fun ω hω => habs_H ω (Finset.ne_of_mem_erase hω)
    rw [heq_all]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : Vec (2 * d) => ω ∈ Kker)]
    have hfirst : ∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * d) => ω ∈ Kker),
        (if ω ∈ Kker then (0 : ℝ) else
          M_F + ((W B ω : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct ω x₀) *
            (W (flatInd S) (linAdjoint L ω) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun ω hω => if_pos (Finset.mem_filter.mp hω).2
    rw [hfirst, zero_add]
    have hsecond : ∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * d) => ω ∉ Kker),
        (if ω ∈ Kker then (0 : ℝ) else
          M_F + ((W B ω : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct ω x₀) *
            (W (flatInd S) (linAdjoint L ω) : ℝ)) =
        ∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * d) => ω ∉ Kker),
          (M_F + ((W B ω : ℝ) / (2 : ℝ) ^ d) * sgnR (dotProduct ω x₀) *
            (W (flatInd S) (linAdjoint L ω) : ℝ)) :=
      Finset.sum_congr rfl fun ω hω => if_neg (Finset.mem_filter.mp hω).2
    rw [hsecond, Finset.sum_add_distrib, hcross_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard_comp : ((Finset.univ.filter (fun ω : Vec (2 * d) => ω ∉ Kker)).card : ℝ) =
        (2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d := by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Vec (2 * d))))
        (p := fun ω => ω ∈ Kker)
      have hsub : Finset.univ.filter (fun ω : Vec (2 * d) => ω ∈ Kker) = Kker := by ext ω; simp
      rw [hsub, hKker_card, Finset.card_univ, card_vec] at hadd
      have : ((Finset.univ.filter (fun ω : Vec (2 * d) => ω ∉ Kker)).card : ℝ) + (2 : ℝ) ^ d =
          (2 : ℝ) ^ (2 * d) := by exact_mod_cast (by omega : _ + 2 ^ d = 2 ^ (2 * d))
      linarith
    rw [hcard_comp]
  -- Step 4: Apply `dual_l1_bound`!
  have hdual := dual_l1_bound (fun z => sgnR (g z)) H w K ((2 : ℝ) ^ d * K + Δ)
    hK (by positivity) hwP.1 hwP.2.1 hwP.2.2
  have hl1 : ∑ z : Vec (2 * d), |w z| = ∑ z : Vec (2 * d), sgnR (g z) * w z :=
    Finset.sum_congr rfl fun z _ => abs_eq_sgnR_mul_of_hasSign hwS z
  rw [hl1]
  rw [hsum_diff, hsum_walsh_H, hβ_def] at hdual
  have hsimp : K * (((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * (1 - M_F / (2 : ℝ) ^ d)) +
      ((2 : ℝ) ^ d * K + Δ) / (2 : ℝ) ^ (2 * d) * (((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * M_F) =
      ((2 : ℝ) ^ (2 * d) - (2 : ℝ) ^ d) * K + (1 - 1 / (2 : ℝ) ^ d) * M_F * Δ := by
    rw [h22d_eq]; field_simp; ring
  rw [hsimp] at hdual
  exact hdual

/-- Automatic admissibility helper: `M_F = max_{v ≠ 0} |W (flatInd S) v|` satisfies
    `|W (flatInd S) 0| + M_F ≤ 2^d` for EVERY subset `S ⊆ 𝔽₂^d` of ANY size `0 ≤ |S| ≤ 2^d`! -/
lemma flatInd_walsh_admissible {d : ℕ} (S : Finset (Vec d)) (v : Vec d) (hv : v ≠ 0) :
    |W (flatInd S) 0| + |W (flatInd S) v| ≤ (2 : ℤ) ^ d := by
  have h0 : W (flatInd S) 0 = (2 : ℤ) ^ d - 2 * (S.card : ℤ) := by
    have hwt : wt (flatInd S) = S.card := by
      simp only [wt, flatInd]
      congr 1; ext x; by_cases hx : x ∈ S <;> simp [hx]
    rw [W_zero_eq, hwt]
  have hsum_v : W (flatInd S) v = -2 * ∑ x ∈ S, sgn (dotProduct v x) := by
    have hpt : ∀ x : Vec d, sgn (flatInd S x) = 1 - 2 * (if x ∈ S then (1 : ℤ) else 0) := by
      intro x; by_cases hx : x ∈ S <;> simp [flatInd, hx, sgn_zero, sgn_one]
    simp only [W, walsh, hpt, sub_mul, one_mul, Finset.sum_sub_distrib, sum_sgn_dotProduct_right,
      if_neg hv, zero_sub]
    simp only [mul_assoc, ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite,
      Finset.sum_const_zero, add_zero]
    have hsub : Finset.univ.filter (fun x : Vec d => x ∈ S) = S := by ext x; simp
    rw [hsub]; ring
  have hsum_comp : W (flatInd S) v = 2 * ∑ x ∈ Finset.univ \ S, sgn (dotProduct v x) := by
    have htot : ∑ x : Vec d, sgn (dotProduct v x) = 0 := by
      rw [sum_sgn_dotProduct_right, if_neg hv]
    have hpart : ∑ x ∈ Finset.univ \ S, sgn (dotProduct v x) + ∑ x ∈ S, sgn (dotProduct v x) = 0 := by
      rw [Finset.sum_sdiff (Finset.subset_univ S)]; exact htot
    linarith [hsum_v]
  have hbd1 : |W (flatInd S) v| ≤ 2 * (S.card : ℤ) := by
    rw [hsum_v, abs_mul]; norm_num
    calc |∑ x ∈ S, sgn (dotProduct v x)| ≤ ∑ x ∈ S, |sgn (dotProduct v x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = (S.card : ℤ) := by simp [abs_sgn]
  have hbd2 : |W (flatInd S) v| ≤ 2 * ((2 : ℤ) ^ d - (S.card : ℤ)) := by
    rw [hsum_comp, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    have hle_sum : |∑ x ∈ Finset.univ \ S, sgn (dotProduct v x)| ≤ (2 : ℤ) ^ d - (S.card : ℤ) := by
      calc |∑ x ∈ Finset.univ \ S, sgn (dotProduct v x)|
          ≤ ∑ x ∈ Finset.univ \ S, |sgn (dotProduct v x)| := Finset.abs_sum_le_sum_abs _ _
        _ = ((Finset.univ \ S).card : ℤ) := by simp [abs_sgn]
        _ = (2 : ℤ) ^ d - (S.card : ℤ) := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_vec]
            have hle : S.card ≤ 2 ^ d := by
              have := Finset.card_le_univ S; rwa [card_vec] at this
            rw [Nat.cast_sub hle]; simp
    linarith
  rw [h0]
  rcases abs_cases ((2 : ℤ) ^ d - 2 * (S.card : ℤ)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

/-! ### Theorem 4: Signed-Quadrant `L²` Uncertainty Lemma & `E_{2n-3}` Eliminations -/

/-- Trivial zero-sum `L²` deficit lower bound: `∑ (K² - w²) ≥ |W g 0| * K²` for any `w`
    with `|w| ≤ K`, `∑ w = 0`, and `HasSign g w`. -/
theorem zero_sum_deficit_ge {m : ℕ} (g : Vec m → ZMod 2) (K : ℝ) (hK : 0 ≤ K)
    (w : Vec m → ℝ) (hw_bd : ∀ z : Vec m, |w z| ≤ K) (hw_zero : ∑ z : Vec m, w z = 0)
    (hwS : HasSign g w) :
    (|W g 0| : ℝ) * K ^ 2 ≤ ∑ z : Vec m, (K ^ 2 - (w z) ^ 2) := by
  let a : Vec m → ℝ := fun z => |w z|
  let r : Vec m → ℝ := fun z => K - a z
  have hr_bd : ∀ z : Vec m, 0 ≤ r z ∧ r z ≤ K := fun z =>
    ⟨by linarith [hw_bd z], by linarith [abs_nonneg (w z)]⟩
  have hdef : ∑ z : Vec m, (K ^ 2 - (w z) ^ 2) ≥ K * ∑ z : Vec m, r z := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hsq : (w z) ^ 2 = (a z) ^ 2 := (sq_abs _).symm
    have h0 := (hr_bd z).1
    have h1 := (hr_bd z).2
    rw [hsq]
    nlinarith [show a z = K - r z by simp [r]]
  have hsum_r_ge : (|W g 0| : ℝ) * K ≤ ∑ z : Vec m, r z := by
    have hsgn : ∑ z : Vec m, sgnR (g z) * r z = (W g 0 : ℝ) * K := by
      have hpt : ∀ z : Vec m, sgnR (g z) * r z = sgnR (g z) * K - w z := by
        intro z
        have h1 := abs_eq_sgnR_mul_of_hasSign hwS z
        have hsq := sgnR_mul_self (g z)
        simp only [r, a, h1]
        linear_combination -w z * hsq
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_zero, sub_zero]
      have hW0 : ∑ z : Vec m, sgnR (g z) = (W g 0 : ℝ) := by
        rw [← walshR_zero, walshR_sgn]
      rw [hW0]
    have habs : |(W g 0 : ℝ) * K| ≤ ∑ z : Vec m, r z := by
      rw [← hsgn]
      calc |∑ z : Vec m, sgnR (g z) * r z| ≤ ∑ z : Vec m, |sgnR (g z) * r z| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ z : Vec m, r z := Finset.sum_congr rfl fun z _ => by
            rw [abs_mul, abs_sgnR, one_mul, abs_of_nonneg (hr_bd z).1]
    rw [abs_mul, abs_of_nonneg hK] at habs
    simpa [Int.cast_abs] using habs
  nlinarith

/-- **Theorem 4 (Signed-Quadrant `L²` Uncertainty Lemma)**:
    For every `d ≥ 1`, every Boolean function `g : 𝔽₂^{2d} → 𝔽₂`, every nonzero frequency
    `u* ≠ 0` with `|W g u*| = 2^d + G` (`G ≥ |W g 0|`), every `K ≥ 0`, every `0 ≤ Δ ≤ 2K`,
    and every `w ∈ 𝒫_d(K, Δ)` sign-compatible with `g`,
      `∑_{z ∈ 𝔽₂^{2d}} (K² - w(z)²) ≥ G * K² - (1/2) * Δ²`. -/
theorem signed_quadrant_l2 {d : ℕ} (hd : 1 ≤ d)
    (g : Vec (2 * d) → ZMod 2) (u : Vec (2 * d)) (hu : u ≠ 0)
    (G : ℤ) (hG_eq : |W g u| = (2 : ℤ) ^ d + G) (hG_ge : |W g 0| ≤ G)
    (K Δ : ℝ) (hK : 0 ≤ K) (hΔ0 : 0 ≤ Δ) (hΔ2K : Δ ≤ 2 * K)
    (w : Vec (2 * d) → ℝ) (hwP : InPolytope d K Δ w) (hwS : HasSign g w) :
    (G : ℝ) * K ^ 2 - (1 / 2 : ℝ) * Δ ^ 2 ≤ ∑ z : Vec (2 * d), (K ^ 2 - (w z) ^ 2) := by
  -- Step 1: Reduce WLOG to `0 ≤ W g 0` by negating `g` and `w` if `W g 0 < 0`!
  suffices hmain : ∀ (g' : Vec (2 * d) → ZMod 2) (w' : Vec (2 * d) → ℝ),
      0 ≤ W g' 0 → |W g' u| = (2 : ℤ) ^ d + G → W g' 0 ≤ G →
      InPolytope d K Δ w' → HasSign g' w' →
      (G : ℝ) * K ^ 2 - (1 / 2 : ℝ) * Δ ^ 2 ≤ ∑ z : Vec (2 * d), (K ^ 2 - (w' z) ^ 2) by
    by_cases h0 : 0 ≤ W g 0
    · exact hmain g w h0 hG_eq (by rw [abs_of_nonneg h0] at hG_ge; exact hG_ge) hwP hwS
    · push Not at h0
      let g' : Vec (2 * d) → ZMod 2 := fun z => g z + 1
      let w' : Vec (2 * d) → ℝ := fun z => -w z
      have hWg' : ∀ ω, W g' ω = -W g ω := fun ω => by simp [g', W_add_const, sgn_one]
      have hsq : ∑ z : Vec (2 * d), (K ^ 2 - (w' z) ^ 2) =
          ∑ z : Vec (2 * d), (K ^ 2 - (w z) ^ 2) :=
        Finset.sum_congr rfl fun z _ => by simp [w']
      rw [← hsq]
      refine hmain g' w' (by rw [hWg']; omega) (by rw [hWg', abs_neg]; exact hG_eq)
        (by rw [hWg']; rw [abs_of_neg h0] at hG_ge; omega) ?_ ?_
      · refine ⟨fun z => by simp [w', hwP.1 z], ?_, fun ω hω => ?_⟩
        · simp [w', Finset.sum_neg_distrib, hwP.2.1]
        · have : walshR w' ω = -walshR w ω := by
            simp only [w', walshR, neg_mul, Finset.sum_neg_distrib]
          rw [this, abs_neg]; exact hwP.2.2 ω hω
      · intro z; simp only [g', w', sgnR_add, sgnR_one]
        have := hwS z; linarith
  intro g' w' hg0_nn hGu_eq hG_ge0 hw'P hw'S
  -- Choose `σ : ZMod 2` so `sgn σ * W g' u = 2^d + G`!
  obtain ⟨σ, hσ⟩ : ∃ σ : ZMod 2, sgn σ * W g' u = (2 : ℤ) ^ d + G := by
    rcases eq_or_eq_neg_of_abs_eq hGu_eq with hp | hn
    · exact ⟨0, by rw [sgn_zero, one_mul, hp]⟩
    · exact ⟨1, by rw [sgn_one, hn]; ring⟩
  -- Both `W g' 0` and `W g' u` are even (since `2^(2*d)` is even), so `G` and `W g' 0` have same parity!
  have h2dvd_0 : (2 : ℤ) ∣ W g' 0 := by
    rw [W_zero_eq]
    have h2 : (2 : ℤ) ∣ (2 : ℤ) ^ (2 * d) := dvd_pow_self 2 (by omega)
    exact dvd_sub h2 (dvd_mul_right 2 _)
  have h2dvd_u : (2 : ℤ) ∣ W g' u := by
    have h1 : W g' u = W (fun x => g' x + dotProduct u x) 0 := by
      simp only [W, walsh, zero_dotProduct, sgn_zero, mul_one, sgn_add]
    rw [h1, W_zero_eq]
    exact dvd_sub (dvd_pow_self 2 (by omega)) (dvd_mul_right 2 _)
  have h2dvd_2d : (2 : ℤ) ∣ (2 : ℤ) ^ d := dvd_pow_self 2 (by omega)
  have h2dvd_G : (2 : ℤ) ∣ G := by
    have : (2 : ℤ) ∣ (sgn σ * W g' u) := dvd_mul_of_dvd_right h2dvd_u _
    rw [hσ] at this
    exact (dvd_add_right h2dvd_2d).mp this
  let mp : ℕ := ((G + W g' 0) / 2).toNat
  let mm : ℕ := ((G - W g' 0) / 2).toNat
  have hm_plus : (2 : ℤ) * (mp : ℤ) = G + W g' 0 := by
    rcases h2dvd_G with ⟨a, ha⟩; rcases h2dvd_0 with ⟨b, hb⟩
    have hnn : 0 ≤ (G + W g' 0) / 2 := by omega
    simp only [mp, Int.toNat_of_nonneg hnn]; omega
  have hm_minus : (2 : ℤ) * (mm : ℤ) = G - W g' 0 := by
    rcases h2dvd_G with ⟨a, ha⟩; rcases h2dvd_0 with ⟨b, hb⟩
    have hnn : 0 ≤ (G - W g' 0) / 2 := by omega
    simp only [mm, Int.toNat_of_nonneg hnn]; omega
  have hm_sum : (mp : ℝ) + (mm : ℝ) = (G : ℝ) := by
    have : (mp : ℤ) + (mm : ℤ) = G := by linarith
    exact_mod_cast this
  -- Partition `Vec (2*d)` into the 4 signed quadrants!
  let Ppos : Finset (Vec (2 * d)) := Finset.univ.filter (fun z => g' z = 0 ∧ dotProduct u z + σ = 0)
  let Pneg : Finset (Vec (2 * d)) := Finset.univ.filter (fun z => g' z = 0 ∧ dotProduct u z + σ = 1)
  let Qpos : Finset (Vec (2 * d)) := Finset.univ.filter (fun z => g' z = 1 ∧ dotProduct u z + σ = 0)
  let Qneg : Finset (Vec (2 * d)) := Finset.univ.filter (fun z => g' z = 1 ∧ dotProduct u z + σ = 1)
  let r : Vec (2 * d) → ℝ := fun z => K - |w' z|
  have hr_bd : ∀ z : Vec (2 * d), 0 ≤ r z ∧ r z ≤ K := fun z =>
    ⟨by linarith [hw'P.1 z], by linarith [abs_nonneg (w' z)]⟩
  have hr_nn : ∀ z : Vec (2 * d), 0 ≤ r z := fun z => (hr_bd z).1
  let RPpos := ∑ z ∈ Ppos, r z
  let RPneg := ∑ z ∈ Pneg, r z
  let RQpos := ∑ z ∈ Qpos, r z
  let RQneg := ∑ z ∈ Qneg, r z
  have hquad_sum : ∀ f : Vec (2 * d) → ℝ,
      ∑ z : Vec (2 * d), f z = (∑ z ∈ Ppos, f z) + (∑ z ∈ Pneg, f z) +
        (∑ z ∈ Qpos, f z) + (∑ z ∈ Qneg, f z) := by
    intro f
    have hsplit1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Vec (2 * d) => g' z = 0) f).symm
    have hP : ∑ z ∈ Finset.univ.filter (fun z => g' z = 0), f z =
        (∑ z ∈ Ppos, f z) + (∑ z ∈ Pneg, f z) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun z => dotProduct u z + σ = 0) f]
      congr 1
      · congr 1; ext z; simp [Ppos]
      · congr 1; ext z; simp only [Pneg, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_cases (dotProduct u z + σ) with hc | hc <;> simp [hc]
    have hQ : ∑ z ∈ Finset.univ.filter (fun z => ¬g' z = 0), f z =
        (∑ z ∈ Qpos, f z) + (∑ z ∈ Qneg, f z) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun z => dotProduct u z + σ = 0) f]
      congr 1
      · congr 1; ext z; simp only [Qpos, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_cases (g' z) with hg' | hg' <;> simp [hg']
      · congr 1; ext z; simp only [Qneg, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_cases (g' z) with hg' | hg' <;> rcases zmod2_cases (dotProduct u z + σ) with hc | hc <;>
          simp [hg', hc]
    linarith
  -- Equation (i): `(RPpos + RPneg) - (RQpos + RQneg) = W g' 0 * K`
  have heq1 : (RPpos + RPneg) - (RQpos + RQneg) = (W g' 0 : ℝ) * K := by
    have hpt : ∀ z : Vec (2 * d), sgnR (g' z) * r z = sgnR (g' z) * K - w' z := by
      intro z
      have h1 := abs_eq_sgnR_mul_of_hasSign hw'S z
      have hsq := sgnR_mul_self (g' z)
      simp only [r, h1]; linear_combination -w' z * hsq
    have htot : ∑ z : Vec (2 * d), sgnR (g' z) * r z = (W g' 0 : ℝ) * K := by
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, hw'P.2.1, sub_zero]
      rw [← walshR_zero, walshR_sgn]
    rw [hquad_sum (fun z => sgnR (g' z) * r z)] at htot
    have h1 : ∑ z ∈ Ppos, sgnR (g' z) * r z = RPpos :=
      Finset.sum_congr rfl fun z hz => by simp [(Finset.mem_filter.mp hz).2.1, sgnR_zero]
    have h2 : ∑ z ∈ Pneg, sgnR (g' z) * r z = RPneg :=
      Finset.sum_congr rfl fun z hz => by simp [(Finset.mem_filter.mp hz).2.1, sgnR_zero]
    have h3 : ∑ z ∈ Qpos, sgnR (g' z) * r z = -RQpos := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun z hz => by simp [(Finset.mem_filter.mp hz).2.1, sgnR_one]
    have h4 : ∑ z ∈ Qneg, sgnR (g' z) * r z = -RQneg := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun z hz => by simp [(Finset.mem_filter.mp hz).2.1, sgnR_one]
    linarith
  -- Equation (ii): `(RPpos + RQneg) - (RPneg + RQpos) ≥ G * K - Δ`
  have heq2 : (G : ℝ) * K - Δ ≤ (RPpos + RQneg) - (RPneg + RQpos) := by
    have hspec : sgnR σ * walshR w' u ≤ (2 : ℝ) ^ d * K + Δ := by
      calc sgnR σ * walshR w' u ≤ |sgnR σ * walshR w' u| := le_abs_self _
        _ = |walshR w' u| := by rw [abs_mul, abs_sgnR, one_mul]
        _ ≤ (2 : ℝ) ^ d * K + Δ := hw'P.2.2 u hu
    have hpt : ∀ z : Vec (2 * d),
        sgnR (g' z + dotProduct u z + σ) * r z =
          sgnR (g' z + dotProduct u z + σ) * K - sgnR σ * (w' z * sgnR (dotProduct u z)) := by
      intro z
      have h1 := abs_eq_sgnR_mul_of_hasSign hw'S z
      have hsq := sgnR_mul_self (g' z)
      simp only [r, h1, sgnR_add]
      linear_combination -(sgnR σ * sgnR (dotProduct u z) * w' z) * hsq
    have htot : ∑ z : Vec (2 * d), sgnR (g' z + dotProduct u z + σ) * r z =
        ((2 : ℝ) ^ d + (G : ℝ)) * K - sgnR σ * walshR w' u := by
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      congr 1
      · have hW : ∑ z : Vec (2 * d), sgnR (g' z + dotProduct u z + σ) =
            ((2 : ℝ) ^ d + (G : ℝ)) := by
          have h1 : ∑ z : Vec (2 * d), sgnR (g' z + dotProduct u z + σ) =
              sgnR σ * (W g' u : ℝ) := by
            rw [← walshR_sgn]; simp only [walshR, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => by simp only [sgnR_add]; ring
          rw [h1]
          have hσR : sgnR σ * (W g' u : ℝ) = (2 : ℝ) ^ d + (G : ℝ) := by
            simpa [sgnR] using (by exact_mod_cast hσ : (sgn σ : ℝ) * (W g' u : ℝ) = (2 : ℝ) ^ d + (G : ℝ))
          exact hσR
        rw [hW]
    rw [hquad_sum (fun z => sgnR (g' z + dotProduct u z + σ) * r z)] at htot
    have h1 : ∑ z ∈ Ppos, sgnR (g' z + dotProduct u z + σ) * r z = RPpos :=
      Finset.sum_congr rfl fun z hz => by
        have h := (Finset.mem_filter.mp hz).2
        rw [add_assoc, h.1, h.2, zero_add, sgnR_zero, one_mul]
    have h2 : ∑ z ∈ Pneg, sgnR (g' z + dotProduct u z + σ) * r z = -RPneg := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun z hz => by
        have h := (Finset.mem_filter.mp hz).2
        rw [add_assoc, h.1, h.2, zero_add, sgnR_one]; ring
    have h3 : ∑ z ∈ Qpos, sgnR (g' z + dotProduct u z + σ) * r z = -RQpos := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun z hz => by
        have h := (Finset.mem_filter.mp hz).2
        rw [add_assoc, h.1, h.2, add_zero, sgnR_one]; ring
    have h4 : ∑ z ∈ Qneg, sgnR (g' z + dotProduct u z + σ) * r z = RQneg :=
      Finset.sum_congr rfl fun z hz => by
        have h := (Finset.mem_filter.mp hz).2
        rw [add_assoc, h.1, h.2, zmod2_add_self, sgnR_zero, one_mul]
    linarith
  -- Add and subtract Equations (i) and (ii)!
  have hRPneg_nn : 0 ≤ RPneg := Finset.sum_nonneg fun z _ => hr_nn z
  have hRQpos_nn : 0 ≤ RQpos := Finset.sum_nonneg fun z _ => hr_nn z
  have hRPpos_ge : (mp : ℝ) * K - Δ / 2 ≤ RPpos := by
    have hmR : 2 * (mp : ℝ) = (G : ℝ) + (W g' 0 : ℝ) := by exact_mod_cast hm_plus
    have hmK : 2 * ((mp : ℝ) * K) = (G : ℝ) * K + (W g' 0 : ℝ) * K := by linear_combination K * hmR
    linarith only [heq1, heq2, hRQpos_nn, hmK]
  have hRQneg_ge : (mm : ℝ) * K - Δ / 2 ≤ RQneg := by
    have hmR : 2 * (mm : ℝ) = (G : ℝ) - (W g' 0 : ℝ) := by exact_mod_cast hm_minus
    have hmK : 2 * ((mm : ℝ) * K) = (G : ℝ) * K - (W g' 0 : ℝ) * K := by linear_combination K * hmR
    linarith only [heq1, heq2, hRPneg_nn, hmK]
  -- Total deficit ≥ deficit on `Ppos` + deficit on `Qneg`!
  have hdef_split :
      (∑ z ∈ Ppos, (2 * K * r z - (r z) ^ 2)) + (∑ z ∈ Qneg, (2 * K * r z - (r z) ^ 2)) ≤
        ∑ z : Vec (2 * d), (K ^ 2 - (w' z) ^ 2) := by
    have hpt : ∀ z : Vec (2 * d), K ^ 2 - (w' z) ^ 2 = 2 * K * r z - (r z) ^ 2 := by
      intro z
      have hsq : (w' z) ^ 2 = |w' z| ^ 2 := (sq_abs _).symm
      rw [hsq]; simp only [r]; ring
    simp_rw [hpt]
    rw [hquad_sum (fun z => 2 * K * r z - (r z) ^ 2)]
    have hnn1 : 0 ≤ ∑ z ∈ Pneg, (2 * K * r z - (r z) ^ 2) :=
      Finset.sum_nonneg fun z _ => by nlinarith only [(hr_bd z).1, (hr_bd z).2]
    have hnn2 : 0 ≤ ∑ z ∈ Qpos, (2 * K * r z - (r z) ^ 2) :=
      Finset.sum_nonneg fun z _ => by nlinarith only [(hr_bd z).1, (hr_bd z).2]
    linarith
  have hη0 : 0 ≤ Δ / 2 := by linarith
  have hηK : Δ / 2 ≤ K := by linarith
  have hnn_Ppos : 0 ≤ ∑ z ∈ Ppos, (2 * K * r z - (r z) ^ 2) :=
    Finset.sum_nonneg fun z _ => by nlinarith only [(hr_bd z).1, (hr_bd z).2]
  have hnn_Qneg : 0 ≤ ∑ z ∈ Qneg, (2 * K * r z - (r z) ^ 2) :=
    Finset.sum_nonneg fun z _ => by nlinarith only [(hr_bd z).1, (hr_bd z).2]
  -- Apply `sum_deficit_ge_piecewise` on `Ppos` and `Qneg`!
  by_cases hm1 : 1 ≤ mp
  · have hP := sum_deficit_ge_piecewise Ppos r K hK (fun z _ => hr_bd z) mp (Δ / 2) hη0 hηK hm1 hRPpos_ge
    by_cases hm2 : 1 ≤ mm
    · have hQ := sum_deficit_ge_piecewise Qneg r K hK (fun z _ => hr_bd z) mm (Δ / 2) hη0 hηK hm2 hRQneg_ge
      nlinarith only [hP, hQ, hdef_split, hm_sum]
    · have hm20 : mm = 0 := by omega
      rw [hm20, Nat.cast_zero, add_zero] at hm_sum
      nlinarith only [hP, hnn_Qneg, hdef_split, hm_sum]
  · have hm10 : mp = 0 := by omega
    have hm20 : mm = 0 := by omega
    rw [hm10, hm20, Nat.cast_zero, add_zero] at hm_sum
    have hG0 : (G : ℝ) = 0 := hm_sum.symm
    rw [hG0]; nlinarith only [hnn_Ppos, hnn_Qneg, hdef_split]

/-- **Corollary 4a (`E_{2n-3}` Balanced Elimination for all `n ≥ 7`)**:
    Combining Theorem 4 (`signed_quadrant_l2`) with our Paper 3 machine-verified theorem
    `balanced_nonlinearity_bound`, every balanced sign pattern `g : 𝔽₂^{2d} → 𝔽₂` (`d ≥ 4`)
    forces deficit `∑ (8² - w²) ≥ 480 > 448 = (8 - 1) * 8²` on `𝒫_d(8, 8)`. -/
theorem e2n_minus_3_balanced_elimination {d : ℕ} (hd : 4 ≤ d)
    (g : Vec (2 * d) → ZMod 2) (hbal : IsBalanced g)
    (w : Vec (2 * d) → ℝ) (hwP : InPolytope d 8 8 w) (hwS : HasSign g w) :
    (480 : ℝ) ≤ ∑ z : Vec (2 * d), ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  rcases balanced_nonlinearity_bound hd g hbal with ⟨u, hu_bd⟩
  have hu_ne : u ≠ 0 := by
    intro hu0; rw [hu0, hbal, abs_zero] at hu_bd
    have : (0 : ℤ) < (2 : ℤ) ^ d := by positivity
    omega
  set G : ℤ := |W g u| - (2 : ℤ) ^ d
  have hG8 : 8 ≤ G := by omega
  have hG_ge : |W g 0| ≤ G := by rw [hbal, abs_zero]; omega
  have hthm := signed_quadrant_l2 (by omega) g u hu_ne G (by omega) hG_ge
    8 8 (by norm_num) (by norm_num) (by norm_num) w hwP hwS
  have hGR : (8 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG8
  norm_num at hthm ⊢
  linarith

/-- **Corollary 4b (`E_{2n-3}` Normal-Flat Elimination for all `n ≥ 7`)**:
    Combining Theorems 3 and 4, EVERY normal-flat modification `g = normalFlatFlip B x₀ L S`
    (arbitrary `S ⊆ 𝔽₂^d`, `d ≥ 4`) strictly exceeds the `E_{2n-3}` threshold `448 = 7 * 8²`
    on `𝒫_d(8, 8)`. -/
theorem e2n_minus_3_normal_flat_elimination {d : ℕ} (hd : 4 ≤ d)
    (B : Vec (2 * d) → ZMod 2) (x₀ : Vec (2 * d)) (L : Vec d →ₗ[ZMod 2] Vec (2 * d))
    (hF : IsNormalFlat d B x₀ L)
    (S : Finset (Vec d))
    (w : Vec (2 * d) → ℝ) (hwP : InPolytope d 8 8 w)
    (hwS : HasSign (normalFlatFlip B x₀ L S) w) :
    (448 : ℝ) < ∑ z : Vec (2 * d), ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  let g := normalFlatFlip B x₀ L S
  by_cases hW0 : 8 ≤ |W g 0|
  · -- Case 1: `|W g 0| ≥ 8` ⇒ zero-sum bound gives `≥ 512 > 448`!
    have hz := zero_sum_deficit_ge g 8 (by norm_num) w hwP.1 hwP.2.1 hwS
    have hR : (8 : ℝ) ≤ (|W g 0| : ℝ) := by exact_mod_cast hW0
    nlinarith
  · push Not at hW0
    by_cases hMF : ∀ v : Vec d, v ≠ 0 → |W (flatInd S) v| ≤ 6
    · -- Case 2: `M_F ≤ 6` ⇒ Theorem 3 gives `∑ |w| ≤ (2^(2d) - 2^d) * 8 + (1 - 2^{-d}) * 6 * 8`!
      have h2d_ge16 : (16 : ℝ) ≤ (2 : ℝ) ^ d := by
        have : 2 ^ 4 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
        exact_mod_cast this
      have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      -- Check admissibility `|W (flatInd S) 0| + 6 ≤ 2^d` (since `|W g 0| = |W (flatInd S) 0| < 8`!)
      have hWg0_eq : W g 0 = W (flatInd S) 0 := by
        have h := W_normalFlatFlip hF S 0
        rw [normalFlat_W_zero hF, zero_dotProduct, sgn_zero, one_mul, map_zero, if_pos rfl] at h
        linarith
      have hMF_bd : |(W (flatInd S) 0 : ℝ)| + 6 ≤ (2 : ℝ) ^ d := by
        have h1 : |W (flatInd S) 0| ≤ 7 := by rw [← hWg0_eq]; omega
        have h1R : |(W (flatInd S) 0 : ℝ)| ≤ 7 := by rw [← Int.cast_abs]; exact_mod_cast h1
        linarith
      have hMF_spec : ∀ v : Vec d, v ≠ 0 → |(W (flatInd S) v : ℝ)| ≤ 6 := fun v hv => by
        rw [← Int.cast_abs]; exact_mod_cast hMF v hv
      have hl1 := universal_normal_flat_l1 B x₀ L hF S 6 (by norm_num) hMF_spec hMF_bd
        8 8 (by norm_num) (by norm_num) w hwP hwS
      have hl2 := l2_le_K_mul_l1 w 8 hwP.1
      have htot : ∑ z : Vec (2 * d), ((8 : ℝ) ^ 2 - (w z) ^ 2) =
          (2 : ℝ) ^ (2 * d) * 64 - ∑ z : Vec (2 * d), (w z) ^ 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat]
        norm_num
      have hinv_pos : 0 < 1 / (2 : ℝ) ^ d := by positivity
      rw [htot]
      nlinarith
    · -- Case 3: `∃ v₀ ≠ 0, |W (flatInd S) v₀| ≥ 8` (since even!) ⇒ coset sign match gives `G ≥ 8`!
      push Not at hMF
      rcases hMF with ⟨v₀, hv₀, hv₀_gt⟩
      have h2dvd_v : (2 : ℤ) ∣ W (flatInd S) v₀ := by
        have h1 : W (flatInd S) v₀ = W (fun x => flatInd S x + dotProduct v₀ x) 0 := by
          simp only [W, walsh, zero_dotProduct, sgn_zero, mul_one, sgn_add]
        rw [h1, W_zero_eq]
        exact dvd_sub (dvd_pow_self 2 (by omega)) (dvd_mul_right 2 _)
      have hv₀_ge8 : 8 ≤ |W (flatInd S) v₀| := by
        rcases h2dvd_v with ⟨t, ht⟩
        rw [ht, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)] at hv₀_gt ⊢
        omega
      -- Find `ω` in the coset `linAdjoint L ω = v₀` matching the sign of `W (flatInd S) v₀`!
      obtain ⟨ω, hω_L, hω_abs⟩ : ∃ ω : Vec (2 * d), linAdjoint L ω = v₀ ∧
          |W g ω| = (2 : ℤ) ^ d + |W (flatInd S) v₀| := by
        rcases normalFlat_coset_both_signs hF v₀ hv₀ with ⟨⟨ω₁, hL₁, hs₁⟩, ⟨ω₂, hL₂, hs₂⟩⟩
        by_cases hpos : 0 ≤ W (flatInd S) v₀
        · refine ⟨ω₁, hL₁, ?_⟩
          have hW := W_normalFlatFlip hF S ω₁
          rw [hL₁, if_neg hv₀, sub_zero] at hW
          have hmul : sgn (dotProduct ω₁ x₀) * W g ω₁ = (2 : ℤ) ^ d + W (flatInd S) v₀ := by
            rw [hW, mul_add, hs₁, ← mul_assoc, sgn_mul_self, one_mul]
          have h2d_nn : (0 : ℤ) ≤ (2 : ℤ) ^ d := by positivity
          calc |W g ω₁| = |sgn (dotProduct ω₁ x₀) * W g ω₁| := by rw [abs_mul, abs_sgn, one_mul]
            _ = (2 : ℤ) ^ d + W (flatInd S) v₀ := by rw [hmul, abs_of_nonneg (by linarith)]
            _ = (2 : ℤ) ^ d + |W (flatInd S) v₀| := by rw [abs_of_nonneg hpos]
        · push Not at hpos
          refine ⟨ω₂, hL₂, ?_⟩
          have hW := W_normalFlatFlip hF S ω₂
          rw [hL₂, if_neg hv₀, sub_zero] at hW
          have hmul : sgn (dotProduct ω₂ x₀) * W g ω₂ = -((2 : ℤ) ^ d - W (flatInd S) v₀) := by
            rw [hW, mul_add, hs₂, ← mul_assoc, sgn_mul_self, one_mul]; ring
          have h2d_nn : (0 : ℤ) ≤ (2 : ℤ) ^ d := by positivity
          calc |W g ω₂| = |sgn (dotProduct ω₂ x₀) * W g ω₂| := by rw [abs_mul, abs_sgn, one_mul]
            _ = (2 : ℤ) ^ d - W (flatInd S) v₀ := by rw [hmul, abs_neg, abs_of_nonneg (by linarith)]
            _ = (2 : ℤ) ^ d + |W (flatInd S) v₀| := by rw [abs_of_neg hpos]; ring
      have hω_ne : ω ≠ 0 := by
        intro h0; rw [h0, map_zero] at hω_L; exact hv₀ hω_L.symm
      set G : ℤ := |W (flatInd S) v₀|
      have hG_ge : |W g 0| ≤ G := by omega
      have hthm := signed_quadrant_l2 (by omega) g ω hω_ne G hω_abs hG_ge
        8 8 (by norm_num) (by norm_num) (by norm_num) w hwP hwS
      have hGR : (8 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hv₀_ge8
      norm_num at hthm ⊢
      linarith

end HypercubeUncertainty2
