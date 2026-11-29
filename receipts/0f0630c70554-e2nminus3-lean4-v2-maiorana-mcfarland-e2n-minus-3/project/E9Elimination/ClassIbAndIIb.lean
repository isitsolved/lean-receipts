import E9Elimination.E9Tools
import E9Elimination.SubcaseIbAndOdd

/-!
# Complete Real-Valued `d = 3` Sharp Parabola for Class `Ib` & Unconditional Real Elimination of Class `IIb`

Proves:
1. **`class_Ib_6var_dual`**: For EVERY Class `Ib` Boolean function `g : Vec 6 → ZMod 2`
   (`∀ ω, 8 ∣ (W g ω - 4)`, `|W g 0| = 4`, `∀ ω, |W g ω| ≤ 12`), across ALL mod-16 quadratic
   ranks `r ∈ {1, 2, 3}` (proving `r = 0` impossible!), there exists an explicit real dual
   function `H : Vec 6 → ℝ` satisfying:
     `∑ z, |sgnR (g z) - H z| = 28` and `∑_{ω ≠ 0} |walshR H ω| = 192`.
2. **`class_Ib_6var_l1_52_3`**: Consequently, EVERY Class `Ib` function on `𝔽₂⁶` satisfies
     `∑ z, |w z| ≤ 52 * K + 3 * Δ`
   for ALL `K, Δ ≥ 0` and ALL real `w ∈ 𝒫_3(K, Δ)` sign-compatible with `g`.
3. **`class_Ib_6var_exact_parabola`**: EVERY Class `Ib` function on `𝔽₂⁶` satisfies the
   EXACT real sharp Conjecture 1 parabola `∑ w² ≤ 56 K² + (7/8) Δ²` for ALL `K, Δ ≥ 0`
   (and deficit `≥ 576 > 448` at `K = Δ = 8`)!
4. **`class_IIb_6var_l1_54_3`** & **`e9_class_IIb_elimination`**: Via `single_flip_dual_transfer`
   on `H`, EVERY Class `IIb` odd-weight function on `𝔽₂⁶` satisfies `∑ |w| ≤ 54 * K + 3 * Δ`
   for ALL `K, Δ ≥ 0`, hence `∑ w² ≤ 3616 < 3648` (deficit `≥ 480 > 448`) for ALL real
   `w ∈ 𝒫_3(8, 8)`!
-/

open Finset BigOperators

namespace E9Elimination

/-- Normalized Class `Ib` explicit dual (`W g 0 = 4`): constructs `H : Vec 6 → ℝ` with
    `∑ |sgnR (g z) - H z| = 28` and `∑_{ω ≠ 0} |walshR H ω| = 192`. -/
lemma class_Ib_6var_dual_pos (g : Vec 6 → ZMod 2)
    (hmod8 : ∀ ω : Vec 6, (8 : ℤ) ∣ (W g ω - 4))
    (hW0 : W g 0 = 4)
    (hW : ∀ ω : Vec 6, |W g ω| ≤ 12) :
    ∃ H : Vec 6 → ℝ,
      (∑ z : Vec 6, |sgnR (g z) - H z| = 28) ∧
      (∑ ω ∈ Finset.univ.erase (0 : Vec 6), |walshR H ω| = 192) := by
  classical
  let Q : Vec 6 → ZMod 2 := fun ω => (((W g ω - 4) / 8 : ℤ) : ZMod 2)
  have hQ_quad : IsQuadratic Q := isQuadratic_div8_of_mod8_four (by omega) g hmod8
  have hQ0 : Q 0 = 0 := by simp [Q, hW0]
  let S12 : Finset (Vec 6) := Finset.univ.filter (fun ω => |W g ω| = 12)
  have h0_not_S12 : (0 : Vec 6) ∉ S12 := by simp [S12, hW0]
  have hW_decomp : ∀ ω : Vec 6,
      W g ω = 4 * sgn (Q ω) + if ω ∈ S12 then -16 * sgn (Q ω) else 0 := by
    intro ω
    have h8 := Int.mul_ediv_cancel' (hmod8 ω)
    set k := (W g ω - 4) / 8
    have hbd := abs_le.mp (hW ω)
    rcases zmod2_cases (Q ω) with hq | hq
    · have hk2 : (2 : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mp (by simpa [Q, k] using hq)
      rcases hk2 with ⟨t, ht⟩
      have hcases : W g ω = 4 ∨ W g ω = -12 := by omega
      rcases hcases with h4 | h12
      · have hn : ω ∉ S12 := by simp [S12, h4]
        rw [hq, sgn_zero, if_neg hn, h4]; ring
      · have hm : ω ∈ S12 := by simp [S12, h12]
        rw [hq, sgn_zero, if_pos hm, h12]; ring
    · have hk2 : (2 : ℤ) ∣ (k - 1) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
        rw [Int.cast_sub, Int.cast_one]
        change Q ω - 1 = 0
        rw [hq]; decide
      rcases hk2 with ⟨t, ht⟩
      have hcases : W g ω = -4 ∨ W g ω = 12 := by omega
      rcases hcases with h4 | h12
      · have hn : ω ∉ S12 := by simp [S12, h4]
        rw [hq, sgn_one, if_neg hn, h4]; ring
      · have hm : ω ∈ S12 := by simp [S12, h12]
        rw [hq, sgn_one, if_pos hm, h12]; ring
  -- Parseval forces `S12.card = 24`!
  have hS12_card : S12.card = 24 := by
    have hP := parseval_W g
    have hsq : ∀ ω : Vec 6, (W g ω) ^ 2 = 16 + if ω ∈ S12 then 128 else 0 := fun ω => by
      rw [hW_decomp ω]
      have h1 := sgn_sq (Q ω)
      split_ifs <;> nlinarith
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
      card_vec, nsmul_eq_mul] at hP
    norm_num at hP
    omega
  -- Exact inner product `∑ z, W Q z * sgn (g z) = ∑ ω, sgn (Q ω) * W g ω = -128`!
  have hSy : ∑ z : Vec 6, W Q z * sgn (g z) = -128 := by
    have hinner : ∑ z : Vec 6, W Q z * sgn (g z) = ∑ ω : Vec 6, sgn (Q ω) * W g ω := by
      change ∑ z : Vec 6, walsh (fun ω => sgn (Q ω)) z * sgn (g z) =
        ∑ ω : Vec 6, sgn (Q ω) * walsh (fun z => sgn (g z)) ω
      exact (walsh_inner _ _).symm
    rw [hinner]
    have hpt : ∀ ω : Vec 6, sgn (Q ω) * W g ω = 4 + if ω ∈ S12 then -16 else 0 := fun ω => by
      rw [hW_decomp ω]
      have h1 := sgn_mul_self (Q ω)
      split_ifs
      · linear_combination -12 * h1
      · linear_combination 4 * h1
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
      card_vec, hS12_card, nsmul_eq_mul]
    norm_num
  -- Define `R z := 4 * sgnR (g z) - (1 / 4) * (W Q z : ℝ)` and compute `walshR R ω`!
  let R : Vec 6 → ℝ := fun z => 4 * sgnR (g z) - (1 / 4 : ℝ) * (W Q z : ℝ)
  have hwalsh_R : ∀ ω : Vec 6,
      walshR R ω = if ω ∈ S12 then -64 * sgnR (Q ω) else 0 := by
    intro ω
    have hWQ_inv : walshR (fun z : Vec 6 => (W Q z : ℝ)) ω = 64 * sgnR (Q ω) := by
      have h1 : (fun z : Vec 6 => (W Q z : ℝ)) = walshR (fun t : Vec 6 => sgnR (Q t)) :=
        funext fun z => (walshR_sgn Q z).symm
      rw [h1, walshR_walshR]; norm_num
    rw [walshR_sub, walshR_smul, walshR_smul, walshR_sgn, hWQ_inv]
    have hdecR : (W g ω : ℝ) = 4 * sgnR (Q ω) + if ω ∈ S12 then -16 * sgnR (Q ω) else 0 := by
      have h := hW_decomp ω
      have hR : ((W g ω : ℤ) : ℝ) =
          ((4 * sgn (Q ω) + if ω ∈ S12 then -16 * sgn (Q ω) else 0 : ℤ) : ℝ) := by exact_mod_cast h
      by_cases hmem : ω ∈ S12
      · simp only [if_pos hmem] at hR ⊢; simpa [sgnR] using hR
      · simp only [if_neg hmem] at hR ⊢; simpa [sgnR] using hR
    rw [hdecR]
    split_ifs <;> ring
  have hR_l1_walsh : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), |walshR (fun z => (1 / 8 : ℝ) * R z) ω| = 192 := by
    have hpt : ∀ ω ∈ Finset.univ.erase (0 : Vec 6),
        |walshR (fun z => (1 / 8 : ℝ) * R z) ω| = if ω ∈ S12 then 8 else 0 := by
      intro ω _
      rw [walshR_smul, hwalsh_R ω]
      split_ifs
      · rw [abs_mul, abs_mul, abs_sgnR, mul_one]; norm_num
      · simp
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : (Finset.univ.erase (0 : Vec 6)).filter (fun ω => ω ∈ S12) = S12 := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h.2, fun h => ⟨fun h0 => h0_not_S12 (h0 ▸ h), h⟩⟩
    rw [hfilt, Finset.sum_const, hS12_card, nsmul_eq_mul]; norm_num
  -- Split by quadratic half-rank `r ∈ {0, 1, 2, 3}` of `Q`!
  rcases quadratic_spectral_full Q hQ_quad with ⟨r, hr_le, hWQ_val, hWQ_L1, _, _⟩
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr_cases with rfl | rfl | hr23
  · -- `r = 0`: impossible since `|-128| ≤ ∑ |W Q| = 64`!
    exfalso
    have habs : |∑ z : Vec 6, W Q z * sgn (g z)| ≤ ∑ z : Vec 6, |W Q z| := by
      calc |∑ z : Vec 6, W Q z * sgn (g z)|
          ≤ ∑ z : Vec 6, |W Q z * sgn (g z)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ z : Vec 6, |W Q z| := Finset.sum_congr rfl fun z _ => by rw [abs_mul, abs_sgn, mul_one]
    rw [hSy, hWQ_L1] at habs
    norm_num at habs
  · -- `r = 1`: `∑ |W Q| = 128 = -∑ W Q * sgn g`, forcing `W Q z * sgn (g z) = -32` on `F₄ = supp(W Q)`!
    have hpt_neg : ∀ z : Vec 6, W Q z * sgn (g z) = -|W Q z| := by
      have hle : ∀ z : Vec 6, -|W Q z| ≤ W Q z * sgn (g z) := fun z => by
        rcases zmod2_cases (g z) with hg | hg
        · rw [hg, sgn_zero, mul_one]; exact neg_abs_le _
        · rw [hg, sgn_one, mul_neg_one]; linarith [le_abs_self (W Q z)]
      have hdiff_nn : ∀ z : Vec 6, 0 ≤ W Q z * sgn (g z) + |W Q z| := fun z => by linarith [hle z]
      have hsum_zero : ∑ z : Vec 6, (W Q z * sgn (g z) + |W Q z|) = 0 := by
        rw [Finset.sum_add_distrib, hSy, hWQ_L1]; norm_num
      intro z
      have hz0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hdiff_nn y)).mp hsum_zero z (Finset.mem_univ z)
      linarith
    -- Define `H z := (1 / 8) * R z + 1 / 2`!
    let H : Vec 6 → ℝ := fun z => (1 / 8 : ℝ) * R z + 1 / 2
    refine ⟨H, ?_, ?_⟩
    · -- Compute `∑ |sgnR (g z) - H z| = 28`!
      have hWQ_eq : ∀ z : Vec 6, (W Q z : ℝ) = 0 ∨ (W Q z : ℝ) = -32 * sgnR (g z) := fun z => by
        rcases hWQ_val z with h0 | h32
        · left; exact_mod_cast h0
        · right
          have h1 : W Q z * sgn (g z) = -32 := by rw [hpt_neg z, h32]; norm_num
          have h2 : W Q z = -32 * sgn (g z) := by
            have hs := sgn_mul_self (g z); linear_combination sgn (g z) * h1 - W Q z * hs
          have hC : ((W Q z : ℤ) : ℝ) = ((-32 * sgn (g z) : ℤ) : ℝ) := by exact_mod_cast h2
          simpa [sgnR] using hC
      have hpt_abs : ∀ z : Vec 6,
          |sgnR (g z) - H z| = (1 / 2 : ℝ) * (1 - sgnR (g z)) - (1 / 32 : ℝ) * (W Q z : ℝ) := by
        intro z
        rcases hWQ_eq z with h0 | h32
        · simp only [H, R, h0, mul_zero, sub_zero]
          rcases zmod2_cases (g z) with hg | hg <;> simp [hg, sgnR_zero, sgnR_one] <;> norm_num
        · simp only [H, R, h32]
          rcases zmod2_cases (g z) with hg | hg <;> simp [hg, sgnR_zero, sgnR_one] <;> norm_num
      simp_rw [hpt_abs, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, mul_one]
      have hWg0 : ∑ z : Vec 6, sgnR (g z) = 4 := by
        rw [← walshR_zero, walshR_sgn, hW0]; norm_num
      have hsum_WQ : ∑ z : Vec 6, (W Q z : ℝ) = 64 := by
        have h1 : (∑ z : Vec 6, W Q z) = (2 : ℤ) ^ 6 * sgn (Q 0) := sum_W Q
        rw [hQ0, sgn_zero] at h1
        have hR : ((∑ z : Vec 6, W Q z : ℤ) : ℝ) = (((2 : ℤ) ^ 6 * 1 : ℤ) : ℝ) := by exact_mod_cast h1
        simpa using hR
      rw [hWg0, hsum_WQ]; norm_num
    · -- `walshR H ω = walshR ((1/8) * R) ω` for `ω ≠ 0`!
      have heq : ∀ ω ∈ Finset.univ.erase (0 : Vec 6),
          |walshR H ω| = |walshR (fun z => (1 / 8 : ℝ) * R z) ω| := by
        intro ω hω
        have hω0 : ω ≠ 0 := Finset.ne_of_mem_erase hω
        simp only [H, walshR_add, walshR_const, if_neg hω0, add_zero]
      rw [Finset.sum_congr rfl heq, hR_l1_walsh]
  · -- `r ∈ {2, 3}`: `|W Q z| ≤ 16`, so `|(1/8) * R z| ≤ 1` everywhere!
    have hWQ_16 : ∀ z : Vec 6, |(W Q z : ℝ)| ≤ 16 := fun z => by
      rcases hWQ_val z with h0 | hpow
      · simp [h0]
      · have hle : (2 : ℤ) ^ (6 - r) ≤ 16 := by rcases hr23 with rfl | rfl <;> norm_num
        have : |W Q z| ≤ 16 := by linarith
        exact_mod_cast this
    let H : Vec 6 → ℝ := fun z => (1 / 8 : ℝ) * R z
    have hH_bd : ∀ z : Vec 6, |H z| ≤ 1 := fun z => by
      simp only [H, R]
      have htri := abs_sub (4 * sgnR (g z)) ((1 / 4 : ℝ) * (W Q z : ℝ))
      have h1 : |4 * sgnR (g z)| = 4 := by rw [abs_mul, abs_sgnR]; norm_num
      have h2 : |(1 / 4 : ℝ) * (W Q z : ℝ)| ≤ 4 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]; linarith [hWQ_16 z]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      linarith
    refine ⟨H, ?_, hR_l1_walsh⟩
    have habs : ∀ z : Vec 6, |sgnR (g z) - H z| = 1 - sgnR (g z) * H z := fun z => by
      have hbd := abs_le.mp (hH_bd z)
      rcases zmod2_cases (g z) with hg | hg
      · rw [hg, sgnR_zero, one_mul, abs_of_nonneg (by linarith)]
      · rw [hg, sgnR_one]
        have : -1 - H z = -(1 + H z) := by ring
        rw [this, abs_neg, abs_of_nonneg (by linarith)]; ring
    simp_rw [habs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec,
      nsmul_eq_mul, mul_one]
    have hpl := sum_walshR_mul H (fun z => sgnR (g z))
    simp_rw [walshR_sgn] at hpl
    have hcomm : ∑ z : Vec 6, sgnR (g z) * H z = ∑ z : Vec 6, H z * sgnR (g z) :=
      Finset.sum_congr rfl fun z _ => mul_comm _ _
    have hsum_wH : ∑ ω : Vec 6, walshR H ω * (W g ω : ℝ) = 2304 := by
      have hpt : ∀ ω : Vec 6, walshR H ω * (W g ω : ℝ) = if ω ∈ S12 then 96 else 0 := fun ω => by
        simp only [H, walshR_smul, hwalsh_R ω]
        by_cases hmem : ω ∈ S12
        · rw [if_pos hmem, if_pos hmem]
          have hdec := hW_decomp ω
          rw [if_pos hmem] at hdec
          have hR : (W g ω : ℝ) = -12 * sgnR (Q ω) := by
            have : W g ω = -12 * sgn (Q ω) := by linarith
            have hC : ((W g ω : ℤ) : ℝ) = ((-12 * sgn (Q ω) : ℤ) : ℝ) := by exact_mod_cast this
            simpa [sgnR] using hC
          rw [hR]; have hsq := sgnR_mul_self (Q ω); linear_combination 96 * hsq
        · simp [if_neg hmem]
      rw [Finset.sum_congr rfl fun ω _ => hpt ω, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, hS12_card, nsmul_eq_mul]
      norm_num
    rw [hcomm]; norm_num at hpl ⊢; linarith

/-- Explicit dual for ANY Class `Ib` function (`|W g 0| = 4`, either sign!):
    `∑ |sgnR (g z) - H z| = 28` and `∑_{ω ≠ 0} |walshR H ω| = 192`. -/
theorem class_Ib_6var_dual (g : Vec 6 → ZMod 2)
    (hmod8 : ∀ ω : Vec 6, (8 : ℤ) ∣ (W g ω - 4))
    (hW0 : |W g 0| = 4)
    (hW : ∀ ω : Vec 6, |W g ω| ≤ 12) :
    ∃ H : Vec 6 → ℝ,
      (∑ z : Vec 6, |sgnR (g z) - H z| = 28) ∧
      (∑ ω ∈ Finset.univ.erase (0 : Vec 6), |walshR H ω| = 192) := by
  rcases eq_or_eq_neg_of_abs_eq hW0 with hpos | hneg
  · exact class_Ib_6var_dual_pos g hmod8 hpos hW
  · let g₁ : Vec 6 → ZMod 2 := fun z => g z + 1
    have hWg₁ : ∀ ω : Vec 6, W g₁ ω = -W g ω := fun ω => by simp [g₁, W_add_const, sgn_one]
    have hmod8₁ : ∀ ω : Vec 6, (8 : ℤ) ∣ (W g₁ ω - 4) := fun ω => by
      rcases hmod8 ω with ⟨t, ht⟩
      rw [hWg₁ ω]; exact ⟨-t - 1, by linarith⟩
    have hW0₁ : W g₁ 0 = 4 := by rw [hWg₁, hneg]; norm_num
    have hW₁ : ∀ ω : Vec 6, |W g₁ ω| ≤ 12 := fun ω => by rw [hWg₁, abs_neg]; exact hW ω
    rcases class_Ib_6var_dual_pos g₁ hmod8₁ hW0₁ hW₁ with ⟨H₁, hL1, hW1⟩
    refine ⟨fun z => -H₁ z, ?_, ?_⟩
    · rw [← hL1]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hs : sgnR (g₁ z) = -sgnR (g z) := by simp [g₁, sgnR_add, sgnR_one]
      rw [hs]
      have : -sgnR (g z) - H₁ z = -(sgnR (g z) - -H₁ z) := by ring
      rw [this, abs_neg]
    · rw [← hW1]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have : walshR (fun z => -H₁ z) ω = -walshR H₁ ω := by
        simp only [walshR, neg_mul, Finset.sum_neg_distrib]
      rw [this, abs_neg]

/-- **Class `Ib` Real `L¹` Bound (`d = 3`)**: EVERY Class `Ib` function on `𝔽₂⁶` satisfies
    `∑ |w| ≤ 52 * K + 3 * Δ` for ALL `K, Δ ≥ 0` and ALL real `w ∈ 𝒫_3(K, Δ)`! -/
theorem class_Ib_6var_l1_52_3 (g : Vec 6 → ZMod 2)
    (hmod8 : ∀ ω : Vec 6, (8 : ℤ) ∣ (W g ω - 4))
    (hW0 : |W g 0| = 4)
    (hW : ∀ ω : Vec 6, |W g ω| ≤ 12)
    (K Δ : ℝ) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ)
    (w : Vec 6 → ℝ) (hwP : InPolytope 3 K Δ w) (hwS : HasSign g w) :
    ∑ z : Vec 6, |w z| ≤ 52 * K + 3 * Δ := by
  rcases class_Ib_6var_dual g hmod8 hW0 hW with ⟨H, hL1, hW1⟩
  have hdual := dual_l1_bound (fun z => sgnR (g z)) H w K ((2 : ℝ) ^ 3 * K + Δ) hK (by positivity)
    hwP.1 hwP.2.1 hwP.2.2
  have hl1 : ∑ z : Vec 6, sgnR (g z) * w z = ∑ z : Vec 6, |w z| :=
    Finset.sum_congr rfl fun z _ => (abs_eq_sgnR_mul_of_hasSign hwS z).symm
  rw [hl1, hL1, hW1] at hdual
  norm_num at hdual
  linarith

/-- **Class `Ib` Exact Real Sharp Parabola (`d = 3`, ALL `Δ ≥ 0`)**:
    For EVERY Class `Ib` Boolean function `g : Vec 6 → ZMod 2`, EVERY `K, Δ ≥ 0`, and EVERY
    real `w ∈ 𝒫_3(K, Δ)` sign-compatible with `g`:
      `∑ z, (w z)² ≤ 56 * K² + (7 / 8) * Δ²`. -/
theorem class_Ib_6var_exact_parabola (g : Vec 6 → ZMod 2)
    (hmod8 : ∀ ω : Vec 6, (8 : ℤ) ∣ (W g ω - 4))
    (hW0 : |W g 0| = 4)
    (hW : ∀ ω : Vec 6, |W g ω| ≤ 12)
    (K Δ : ℝ) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ)
    (w : Vec 6 → ℝ) (hwP : InPolytope 3 K Δ w) (hwS : HasSign g w) :
    ∑ z : Vec 6, (w z) ^ 2 ≤ 56 * K ^ 2 + (7 / 8 : ℝ) * Δ ^ 2 :=
  sharp_parabola_from_l1_52_3 K Δ hK w hwP.1
    (class_Ib_6var_l1_52_3 g hmod8 hW0 hW K Δ hK hΔ w hwP hwS)

/-- **Class `IIb` Real `L¹` Bound (`d = 3`)**: EVERY Class `IIb` odd-weight function on `𝔽₂⁶`
    satisfies `∑ |w| ≤ 54 * K + 3 * Δ` for ALL `K, Δ ≥ 0` and ALL real `w ∈ 𝒫_3(K, Δ)`! -/
theorem class_IIb_6var_l1_54_3 (g : Vec 6 → ZMod 2) (x₀ : Vec 6)
    (hmod8 : ∀ ω : Vec 6, (8 : ℤ) ∣ (W (fun z => g z + if z = x₀ then 1 else 0) ω - 4))
    (hW0 : |W (fun z => g z + if z = x₀ then 1 else 0) 0| = 4)
    (hW : ∀ ω : Vec 6, |W (fun z => g z + if z = x₀ then 1 else 0) ω| ≤ 12)
    (K Δ : ℝ) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ)
    (w : Vec 6 → ℝ) (hwP : InPolytope 3 K Δ w) (hwS : HasSign g w) :
    ∑ z : Vec 6, |w z| ≤ 54 * K + 3 * Δ := by
  let g' : Vec 6 → ZMod 2 := fun z => g z + if z = x₀ then 1 else 0
  rcases class_Ib_6var_dual g' hmod8 hW0 hW with ⟨H, hL1, hW1⟩
  have htrans := single_flip_dual_transfer g x₀ H
  have hdual := dual_l1_bound (fun z => sgnR (g z)) H w K ((2 : ℝ) ^ 3 * K + Δ) hK (by positivity)
    hwP.1 hwP.2.1 hwP.2.2
  have hl1 : ∑ z : Vec 6, sgnR (g z) * w z = ∑ z : Vec 6, |w z| :=
    Finset.sum_congr rfl fun z _ => (abs_eq_sgnR_mul_of_hasSign hwS z).symm
  rw [hl1, hW1] at hdual
  have hL1_g : ∑ z : Vec 6, |sgnR (g z) - H z| ≤ 30 := by linarith
  have hmul : K * ∑ z : Vec 6, |sgnR (g z) - H z| ≤ K * 30 := mul_le_mul_of_nonneg_left hL1_g hK
  norm_num at hdual
  linarith

/-- **Unconditional Real `E₉` Elimination for Class `IIb` (`d = 3`)**:
    For EVERY Class `IIb` function `g : Vec 6 → ZMod 2` and EVERY real `w ∈ 𝒫_3(8, 8)`
    sign-compatible with `g`: `448 < ∑ (8² - w²)` (in fact deficit `≥ 480`)! -/
theorem e9_class_IIb_elimination (g : Vec 6 → ZMod 2) (x₀ : Vec 6)
    (hmod8 : ∀ ω : Vec 6, (8 : ℤ) ∣ (W (fun z => g z + if z = x₀ then 1 else 0) ω - 4))
    (hW0 : |W (fun z => g z + if z = x₀ then 1 else 0) 0| = 4)
    (hW : ∀ ω : Vec 6, |W (fun z => g z + if z = x₀ then 1 else 0) ω| ≤ 12)
    (w : Vec 6 → ℝ) (hwP : InPolytope 3 8 8 w) (hwS : HasSign g w) :
    448 < ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  have hl1 := class_IIb_6var_l1_54_3 g x₀ hmod8 hW0 hW 8 8 (by norm_num) (by norm_num) w hwP hwS
  exact zero_mean_l2_from_l1_e9 w hwP.1 hwP.2.1 (by linarith)

end E9Elimination
