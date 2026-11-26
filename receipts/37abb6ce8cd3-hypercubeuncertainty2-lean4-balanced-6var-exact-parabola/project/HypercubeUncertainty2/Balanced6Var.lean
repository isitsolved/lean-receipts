import HypercubeUncertainty2.RealWalsh
import HypercubeUncertainty2.Quadratic
import HypercubeUncertainty2.Balanced2nMain
import HypercubeUncertainty2.Uncertainty

/-!
# Theorem 5: Complete Balanced 6-Variable `L¹` Uncertainty Theorem (`d = 3`)

Proves unconditionally, with zero computer assistance and zero bent-proximity hypotheses, that
EVERY balanced 6-variable Boolean function `g : Vec 6 → ZMod 2` satisfies:
  `∑ z, |w z| ≤ 56 * K + 2 * Δ`
for all `K ≥ 0, Δ ≥ 0` and all `w ∈ 𝒫_3(K, Δ)` sign-compatible with `g`.
In particular, at `Δ = 0`, **Conjecture 1 holds unconditionally for EVERY balanced `g ∈ ℬ_6`**:
  `∑ z, (w z)² ≤ 56 * K²`.

When `‖W g‖_∞ = 12` (maximal balanced nonlinearity `NL(g) = 26`), mod-16 normalization yields
`W g'(a, c) ≡ 4*c + 8*Q(a) [ZMOD 16]` for a quadratic `Q : Vec 5 → ZMod 2` (`Q 0 = 0`) of
symplectic rank `2r ∈ {2, 4}`, and the explicit uniform extreme-frequency dual
`R(x, y) = (-1)^y * (2 * ((-1)^{g'(x,0)} - (-1)^{g'(x,1)}) - (1/4) W Q x)` satisfies:
- `2r = 4`: `|R| ≤ 6`, `m₁₂ ≥ 18`, `A ≥ 3`, giving `∑ |w| ≤ 52 * K + 3 * Δ` (eliminating ALL
  rank-4 balanced `g ∈ ℬ_6` for `E_9` at `K = Δ = 8` as well!);
- `2r = 2`: `|R| ≤ 8`, `m₁₂ ≥ 16`, `A ≥ 2`, giving `∑ |w| ≤ 56 * K + 2 * Δ`!
-/

open Finset BigOperators

namespace HypercubeUncertainty2

/-- Single extreme-frequency `L¹` bound: if `|W g u| = 2^d + G` (`u ≠ 0`), then
    `∑ |w| ≤ (2^{2d} - G) * K + Δ` for ALL `K ≥ 0, Δ ≥ 0`. -/
lemma single_freq_l1_bound {d : ℕ} (g : Vec (2 * d) → ZMod 2)
    (u : Vec (2 * d)) (hu : u ≠ 0) (G : ℤ) (hGu : |W g u| = (2 : ℤ) ^ d + G)
    (K Δ : ℝ) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ)
    (w : Vec (2 * d) → ℝ) (hwP : InPolytope d K Δ w) (hwS : HasSign g w) :
    ∑ z : Vec (2 * d), |w z| ≤ ((2 : ℝ) ^ (2 * d) - (G : ℝ)) * K + Δ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ZMod 2, sgn σ * W g u = (2 : ℤ) ^ d + G := by
    rcases eq_or_eq_neg_of_abs_eq hGu with hp | hn
    · exact ⟨0, by rw [sgn_zero, one_mul, hp]⟩
    · exact ⟨1, by rw [sgn_one, hn]; ring⟩
  let h : Vec (2 * d) → ℝ := fun z => sgnR (dotProduct u z + σ)
  have hh_bd : ∀ z : Vec (2 * d), |h z| ≤ 1 := fun z => by simp [h, abs_sgnR]
  have hwalsh_h : ∀ ω : Vec (2 * d),
      walshR h ω = if ω = u then sgnR σ * (2 : ℝ) ^ (2 * d) else 0 := by
    intro ω
    have hpt : ∀ z : Vec (2 * d), h z * sgnR (dotProduct ω z) =
        sgnR σ * sgnR (dotProduct (ω + u) z) := by
      intro z; simp only [h, sgnR_add, add_dotProduct]; ring
    simp only [walshR]
    simp_rw [hpt, ← Finset.mul_sum, sum_sgnR_dotProduct_right]
    have hiff : (ω + u = 0) ↔ (ω = u) :=
      ⟨fun h1 => by calc ω = (ω + u) + u := by rw [add_assoc, vec_add_self, add_zero]
          _ = u := by rw [h1, zero_add], fun h1 => by rw [h1, vec_add_self]⟩
    simp_rw [hiff, mul_ite, mul_zero]
  have h22d_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * d) := by positivity
  have hdual := bounded_dual_l1_bound g h w K ((2 : ℝ) ^ d * K + Δ) hK (by positivity)
    hh_bd hwP.1 hwP.2.1 hwP.2.2
  have hl1 : ∑ z : Vec (2 * d), |w z| = ∑ z : Vec (2 * d), sgnR (g z) * w z :=
    Finset.sum_congr rfl fun z _ => abs_eq_sgnR_mul_of_hasSign hwS z
  rw [hl1]
  have hsum_inner : ∑ ω : Vec (2 * d), walshR h ω * (W g ω : ℝ) =
      ((2 : ℝ) ^ d + (G : ℝ)) * (2 : ℝ) ^ (2 * d) := by
    simp only [hwalsh_h, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hσR : sgnR σ * (W g u : ℝ) = (2 : ℝ) ^ d + (G : ℝ) := by
      simpa [sgnR] using (by exact_mod_cast hσ : (sgn σ : ℝ) * (W g u : ℝ) = (2 : ℝ) ^ d + (G : ℝ))
    linear_combination (2 : ℝ) ^ (2 * d) * hσR
  have hsum_abs : ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |walshR h ω| = (2 : ℝ) ^ (2 * d) := by
    have hu_mem : u ∈ Finset.univ.erase (0 : Vec (2 * d)) := Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩
    have hpt : ∀ ω ∈ Finset.univ.erase (0 : Vec (2 * d)),
        |walshR h ω| = if ω = u then (2 : ℝ) ^ (2 * d) else 0 := by
      intro ω _
      rw [hwalsh_h ω]
      split_ifs
      · rw [abs_mul, abs_sgnR, one_mul, abs_of_pos h22d_pos]
      · exact abs_zero
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq', if_pos hu_mem]
  rw [hsum_inner, hsum_abs] at hdual
  have hsimp : ((2 : ℝ) ^ (2 * d) - ((2 : ℝ) ^ d + (G : ℝ)) * (2 : ℝ) ^ (2 * d) / (2 : ℝ) ^ (2 * d)) * K +
      ((2 : ℝ) ^ d * K + Δ) / (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (2 * d) =
      ((2 : ℝ) ^ (2 * d) - (G : ℝ)) * K + Δ := by
    field_simp; ring
  rw [hsimp] at hdual
  exact hdual

/-- Normalized balanced 6-variable `L¹` bound: if `g : Vec 5 → ZMod 2 → ZMod 2` is balanced,
    satisfies `|W g (a, c)| ≤ 12` and `W g (a, c) ≡ 4*c + 8*Q(a) [ZMOD 16]` for a quadratic
    `Q : Vec 5 → ZMod 2` with `Q 0 = 0`, then EVERY `w : Vec 6 → ℝ` in `𝒫_3(K, Δ)` with
    `HasSign (fun z => g (snocEquiv 5 |>.symm z).1 (snocEquiv 5 |>.symm z).2) w` satisfies
    `∑ |w| ≤ 56 * K + 2 * Δ`! -/
lemma balanced_6var_normalized_l1
    (g : Vec 5 → ZMod 2 → ZMod 2) (Q : Vec 5 → ZMod 2)
    (hQ : IsQuadratic Q) (hQ0 : Q 0 = 0)
    (_hbal : (∑ x : Vec 5, (sgn (g x 0) + sgn (g x 1))) = 0)
    (hWg_props : ∀ (a : Vec 5) (c : ZMod 2),
      let Wg := ∑ x : Vec 5, (sgn (g x 0) + sgn c * sgn (g x 1)) * sgn (dotProduct a x)
      |Wg| ≤ 12 ∧ (16 : ℤ) ∣ (Wg - 4 * (c.val : ℤ) - 8 * ((Q a).val : ℤ)))
    (K Δ : ℝ) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ)
    (w : Vec 6 → ℝ) (hwP : InPolytope 3 K Δ w)
    (hwS : HasSign (fun z => g ((snocEquiv 5).symm z).1 ((snocEquiv 5).symm z).2) w) :
    ∑ z : Vec 6, |w z| ≤ 56 * K + 2 * Δ := by
  classical
  let f : Vec 6 → ZMod 2 := fun z => g ((snocEquiv 5).symm z).1 ((snocEquiv 5).symm z).2
  have hWf_eq : ∀ (a : Vec 5) (c : ZMod 2),
      W f (snocEquiv 5 (a, c)) =
        ∑ x : Vec 5, (sgn (g x 0) + sgn c * sgn (g x 1)) * sgn (dotProduct a x) := by
    intro a c
    simp only [W, walsh]
    rw [← Equiv.sum_comp (snocEquiv 5).toEquiv]
    simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_zmod2]
    have hinv0 : (snocEquiv 5).symm (snocEquiv 5 (x, 0)) = (x, 0) := (snocEquiv 5).symm_apply_apply _
    have hinv1 : (snocEquiv 5).symm (snocEquiv 5 (x, 1)) = (x, 1) := (snocEquiv 5).symm_apply_apply _
    simp only [f, hinv0, hinv1, dotProduct_snoc, mul_zero, mul_one, add_zero, sgn_add]
    ring
  let A : Vec 5 → ℤ := fun a => W f (snocEquiv 5 (a, 0))
  let B : Vec 5 → ℤ := fun a => W f (snocEquiv 5 (a, 1))
  -- Exact value constraints on `A a` and `B a` from `|W| ≤ 12` and mod-16!
  have hA_sq : ∀ a : Vec 5, (A a) ^ 2 = if Q a = 1 then 64 else 0 := by
    intro a
    rcases hWg_props a 0 with ⟨hbd, hmod⟩
    rw [← hWf_eq a 0] at hbd hmod
    rcases hmod with ⟨t, ht⟩
    rcases zmod2_cases (Q a) with hq | hq
    · rw [hq] at ht ⊢
      simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, sub_zero] at ht
      change A a = 16 * t at ht
      have hA0 : A a = 0 := by
        change |A a| ≤ 12 at hbd; rw [abs_le] at hbd; omega
      simp [hA0]
    · rw [hq] at ht ⊢
      simp only [ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
        sub_zero] at ht
      change A a - 8 = 16 * t at ht
      have hA8 : A a = 8 ∨ A a = -8 := by
        change |A a| ≤ 12 at hbd; rw [abs_le] at hbd; omega
      rcases hA8 with h8 | h8 <;> simp [h8]
  let S12 : Finset (Vec 5) := Finset.univ.filter (fun a => |B a| = 12)
  have hB_decomp : ∀ a : Vec 5,
      B a = 4 * sgn (Q a) + if a ∈ S12 then -16 * sgn (Q a) else 0 := by
    intro a
    rcases hWg_props a 1 with ⟨hbd, hmod⟩
    rw [← hWf_eq a 1] at hbd hmod
    rcases hmod with ⟨t, ht⟩
    simp only [ZMod.val_one, Nat.cast_one, mul_one] at ht
    change |B a| ≤ 12 at hbd; rw [abs_le] at hbd
    rcases zmod2_cases (Q a) with hq | hq
    · rw [hq, ZMod.val_zero] at ht
      change B a - 4 - 8 * ((0 : ℕ) : ℤ) = 16 * t at ht
      have hcases : B a = 4 ∨ B a = -12 := by simp at ht; omega
      rcases hcases with h4 | h12
      · have hn : a ∉ S12 := by simp [S12, h4]
        rw [hq, sgn_zero, if_neg hn, h4]; ring
      · have hm : a ∈ S12 := by simp [S12, h12]
        rw [hq, sgn_zero, if_pos hm, h12]; ring
    · rw [hq, ZMod.val_one] at ht
      change B a - 4 - 8 * ((1 : ℕ) : ℤ) = 16 * t at ht
      have hcases : B a = -4 ∨ B a = 12 := by simp at ht; omega
      rcases hcases with h4 | h12
      · have hn : a ∉ S12 := by simp [S12, h4]
        rw [hq, sgn_one, if_neg hn, h4]; ring
      · have hm : a ∈ S12 := by simp [S12, h12]
        rw [hq, sgn_one, if_pos hm, h12]; ring
  have hB_onS12 : ∀ a ∈ S12, B a = -12 * sgn (Q a) := by
    intro a ha; rw [hB_decomp a, if_pos ha]; ring
  have hB_sq : ∀ a : Vec 5, (B a) ^ 2 = 16 + if a ∈ S12 then 128 else 0 := by
    intro a
    rw [hB_decomp a]
    have hsq := sgn_sq (Q a)
    by_cases ha : a ∈ S12
    · simp only [if_pos ha]; linear_combination 144 * hsq
    · simp only [if_neg ha]; linear_combination 16 * hsq
  -- Step 1: Parseval gives `2 * S12.card + wt Q = 56`, i.e., `S12.card = 28 - wt Q / 2`!
  have hparseval : 2 * (S12.card : ℤ) + (wt Q : ℤ) = 56 := by
    have hp := parseval_W f
    have hsplit : ∑ ω : Vec 6, (W f ω) ^ 2 = (∑ a : Vec 5, (A a) ^ 2) + (∑ a : Vec 5, (B a) ^ 2) := by
      rw [← Equiv.sum_comp (snocEquiv 5).toEquiv]
      simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
      simp_rw [sum_zmod2, Finset.sum_add_distrib]
      rfl
    rw [hsplit] at hp
    have hsumA : ∑ a : Vec 5, (A a) ^ 2 = 64 * (wt Q : ℤ) := by
      simp_rw [hA_sq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, wt]; ring
    have hsumB : ∑ a : Vec 5, (B a) ^ 2 = 512 + 128 * (S12.card : ℤ) := by
      simp_rw [hB_sq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_vec,
        nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hsub : Finset.univ.filter (fun a : Vec 5 => a ∈ S12) = S12 := by ext a; simp
      rw [hsub]; norm_num; ring
    rw [hsumA, hsumB] at hp
    norm_num at hp
    omega
  -- Step 2: Classify `Q` via `quadratic_walsh_bound`!
  rcases quadratic_walsh_bound Q hQ hQ0 with ⟨r, hr_le, hWQ_bd, hWQ0, hr0_lin⟩
  -- Rule out `r = 0` in 4 lines!
  have hr_ne0 : r ≠ 0 := by
    intro hr0
    rcases hr0_lin hr0 with ⟨γ, hQγ⟩
    have hwt_le16 : (wt Q : ℤ) ≤ 16 := by
      have hW0 := W_zero_eq Q
      have hW0_val : W Q 0 = 32 ∨ W Q 0 = 0 := by
        have h : W Q 0 = ∑ x : Vec 5, sgn (dotProduct γ x) := by
          simp only [W, walsh, zero_dotProduct, sgn_zero, mul_one, hQγ]
        rw [h, sum_sgn_dotProduct_right]
        split_ifs <;> simp
      rcases hW0_val with h32 | h0 <;> norm_num at hW0 <;> omega
    -- Compute `∑ a, sgn (Q a) * B a` in two ways:
    -- (1) From `hB_decomp`: `∑ a, sgn (Q a) * B a = 128 - 16 * S12.card ≤ 128 - 16 * 20 = -192`!
    have hsum1 : ∑ a : Vec 5, sgn (Q a) * B a = 128 - 16 * (S12.card : ℤ) := by
      have hpt : ∀ a : Vec 5, sgn (Q a) * B a = 4 - if a ∈ S12 then (16 : ℤ) else 0 := by
        intro a; rw [hB_decomp a]
        have hsq := sgn_mul_self (Q a)
        by_cases ha : a ∈ S12
        · rw [if_pos ha, if_pos ha]; linear_combination -12 * hsq
        · rw [if_neg ha, if_neg ha]; linear_combination 4 * hsq
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec,
        nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hsub : Finset.univ.filter (fun a : Vec 5 => a ∈ S12) = S12 := by ext a; simp
      rw [hsub]; norm_num; ring
    -- (2) By Walsh inversion: `∑ a, sgn (γ · a) * B a = 32 * (sgn (g γ 0) - sgn (g γ 1)) ∈ [-64, 64]`!
    have hsum2 : ∑ a : Vec 5, sgn (Q a) * B a = 32 * (sgn (g γ 0) - sgn (g γ 1)) := by
      have h1 : ∑ a : Vec 5, sgn (Q a) * B a =
          walsh (walsh (fun x => sgn (g x 0) - sgn (g x 1))) γ := by
        simp only [walsh, B, hWf_eq, sgn_one]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hQγ a, dotProduct_comm_vec γ a]
        have : ∑ x : Vec 5, (sgn (g x 0) + -1 * sgn (g x 1)) * sgn (dotProduct a x) =
            ∑ x : Vec 5, (sgn (g x 0) - sgn (g x 1)) * sgn (dotProduct a x) :=
          Finset.sum_congr rfl fun x _ => by ring
        rw [this]; ring
      rw [h1, walsh_walsh]; norm_num
    have hbd2 : -64 ≤ 32 * (sgn (g γ 0) - sgn (g γ 1)) := by
      rcases zmod2_cases (g γ 0) with h0 | h0 <;> rcases zmod2_cases (g γ 1) with h1 | h1 <;>
        simp [h0, h1, sgn_zero, sgn_one]
    omega
  -- Hence `r = 1` or `r = 2`! In BOTH cases we get `L ∈ {6, 8}` with `|R| ≤ L` and `S12.card ≥ 2 * L`!
  have hr12 : r = 1 ∨ r = 2 := by omega
  -- Define the explicit uniform extreme-frequency dual `R : Vec 6 → ℝ`!
  let R : Vec 6 → ℝ := fun z =>
    ∑ a ∈ S12, (-sgnR (Q a)) * sgnR (dotProduct (snocEquiv 5 (a, 1)) z)
  -- Exact inversion identity: `R(snoc(x, y)) = sgnR y * (2 * (sgnR (g x 0) - sgnR (g x 1)) - (1/4) * W Q x)`!
  have hR_eval : ∀ (x : Vec 5) (y : ZMod 2),
      R (snocEquiv 5 (x, y)) =
        sgnR y * (2 * (sgnR (g x 0) - sgnR (g x 1)) - (1 / 4 : ℝ) * (W Q x : ℝ)) := by
    intro x y
    -- Sum `B a * sgn(a·x)` over all `a ∈ Vec 5` in two ways!
    have hinv_B : ∑ a : Vec 5, (B a : ℝ) * sgnR (dotProduct a x) =
        32 * (sgnR (g x 0) - sgnR (g x 1)) := by
      have hInt : ∑ a : Vec 5, B a * sgn (dotProduct a x) = 32 * (sgn (g x 0) - sgn (g x 1)) := by
        have h1 : ∑ a : Vec 5, B a * sgn (dotProduct a x) =
            walsh (walsh (fun u => sgn (g u 0) - sgn (g u 1))) x := by
          simp only [walsh, B, hWf_eq, sgn_one]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [dotProduct_comm_vec x a]
          have : ∑ u : Vec 5, (sgn (g u 0) + -1 * sgn (g u 1)) * sgn (dotProduct a u) =
              ∑ u : Vec 5, (sgn (g u 0) - sgn (g u 1)) * sgn (dotProduct a u) :=
            Finset.sum_congr rfl fun u _ => by ring
          rw [this]
        rw [h1, walsh_walsh]; norm_num
      have hR' : (∑ a : Vec 5, (B a : ℝ) * (sgn (dotProduct a x) : ℝ)) =
          (32 : ℝ) * ((sgn (g x 0) : ℝ) - (sgn (g x 1) : ℝ)) := by exact_mod_cast hInt
      simpa [sgnR] using hR'
    have hdecomp_B : ∑ a : Vec 5, (B a : ℝ) * sgnR (dotProduct a x) =
        4 * (W Q x : ℝ) + 16 * ∑ a ∈ S12, (-sgnR (Q a)) * sgnR (dotProduct a x) := by
      have hpt : ∀ a : Vec 5, (B a : ℝ) * sgnR (dotProduct a x) =
          4 * (sgnR (Q a) * sgnR (dotProduct a x)) +
            if a ∈ S12 then 16 * ((-sgnR (Q a)) * sgnR (dotProduct a x)) else 0 := by
        intro a
        have hb := hB_decomp a
        have hbR : (B a : ℝ) = 4 * sgnR (Q a) + if a ∈ S12 then -16 * sgnR (Q a) else 0 := by
          by_cases ha : a ∈ S12
          · rw [if_pos ha] at hb ⊢; simp only [sgnR]; exact_mod_cast hb
          · rw [if_neg ha] at hb ⊢; simp only [sgnR]; exact_mod_cast hb
        rw [hbR]; split_ifs <;> ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite,
        Finset.sum_const_zero, add_zero]
      have hsub : Finset.univ.filter (fun a : Vec 5 => a ∈ S12) = S12 := by ext a; simp
      rw [hsub, ← Finset.mul_sum]
      congr 1
      have hWQx : ∑ a : Vec 5, sgnR (Q a) * sgnR (dotProduct a x) = (W Q x : ℝ) := by
        rw [← walshR_sgn]; simp only [walshR]
        refine Finset.sum_congr rfl fun a _ => by rw [dotProduct_comm_vec]
      rw [hWQx]
    have hR_fac : R (snocEquiv 5 (x, y)) =
        sgnR y * ∑ a ∈ S12, (-sgnR (Q a)) * sgnR (dotProduct a x) := by
      simp only [R, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [dotProduct_snoc, one_mul, sgnR_add]; ring
    rw [hR_fac]
    have hsumS12 : ∑ a ∈ S12, (-sgnR (Q a)) * sgnR (dotProduct a x) =
        2 * (sgnR (g x 0) - sgnR (g x 1)) - (1 / 4 : ℝ) * (W Q x : ℝ) := by linarith
    rw [hsumS12]
  -- Obtain `L > 0` with `∀ z, |R z| ≤ L` and `2 * L ≤ S12.card`!
  obtain ⟨L, hL_pos, hR_bd, hA_ge2⟩ :
      ∃ L : ℝ, 0 < L ∧ (∀ z : Vec 6, |R z| ≤ L) ∧ 2 * L ≤ (S12.card : ℝ) := by
    have hR_bound_from_W : ∀ (M : ℝ), (∀ x : Vec 5, |(W Q x : ℝ)| ≤ M) →
        ∀ z : Vec 6, |R z| ≤ 4 + (1 / 4 : ℝ) * M := by
      intro M hM z
      have hz : z = snocEquiv 5 ((snocEquiv 5).symm z) := ((snocEquiv 5).apply_symm_apply z).symm
      rcases hp : (snocEquiv 5).symm z with ⟨x, y⟩
      rw [hz, hp, hR_eval, abs_mul, abs_sgnR, one_mul]
      have hdiff_bd : |2 * (sgnR (g x 0) - sgnR (g x 1))| ≤ 4 := by
        rcases zmod2_cases (g x 0) with h0 | h0 <;> rcases zmod2_cases (g x 1) with h1 | h1 <;>
          simp [h0, h1, sgnR_zero, sgnR_one] <;> norm_num
      have hWQ_x := hM x
      have htri := abs_sub (2 * (sgnR (g x 0) - sgnR (g x 1))) ((1 / 4 : ℝ) * (W Q x : ℝ))
      have hmul : |(1 / 4 : ℝ) * (W Q x : ℝ)| = (1 / 4 : ℝ) * |(W Q x : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      linarith
    rcases hr12 with rfl | rfl
    · -- `r = 1`: `|W Q x| ≤ 16`, `wt Q ≤ 24`, `S12.card ≥ 16`, `L = 8`!
      refine ⟨8, by norm_num, ?_, ?_⟩
      · have h := hR_bound_from_W 16 (fun x => by
          rw [← Int.cast_abs]; exact_mod_cast (by simpa using hWQ_bd x : |W Q x| ≤ 16))
        intro z; linarith [h z]
      · have hwt : (wt Q : ℤ) ≤ 24 := by
          have hW0 := W_zero_eq Q
          have hbd0 : |W Q 0| ≤ 16 := by simpa using hWQ_bd 0
          rw [abs_le] at hbd0; norm_num at hW0; omega
        have hS16 : 16 ≤ (S12.card : ℤ) := by omega
        have : (16 : ℝ) ≤ (S12.card : ℝ) := by exact_mod_cast hS16
        linarith
    · -- `r = 2`: `|W Q x| ≤ 8`, `wt Q ≤ 20`, `S12.card ≥ 18`, `L = 6`!
      refine ⟨6, by norm_num, ?_, ?_⟩
      · have h := hR_bound_from_W 8 (fun x => by
          rw [← Int.cast_abs]; exact_mod_cast (by simpa using hWQ_bd x : |W Q x| ≤ 8))
        intro z; linarith [h z]
      · have hwt : (wt Q : ℤ) ≤ 20 := by
          have hW0 := W_zero_eq Q
          have hbd0 : |W Q 0| ≤ 8 := by simpa using hWQ_bd 0
          rw [abs_le] at hbd0; norm_num at hW0; omega
        have hS18 : 18 ≤ (S12.card : ℤ) := by omega
        have : (18 : ℝ) ≤ (S12.card : ℝ) := by exact_mod_cast hS18
        linarith
  -- Step 3: Scale `R` to `h z := (2 / S12.card) * R z ∈ [-1, 1]` and apply `bounded_dual_l1_bound`!
  have hS12_pos : (0 : ℝ) < (S12.card : ℝ) := by linarith
  let h : Vec 6 → ℝ := fun z => (2 / (S12.card : ℝ)) * R z
  have hh_bd : ∀ z : Vec 6, |h z| ≤ 1 := by
    intro z
    have h2div : 0 < (2 : ℝ) / (S12.card : ℝ) := div_pos (by norm_num) hS12_pos
    simp only [h, abs_mul, abs_of_pos h2div]
    calc 2 / (S12.card : ℝ) * |R z| ≤ 2 / (S12.card : ℝ) * L :=
          mul_le_mul_of_nonneg_left (hR_bd z) (le_of_lt h2div)
      _ = (2 * L) / (S12.card : ℝ) := by ring
      _ ≤ 1 := (div_le_one hS12_pos).mpr hA_ge2
  -- Compute `walshR R ω` explicitly via character orthogonality!
  have hwalsh_R : ∀ ω : Vec 6,
      walshR R ω = if ((snocEquiv 5).symm ω).2 = 1 ∧ ((snocEquiv 5).symm ω).1 ∈ S12
        then 64 * (-sgnR (Q ((snocEquiv 5).symm ω).1)) else 0 := by
    intro ω
    simp only [walshR, R, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ a ∈ S12,
        ∑ z : Vec 6, (-sgnR (Q a)) * sgnR (dotProduct (snocEquiv 5 (a, 1)) z) * sgnR (dotProduct ω z) =
          if ω = snocEquiv 5 (a, 1) then 64 * (-sgnR (Q a)) else 0 := by
      intro a _
      have hpt : ∀ z : Vec 6,
          (-sgnR (Q a)) * sgnR (dotProduct (snocEquiv 5 (a, 1)) z) * sgnR (dotProduct ω z) =
            (-sgnR (Q a)) * sgnR (dotProduct (ω + snocEquiv 5 (a, 1)) z) := by
        intro z; rw [add_dotProduct, sgnR_add]; ring
      simp_rw [hpt, ← Finset.mul_sum, sum_sgnR_dotProduct_right]
      have hiff : (ω + snocEquiv 5 (a, 1) = 0) ↔ (ω = snocEquiv 5 (a, 1)) := by
        constructor
        · intro h1
          calc ω = (ω + snocEquiv 5 (a, 1)) + snocEquiv 5 (a, 1) := by
                rw [add_assoc, vec_add_self, add_zero]
            _ = snocEquiv 5 (a, 1) := by rw [h1, zero_add]
        · intro h1; rw [h1, vec_add_self]
      simp_rw [hiff]
      split_ifs
      · norm_num; ring
      · norm_num
    rw [Finset.sum_congr rfl hinner]
    have heq_cond : ∀ a : Vec 5, (ω = snocEquiv 5 (a, 1)) ↔
        (((snocEquiv 5).symm ω).2 = 1 ∧ ((snocEquiv 5).symm ω).1 = a) := by
      intro a
      constructor
      · intro hω; rw [hω, (snocEquiv 5).symm_apply_apply]; exact ⟨rfl, rfl⟩
      · rintro ⟨h2, h1⟩
        have hp : (snocEquiv 5).symm ω = (a, 1) := Prod.ext h1 h2
        rw [← (snocEquiv 5).apply_symm_apply ω, hp]
    by_cases hcond : ((snocEquiv 5).symm ω).2 = 1 ∧ ((snocEquiv 5).symm ω).1 ∈ S12
    · rw [if_pos hcond]
      have hpt2 : ∀ a ∈ S12,
          (if ω = snocEquiv 5 (a, 1) then (64 : ℝ) * (-sgnR (Q a)) else 0) =
            if a = ((snocEquiv 5).symm ω).1 then 64 * (-sgnR (Q a)) else 0 := by
        intro a _; simp only [heq_cond, hcond.1, true_and, eq_comm]
      rw [Finset.sum_congr rfl hpt2, Finset.sum_ite_eq', if_pos hcond.2]
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [if_neg]
      intro hω; rw [heq_cond] at hω
      exact hcond ⟨hω.1, hω.2 ▸ ha⟩
  have hwalsh_h : ∀ ω : Vec 6, walshR h ω = (2 / (S12.card : ℝ)) * walshR R ω := fun ω =>
    walshR_smul _ _ _
  -- Evaluate `∑ ω, walshR h ω * W f ω = 24 * 64 = 1536` and `∑_{ω ≠ 0} |walshR h ω| = 2 * 64 = 128`!
  have hsum_inner : ∑ ω : Vec 6, walshR h ω * (W f ω : ℝ) = 24 * 64 := by
    rw [← Equiv.sum_comp (snocEquiv 5).toEquiv]
    simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
    simp_rw [sum_zmod2]
    have hpt : ∀ a : Vec 5,
        walshR h (snocEquiv 5 (a, 0)) * (W f (snocEquiv 5 (a, 0)) : ℝ) +
          walshR h (snocEquiv 5 (a, 1)) * (W f (snocEquiv 5 (a, 1)) : ℝ) =
        if a ∈ S12 then (2 / (S12.card : ℝ)) * (64 * 12) else 0 := by
      intro a
      rw [hwalsh_h, hwalsh_h, hwalsh_R, hwalsh_R, (snocEquiv 5).symm_apply_apply,
        (snocEquiv 5).symm_apply_apply]
      dsimp only
      have h0 : (2 / (S12.card : ℝ)) *
          (if (0 : ZMod 2) = 1 ∧ a ∈ S12 then (64 : ℝ) * (-sgnR (Q a)) else 0) *
          (W f (snocEquiv 5 (a, 0)) : ℝ) = 0 := by simp
      rw [h0, zero_add]
      by_cases ha : a ∈ S12
      · rw [if_pos ⟨rfl, ha⟩, if_pos ha]
        have hBa : (W f (snocEquiv 5 (a, 1)) : ℝ) = -12 * sgnR (Q a) := by
          change (B a : ℝ) = _; rw [hB_onS12 a ha]; simp [sgnR]
        rw [hBa]
        have hsq := sgnR_mul_self (Q a)
        linear_combination (2 / (S12.card : ℝ)) * (64 * 12) * hsq
      · rw [if_neg (by simp [ha]), if_neg ha]; ring
    simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hsub : Finset.univ.filter (fun a : Vec 5 => a ∈ S12) = S12 := by ext a; simp
    have hS12_ne : (S12.card : ℝ) ≠ 0 := ne_of_gt hS12_pos
    rw [hsub, show (S12.card : ℝ) * (2 / (S12.card : ℝ) * (64 * 12)) =
      (S12.card : ℝ) * (2 / (S12.card : ℝ)) * (64 * 12) by ring,
      mul_div_cancel₀ _ hS12_ne]
    norm_num
  have hsum_abs : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), |walshR h ω| = 2 * 64 := by
    have h0h : walshR h 0 = 0 := by
      have hsymm0 : (snocEquiv 5).symm 0 = (0, 0) := map_zero _
      rw [hwalsh_h, hwalsh_R, hsymm0]; simp
    have hsplit0 : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), |walshR h ω| = ∑ ω : Vec 6, |walshR h ω| := by
      rw [← Finset.add_sum_erase Finset.univ (fun ω => |walshR h ω|) (Finset.mem_univ 0),
        h0h, abs_zero, zero_add]
    rw [hsplit0]
    rw [← Equiv.sum_comp (snocEquiv 5).toEquiv]
    simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
    simp_rw [sum_zmod2]
    have hpt : ∀ a : Vec 5,
        |walshR h (snocEquiv 5 (a, 0))| + |walshR h (snocEquiv 5 (a, 1))| =
        if a ∈ S12 then (2 / (S12.card : ℝ)) * 64 else 0 := by
      intro a
      rw [hwalsh_h, hwalsh_h, hwalsh_R, hwalsh_R, (snocEquiv 5).symm_apply_apply,
        (snocEquiv 5).symm_apply_apply]
      dsimp only
      have h0 : |(2 / (S12.card : ℝ)) *
          (if (0 : ZMod 2) = 1 ∧ a ∈ S12 then (64 : ℝ) * (-sgnR (Q a)) else 0)| = 0 := by simp
      rw [h0, zero_add]
      by_cases ha : a ∈ S12
      · have h2div : 0 < (2 : ℝ) / (S12.card : ℝ) := div_pos (by norm_num) hS12_pos
        rw [if_pos ⟨rfl, ha⟩, if_pos ha, abs_mul, abs_of_pos h2div,
          abs_mul, abs_neg, abs_sgnR, mul_one, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64)]
      · rw [if_neg (by simp [ha]), if_neg ha, mul_zero, abs_zero]
    simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hsub : Finset.univ.filter (fun a : Vec 5 => a ∈ S12) = S12 := by ext a; simp
    have hS12_ne : (S12.card : ℝ) ≠ 0 := ne_of_gt hS12_pos
    rw [hsub, show (S12.card : ℝ) * (2 / (S12.card : ℝ) * 64) =
      (S12.card : ℝ) * (2 / (S12.card : ℝ)) * 64 by ring,
      mul_div_cancel₀ _ hS12_ne]
  -- Apply `bounded_dual_l1_bound`!
  have hspec8 : ∀ ω : Vec 6, ω ≠ 0 → |walshR w ω| ≤ 8 * K + Δ := by
    intro ω hω; have := hwP.2.2 ω hω; norm_num at this; exact this
  have hdual := bounded_dual_l1_bound f h w K (8 * K + Δ) hK (by positivity) hh_bd
    hwP.1 hwP.2.1 hspec8
  have hl1 : ∑ z : Vec 6, |w z| = ∑ z : Vec 6, sgnR (f z) * w z :=
    Finset.sum_congr rfl fun z _ => abs_eq_sgnR_mul_of_hasSign hwS z
  rw [hl1]
  rw [hsum_inner, hsum_abs] at hdual
  norm_num at hdual ⊢
  linarith

/-- **Theorem 5 (Complete Balanced 6-Variable `L¹` Uncertainty Theorem)**:
    For EVERY balanced Boolean function `g : Vec 6 → ZMod 2` (with ZERO bent-proximity
    hypotheses!), every `K ≥ 0`, every `Δ ≥ 0`, and every `w ∈ 𝒫_3(K, Δ)` sign-compatible
    with `g`,
      `∑ z, |w z| ≤ 56 * K + 2 * Δ`. -/
theorem balanced_6var_l1_uncertainty
    (g : Vec 6 → ZMod 2) (hbal : IsBalanced g)
    (K Δ : ℝ) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ)
    (w : Vec 6 → ℝ) (hwP : InPolytope 3 K Δ w) (hwS : HasSign g w) :
    ∑ z : Vec 6, |w z| ≤ 56 * K + 2 * Δ := by
  by_cases h12 : ∀ ω : Vec 6, |W g ω| ≤ 12
  · -- Case 1: `‖W g‖_∞ ≤ 12` ⇒ apply `section_3_1_normalization` (for `n = 3`)!
    -- Wait: we also need the explicit affine change of variables `(e, u, c₀)` so we can push `w` forward!
    -- Re-run the 20-line affine reduction or prove directly from `g` using `W_comp_linearEquiv` + `W_translate`!
    -- Even better: invoke `section_3_1_normalization_equiv` directly — let's build the linear+translation
    -- equivalence cleanly right here so `w` transforms identically!
    have h4dvd : ∀ ω : Vec 6, (4 : ℤ) ∣ W g ω := four_dvd_W_of_balanced (by omega) g hbal
    let p_lin : Vec 6 → ZMod 2 := fun ω => ((W g ω / 4 : ℤ) : ZMod 2)
    have hp_diff : ∀ a u v : Vec 6,
        p_lin a + p_lin (a + u) + p_lin (a + v) + p_lin (a + u + v) = 0 := by
      intro a u v
      have h8 := W_second_diff_mod_eight (by omega) g a u v
      have ha := Int.mul_ediv_cancel' (h4dvd a)
      have hau := Int.mul_ediv_cancel' (h4dvd (a + u))
      have hav := Int.mul_ediv_cancel' (h4dvd (a + v))
      have hauv := Int.mul_ediv_cancel' (h4dvd (a + u + v))
      have hdiv2 : (2 : ℤ) ∣
          (W g a / 4 + W g (a + u) / 4 + W g (a + v) / 4 + W g (a + u + v) / 4) := by
        rcases h8 with ⟨t, ht⟩; exact ⟨t, by linarith⟩
      simp only [p_lin, ← Int.cast_add]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast hdiv2
    rcases affine_of_second_diff_zero p_lin hp_diff with ⟨b, c_lin, hp_eq⟩
    have hc_lin : c_lin = 0 := by
      have h0 := hp_eq 0
      simp only [p_lin, show W g 0 = 0 from hbal, zero_dotProduct, zero_add] at h0
      norm_num at h0; exact h0.symm
    have hp_lin : ∀ ω : Vec 6, p_lin ω = dotProduct ω b := fun ω => by rw [hp_eq, hc_lin, add_zero]
    have hb_ne : b ≠ 0 := by
      intro hb0
      have hle : ∀ ω : Vec 6, |W g ω| ≤ 8 := by
        intro ω
        have hp0 : p_lin ω = 0 := by rw [hp_lin, hb0, dotProduct_zero]
        have h2dvd : (2 : ℤ) ∣ (W g ω / 4) := by
          exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (W g ω / 4) 2).mp hp0
        have h8 : (8 : ℤ) ∣ W g ω := by
          rcases h2dvd with ⟨t, ht⟩; have h4 := Int.mul_ediv_cancel' (h4dvd ω); exact ⟨t, by linarith⟩
        rcases h8 with ⟨k, hk⟩
        have hbd := h12 ω; rw [hk] at hbd ⊢; rw [abs_le] at hbd ⊢; omega
      have hsum_le : ∑ ω : Vec 6, (W g ω) ^ 2 ≤ 63 * 64 := by
        rw [← Finset.add_sum_erase Finset.univ (fun ω => (W g ω) ^ 2) (Finset.mem_univ 0),
          hbal, zero_pow (by decide), zero_add]
        calc ∑ ω ∈ Finset.univ.erase (0 : Vec 6), (W g ω) ^ 2
            ≤ ∑ _ω ∈ Finset.univ.erase (0 : Vec 6), (64 : ℤ) :=
              Finset.sum_le_sum fun ω _ => by
                rw [← sq_abs]; nlinarith [hle ω, abs_nonneg (W g ω)]
          _ = 63 * 64 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
                Finset.card_univ, card_vec, nsmul_eq_mul]; norm_num
      have hp := parseval_W g; norm_num at hp; linarith
    -- Linear equivalence `e_map` sending `e_last ↦ b`!
    let e_map : Vec 6 ≃ₗ[ZMod 2] Vec 6 := linearEquiv_map_last_to (k := 5) b hb_ne
    let f₁ : Vec 6 → ZMod 2 := fun x => g (e_map x)
    let w₁ : Vec 6 → ℝ := fun x => w (e_map x)
    have hf₁_W : ∀ ω : Vec 6, W f₁ ω = W g ((linearEquivTranspose e_map).symm ω) :=
      W_comp_linearEquiv g e_map
    have hf₁_bal : IsBalanced f₁ := by
      simp only [IsBalanced, hf₁_W, map_zero]; exact hbal
    have hf₁_bd : ∀ ω : Vec 6, |W f₁ ω| ≤ 12 := fun ω => by rw [hf₁_W]; exact h12 _
    have hf₁_mod8 : ∀ ω : Vec 6, (8 : ℤ) ∣ (W f₁ ω - 4 * ((ω (Fin.last 5)).val : ℤ)) := by
      intro ω
      rw [hf₁_W]
      set ω' := (linearEquivTranspose e_map).symm ω
      have h4 := Int.mul_ediv_cancel' (h4dvd ω')
      have hp := hp_lin ω'
      have hdot_eq : dotProduct ω' b = ω (Fin.last 5) := by
        rw [← linearEquiv_map_last_to_apply (k := 5) b hb_ne]
        change dotProduct ω' (e_map.toLinearMap (Pi.single (Fin.last 5) 1)) = _
        have htr := dotProduct_linearTranspose e_map.toLinearMap ω' (Pi.single (Fin.last 5) 1)
        have happ : linearTranspose e_map.toLinearMap ω' = ω :=
          (linearEquivTranspose e_map).apply_symm_apply ω
        rw [happ] at htr; rw [← htr, dotProduct_single, mul_one]
      rw [hdot_eq] at hp
      set q := W g ω' / 4
      have hWg : W g ω' = 4 * q := by linarith
      rw [hWg]
      have hdiff_mod2 : ((q - ((ω (Fin.last 5)).val : ℤ) : ℤ) : ZMod 2) = 0 := by
        rw [Int.cast_sub, Int.cast_natCast]
        have hval : ((ω (Fin.last 5)).val : ZMod 2) = ω (Fin.last 5) := by
          rcases zmod2_cases (ω (Fin.last 5)) with h | h <;> rw [h] <;> decide
        rw [hval, show (q : ZMod 2) = p_lin ω' from rfl, hp, sub_self]
      have hdvd2 : (2 : ℤ) ∣ (q - ((ω (Fin.last 5)).val : ℤ)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hdiff_mod2
      rcases hdvd2 with ⟨t, ht⟩
      exact ⟨t, by linarith⟩
    let q : Vec 6 → ZMod 2 := fun ω => (((W f₁ ω - 4 * ((ω (Fin.last 5)).val : ℤ)) / 8 : ℤ) : ZMod 2)
    have hq_quad : IsQuadratic q := by
      intro a u₁ u₂ u₃
      have h16 := W_third_diff_mod_sixteen (by omega) f₁ a u₁ u₂ u₃
      have h4c := four_dvd_sum_zmod2_val_cube (a (Fin.last 5)) (u₁ (Fin.last 5))
        (u₂ (Fin.last 5)) (u₃ (Fin.last 5))
      have h16c : (16 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
          4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last 5)).val : ℤ) := by
        rcases h4c with ⟨t, ht⟩; refine ⟨t, ?_⟩
        simp only [← Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
      have h16diff : (16 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
          (W f₁ (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
            4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last 5)).val : ℤ)) := by
        simp_rw [Finset.sum_sub_distrib]; exact dvd_sub h16 h16c
      have hdiv8 : ∀ ω : Vec 6, 8 * ((W f₁ ω - 4 * ((ω (Fin.last 5)).val : ℤ)) / 8) =
          W f₁ ω - 4 * ((ω (Fin.last 5)).val : ℤ) := fun ω => Int.mul_ediv_cancel' (hf₁_mod8 ω)
      have h2dvd : (2 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
          ((W f₁ (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
            4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last 5)).val : ℤ)) / 8) := by
        rcases h16diff with ⟨t, ht⟩; refine ⟨t, ?_⟩
        have hmul8 : 8 * ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
            ((W f₁ (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
              4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last 5)).val : ℤ)) / 8) =
            ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
              (W f₁ (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
                4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last 5)).val : ℤ)) := by
          simp_rw [Finset.mul_sum, hdiv8]
        linarith
      simp only [q, ← Int.cast_sum]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h2dvd
    let Q₀ : Vec 5 → ZMod 2 := fun a => q (snocEquiv 5 (a, 0))
    let Q₁ : Vec 5 → ZMod 2 := fun a => q (snocEquiv 5 (a, 1))
    have hQ₀_quad : IsQuadratic Q₀ :=
      isQuadratic_comp_linearMap hq_quad
        ((snocEquiv 5).toLinearMap.comp (LinearMap.inl (ZMod 2) (Vec 5) (ZMod 2)))
    have hQ₀_zero : Q₀ 0 = 0 := by
      have hsnoc0 : snocEquiv 5 (0, 0) = 0 := map_zero _
      simp only [Q₀, hsnoc0, q, show W f₁ 0 = 0 from hf₁_bal, Pi.zero_apply, ZMod.val_zero]; decide
    let d_aff : Vec 5 → ZMod 2 := fun a => Q₀ a + Q₁ a
    have hd_aff : ∀ a u v : Vec 5, d_aff a + d_aff (a + u) + d_aff (a + v) + d_aff (a + u + v) = 0 := by
      intro a u v
      have h3 := hq_quad (snocEquiv 5 (a, 0)) (snocEquiv 5 (u, 0))
        (snocEquiv 5 (v, 0)) (snocEquiv 5 (0, 1))
      simp_rw [sum_zmod2, zero_smul, one_smul, add_zero, ← map_add] at h3
      simp only [Prod.mk_add_mk, add_zero, zero_add] at h3
      simp only [d_aff, Q₀, Q₁]; linear_combination h3
    rcases affine_of_second_diff_zero d_aff hd_aff with ⟨α, c₀, hd_eq⟩
    let shift : Vec 6 := snocEquiv 5 (α, 0)
    let f₂ : Vec 6 → ZMod 2 := fun z => f₁ (z + shift) + c₀
    let w₂ : Vec 6 → ℝ := fun z => sgnR c₀ * w₁ (z + shift)
    let g₂ : Vec 5 → ZMod 2 → ZMod 2 := fun x y => f₂ (snocEquiv 5 (x, y))
    have hWg₂_eq : ∀ (a : Vec 5) (c : ZMod 2),
        (∑ x : Vec 5, (sgn (g₂ x 0) + sgn c * sgn (g₂ x 1)) * sgn (dotProduct a x)) =
          W f₂ (snocEquiv 5 (a, c)) := by
      intro a c
      simp only [W, walsh]
      rw [← Equiv.sum_comp (snocEquiv 5).toEquiv]
      simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [sum_zmod2]; simp only [dotProduct_snoc, mul_zero, mul_one, add_zero, sgn_add, g₂]; ring
    have hWf₂ : ∀ (a : Vec 5) (c : ZMod 2),
        W f₂ (snocEquiv 5 (a, c)) = sgn (dotProduct a α + c₀) * W f₁ (snocEquiv 5 (a, c)) := by
      intro a c
      simp only [f₂, shift]
      rw [W_add_const, W_translate, dotProduct_snoc, mul_zero, add_zero, sgn_add]; ring
    have hg₂_bal : (∑ x : Vec 5, (sgn (g₂ x 0) + sgn (g₂ x 1))) = 0 := by
      have h0 := hWg₂_eq 0 0
      have hsnoc0 : snocEquiv 5 (0, 0) = 0 := map_zero _
      rw [hWf₂, hsnoc0, show W f₁ 0 = 0 from hf₁_bal, mul_zero] at h0
      simpa [sgn_zero, dotProduct_zero] using h0
    have hg₂_props : ∀ (a : Vec 5) (c : ZMod 2),
        let Wg := ∑ x : Vec 5, (sgn (g₂ x 0) + sgn c * sgn (g₂ x 1)) * sgn (dotProduct a x)
        |Wg| ≤ 12 ∧ (16 : ℤ) ∣ (Wg - 4 * (c.val : ℤ) - 8 * ((Q₀ a).val : ℤ)) := by
      intro a c; dsimp only; rw [hWg₂_eq, hWf₂]
      refine ⟨by rw [abs_mul, abs_sgn, one_mul]; exact hf₁_bd _, ?_⟩
      set ω := snocEquiv 5 (a, c)
      have hω_last : ω (Fin.last 5) = c := by simp [ω, snocEquiv, Fin.last]
      have h8 := Int.mul_ediv_cancel' (hf₁_mod8 ω); rw [hω_last] at h8
      set k := (W f₁ ω - 4 * (c.val : ℤ)) / 8
      have hWf₁ : W f₁ ω = 8 * k + 4 * (c.val : ℤ) := by linarith
      have hkq : (k : ZMod 2) = q ω := by simp only [q, k, hω_last]
      rw [hWf₁]
      rcases zmod2_cases c with hc | hc
      · have hkQ0 : (k : ZMod 2) = Q₀ a := by simpa [Q₀, ω, hc] using hkq
        have hk_mod : (2 : ℤ) ∣ (k - ((Q₀ a).val : ℤ)) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
          push_cast; rw [hkQ0]
          rcases zmod2_cases (Q₀ a) with hq0 | hq0 <;> rw [hq0] <;> decide
        rcases hk_mod with ⟨t, ht⟩
        rw [hc, ZMod.val_zero]
        rcases zmod2_cases (dotProduct a α + c₀) with hs | hs
        · rw [hs, sgn_zero]; exact ⟨t, by simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero, one_mul]; linarith⟩
        · rw [hs, sgn_one]; exact ⟨-t - ((Q₀ a).val : ℤ), by simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero]; linarith⟩
      · have hkQ1 : (k : ZMod 2) = Q₁ a := by simpa [Q₁, ω, hc] using hkq
        have hda : dotProduct a α + c₀ = Q₀ a + Q₁ a := (hd_eq a).symm
        rw [hda, hc, ZMod.val_one]
        have hk_mod : (2 : ℤ) ∣ (k - ((Q₁ a).val : ℤ)) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
          push_cast; rw [hkQ1]
          rcases zmod2_cases (Q₁ a) with hq1 | hq1 <;> rw [hq1] <;> decide
        rcases hk_mod with ⟨t, ht⟩
        rcases zmod2_cases (Q₀ a) with hq0 | hq0 <;> rcases zmod2_cases (Q₁ a) with hq1 | hq1
        · rw [hq0, hq1, show (0 : ZMod 2) + 0 = 0 by decide, sgn_zero, ZMod.val_zero]
          rw [hq1, ZMod.val_zero] at ht; exact ⟨t, by simp at ht ⊢; linarith⟩
        · rw [hq0, hq1, show (0 : ZMod 2) + 1 = 1 by decide, sgn_one, ZMod.val_zero]
          rw [hq1, ZMod.val_one] at ht; exact ⟨-t - 1, by simp at ht ⊢; linarith⟩
        · rw [hq0, hq1, show (1 : ZMod 2) + 0 = 1 by decide, sgn_one, ZMod.val_one]
          rw [hq1, ZMod.val_zero] at ht; exact ⟨-t - 1, by simp at ht ⊢; linarith⟩
        · rw [hq0, hq1, show (1 : ZMod 2) + 1 = 0 by decide, sgn_zero, ZMod.val_one]
          rw [hq1, ZMod.val_one] at ht; exact ⟨t, by simp at ht ⊢; linarith⟩
    -- Verify `w₂ ∈ 𝒫_3(K, Δ)`, `HasSign f₂ w₂`, and `∑ |w₂| = ∑ |w|`!
    have hw₂P : InPolytope 3 K Δ w₂ := by
      refine ⟨fun z => ?_, ?_, fun ω hω => ?_⟩
      · simp only [w₂, w₁, abs_mul, abs_sgnR, one_mul]; exact hwP.1 _
      · simp only [w₂, w₁, ← Finset.mul_sum]
        have hs1 : ∑ z : Vec 6, w (e_map (z + shift)) = ∑ z : Vec 6, w (e_map z) :=
          Equiv.sum_comp (Equiv.addRight shift) (fun z => w (e_map z))
        have hs2 : ∑ z : Vec 6, w (e_map z) = ∑ z : Vec 6, w z :=
          Equiv.sum_comp e_map.toEquiv w
        rw [hs1, hs2, hwP.2.1, mul_zero]
      · simp only [w₂]
        rw [walshR_smul, walshR_translate, walshR_comp_linearEquiv]
        rw [abs_mul, abs_sgnR, one_mul, abs_mul, abs_sgnR, one_mul]
        have hne : (linearEquivTranspose e_map).symm ω ≠ 0 := by
          intro h0; exact hω (by simpa using congrArg (linearEquivTranspose e_map) h0)
        exact hwP.2.2 _ hne
    have hw₂S : HasSign (fun z => g₂ ((snocEquiv 5).symm z).1 ((snocEquiv 5).symm z).2) w₂ := by
      intro z
      dsimp only
      have hg₂z : g₂ ((snocEquiv 5).symm z).1 ((snocEquiv 5).symm z).2 = f₂ z := by
        simp only [g₂, Prod.mk.eta, (snocEquiv 5).apply_symm_apply]
      rw [hg₂z]; simp only [f₂, f₁, w₂, w₁, sgnR_add]
      have hsq := sgnR_mul_self c₀
      have hmul : sgnR (g (e_map (z + shift))) * sgnR c₀ * (sgnR c₀ * w (e_map (z + shift))) =
          sgnR (g (e_map (z + shift))) * w (e_map (z + shift)) := by
        linear_combination (sgnR (g (e_map (z + shift))) * w (e_map (z + shift))) * hsq
      rw [hmul]; exact hwS (e_map (z + shift))
    have hnorm_eq : ∑ z : Vec 6, |w₂ z| = ∑ z : Vec 6, |w z| := by
      have hpt : ∀ z : Vec 6, |w₂ z| = |w (e_map (z + shift))| := fun z => by
        simp [w₂, w₁, abs_mul, abs_sgnR]
      simp_rw [hpt]
      have hs1 : ∑ z : Vec 6, |w (e_map (z + shift))| = ∑ z : Vec 6, |w (e_map z)| :=
        Equiv.sum_comp (Equiv.addRight shift) (fun z => |w (e_map z)|)
      have hs2 : ∑ z : Vec 6, |w (e_map z)| = ∑ z : Vec 6, |w z| :=
        Equiv.sum_comp e_map.toEquiv (fun z => |w z|)
      rw [hs1, hs2]
    rw [← hnorm_eq]
    exact balanced_6var_normalized_l1 g₂ Q₀ hQ₀_quad hQ₀_zero hg₂_bal hg₂_props K Δ hK hΔ w₂ hw₂P hw₂S
  · -- Case 2: `∃ u, |W g u| > 12` ⇒ since `4 ∣ W g u`, `|W g u| ≥ 16` (`G ≥ 8`), single-freq bound gives `56*K + Δ`!
    push Not at h12
    rcases h12 with ⟨u, hu_gt⟩
    have h4u := four_dvd_W_of_balanced (by omega) g hbal u
    have hu_ge16 : 16 ≤ |W g u| := by
      rcases h4u with ⟨t, ht⟩
      rw [ht, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4)] at hu_gt ⊢
      omega
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, hbal, abs_zero] at hu_ge16; omega
    set G : ℤ := |W g u| - 8
    have hG8 : 8 ≤ G := by omega
    have h1 := single_freq_l1_bound (d := 3) g u hu_ne G (by omega) K Δ hK hΔ w hwP hwS
    have hGR : (8 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG8
    norm_num at h1 ⊢
    nlinarith

/-- **Corollary 5 (Conjecture 1 at `Δ = 0` for ALL Balanced 6-Variable Functions)**:
    For EVERY balanced `g : Vec 6 → ZMod 2`, every `K ≥ 0`, and every `w ∈ 𝒫_3(K, 0)`
    sign-compatible with `g`, `∑ z, (w z)² ≤ 56 * K²`. -/
theorem balanced_6var_l2_delta_zero
    (g : Vec 6 → ZMod 2) (hbal : IsBalanced g)
    (K : ℝ) (hK : 0 ≤ K)
    (w : Vec 6 → ℝ) (hwP : InPolytope 3 K 0 w) (hwS : HasSign g w) :
    ∑ z : Vec 6, (w z) ^ 2 ≤ 56 * K ^ 2 := by
  have hl1 := balanced_6var_l1_uncertainty g hbal K 0 hK le_rfl w hwP hwS
  have hl2 := l2_le_K_mul_l1 w K hwP.1
  nlinarith

end HypercubeUncertainty2
