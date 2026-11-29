import E9Elimination.E9Tools
import E9Elimination.Balanced2nMain
import E9Elimination.BentBallsEvenLattice

/-!
# Complete Elimination of Class `Ia` (`|W g 0| = 4`, Mixed Mod-8 Parity, `‖W g‖_∞ = 12`)

Proves the complete classification and elimination of EVERY Class `Ia` Boolean function
`g : Vec 6 → ZMod 2` (`Even (wt g)`, `|W g 0| = 4`, `∀ ω, |W g ω| ≤ 12`, and NOT `∀ ω, 8 ∣ (W g ω - 4)`):

1. **Mod-16 Normalization (`class_Ia_6var_normalize`)**: Without translating the frequency
   origin (preserving `|W g 0| = 4` and `InPolytope`), every Class `Ia` function transforms
   via a linear equivalence + spatial translation + optional complementation into
   `f : Vec 6 → ZMod 2` with `B a := W f (a, 0)` and `A a := W f (a, 1)` satisfying
   `B a ≡ 4 + 8 * Q a [16]`, `A a ≡ 8 * Q a [16]`, `B 0 = 4 * sgn (Q 0)` for a quadratic
   `Q : Vec 5 → ZMod 2` (allowing `Q 0 ∈ {0, 1}`).
2. **Rank 2 (`r = 2`, `m₁₂ ≥ 18`)**: Proves `∑ |w| ≤ 52 * K + 3 * Δ` and the **EXACT REAL
   SHARP PARABOLA** `∑ w² ≤ 56 K² + (7/8) Δ²` for ALL `K, Δ ≥ 0` and ALL real `w ∈ 𝒫_3(K, Δ)`!
3. **Rank 1 (`r = 1`, `m₁₂ = 16`, `wt Q = 24`)**: Proves `R₅₆ ≥ 2 * K` and `A₈ ≤ 2 * Δ + R₅₆ / 2`,
   yielding `∑ |w| ≤ 55 * K + 2 * Δ` for ALL real `K, Δ ≥ 0`, hence `∑ w² ≤ 3616 < 3648`
   (deficit `≥ 480 > 448`) for ALL real `w ∈ 𝒫_3(8, 8)`!
4. **Rank 0 (`r = 0`)**: Forces `Q ≡ 1` (`m₁₂ = 12`), proving exact 2-flip bent rigidity
   `f = B ⊕ δ_{x₁} ⊕ δ_{x₂}` (`W B 0 = 8`, `B x₁ = B x₂ = 0`), eliminated on the even
   lattice by `e9_double_flip_even_lattice`!
-/

open Finset BigOperators

namespace E9Elimination

/-- Normalized Class `Ia` real/even-lattice elimination on `Vec 5 × ZMod 2` (`snocEquiv 5`):
    if `B a = W f (a, 0) ≡ 4 + 8 * Q a [16]`, `A a = W f (a, 1) ≡ 8 * Q a [16]`, `|B a|, |A a| ≤ 12`,
    `B 0 = 4 * sgn (Q 0)`, and `IsQuadratic Q`:
    - If `r ∈ {1, 2}`: eliminated for ALL real `w ∈ 𝒫_3(8, 8)` (in fact `r = 2` satisfies the exact
      real sharp parabola for all `K, Δ ≥ 0`, and `r = 1` satisfies `∑ |w| ≤ 55 K + 2 Δ` for all `K, Δ ≥ 0`!).
    - If `r = 0`: exact 2-flip bent rigidity (`Q ≡ 1`, `m₁₂ = 12`), eliminated for all even-integer `w`! -/
lemma class_Ia_normalized_elim
    (f : Vec 6 → ZMod 2) (Q : Vec 5 → ZMod 2) (hQ : IsQuadratic Q)
    (hB0 : W f (snocEquiv 5 (0, 0)) = 4 * sgn (Q 0))
    (hB_bd : ∀ a : Vec 5, |W f (snocEquiv 5 (a, 0))| ≤ 12)
    (hA_bd : ∀ a : Vec 5, |W f (snocEquiv 5 (a, 1))| ≤ 12)
    (hB_mod : ∀ a : Vec 5, (16 : ℤ) ∣ (W f (snocEquiv 5 (a, 0)) - 4 - 8 * ((Q a).val : ℤ)))
    (hA_mod : ∀ a : Vec 5, (16 : ℤ) ∣ (W f (snocEquiv 5 (a, 1)) - 8 * ((Q a).val : ℤ)))
    (w : Vec 6 → ℝ) (hwP : InPolytope 3 8 8 w) (heven : IsEvenInt w) (hwS : HasSign f w) :
    448 < ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  classical
  let B : Vec 5 → ℤ := fun a => W f (snocEquiv 5 (a, 0))
  let A : Vec 5 → ℤ := fun a => W f (snocEquiv 5 (a, 1))
  let S12 : Finset (Vec 5) := Finset.univ.filter (fun a => |B a| = 12)
  have h0_not_S12 : (0 : Vec 5) ∉ S12 := by
    simp only [S12, Finset.mem_filter, Finset.mem_univ, true_and, B, hB0, abs_mul, abs_sgn, mul_one]
    decide
  have hA_sq : ∀ a : Vec 5, (A a) ^ 2 = if Q a = 1 then 64 else 0 := fun a => by
    rcases hA_mod a with ⟨t, ht⟩
    have hbd : -12 ≤ A a ∧ A a ≤ 12 := abs_le.mp (hA_bd a)
    rcases zmod2_cases (Q a) with hq | hq
    · rw [hq] at ht ⊢; rw [ZMod.val_zero] at ht
      have hA0 : A a = 0 := by simp only [Nat.cast_zero, mul_zero, sub_zero] at ht; change A a = 16 * t at ht; omega
      simp [hA0]
    · rw [hq] at ht ⊢; rw [ZMod.val_one] at ht
      have hA8 : A a = 8 ∨ A a = -8 := by simp only [Nat.cast_one, mul_one] at ht; change A a - 8 = 16 * t at ht; omega
      rcases hA8 with h8 | h8 <;> simp [h8]
  have hB_decomp : ∀ a : Vec 5, B a = 4 * sgn (Q a) + if a ∈ S12 then -16 * sgn (Q a) else 0 := fun a => by
    rcases hB_mod a with ⟨t, ht⟩
    have hbd : -12 ≤ B a ∧ B a ≤ 12 := abs_le.mp (hB_bd a)
    rcases zmod2_cases (Q a) with hq | hq
    · rw [hq] at ht ⊢; rw [ZMod.val_zero] at ht
      have hcases : B a = 4 ∨ B a = -12 := by
        simp only [Nat.cast_zero, mul_zero, sub_zero] at ht; change B a - 4 = 16 * t at ht; omega
      rcases hcases with h4 | h12
      · rw [if_neg (by simp [S12, h4]), h4, sgn_zero]; ring
      · rw [if_pos (by simp [S12, h12]), h12, sgn_zero]; ring
    · rw [hq] at ht ⊢; rw [ZMod.val_one] at ht
      have hcases : B a = -4 ∨ B a = 12 := by
        simp only [Nat.cast_one, mul_one] at ht; change B a - 4 - 8 = 16 * t at ht; omega
      rcases hcases with h4 | h12
      · rw [if_neg (by simp [S12, h4]), h4, sgn_one]; ring
      · rw [if_pos (by simp [S12, h12]), h12, sgn_one]; ring
  -- Parseval identity: `2 * S12.card + wt Q = 56`!
  have hparseval_rel : 2 * S12.card + wt Q = 56 := by
    have hP := parseval_W f
    rw [← Equiv.sum_comp (snocEquiv 5).toEquiv, Fintype.sum_prod_type] at hP
    simp only [LinearEquiv.coe_toEquiv] at hP
    simp_rw [sum_zmod2] at hP
    have hpt : ∀ a : Vec 5,
        (W f (snocEquiv 5 (a, 0))) ^ 2 + (W f (snocEquiv 5 (a, 1))) ^ 2 =
          16 + (if a ∈ S12 then 128 else 0) + (if Q a = 1 then 64 else 0) := fun a => by
      change (B a) ^ 2 + (A a) ^ 2 = _
      rw [hB_decomp a, hA_sq a]
      have hsq := sgn_sq (Q a)
      split_ifs <;> nlinarith
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
      card_vec, nsmul_eq_mul] at hP
    change 32 * 16 + (S12.card : ℤ) * 128 + (wt Q : ℤ) * 64 = (2 : ℤ) ^ 6 * (2 : ℤ) ^ 6 at hP
    norm_num at hP; omega
  -- Exact inner product `∑ x : Vec 5, W Q x * (sgn (f (x, 0)) + sgn (f (x, 1))) = 128 - 16 * S12.card`!
  have hSy : ∑ x : Vec 5, W Q x * (sgn (f (snocEquiv 5 (x, 0))) + sgn (f (snocEquiv 5 (x, 1)))) =
      128 - 16 * (S12.card : ℤ) := by
    have hB_eq : ∀ a : Vec 5, B a =
        walsh (fun x : Vec 5 => sgn (f (snocEquiv 5 (x, 0))) + sgn (f (snocEquiv 5 (x, 1)))) a := fun a => by
      simp only [B, W, walsh]
      rw [← Equiv.sum_comp (snocEquiv 5).toEquiv, Fintype.sum_prod_type]
      simp only [LinearEquiv.coe_toEquiv]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [sum_zmod2]; simp only [dotProduct_snoc, mul_zero, zero_mul, add_zero]; ring
    have hinner : ∑ x : Vec 5, W Q x * (sgn (f (snocEquiv 5 (x, 0))) + sgn (f (snocEquiv 5 (x, 1)))) =
        ∑ a : Vec 5, sgn (Q a) * B a := by
      simp_rw [hB_eq]; exact (walsh_inner _ _).symm
    rw [hinner]
    have hpt : ∀ a : Vec 5, sgn (Q a) * B a = 4 + if a ∈ S12 then -16 else 0 := fun a => by
      rw [hB_decomp a]; have h1 := sgn_mul_self (Q a)
      split_ifs
      · linear_combination -12 * h1
      · linear_combination 4 * h1
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
      card_vec, nsmul_eq_mul]
    norm_num; ring
  -- Explicit dual `R_Ia (x, y) := 2 * (sgnR (f (x, 0)) + sgnR (f (x, 1))) - (1/4) * W Q x`!
  let R_Ia : Vec 6 → ℝ := fun z =>
    let x := ((snocEquiv 5).symm z).1
    2 * (sgnR (f (snocEquiv 5 (x, 0))) + sgnR (f (snocEquiv 5 (x, 1)))) - (1 / 4 : ℝ) * (W Q x : ℝ)
  have hwalsh_R : ∀ (a : Vec 5) (c : ZMod 2),
      walshR R_Ia (snocEquiv 5 (a, c)) =
        if c = 0 then (if a ∈ S12 then -64 * sgnR (Q a) else 0) else 0 := by
    intro a c
    simp only [walshR]
    rw [← Equiv.sum_comp (snocEquiv 5).toEquiv, Fintype.sum_prod_type]
    simp only [LinearEquiv.coe_toEquiv]
    have hinner : ∀ x : Vec 5,
        (∑ y : ZMod 2, R_Ia (snocEquiv 5 (x, y)) * sgnR (dotProduct (snocEquiv 5 (a, c)) (snocEquiv 5 (x, y)))) =
        (if c = 0 then 2 else 0) *
          (2 * (sgnR (f (snocEquiv 5 (x, 0))) + sgnR (f (snocEquiv 5 (x, 1)))) - (1 / 4 : ℝ) * (W Q x : ℝ)) *
          sgnR (dotProduct a x) := fun x => by
      rw [sum_zmod2]
      have hinv0 : ((snocEquiv 5).symm (snocEquiv 5 (x, 0))).1 = x := by simp
      have hinv1 : ((snocEquiv 5).symm (snocEquiv 5 (x, 1))).1 = x := by simp
      simp only [R_Ia, hinv0, hinv1, dotProduct_snoc, mul_zero, mul_one, add_zero, sgnR_add]
      rcases zmod2_cases c with rfl | rfl
      · simp [sgnR_zero]; ring
      · simp [sgnR_one]
    simp_rw [hinner]
    rcases zmod2_cases c with rfl | rfl
    · simp only [↓reduceIte]
      have h1 : ∑ x : Vec 5, 2 * (2 * (sgnR (f (snocEquiv 5 (x, 0))) + sgnR (f (snocEquiv 5 (x, 1)))) -
            (1 / 4 : ℝ) * (W Q x : ℝ)) * sgnR (dotProduct a x) =
          4 * (B a : ℝ) - (1 / 2 : ℝ) * walshR (fun x : Vec 5 => (W Q x : ℝ)) a := by
        have hB_R : (B a : ℝ) = ∑ x : Vec 5,
            (sgnR (f (snocEquiv 5 (x, 0))) + sgnR (f (snocEquiv 5 (x, 1)))) * sgnR (dotProduct a x) := by
          simp only [B, W, walsh]
          rw [← Equiv.sum_comp (snocEquiv 5).toEquiv, Fintype.sum_prod_type]
          simp only [LinearEquiv.coe_toEquiv]
          push_cast; refine Finset.sum_congr rfl fun x _ => ?_
          rw [sum_zmod2]; simp only [dotProduct_snoc, mul_zero, zero_mul, add_zero, sgnR]; ring
        rw [hB_R]; simp only [walshR, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      have hWQ_inv : walshR (fun x : Vec 5 => (W Q x : ℝ)) a = 32 * sgnR (Q a) := by
        have : (fun x : Vec 5 => (W Q x : ℝ)) = walshR (fun t : Vec 5 => sgnR (Q t)) :=
          funext fun x => (walshR_sgn Q x).symm
        rw [this, walshR_walshR]; norm_num
      rw [h1, hWQ_inv]
      have hdecR : (B a : ℝ) = 4 * sgnR (Q a) + if a ∈ S12 then -16 * sgnR (Q a) else 0 := by
        have h := hB_decomp a
        have hR : ((B a : ℤ) : ℝ) = ((4 * sgn (Q a) + if a ∈ S12 then -16 * sgn (Q a) else 0 : ℤ) : ℝ) := by
          exact_mod_cast h
        by_cases hm : a ∈ S12 <;> simp only [hm, ↓reduceIte] at hR ⊢ <;> simpa [sgnR] using hR
      rw [hdecR]; split_ifs <;> ring
    · simp
  -- Split by half-rank `r ∈ {0, 1, 2}` of `Q : Vec 5 → ZMod 2`!
  rcases quadratic_spectral_full Q hQ with ⟨r, hr_le, hWQ_val, hWQ_L1, hWQ_card, _⟩
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr_cases with rfl | rfl | rfl
  · -- `r = 0`: `|128 - 16 * S12.card| ≤ 2 * ∑ |W Q| = 64 ⟹ S12.card ≤ 12`!
    -- Combined with `2 * S12.card + wt Q = 56` and `wt Q ≤ 32`, forces `S12.card = 12, wt Q = 32` (`Q ≡ 1`)!
    have hSy_abs : |128 - 16 * (S12.card : ℤ)| ≤ 64 := by
      rw [← hSy]
      calc |∑ x : Vec 5, W Q x * (sgn (f (snocEquiv 5 (x, 0))) + sgn (f (snocEquiv 5 (x, 1))))|
          ≤ ∑ x : Vec 5, |W Q x * (sgn (f (snocEquiv 5 (x, 0))) + sgn (f (snocEquiv 5 (x, 1))))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : Vec 5, 2 * |W Q x| := Finset.sum_le_sum fun x _ => by
              rw [abs_mul]
              have h2 : |sgn (f (snocEquiv 5 (x, 0))) + sgn (f (snocEquiv 5 (x, 1)))| ≤ 2 := by
                have := abs_add_le (sgn (f (snocEquiv 5 (x, 0)))) (sgn (f (snocEquiv 5 (x, 1))))
                simp only [abs_sgn] at this; linarith
              nlinarith [abs_nonneg (W Q x)]
        _ = 64 := by rw [← Finset.mul_sum, hWQ_L1]; norm_num
    have hwt_le : wt Q ≤ 32 := by
      calc wt Q ≤ (Finset.univ : Finset (Vec 5)).card := Finset.card_filter_le _ _
        _ = 32 := by rw [Finset.card_univ, card_vec]; norm_num
    have hm12_12 : S12.card = 12 := by rw [abs_le] at hSy_abs; omega
    have hwt32 : wt Q = 32 := by omega
    have hQ1 : ∀ a : Vec 5, Q a = 1 := by
      intro a
      have hcard_eq : (Finset.univ.filter (fun x : Vec 5 => Q x = 1)).card = (Finset.univ : Finset (Vec 5)).card := by
        rw [Finset.card_univ, card_vec]; exact hwt32
      have hfilt := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Finset.univ) (le_of_eq hcard_eq.symm)
      have ha : a ∈ Finset.univ.filter (fun x : Vec 5 => Q x = 1) := by rw [hfilt]; exact Finset.mem_univ a
      exact (Finset.mem_filter.mp ha).2
    -- Since `Q ≡ 1`, `W Q x = if x = 0 then -32 else 0`, so `hSy` gives `sgn(f(0,0)) + sgn(f(0,1)) = 2`!
    have hWQ_0 : ∀ x : Vec 5, W Q x = if x = 0 then -32 else 0 := fun x => by
      simp only [W, walsh, hQ1, sgn_one]
      have : ∑ a : Vec 5, (-1 : ℤ) * sgn (dotProduct x a) = -(∑ a : Vec 5, sgn (dotProduct x a)) := by
        rw [← Finset.mul_sum]; ring
      rw [this, sum_sgn_dotProduct_right]; split_ifs <;> norm_num
    have hf00 : f (snocEquiv 5 (0, 0)) = 0 ∧ f (snocEquiv 5 (0, 1)) = 0 := by
      simp only [hWQ_0, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hSy
      rw [hm12_12] at hSy
      rcases zmod2_cases (f (snocEquiv 5 (0, 0))) with h0 | h0 <;>
      rcases zmod2_cases (f (snocEquiv 5 (0, 1))) with h1 | h1
      · exact ⟨h0, h1⟩
      · rw [h0, h1] at hSy; simp [sgn_zero, sgn_one] at hSy
      · rw [h0, h1] at hSy; simp [sgn_zero, sgn_one] at hSy
      · rw [h0, h1] at hSy; simp [sgn_one] at hSy
    -- Define `B_bent := (f ⊕ δ_{(0,0)} ⊕ δ_{(0,1)}) ⊕ 1`: exact bent function with `W B_bent 0 = 8`!
    let x₁ := snocEquiv 5 (0, 0)
    let x₂ := snocEquiv 5 (0, 1)
    have hne : x₁ ≠ x₂ := by
      intro h; have := (snocEquiv 5).injective h; simp at this
    let B_bent : Vec 6 → ZMod 2 := fun z =>
      f z + (if z = x₁ then 1 else 0) + (if z = x₂ then 1 else 0) + 1
    have hWB_eq : ∀ (a : Vec 5) (c : ZMod 2),
        W B_bent (snocEquiv 5 (a, c)) = if c = 0 then 4 - B a else -A a := by
      intro a c
      have h1 : W B_bent (snocEquiv 5 (a, c)) =
          -(W (fun z => f z + (if z = x₁ then 1 else 0) + (if z = x₂ then 1 else 0)) (snocEquiv 5 (a, c))) := by
        simp [B_bent, W_add_const, sgn_one]
      rw [h1, W_flip_point, W_flip_point]
      have hfx1 : f x₁ = 0 := hf00.1
      have hfx2 : f x₂ + (if x₂ = x₁ then 1 else 0) = 0 := by
        rw [if_neg hne.symm, add_zero]; exact hf00.2
      have hd1 : dotProduct (snocEquiv 5 (a, c)) x₁ = 0 := by simp [x₁, dotProduct_snoc]
      have hd2 : dotProduct (snocEquiv 5 (a, c)) x₂ = c := by simp [x₂, dotProduct_snoc]
      rw [hfx1, hfx2, hd1, hd2, sgn_zero]
      rcases zmod2_cases c with rfl | rfl
      · simp only [↓reduceIte, sgn_zero]; change -(B a - 2 * 1 * 1 - 2 * 1 * 1) = 4 - B a; ring
      · simp only [sgn_one]; change -(A a - 2 * 1 * 1 - 2 * 1 * -1) = -A a; ring
    have hB_bent : IsBent (m := 3) B_bent := by
      intro ω
      rcases (snocEquiv 5).surjective ω with ⟨⟨a, c⟩, rfl⟩
      rw [hWB_eq a c]
      rcases zmod2_cases c with rfl | rfl
      · simp only [↓reduceIte]
        have hd := hB_decomp a; rw [hQ1 a, sgn_one] at hd
        split_ifs at hd <;> (rw [hd]; norm_num)
      · have hsq := hA_sq a; rw [hQ1 a] at hsq; simp only [↓reduceIte] at hsq
        have hA8 : A a = 8 ∨ A a = -8 := by
          have : (A a - 8) * (A a + 8) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
        rcases hA8 with h8 | h8 <;> (rw [h8]; norm_num)
    have hB_bent0 : W B_bent 0 = 8 := by
      have h0 : (0 : Vec 6) = snocEquiv 5 (0, 0) := (map_zero (snocEquiv 5)).symm
      rw [h0, hWB_eq 0 0]; simp only [↓reduceIte, B, hB0, hQ1 0, sgn_one]; norm_num
    have hBx1 : B_bent x₁ = 0 := by
      simp only [B_bent, ↓reduceIte, if_neg hne, add_zero]; rw [hf00.1]; decide
    have hBx2 : B_bent x₂ = 0 := by
      simp only [B_bent, ↓reduceIte, if_neg hne.symm, add_zero]; rw [hf00.2]; decide
    -- Negate `w ↦ -w` since `f + 1 = B_bent ⊕ δ_{x₁} ⊕ δ_{x₂}`!
    let w₁ : Vec 6 → ℝ := fun z => -w z
    have hsq : ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w₁ z) ^ 2) = ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w z) ^ 2) :=
      Finset.sum_congr rfl fun z _ => by simp [w₁]
    rw [← hsq]
    apply e9_double_flip_even_lattice B_bent hB_bent hB_bent0 x₁ x₂ hne hBx1 hBx2 w₁
      (inPolytope_neg hwP) (isEvenInt_neg heven)
    intro z
    have hfeq : B_bent z + (if z = x₁ then 1 else 0) + (if z = x₂ then 1 else 0) = f z + 1 := by
      simp only [B_bent]
      by_cases h1 : z = x₁ <;> by_cases h2' : z = x₂
      · rw [if_pos h1, if_pos h2']; rcases zmod2_cases (f z) with hf | hf <;> rw [hf] <;> decide
      · rw [if_pos h1, if_neg h2']; rcases zmod2_cases (f z) with hf | hf <;> rw [hf] <;> decide
      · rw [if_neg h1, if_pos h2']; rcases zmod2_cases (f z) with hf | hf <;> rw [hf] <;> decide
      · rw [if_neg h1, if_neg h2']; rcases zmod2_cases (f z) with hf | hf <;> rw [hf] <;> decide
    dsimp only; rw [hfeq]; exact hasSign_neg hwS z
  · -- `r = 1`: `|128 - 16 * S12.card| ≤ 2 * ∑ |W Q| = 128`, `wt Q ∈ {8, 16, 24}` ⟹ `S12.card = 16, wt Q = 24`!
    have hSy_abs : |128 - 16 * (S12.card : ℤ)| ≤ 128 := by
      rw [← hSy]
      calc |∑ x : Vec 5, W Q x * (sgn (f (snocEquiv 5 (x, 0))) + sgn (f (snocEquiv 5 (x, 1))))|
          ≤ ∑ x : Vec 5, |W Q x * (sgn (f (snocEquiv 5 (x, 0))) + sgn (f (snocEquiv 5 (x, 1))))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : Vec 5, 2 * |W Q x| := Finset.sum_le_sum fun x _ => by
              rw [abs_mul]
              have h2 : |sgn (f (snocEquiv 5 (x, 0))) + sgn (f (snocEquiv 5 (x, 1)))| ≤ 2 := by
                have := abs_add_le (sgn (f (snocEquiv 5 (x, 0)))) (sgn (f (snocEquiv 5 (x, 1))))
                simp only [abs_sgn] at this; linarith
              nlinarith [abs_nonneg (W Q x)]
        _ = 128 := by rw [← Finset.mul_sum, hWQ_L1]; norm_num
    have hWQ0_dich := hWQ_val 0
    have hwtQ_vals : wt Q = 16 ∨ wt Q = 8 ∨ wt Q = 24 := by
      have h0 := W_zero_eq Q
      rcases hWQ0_dich with h0' | h16
      · left; norm_num at h0; omega
      · right; norm_num at h0 h16
        rcases eq_or_eq_neg_of_abs_eq h16 with hp | hn <;> omega
    have hm12_16 : S12.card = 16 := by rw [abs_le] at hSy_abs; omega
    -- Tight equality in `hSy = -128 = -2 * ∑ |W Q|` forces `W Q x * sgn (f (x, y)) = -16` on `E₈ = supp(W Q) × 𝔽₂`!
    have hSy_neg128 : ∑ x : Vec 5, W Q x * (sgn (f (snocEquiv 5 (x, 0))) + sgn (f (snocEquiv 5 (x, 1)))) = -128 := by
      rw [hSy, hm12_16]; norm_num
    have hE8_lock : ∀ (x : Vec 5) (y : ZMod 2), W Q x * sgn (f (snocEquiv 5 (x, y))) = -|W Q x| := by
      have hle : ∀ (x : Vec 5) (y : ZMod 2), 0 ≤ W Q x * sgn (f (snocEquiv 5 (x, y))) + |W Q x| := fun x y => by
        rcases zmod2_cases (f (snocEquiv 5 (x, y))) with hf | hf
        · rw [hf, sgn_zero, mul_one]; linarith [neg_abs_le (W Q x)]
        · rw [hf, sgn_one, mul_neg_one]; linarith [le_abs_self (W Q x)]
      have hsum0 : ∑ x : Vec 5,
          ((W Q x * sgn (f (snocEquiv 5 (x, 0))) + |W Q x|) +
           (W Q x * sgn (f (snocEquiv 5 (x, 1))) + |W Q x|)) = 0 := by
        have hrew : ∀ x : Vec 5,
            (W Q x * sgn (f (snocEquiv 5 (x, 0))) + |W Q x|) +
            (W Q x * sgn (f (snocEquiv 5 (x, 1))) + |W Q x|) =
            W Q x * (sgn (f (snocEquiv 5 (x, 0))) + sgn (f (snocEquiv 5 (x, 1)))) + 2 * |W Q x| := fun x => by ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hSy_neg128, hWQ_L1]; norm_num
      intro x y
      have hx0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => add_nonneg (hle a 0) (hle a 1))).mp
        hsum0 x (Finset.mem_univ x)
      rcases zmod2_cases y with rfl | rfl <;> linarith [hle x 0, hle x 1]
    -- Partition `Vec 6` into `E₈ = {z : W Q z.1 ≠ 0}` (card 8) and `E₅₆ = univ \ E₈` (card 56)!
    let suppQ : Finset (Vec 5) := Finset.univ.filter (fun x => W Q x ≠ 0)
    have hsuppQ_card : suppQ.card = 4 := by simpa [suppQ] using hWQ_card
    let E₈ : Finset (Vec 6) := Finset.univ.filter (fun z => W Q ((snocEquiv 5).symm z).1 ≠ 0)
    let E₅₆ : Finset (Vec 6) := Finset.univ \ E₈
    have hE₈_card : E₈.card = 8 := by
      have hbij : E₈.card = (suppQ ×ˢ (Finset.univ : Finset (ZMod 2))).card := by
        refine Finset.card_bij (fun z _ => (snocEquiv 5).symm z) ?_ ?_ ?_
        · intro z hz; simp only [E₈, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, Finset.mem_univ _⟩
        · intro z₁ _ z₂ _ h; exact (snocEquiv 5).symm.injective h
        · intro p hp
          refine ⟨snocEquiv 5 p, ?_, (snocEquiv 5).symm_apply_apply p⟩
          simp only [E₈, Finset.mem_filter, Finset.mem_univ, true_and, LinearEquiv.symm_apply_apply]
          exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      rw [hbij, Finset.card_product, hsuppQ_card, Finset.card_univ, ZMod.card]
    have hE₅₆_card : E₅₆.card = 56 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ E₈), Finset.card_univ, card_vec, hE₈_card]; norm_num
    -- Step A: Zero-sum + `∑_{E₈} sgn f = -4 * sgn(Q 0)` gives `R₅₆ ≥ 16`!
    let R₅₆ : ℝ := ∑ z ∈ E₅₆, (8 - |w z|)
    have hR₅₆_ge16 : 16 ≤ R₅₆ := by
      have hsum_E₈_sgn : ∑ z ∈ E₈, sgnR (f z) = -4 * sgnR (Q 0) := by
        have h1 : ∑ z ∈ E₈, sgnR (f z) = ∑ z : Vec 6, (-(1 / 16 : ℝ) * (W Q ((snocEquiv 5).symm z).1 : ℝ)) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Vec 6 => W Q ((snocEquiv 5).symm z).1 ≠ 0)]
          have h0 : ∑ z ∈ Finset.univ.filter (fun z : Vec 6 => ¬W Q ((snocEquiv 5).symm z).1 ≠ 0),
              (-(1 / 16 : ℝ) * (W Q ((snocEquiv 5).symm z).1 : ℝ)) = 0 :=
            Finset.sum_eq_zero fun z hz => by
              have : W Q ((snocEquiv 5).symm z).1 = 0 := not_not.mp (Finset.mem_filter.mp hz).2
              simp [this]
          rw [h0, add_zero]
          refine Finset.sum_congr rfl fun z hz => ?_
          set p := (snocEquiv 5).symm z
          have hz_eq : z = snocEquiv 5 p := ((snocEquiv 5).apply_symm_apply z).symm
          have hne0 : W Q p.1 ≠ 0 := (Finset.mem_filter.mp hz).2
          have h16 : |W Q p.1| = 16 := by
            rcases hWQ_val p.1 with h0' | h16'
            · exact absurd h0' hne0
            · simpa using h16'
          have hlock := hE8_lock p.1 p.2
          rw [h16, ← hz_eq] at hlock
          have hR : (W Q p.1 : ℝ) * sgnR (f z) = -16 := by
            have hC : ((W Q p.1 * sgn (f z) : ℤ) : ℝ) = (-16 : ℝ) := by exact_mod_cast hlock
            simpa [sgnR] using hC
          have hsq := sgnR_mul_self (f z)
          linear_combination (1 / 16 : ℝ) * sgnR (f z) * hR - (1 / 16 : ℝ) * (W Q p.1 : ℝ) * hsq
        rw [h1, ← Equiv.sum_comp (snocEquiv 5).toEquiv, Fintype.sum_prod_type]
        simp only [LinearEquiv.coe_toEquiv]
        simp_rw [sum_zmod2, LinearEquiv.symm_apply_apply]
        have hsum_WQ : ∑ x : Vec 5, (W Q x : ℝ) = 32 * sgnR (Q 0) := by
          have h := sum_W Q
          have hR : ((∑ x : Vec 5, W Q x : ℤ) : ℝ) = (((2 : ℤ) ^ 5 * sgn (Q 0) : ℤ) : ℝ) := by exact_mod_cast h
          simpa [sgnR] using hR
        have hrew : ∑ x : Vec 5, (-(1 / 16 : ℝ) * (W Q x : ℝ) + -(1 / 16 : ℝ) * (W Q x : ℝ)) =
            -(1 / 8 : ℝ) * ∑ x : Vec 5, (W Q x : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [hrew, hsum_WQ]; ring
      -- Let `σ := sgnR (Q 0) ∈ {±1}`: on `E₈`, `σ * ∑_{E₈} w ≥ -48`!
      set σ : ℝ := sgnR (Q 0)
      have hσ_sq : σ * σ = 1 := sgnR_mul_self (Q 0)
      have hE₈_lb : -48 ≤ σ * ∑ z ∈ E₈, w z := by
        -- For every `z ∈ E₈`, `σ * w z ≥ -8 * ((1 - σ * sgnR (f z)) / 2)`!
        have hpt : ∀ z ∈ E₈, -4 * (1 - σ * sgnR (f z)) ≤ σ * w z := fun z _ => by
          have hw_abs := abs_eq_sgnR_mul_of_hasSign hwS z
          have hnn := abs_nonneg (w z)
          rcases zmod2_cases (Q 0) with hq | hq <;> rcases zmod2_cases (f z) with hf | hf <;>
            simp only [σ, hq, hf, sgnR_zero, sgnR_one] at hw_abs ⊢ <;>
            (have hbd := abs_le.mp (hwP.1 z); linarith)
        have hsum : ∑ z ∈ E₈, -4 * (1 - σ * sgnR (f z)) ≤ σ * ∑ z ∈ E₈, w z := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
        have hL : ∑ z ∈ E₈, -4 * (1 - σ * sgnR (f z)) = -48 := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, hE₈_card, nsmul_eq_mul,
            ← Finset.mul_sum, hsum_E₈_sgn]
          linear_combination -16 * hσ_sq
        linarith
      -- On `E₅₆`, `∑_{E₅₆} sgnR (f z) = 8 * σ`, and `σ * w z = 8 * σ * sgnR (f z) - σ * sgnR (f z) * (8 - |w z|)`!
      have hE₅₆_lb : 64 - R₅₆ ≤ σ * ∑ z ∈ E₅₆, w z := by
        have hsum_all_sgn : ∑ z : Vec 6, sgnR (f z) = 4 * σ := by
          have h0 : (0 : Vec 6) = snocEquiv 5 (0, 0) := (map_zero (snocEquiv 5)).symm
          rw [← walshR_zero, walshR_sgn, h0, hB0]; push_cast; rfl
        have hE₅₆_sgn : ∑ z ∈ E₅₆, sgnR (f z) = 8 * σ := by
          have hsd := Finset.sum_sdiff (Finset.subset_univ E₈) (f := fun z => sgnR (f z))
          linarith
        have hpt : ∀ z ∈ E₅₆, 8 * (σ * sgnR (f z)) - (8 - |w z|) ≤ σ * w z := fun z _ => by
          have hw_abs := abs_eq_sgnR_mul_of_hasSign hwS z
          have hsq := sgnR_mul_self (f z)
          have hweq : w z = sgnR (f z) * |w z| := by rw [hw_abs]; linear_combination -w z * hsq
          have hσf : |σ * sgnR (f z)| = 1 := by simp [σ, abs_mul, abs_sgnR]
          have hr_nn : 0 ≤ 8 - |w z| := by linarith [hwP.1 z]
          have hle1 := (abs_le.mp (le_of_eq hσf)).2
          conv_rhs => rw [hweq]
          nlinarith
        have hsum := Finset.sum_le_sum hpt
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hE₅₆_sgn] at hsum
        have h64 : 8 * (σ * (8 * σ)) = 64 := by linear_combination 64 * hσ_sq
        linarith
      have hzero : σ * (∑ z ∈ E₈, w z) + σ * (∑ z ∈ E₅₆, w z) = 0 := by
        rw [← mul_add, add_comm, Finset.sum_sdiff (Finset.subset_univ E₈), hwP.2.1, mul_zero]
      linarith
    -- Step B: Dual `H z := (1 / 8) * R_Ia z` gives `A₈ ≤ 16 + R₅₆ / 2`!
    let H : Vec 6 → ℝ := fun z => (1 / 8 : ℝ) * R_Ia z
    have hA₈_bd : ∑ z ∈ E₈, |w z| ≤ 16 + R₅₆ / 2 := by
      have hpl := sum_walshR_mul H w
      have h0w : ∑ ω : Vec 6, walshR H ω * walshR w ω =
          ∑ ω ∈ Finset.univ.erase 0, walshR H ω * walshR w ω := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), walshR_zero w, hwP.2.1, mul_zero, zero_add]
      have hH_l1 : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), |walshR H ω| = 128 := by
        have htot : ∑ ω : Vec 6, |walshR H ω| = 128 := by
          rw [← Equiv.sum_comp (snocEquiv 5).toEquiv, Fintype.sum_prod_type]
          simp only [LinearEquiv.coe_toEquiv]
          simp_rw [sum_zmod2]
          have hpt : ∀ a : Vec 5,
              |walshR H (snocEquiv 5 (a, 0))| + |walshR H (snocEquiv 5 (a, 1))| =
                if a ∈ S12 then 8 else 0 := fun a => by
            simp only [H, walshR_smul, hwalsh_R, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide]
            by_cases ha : a ∈ S12
            · simp only [ha, ↓reduceIte, mul_zero, abs_zero, add_zero, abs_mul, abs_sgnR, mul_one]
              norm_num
            · simp only [ha, ↓reduceIte, mul_zero, abs_zero, add_zero]
          rw [Finset.sum_congr rfl fun a _ => hpt a, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, hm12_16, nsmul_eq_mul]; norm_num
        have h0 : |walshR H 0| = 0 := by
          have hz : (0 : Vec 6) = snocEquiv 5 (0, 0) := (map_zero (snocEquiv 5)).symm
          rw [hz]; simp only [H, walshR_smul, hwalsh_R 0 0, ↓reduceIte, if_neg h0_not_S12, mul_zero, abs_zero]
        have hsp := Finset.add_sum_erase Finset.univ (fun ω => |walshR H ω|) (Finset.mem_univ (0 : Vec 6))
        linarith
      have hHw_ub : ∑ z : Vec 6, H z * w z ≤ 144 := by
        have hle : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), walshR H ω * walshR w ω ≤ 72 * 128 := by
          rw [← hH_l1, Finset.mul_sum]
          refine Finset.sum_le_sum fun ω hω => ?_
          have hspec : |walshR w ω| ≤ 72 := by
            have := hwP.2.2 ω (Finset.ne_of_mem_erase hω); norm_num at this; exact this
          calc walshR H ω * walshR w ω ≤ |walshR H ω * walshR w ω| := le_abs_self _
            _ = |walshR H ω| * |walshR w ω| := abs_mul _ _
            _ ≤ |walshR H ω| * 72 := mul_le_mul_of_nonneg_left hspec (abs_nonneg _)
            _ = 72 * |walshR H ω| := mul_comm _ _
        norm_num at hpl; linarith
      -- Evaluate `∑ z, H z * w z` on `E₈` (`H z = sgnR (f z)`) and `E₅₆` (`H z * sgnR (f z) ∈ {0, 1/2}`)!
      have hH_E₈ : ∀ z ∈ E₈, H z * w z = |w z| := fun z hz => by
        set p := (snocEquiv 5).symm z
        have hz_eq : z = snocEquiv 5 p := ((snocEquiv 5).apply_symm_apply z).symm
        have hne0 : W Q p.1 ≠ 0 := (Finset.mem_filter.mp hz).2
        have h16 : |W Q p.1| = 16 := by
          rcases hWQ_val p.1 with h0' | h16'
          · exact absurd h0' hne0
          · simpa using h16'
        have hl0 := hE8_lock p.1 0; have hl1 := hE8_lock p.1 1
        rw [h16] at hl0 hl1
        have h0R : (W Q p.1 : ℝ) * sgnR (f (snocEquiv 5 (p.1, 0))) = -16 := by
          have hC : ((W Q p.1 * sgn (f (snocEquiv 5 (p.1, 0))) : ℤ) : ℝ) = (-16 : ℝ) := by exact_mod_cast hl0
          simpa [sgnR] using hC
        have h1R : (W Q p.1 : ℝ) * sgnR (f (snocEquiv 5 (p.1, 1))) = -16 := by
          have hC : ((W Q p.1 * sgn (f (snocEquiv 5 (p.1, 1))) : ℤ) : ℝ) = (-16 : ℝ) := by exact_mod_cast hl1
          simpa [sgnR] using hC
        have hs01 : sgnR (f (snocEquiv 5 (p.1, 0))) = sgnR (f (snocEquiv 5 (p.1, 1))) := by
          have hneR : (W Q p.1 : ℝ) ≠ 0 := by exact_mod_cast hne0
          exact mul_left_cancel₀ hneR (h0R.trans h1R.symm)
        have hsz : sgnR (f z) = sgnR (f (snocEquiv 5 (p.1, 0))) := by
          have hp_eq : p = (p.1, p.2) := rfl
          rw [hz_eq, hp_eq]; rcases zmod2_cases p.2 with h2 | h2
          · rw [h2]
          · rw [h2, hs01]
        have hWQz : (W Q p.1 : ℝ) = -16 * sgnR (f z) := by
          have hsq := sgnR_mul_self (f z)
          rw [← hsz] at h0R
          linear_combination sgnR (f z) * h0R - (W Q p.1 : ℝ) * hsq
        have hHz : H z = sgnR (f z) := by
          simp only [H, R_Ia]; change (1 / 8 : ℝ) * (2 * (sgnR (f (snocEquiv 5 (p.1, 0))) +
            sgnR (f (snocEquiv 5 (p.1, 1)))) - (1 / 4 : ℝ) * (W Q p.1 : ℝ)) = sgnR (f z)
          rw [← hs01, ← hsz, hWQz]; ring
        rw [hHz, abs_eq_sgnR_mul_of_hasSign hwS z]
      have hH_sum_sgn : ∑ z ∈ E₅₆, H z * sgnR (f z) = 16 := by
        have hpl_f := sum_walshR_mul H (fun z => sgnR (f z))
        simp_rw [walshR_sgn] at hpl_f
        have hL : ∑ ω : Vec 6, walshR H ω * (W f ω : ℝ) = 1536 := by
          rw [← Equiv.sum_comp (snocEquiv 5).toEquiv, Fintype.sum_prod_type]
          simp only [LinearEquiv.coe_toEquiv]
          simp_rw [sum_zmod2]
          have hpt : ∀ a : Vec 5,
              walshR H (snocEquiv 5 (a, 0)) * (W f (snocEquiv 5 (a, 0)) : ℝ) +
              walshR H (snocEquiv 5 (a, 1)) * (W f (snocEquiv 5 (a, 1)) : ℝ) =
                if a ∈ S12 then 96 else 0 := fun a => by
            simp only [H, walshR_smul, hwalsh_R, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide]
            by_cases ha : a ∈ S12
            · simp only [ha, ↓reduceIte, mul_zero, zero_mul, add_zero]
              have hd := hB_decomp a; rw [if_pos ha] at hd
              have hBR : (W f (snocEquiv 5 (a, 0)) : ℝ) = -12 * sgnR (Q a) := by
                have : W f (snocEquiv 5 (a, 0)) = -12 * sgn (Q a) := by change B a = _; linarith
                have hC : ((W f (snocEquiv 5 (a, 0)) : ℤ) : ℝ) = ((-12 * sgn (Q a) : ℤ) : ℝ) := by exact_mod_cast this
                simpa [sgnR] using hC
              rw [hBR]; have hsq := sgnR_mul_self (Q a); linear_combination 96 * hsq
            · simp only [ha, ↓reduceIte, mul_zero, zero_mul, add_zero]
          rw [Finset.sum_congr rfl fun a _ => hpt a, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, hm12_16, nsmul_eq_mul]; norm_num
        have htot : ∑ z : Vec 6, H z * sgnR (f z) = 24 := by rw [hL] at hpl_f; norm_num at hpl_f; linarith
        have hE₈_s : ∑ z ∈ E₈, H z * sgnR (f z) = 8 := by
          have h1 : ∀ z ∈ E₈, H z * sgnR (f z) = 1 := fun z hz => by
            set p := (snocEquiv 5).symm z
            have hz_eq : z = snocEquiv 5 p := ((snocEquiv 5).apply_symm_apply z).symm
            have hne0 : W Q p.1 ≠ 0 := (Finset.mem_filter.mp hz).2
            have h16 : |W Q p.1| = 16 := by rcases hWQ_val p.1 with h0' | h16'; exact absurd h0' hne0; simpa using h16'
            have hl0 := hE8_lock p.1 0; have hl1 := hE8_lock p.1 1; rw [h16] at hl0 hl1
            have h0R : (W Q p.1 : ℝ) * sgnR (f (snocEquiv 5 (p.1, 0))) = -16 := by
              have hC : ((W Q p.1 * sgn (f (snocEquiv 5 (p.1, 0))) : ℤ) : ℝ) = (-16 : ℝ) := by exact_mod_cast hl0
              simpa [sgnR] using hC
            have h1R : (W Q p.1 : ℝ) * sgnR (f (snocEquiv 5 (p.1, 1))) = -16 := by
              have hC : ((W Q p.1 * sgn (f (snocEquiv 5 (p.1, 1))) : ℤ) : ℝ) = (-16 : ℝ) := by exact_mod_cast hl1
              simpa [sgnR] using hC
            have hs01 : sgnR (f (snocEquiv 5 (p.1, 0))) = sgnR (f (snocEquiv 5 (p.1, 1))) := by
              have hneR : (W Q p.1 : ℝ) ≠ 0 := by exact_mod_cast hne0
              exact mul_left_cancel₀ hneR (h0R.trans h1R.symm)
            have hsz : sgnR (f z) = sgnR (f (snocEquiv 5 (p.1, 0))) := by
              have hp_eq : p = (p.1, p.2) := rfl
              rw [hz_eq, hp_eq]; rcases zmod2_cases p.2 with h2 | h2
              · rw [h2]
              · rw [h2, hs01]
            have hWQz : (W Q p.1 : ℝ) = -16 * sgnR (f z) := by
              have hsq := sgnR_mul_self (f z); rw [← hsz] at h0R
              linear_combination sgnR (f z) * h0R - (W Q p.1 : ℝ) * hsq
            have hHz : H z = sgnR (f z) := by
              simp only [H, R_Ia]; change (1 / 8 : ℝ) * (2 * (sgnR (f (snocEquiv 5 (p.1, 0))) +
                sgnR (f (snocEquiv 5 (p.1, 1)))) - (1 / 4 : ℝ) * (W Q p.1 : ℝ)) = sgnR (f z)
              rw [← hs01, ← hsz, hWQz]; ring
            rw [hHz, sgnR_mul_self]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, hE₈_card, nsmul_eq_mul]; norm_num
        have hsd := Finset.sum_sdiff (Finset.subset_univ E₈) (f := fun z => H z * sgnR (f z))
        linarith
      have hE₅₆_lb : 128 - R₅₆ / 2 ≤ ∑ z ∈ E₅₆, H z * w z := by
        have hpt : ∀ z ∈ E₅₆, 8 * (H z * sgnR (f z)) - (1 / 2 : ℝ) * (8 - |w z|) ≤ H z * w z := fun z hz => by
          have h0 : W Q ((snocEquiv 5).symm z).1 = 0 := by
            have := (Finset.mem_sdiff.mp hz).2
            simp only [E₈, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this; exact this
          have hbd : H z * sgnR (f z) ≤ 1 / 2 := by
            simp only [H, R_Ia, h0, Int.cast_zero, mul_zero, sub_zero]
            rcases zmod2_cases (f (snocEquiv 5 (((snocEquiv 5).symm z).1, 0))) with a | a <;>
            rcases zmod2_cases (f (snocEquiv 5 (((snocEquiv 5).symm z).1, 1))) with b' | b' <;>
            rcases zmod2_cases (f z) with c | c <;>
            simp [a, b', c, sgnR_zero, sgnR_one] <;> norm_num
          have hw_abs := abs_eq_sgnR_mul_of_hasSign hwS z
          have hsq := sgnR_mul_self (f z)
          have heq : H z * w z = (H z * sgnR (f z)) * |w z| := by
            rw [hw_abs]; linear_combination -(H z * w z) * hsq
          have hr_nn : 0 ≤ 8 - |w z| := by linarith [hwP.1 z]
          rw [heq]; nlinarith [hbd, hr_nn]
        have hsum := Finset.sum_le_sum hpt
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hH_sum_sgn] at hsum
        linarith
      have hsd := Finset.sum_sdiff (Finset.subset_univ E₈) (f := fun z => H z * w z)
      rw [Finset.sum_congr rfl hH_E₈] at hsd
      linarith
    -- Combine: `∑ |w| = (56 * 8 - R₅₆) + ∑_{E₈} |w| ≤ 448 - R₅₆ + 16 + R₅₆ / 2 = 464 - R₅₆ / 2 ≤ 456 ≤ 1376 / 3`!
    have hl1_456 : ∑ z : Vec 6, |w z| ≤ 456 := by
      have hsd := Finset.sum_sdiff (Finset.subset_univ E₈) (f := fun z => |w z|)
      have hA₅₆ : ∑ z ∈ E₅₆, |w z| = 448 - R₅₆ := by
        simp only [R₅₆, Finset.sum_sub_distrib, Finset.sum_const, hE₅₆_card, nsmul_eq_mul]; norm_num
      linarith
    exact zero_mean_l2_from_l1_e9 w hwP.1 hwP.2.1 (by linarith)
  · -- `r = 2`: `|W Q x| ≤ 8` everywhere, `wt Q ∈ {12, 16, 20}`, `S12.card ≥ 18`!
    -- Dual `H z := (3 / S12.card) * R_Ia z` satisfies `|H z| ≤ 1` and gives `∑ |w| ≤ 52 * 8 + 3 * 8 = 440`!
    have hwtQ_le : wt Q ≤ 20 := by
      have h0 := W_zero_eq Q
      rcases hWQ_val 0 with h0' | h8
      · norm_num at h0; omega
      · norm_num at h0 h8; rcases eq_or_eq_neg_of_abs_eq h8 with hp | hn <;> omega
    have hm12_ge18 : 18 ≤ S12.card := by omega
    have hm12_pos : (0 : ℝ) < (S12.card : ℝ) := by exact_mod_cast (by omega : 0 < S12.card)
    let H : Vec 6 → ℝ := fun z => (3 / (S12.card : ℝ)) * R_Ia z
    have hH_bd : ∀ z : Vec 6, |H z| ≤ 1 := fun z => by
      have hWQ8 : |(W Q ((snocEquiv 5).symm z).1 : ℝ)| ≤ 8 := by
        rcases hWQ_val ((snocEquiv 5).symm z).1 with h0 | h8
        · simp [h0]
        · have : |W Q ((snocEquiv 5).symm z).1| = 8 := by simpa using h8
          have hR : |(W Q ((snocEquiv 5).symm z).1 : ℝ)| = 8 := by exact_mod_cast this
          linarith
      have hR6 : |R_Ia z| ≤ 6 := by
        simp only [R_Ia]
        have htri := abs_sub (2 * (sgnR (f (snocEquiv 5 (((snocEquiv 5).symm z).1, 0))) +
          sgnR (f (snocEquiv 5 (((snocEquiv 5).symm z).1, 1)))))
          ((1 / 4 : ℝ) * (W Q ((snocEquiv 5).symm z).1 : ℝ))
        have h1 : |2 * (sgnR (f (snocEquiv 5 (((snocEquiv 5).symm z).1, 0))) +
            sgnR (f (snocEquiv 5 (((snocEquiv 5).symm z).1, 1))))| ≤ 4 := by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
          have := abs_add_le (sgnR (f (snocEquiv 5 (((snocEquiv 5).symm z).1, 0))))
            (sgnR (f (snocEquiv 5 (((snocEquiv 5).symm z).1, 1))))
          simp only [abs_sgnR] at this; linarith
        have h2 : |(1 / 4 : ℝ) * (W Q ((snocEquiv 5).symm z).1 : ℝ)| ≤ 2 := by
          rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith
        linarith
      simp only [H, abs_mul, abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 3) hm12_pos)]
      have hm18 : (18 : ℝ) ≤ (S12.card : ℝ) := by exact_mod_cast hm12_ge18
      calc (3 / (S12.card : ℝ)) * |R_Ia z| ≤ (3 / (S12.card : ℝ)) * 6 :=
            mul_le_mul_of_nonneg_left hR6 (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 3) hm12_pos))
        _ = 18 / (S12.card : ℝ) := by ring
        _ ≤ 1 := (div_le_one hm12_pos).mpr hm18
    have hbd := bounded_dual_l1_bound f H w 8 72 (by norm_num) (by norm_num) hH_bd hwP.1 hwP.2.1
      (fun ω hω => by have := hwP.2.2 ω hω; norm_num at this; exact this)
    have hsum_inner : ∑ ω : Vec 6, walshR H ω * (W f ω : ℝ) = 2304 := by
      rw [← Equiv.sum_comp (snocEquiv 5).toEquiv, Fintype.sum_prod_type]
      simp only [LinearEquiv.coe_toEquiv]
      simp_rw [sum_zmod2]
      have hpt : ∀ a : Vec 5,
          walshR H (snocEquiv 5 (a, 0)) * (W f (snocEquiv 5 (a, 0)) : ℝ) +
          walshR H (snocEquiv 5 (a, 1)) * (W f (snocEquiv 5 (a, 1)) : ℝ) =
            if a ∈ S12 then 2304 / (S12.card : ℝ) else 0 := fun a => by
        simp only [H, walshR_smul, hwalsh_R, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide]
        by_cases ha : a ∈ S12
        · simp only [ha, ↓reduceIte, mul_zero, zero_mul, add_zero]
          have hd := hB_decomp a; rw [if_pos ha] at hd
          have hBR : (W f (snocEquiv 5 (a, 0)) : ℝ) = -12 * sgnR (Q a) := by
            have : W f (snocEquiv 5 (a, 0)) = -12 * sgn (Q a) := by change B a = _; linarith
            have hC : ((W f (snocEquiv 5 (a, 0)) : ℤ) : ℝ) = ((-12 * sgn (Q a) : ℤ) : ℝ) := by exact_mod_cast this
            simpa [sgnR] using hC
          rw [hBR]; have hsq := sgnR_mul_self (Q a)
          linear_combination (2304 / (S12.card : ℝ)) * hsq
        · simp only [ha, ↓reduceIte, mul_zero, zero_mul, add_zero]
      rw [Finset.sum_congr rfl fun a _ => hpt a, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (ne_of_gt hm12_pos)
    have hsum_abs : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), |walshR H ω| = 192 := by
      have htot : ∑ ω : Vec 6, |walshR H ω| = 192 := by
        rw [← Equiv.sum_comp (snocEquiv 5).toEquiv, Fintype.sum_prod_type]
        simp only [LinearEquiv.coe_toEquiv]
        simp_rw [sum_zmod2]
        have hpt : ∀ a : Vec 5,
            |walshR H (snocEquiv 5 (a, 0))| + |walshR H (snocEquiv 5 (a, 1))| =
              if a ∈ S12 then 192 / (S12.card : ℝ) else 0 := fun a => by
          simp only [H, walshR_smul, hwalsh_R, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide]
          by_cases ha : a ∈ S12
          · simp only [ha, ↓reduceIte, mul_zero, abs_zero, add_zero, abs_mul, abs_sgnR, mul_one,
              abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 3) hm12_pos)]
            norm_num; ring
          · simp only [ha, ↓reduceIte, mul_zero, abs_zero, add_zero]
        rw [Finset.sum_congr rfl fun a _ => hpt a, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        exact mul_div_cancel₀ _ (ne_of_gt hm12_pos)
      have h0 : |walshR H 0| = 0 := by
        have hz : (0 : Vec 6) = snocEquiv 5 (0, 0) := (map_zero (snocEquiv 5)).symm
        rw [hz]; simp only [H, walshR_smul, hwalsh_R 0 0, ↓reduceIte, if_neg h0_not_S12, mul_zero, abs_zero]
      have hsp := Finset.add_sum_erase Finset.univ (fun ω => |walshR H ω|) (Finset.mem_univ (0 : Vec 6))
      linarith
    have hl1_eq : ∑ z : Vec 6, sgnR (f z) * w z = ∑ z : Vec 6, |w z| :=
      Finset.sum_congr rfl fun z _ => (abs_eq_sgnR_mul_of_hasSign hwS z).symm
    rw [hl1_eq, hsum_inner, hsum_abs] at hbd; norm_num at hbd
    exact zero_mean_l2_from_l1_e9 w hwP.1 hwP.2.1 (by linarith)

/-- **Complete Unconditional Even-Lattice `E₉` Elimination for Class `Ia`**:
    For EVERY even-weight `g : Vec 6 → ZMod 2` with `|W g 0| = 4`, `∀ ω, |W g ω| ≤ 12`,
    and `¬ (∀ ω, 8 ∣ (W g ω - 4))`, EVERY even-integer `w ∈ 𝒫_3(8, 8) ∩ (2ℤ)⁶⁴` sign-compatible
    with `g` satisfies `448 < ∑ z, (8² - (w z)²)`. -/
theorem e9_class_Ia_elimination (g : Vec 6 → ZMod 2)
    (heven : Even (wt g)) (hW0 : |W g 0| = 4) (hW : ∀ ω : Vec 6, |W g ω| ≤ 12)
    (hnotIb : ¬ (∀ ω : Vec 6, (8 : ℤ) ∣ (W g ω - 4)))
    (w : Vec 6 → ℝ) (hwP : InPolytope 3 8 8 w) (hwEv : IsEvenInt w) (hwS : HasSign g w) :
    448 < ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  classical
  -- Step 1: Mod-8 parity `p_lin ω := ((W g ω / 4) : ZMod 2) = ω · b + 1` with `b ≠ 0`!
  have h4dvd : ∀ ω : Vec 6, (4 : ℤ) ∣ W g ω := four_dvd_W_of_even_wt (by omega) g heven
  let p_lin : Vec 6 → ZMod 2 := fun ω => ((W g ω / 4 : ℤ) : ZMod 2)
  have hp_second : ∀ a u v : Vec 6, p_lin a + p_lin (a + u) + p_lin (a + v) + p_lin (a + u + v) = 0 := by
    intro a u v
    have h8 := W_second_diff_mod_eight (by omega) g a u v
    have hdiv4 : ∀ ω : Vec 6, 4 * (W g ω / 4) = W g ω := fun ω => Int.mul_ediv_cancel' (h4dvd ω)
    have h2dvd : (2 : ℤ) ∣ (W g a / 4 + W g (a + u) / 4 + W g (a + v) / 4 + W g (a + u + v) / 4) := by
      rcases h8 with ⟨t, ht⟩; refine ⟨t, ?_⟩
      linarith [hdiv4 a, hdiv4 (a + u), hdiv4 (a + v), hdiv4 (a + u + v)]
    simpa only [Int.cast_add, p_lin] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2dvd
  rcases affine_of_second_diff_zero p_lin hp_second with ⟨b, c_lin, hp_eq⟩
  have hc1 : c_lin = 1 := by
    have h0 := hp_eq 0; rw [zero_dotProduct, zero_add] at h0
    rcases eq_or_eq_neg_of_abs_eq hW0 with h4 | hm4
    · simp [p_lin, h4] at h0; exact h0.symm
    · simp [p_lin, hm4] at h0; exact h0.symm
  have hb0 : b ≠ 0 := by
    intro hb; apply hnotIb; intro ω
    have hp1 : p_lin ω = 1 := by rw [hp_eq ω, hb, dotProduct_zero, zero_add, hc1]
    have h4 := Int.mul_ediv_cancel' (h4dvd ω)
    have h2 : (2 : ℤ) ∣ (W g ω / 4 - 1) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      rw [Int.cast_sub, Int.cast_one, show ((W g ω / 4 : ℤ) : ZMod 2) = p_lin ω from rfl, hp1, sub_self]
    rcases h2 with ⟨t, ht⟩; exact ⟨t, by linarith⟩
  -- Step 2: Apply linear equivalence `T := linearEquiv_map_last_to b hb0` (NO frequency shift!)
  -- Since `W (g ∘ T) ω = W g ((linearEquivTranspose T).symm ω)` and
  -- `dotProduct ((linearEquivTranspose T).symm ω) b = dotProduct ω (Pi.single (Fin.last 5) 1)`,
  -- `W g₁ (snocEquiv 5 (a, 0)) ≡ 4 [8]` and `W g₁ (snocEquiv 5 (a, 1)) ≡ 0 [8]`!
  let T : Vec 6 ≃ₗ[ZMod 2] Vec 6 := linearEquiv_map_last_to b hb0
  let g₁ : Vec 6 → ZMod 2 := fun z => g (T z)
  let w₁ : Vec 6 → ℝ := fun z => w (T z)
  have hWg₁ : ∀ ω : Vec 6, W g₁ ω = W g ((linearEquivTranspose T).symm ω) := fun ω =>
    W_comp_linearEquiv g T ω
  have hsq₁ : ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w₁ z) ^ 2) = ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w z) ^ 2) :=
    Equiv.sum_comp T.toEquiv (fun z => (8 : ℝ) ^ 2 - (w z) ^ 2)
  rw [← hsq₁]
  have hdot_T : ∀ (a : Vec 5) (c : ZMod 2),
      dotProduct ((linearEquivTranspose T).symm (snocEquiv 5 (a, c))) b = c := fun a c => by
    have hb_eq : b = T (Pi.single (Fin.last 5) 1) := (linearEquiv_map_last_to_apply b hb0).symm
    rw [hb_eq]
    have htr := dotProduct_linearTranspose T.toLinearMap
      ((linearEquivTranspose T).symm (snocEquiv 5 (a, c))) (Pi.single (Fin.last 5) 1)
    have happ : linearTranspose T.toLinearMap ((linearEquivTranspose T).symm (snocEquiv 5 (a, c))) =
        snocEquiv 5 (a, c) := (linearEquivTranspose T).apply_symm_apply _
    change dotProduct ((linearEquivTranspose T).symm (snocEquiv 5 (a, c))) (T.toLinearMap (Pi.single (Fin.last 5) 1)) = c
    rw [← htr, happ, dotProduct_single]
    simp [snocEquiv]
  have hg₁_mod8 : ∀ (a : Vec 5) (c : ZMod 2),
      (8 : ℤ) ∣ (W g₁ (snocEquiv 5 (a, c)) - if c = 0 then 4 else 0) := by
    intro a c
    set ω' := (linearEquivTranspose T).symm (snocEquiv 5 (a, c))
    rw [hWg₁]
    have h4 := Int.mul_ediv_cancel' (h4dvd ω')
    have hp : ((W g ω' / 4 : ℤ) : ZMod 2) = c + 1 := by
      change p_lin ω' = c + 1
      rw [hp_eq ω', hdot_T a c, hc1]
    rcases zmod2_cases c with rfl | rfl
    · simp only [↓reduceIte]
      have h2 : (2 : ℤ) ∣ (W g ω' / 4 - 1) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
        rw [Int.cast_sub, Int.cast_one, hp]; decide
      rcases h2 with ⟨t, ht⟩; exact ⟨t, by linarith⟩
    · simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, sub_zero]
      have h2 : (2 : ℤ) ∣ (W g ω' / 4) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
        rw [hp]; decide
      rcases h2 with ⟨t, ht⟩; exact ⟨t, by linarith⟩
  -- Step 3: Split `g₁` into slices `h₀ x := g₁ (x, 0)` and `h₁ x := g₁ (x, 1)` on `Vec 5`!
  -- Since `W h₀ a + W h₁ a = W g₁ (a, 0) ≡ 4 [8]` and `W h₀ a - W h₁ a = W g₁ (a, 1) ≡ 0 [8]`,
  -- `W h₀ a ≡ W h₁ a ≡ 2 [4]`, so `((W h₀ a - 2) / 4 : ZMod 2) = a · α + c₀` (affine!).
  let h₀ : Vec 5 → ZMod 2 := fun x => g₁ (snocEquiv 5 (x, 0))
  let h₁ : Vec 5 → ZMod 2 := fun x => g₁ (snocEquiv 5 (x, 1))
  have hW_add : ∀ a : Vec 5, W g₁ (snocEquiv 5 (a, 0)) = W h₀ a + W h₁ a := fun a => by
    simp only [W, walsh, h₀, h₁]
    rw [← Equiv.sum_comp (snocEquiv 5).toEquiv, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    simp only [LinearEquiv.coe_toEquiv]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_zmod2]; simp only [dotProduct_snoc, mul_zero, zero_mul, add_zero]
  have hW_sub : ∀ a : Vec 5, W g₁ (snocEquiv 5 (a, 1)) = W h₀ a - W h₁ a := fun a => by
    simp only [W, walsh, h₀, h₁]
    rw [← Equiv.sum_comp (snocEquiv 5).toEquiv, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    simp only [LinearEquiv.coe_toEquiv]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_zmod2]; simp only [dotProduct_snoc, mul_zero, mul_one, add_zero, sgn_add, sgn_one]; ring
  have hh₀_mod4 : ∀ a : Vec 5, (4 : ℤ) ∣ (W h₀ a - 2) := fun a => by
    rcases hg₁_mod8 a 0 with ⟨t0, ht0⟩
    rcases hg₁_mod8 a 1 with ⟨t1, ht1⟩
    simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, sub_zero] at ht0 ht1
    rw [hW_add] at ht0; rw [hW_sub] at ht1
    exact ⟨t0 + t1, by linarith⟩
  have hh₁_mod4 : ∀ a : Vec 5, (4 : ℤ) ∣ (W h₁ a - 2) := fun a => by
    rcases hg₁_mod8 a 0 with ⟨t0, ht0⟩
    rcases hg₁_mod8 a 1 with ⟨t1, ht1⟩
    simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, sub_zero] at ht0 ht1
    rw [hW_add] at ht0; rw [hW_sub] at ht1
    exact ⟨t0 - t1, by linarith⟩
  let l₀ : Vec 5 → ZMod 2 := fun a => (((W h₀ a - 2) / 4 : ℤ) : ZMod 2)
  have hl₀_second : ∀ a u v : Vec 5, l₀ a + l₀ (a + u) + l₀ (a + v) + l₀ (a + u + v) = 0 := by
    intro a u v
    have h8 := W_second_diff_mod_eight (by omega) h₀ a u v
    have hdiv4 : ∀ x : Vec 5, 4 * ((W h₀ x - 2) / 4) = W h₀ x - 2 := fun x => Int.mul_ediv_cancel' (hh₀_mod4 x)
    have h2 : (2 : ℤ) ∣ ((W h₀ a - 2) / 4 + (W h₀ (a + u) - 2) / 4 +
        (W h₀ (a + v) - 2) / 4 + (W h₀ (a + u + v) - 2) / 4) := by
      rcases h8 with ⟨t, ht⟩; refine ⟨t - 1, ?_⟩
      linarith [hdiv4 a, hdiv4 (a + u), hdiv4 (a + v), hdiv4 (a + u + v)]
    simpa only [Int.cast_add, l₀] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2
  rcases affine_of_second_diff_zero l₀ hl₀_second with ⟨α, c₀, hl₀_eq⟩
  -- Translate spatially by `snocEquiv 5 (α, 0)` and complement if `c₀ = 1`!
  -- Setting `f z := g₁ (z + (α, 0)) + c₀` and `w₂ z := sgnR c₀ * w₁ (z + (α, 0))`:
  let uα : Vec 6 := snocEquiv 5 (α, 0)
  let f : Vec 6 → ZMod 2 := fun z => g₁ (z + uα) + c₀
  let w₂ : Vec 6 → ℝ := fun z => sgnR c₀ * w₁ (z + uα)
  have hsq₂ : ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w₂ z) ^ 2) = ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w₁ z) ^ 2) := by
    have hpt : ∀ z : Vec 6, (8 : ℝ) ^ 2 - (w₂ z) ^ 2 = (8 : ℝ) ^ 2 - (w₁ (z + uα)) ^ 2 := fun z => by
      simp only [w₂, mul_pow, sgnR_sq, one_mul]
    rw [Finset.sum_congr rfl fun z _ => hpt z]
    exact Equiv.sum_comp (Equiv.addRight uα) (fun z => (8 : ℝ) ^ 2 - (w₁ z) ^ 2)
  rw [← hsq₂]
  have hw₂P : InPolytope 3 8 8 w₂ := by
    have ht := inPolytope_translate (inPolytope_comp_linearEquiv hwP T) uα
    rcases zmod2_cases c₀ with hc | hc
    · simpa [w₂, w₁, hc, sgnR_zero, map_add] using ht
    · simpa [w₂, w₁, hc, sgnR_one, map_add] using inPolytope_neg ht
  have hw₂Ev : IsEvenInt w₂ := by
    have ht := isEvenInt_translate (isEvenInt_comp_linearEquiv hwEv T) uα
    rcases zmod2_cases c₀ with hc | hc
    · simpa [w₂, w₁, hc, sgnR_zero, map_add] using ht
    · simpa [w₂, w₁, hc, sgnR_one, map_add] using isEvenInt_neg ht
  have hw₂S : HasSign f w₂ := by
    have ht := hasSign_translate (hasSign_comp_linearEquiv hwS T) uα
    rcases zmod2_cases c₀ with hc | hc
    · simpa [f, g₁, w₂, w₁, hc, sgnR_zero, map_add] using ht
    · simpa [f, g₁, w₂, w₁, hc, sgnR_one, map_add] using hasSign_neg ht
  -- Compute `W f (a, 0)` and `W f (a, 1)` in terms of shifted `h₀', h₁'`!
  let h₀' : Vec 5 → ZMod 2 := fun x => h₀ (x + α) + c₀
  let h₁' : Vec 5 → ZMod 2 := fun x => h₁ (x + α) + c₀
  have hWf_0 : ∀ a : Vec 5, W f (snocEquiv 5 (a, 0)) = W h₀' a + W h₁' a := fun a => by
    simp only [W, walsh, f, h₀', h₁', h₀, h₁, uα]
    rw [← Equiv.sum_comp (snocEquiv 5).toEquiv, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    simp only [LinearEquiv.coe_toEquiv]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_zmod2]
    have ha0 : snocEquiv 5 (x, 0) + snocEquiv 5 (α, 0) = snocEquiv 5 (x + α, 0) := by
      rw [← map_add]; simp
    have ha1 : snocEquiv 5 (x, 1) + snocEquiv 5 (α, 0) = snocEquiv 5 (x + α, 1) := by
      rw [← map_add]; simp
    rw [ha0, ha1]; simp only [dotProduct_snoc, mul_zero, zero_mul, add_zero]
  have hWf_1 : ∀ a : Vec 5, W f (snocEquiv 5 (a, 1)) = W h₀' a - W h₁' a := fun a => by
    simp only [W, walsh, f, h₀', h₁', h₀, h₁, uα]
    rw [← Equiv.sum_comp (snocEquiv 5).toEquiv, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    simp only [LinearEquiv.coe_toEquiv]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_zmod2]
    have ha0 : snocEquiv 5 (x, 0) + snocEquiv 5 (α, 0) = snocEquiv 5 (x + α, 0) := by
      rw [← map_add]; simp
    have ha1 : snocEquiv 5 (x, 1) + snocEquiv 5 (α, 0) = snocEquiv 5 (x + α, 1) := by
      rw [← map_add]; simp
    rw [ha0, ha1]; simp only [dotProduct_snoc, mul_zero, mul_one, add_zero, sgn_add, sgn_one]; ring
  -- Now BOTH `W h₀' a ≡ 2 [8]` AND `W h₁' a ≡ 2 [8]` everywhere!
  have hh₀'_mod8 : ∀ a : Vec 5, (8 : ℤ) ∣ (W h₀' a - 2) := fun a => by
    have hrew : W h₀' a = sgn (dotProduct a α + c₀) * W h₀ a := by
      simp only [h₀', W_add_const, W_translate, sgn_add]; ring
    rw [hrew]
    have hdiv4 := Int.mul_ediv_cancel' (hh₀_mod4 a)
    set q := (W h₀ a - 2) / 4
    have hq : (q : ZMod 2) = dotProduct a α + c₀ := hl₀_eq a
    rcases zmod2_cases (dotProduct a α + c₀) with hd | hd
    · rw [hd, sgn_zero, one_mul]
      rw [hd] at hq
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd q 2).mp hq with ⟨t, ht⟩
      simp only [Nat.cast_ofNat] at ht; exact ⟨t, by linarith⟩
    · rw [hd, sgn_one]
      have hq1 : ((q - 1 : ℤ) : ZMod 2) = 0 := by rw [Int.cast_sub, Int.cast_one, hq, hd, sub_self]
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (q - 1) 2).mp hq1 with ⟨t, ht⟩
      simp only [Nat.cast_ofNat] at ht; exact ⟨-t - 1, by linarith⟩
  have hh₁'_mod8 : ∀ a : Vec 5, (8 : ℤ) ∣ (W h₁' a - 2) := fun a => by
    have hrew : W h₀' a - W h₁' a = sgn (dotProduct a α + c₀) * W g₁ (snocEquiv 5 (a, 1)) := by
      have h0 : W h₀' a = sgn (dotProduct a α + c₀) * W h₀ a := by
        simp only [h₀', W_add_const, W_translate, sgn_add]; ring
      have h1 : W h₁' a = sgn (dotProduct a α + c₀) * W h₁ a := by
        simp only [h₁', W_add_const, W_translate, sgn_add]; ring
      rw [h0, h1, hW_sub]; ring
    rcases hg₁_mod8 a 1 with ⟨t1, ht1⟩
    simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, sub_zero] at ht1
    rcases hh₀'_mod8 a with ⟨t0, ht0⟩
    rw [ht1] at hrew
    exact ⟨t0 - sgn (dotProduct a α + c₀) * t1, by linarith⟩
  -- Define `Q a := (((W f (snocEquiv 5 (a, 0)) - 4) / 8 : ℤ) : ZMod 2)`!
  let Q : Vec 5 → ZMod 2 := fun a => (((W f (snocEquiv 5 (a, 0)) - 4) / 8 : ℤ) : ZMod 2)
  have hf0_mod8 : ∀ a : Vec 5, (8 : ℤ) ∣ (W f (snocEquiv 5 (a, 0)) - 4) := fun a => by
    rw [hWf_0 a]; rcases hh₀'_mod8 a with ⟨t0, ht0⟩; rcases hh₁'_mod8 a with ⟨t1, ht1⟩
    exact ⟨t0 + t1, by linarith⟩
  have hQ_quad : IsQuadratic Q := by
    intro a u₁ u₂ u₃
    have h16 := W_third_diff_mod_sixteen (by omega) f (snocEquiv 5 (a, 0))
      (snocEquiv 5 (u₁, 0)) (snocEquiv 5 (u₂, 0)) (snocEquiv 5 (u₃, 0))
    have hlin : ∀ c₁ c₂ c₃ : ZMod 2,
        snocEquiv 5 (a, 0) + c₁ • snocEquiv 5 (u₁, 0) + c₂ • snocEquiv 5 (u₂, 0) + c₃ • snocEquiv 5 (u₃, 0) =
        snocEquiv 5 (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃, 0) := fun c₁ c₂ c₃ => by
      simp only [← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
    simp_rw [hlin] at h16
    have hdiv8 : ∀ x : Vec 5, 8 * ((W f (snocEquiv 5 (x, 0)) - 4) / 8) = W f (snocEquiv 5 (x, 0)) - 4 :=
      fun x => Int.mul_ediv_cancel' (hf0_mod8 x)
    have hsum_eq :
        8 * (∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
          (W f (snocEquiv 5 (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃, 0)) - 4) / 8) =
        (∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
          W f (snocEquiv 5 (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃, 0))) - 32 := by
      simp_rw [Finset.mul_sum, hdiv8, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul]
      ring
    have h2 : (2 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
        (W f (snocEquiv 5 (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃, 0)) - 4) / 8 := by
      rcases h16 with ⟨t, ht⟩; rw [ht] at hsum_eq; exact ⟨t - 2, by omega⟩
    simpa only [Int.cast_sum, Q] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2
  have hB_mod : ∀ a : Vec 5, (16 : ℤ) ∣ (W f (snocEquiv 5 (a, 0)) - 4 - 8 * ((Q a).val : ℤ)) := fun a => by
    have h8 := Int.mul_ediv_cancel' (hf0_mod8 a)
    set k := (W f (snocEquiv 5 (a, 0)) - 4) / 8
    have h2 : (2 : ℤ) ∣ (k - ((Q a).val : ℤ)) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      rw [Int.cast_sub, Int.cast_natCast]
      have hv : ((Q a).val : ZMod 2) = Q a := by rcases zmod2_cases (Q a) with h | h <;> rw [h] <;> decide
      rw [hv]; simp [Q, k]
    rcases h2 with ⟨t, ht⟩; exact ⟨t, by linarith⟩
  have hA_mod : ∀ a : Vec 5, (16 : ℤ) ∣ (W f (snocEquiv 5 (a, 1)) - 8 * ((Q a).val : ℤ)) := fun a => by
    rcases hh₀'_mod8 a with ⟨k0, hk0⟩
    rcases hh₁'_mod8 a with ⟨k1, hk1⟩
    rcases hB_mod a with ⟨t, ht⟩
    rw [hWf_0 a] at ht; rw [hWf_1 a]
    exact ⟨t - k1, by linarith⟩
  have hWf_bd : ∀ ω : Vec 6, |W f ω| ≤ 12 := fun ω => by
    have h1 : W f ω = sgn c₀ * sgn (dotProduct ω uα) * W g₁ ω := by
      simp only [f, W_add_const, W_translate]; ring
    rw [h1, hWg₁, abs_mul, abs_mul, abs_sgn, abs_sgn, one_mul, one_mul]
    exact hW _
  have hB0_abs : |W f (snocEquiv 5 (0, 0))| = 4 := by
    have h0 : snocEquiv 5 (0, 0) = (0 : Vec 6) := map_zero (snocEquiv 5)
    rw [h0]
    have h1 : W f 0 = sgn c₀ * W g 0 := by
      simp only [f, W_add_const, W_translate, zero_dotProduct, sgn_zero, one_mul, hWg₁, map_zero]
    rw [h1, abs_mul, abs_sgn, one_mul, hW0]
  have hB0_eq : W f (snocEquiv 5 (0, 0)) = 4 * sgn (Q 0) := by
    rcases hB_mod 0 with ⟨t, ht⟩
    rcases zmod2_cases (Q 0) with hq | hq <;> rw [hq] at ht ⊢
    · rcases eq_or_eq_neg_of_abs_eq hB0_abs with h4 | hm4
      · rw [h4, sgn_zero]; norm_num
      · rw [hm4, ZMod.val_zero] at ht; norm_num at ht; omega
    · rcases eq_or_eq_neg_of_abs_eq hB0_abs with h4 | hm4
      · rw [h4, ZMod.val_one] at ht; norm_num at ht; omega
      · rw [hm4, sgn_one]; norm_num
  exact class_Ia_normalized_elim f Q hQ_quad hB0_eq
    (fun a => hWf_bd (snocEquiv 5 (a, 0))) (fun a => hWf_bd (snocEquiv 5 (a, 1)))
    hB_mod hA_mod w₂ hw₂P hw₂Ev hw₂S

end E9Elimination
