import E9Elimination.Walsh
import E9Elimination.Quadratic
import E9Elimination.Balanced2nMain
import NLB12Unrestricted.AxDivisibility
import NLB12Unrestricted.PoissonRM
import NLB12Unrestricted.CaseAUnrestricted
import NLB12Degree7.KasamiTokura

/-!
# Spectral Classification, Fiber Rigidity, and Rank Barriers for the `g_{2k}` Lifting Target

Analyzes Paper 10 Theorem 6's exact unbalanced `(2k)`-variable lifting target:
  `g : Vec (2*k) → ZMod 2` with `∀ a, |W g (a, 0)| ≤ 4` and `∀ a b, b ≠ 0 → |W g (a, b)| ≤ 2^k + 4`.

Proves unconditionally for EVERY `k ≥ 4` (`2k ≥ 8`, including `g₁₀` at `k = 5`):
1. **`g2k_caseI_odd_weight_impossible`**: Case (I) (odd weight, `W g ≡ 2 [4]`) is IMPOSSIBLE.
2. **`g2k_caseIIa_eight_dvd_impossible`**: Case (IIa) (`8 ∣ W g`) is IMPOSSIBLE.
3. **`g2k_caseIIc_nonconst_p_impossible`**: Case (IIc) (`(W g / 4) mod 2` nonconstant affine,
   BOTH `α ≠ 0` and `α = 0`, ALL ranks `r`) is IMPOSSIBLE.
4. **`g2k_lifting_classification_and_rank_bound`**: Combined master theorem forcing Case (IIb)
   (`W g ≡ 4 [8]` everywhere), globally quadratic `q(ω) = ((W g ω - 4)/8) mod 2`, exact fiber
   rigidity (`W g (a, 0) = 4 * sgn(q(a, 0))`, `∑ F(x)^2 = 16`, `2^(k-1) ∣ W_{q(·,0)}`),
   and universal rank lower bound `2^(k - 3) + 2 ≤ 2^r` (forcing `r ≥ k - 2`, sharp at `g₈`!).
5. **`g10_caseIIb_r3_mod32_rigidity`**: At `2k = 10` (`g₁₀`) and `r = 3`, forces
   `32 ∣ (W g ω - 4 * sgn (q ω))` everywhere AND the off-slice zero set `Z'_s` is either empty
   or a 4-dimensional affine flat of cardinality `16`!
-/

open Finset BigOperators
open E9Elimination NLB12Unrestricted

namespace NLB12Degree7

/-! ### Helper: `splitTwoMulEquiv` dot product and zero preservation -/

private lemma splitTwoMul_dot {k : ℕ} (a b x y : Vec k) :
    dotProduct ((splitTwoMulEquiv k).symm (a, b)) ((splitTwoMulEquiv k).symm (x, y)) =
    dotProduct a x + dotProduct b y := by
  simp only [dotProduct, splitTwoMulEquiv, LinearEquiv.coe_symm_mk]
  let eAdd : Fin (k + k) ≃ Fin (2 * k) := finCongr (by omega)
  rw [← Equiv.sum_comp eAdd, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => by simp [eAdd, Fin.castAdd, i.2]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hnot : ¬ (k + i.1 < k) := by omega
    simp only [eAdd, finCongr_apply, Fin.cast_mk, Fin.natAdd, hnot, ↓reduceDIte]
    congr 1 <;> (congr 1; ext; dsimp; omega)

private lemma g2k_all_bound {k : ℕ} (_hk : 4 ≤ k) (g : Vec (2 * k) → ZMod 2)
    (hg0 : ∀ a : Vec k, |W g ((splitTwoMulEquiv k).symm (a, 0))| ≤ 4)
    (hgnz : ∀ a b : Vec k, b ≠ 0 → |W g ((splitTwoMulEquiv k).symm (a, b))| ≤ (2 : ℤ) ^ k + 4) :
    ∀ ω : Vec (2 * k), |W g ω| ≤ (2 : ℤ) ^ k + 4 := by
  intro ω
  rcases (splitTwoMulEquiv k).symm.surjective ω with ⟨⟨a, b⟩, rfl⟩
  by_cases hb : b = 0
  · subst hb
    have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ k := by positivity
    linarith [hg0 a]
  · exact hgnz a b hb

private lemma W_add_linear {m : ℕ} (g : Vec m → ZMod 2) (v ω : Vec m) :
    W (fun z => g z + dotProduct v z) ω = W g (ω + v) := by
  simp only [W, walsh]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [sgn_add, add_dotProduct, sgn_add]; ring

/-! ### Theorem 7a: Elimination of Case (I) (Odd Weight, `W g ≡ 2 [4]`) for ALL `k ≥ 4` -/

/-- **Theorem 7a (`g2k_caseI_odd_weight_impossible`, ALL `k ≥ 4`)**:
    No odd-weight Boolean function `g : Vec (2*k) → ZMod 2` (`k ≥ 4`) can satisfy
    `|W g (a, 0)| ≤ 4` and `|W g (a, b)| ≤ 2^k + 4` (`b ≠ 0`). -/
theorem g2k_caseI_odd_weight_impossible {k : ℕ} (hk : 4 ≤ k)
    (g : Vec (2 * k) → ZMod 2)
    (hg0 : ∀ a : Vec k, |W g ((splitTwoMulEquiv k).symm (a, 0))| ≤ 4)
    (hgnz : ∀ a b : Vec k, b ≠ 0 → |W g ((splitTwoMulEquiv k).symm (a, b))| ≤ (2 : ℤ) ^ k + 4)
    (hodd : ¬ Even (wt g)) : False := by
  have hall := g2k_all_bound hk g hg0 hgnz
  rcases Nat.not_even_iff_odd.mp hodd with ⟨t, ht⟩
  have hmod4 : ∀ ω : Vec (2 * k), (4 : ℤ) ∣ (W g ω - 2) := by
    intro ω
    have h := W_mod_four (by omega : 2 ≤ 2 * k) g ω
    have h2 : (4 : ℤ) ∣ (2 * (wt g : ℤ) - 2) := ⟨t, by omega⟩
    simpa [sub_add_sub_cancel] using dvd_add h h2
  have h4_2k : (4 : ℤ) ∣ (2 : ℤ) ^ k := by
    have : (2 : ℤ) ^ k = 4 * (2 : ℤ) ^ (k - 2) := by
      calc (2 : ℤ) ^ k = (2 : ℤ) ^ (2 + (k - 2)) := by rw [Nat.add_sub_of_le (by omega)]
        _ = 4 * (2 : ℤ) ^ (k - 2) := by rw [pow_add]; norm_num
    exact ⟨(2 : ℤ) ^ (k - 2), this⟩
  -- Pointwise tightened bound `|W g ω| ≤ 2^k + 2`!
  have htight : ∀ ω : Vec (2 * k), |W g ω| ≤ (2 : ℤ) ^ k + 2 := by
    intro ω
    rcases hmod4 ω with ⟨q, hq⟩
    rcases h4_2k with ⟨r, hr⟩
    have hb := hall ω
    have hW : W g ω = 4 * q + 2 := by linarith
    rw [hW, hr, abs_le] at hb ⊢
    omega
  -- At `ω = 0`: `W g 0 = 2 ∨ W g 0 = -2`!
  have hW0_pm2 : W g 0 = 2 ∨ W g 0 = -2 := by
    have h0 := hg0 0
    have hz : (splitTwoMulEquiv k).symm (0, 0) = 0 := map_zero (splitTwoMulEquiv k).symm
    rw [hz, abs_le] at h0
    rcases hmod4 0 with ⟨q, hq⟩
    omega
  -- Pick `z₀ : Vec (2 * k)` with `sgn (g z₀) = if W g 0 = 2 then 1 else -1`!
  let target : ℤ := if W g 0 = 2 then 1 else -1
  have hex_z0 : ∃ z₀ : Vec (2 * k), sgn (g z₀) = target := by
    by_contra hall_ne; push Not at hall_ne
    have hall_opp : ∀ z : Vec (2 * k), sgn (g z) = -target := fun z => by
      have hne := hall_ne z
      rcases zmod2_cases (g z) with h | h <;> simp only [target] at hne ⊢ <;> split_ifs at hne ⊢ <;>
        simp [h, sgn] at hne ⊢
    have hW0_big : W g 0 = (2 : ℤ) ^ (2 * k) * (-target) := by
      simp only [W, walsh, zero_dotProduct, sgn_zero, mul_one]
      simp_rw [hall_opp, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (16 : ℤ) ≤ (2 : ℤ) ^ (2 * k) := by
      calc (16 : ℤ) = (2 : ℤ) ^ 4 := by norm_num
        _ ≤ (2 : ℤ) ^ (2 * k) := pow_le_pow_right₀ (by decide) (by omega)
    rcases hW0_pm2 with h2 | hm2
    · simp only [target, h2, ↓reduceIte] at hW0_big; linarith
    · simp only [target, hm2, show (-2 : ℤ) ≠ 2 by decide, ↓reduceIte] at hW0_big; linarith
  rcases hex_z0 with ⟨z₀, hz₀⟩
  -- Flip `g` at `z₀` to get a balanced `g'` with `|W g'| ≤ 2^k + 4`, contradicting Paper 3!
  let g' : Vec (2 * k) → ZMod 2 := fun z => g z + if z = z₀ then 1 else 0
  have hg'_bal : IsBalanced g' := by
    simp only [IsBalanced, g']
    rw [W_flip_point, zero_dotProduct, sgn_zero, mul_one, hz₀]
    rcases hW0_pm2 with h2 | h2 <;> simp [target, h2]
  rcases balanced_nonlinearity_bound hk g' hg'_bal with ⟨ω, hω⟩
  have hle : |W g' ω| ≤ (2 : ℤ) ^ k + 4 := by
    simp only [g']
    rw [W_flip_point]
    calc |W g ω - 2 * sgn (g z₀) * sgn (dotProduct ω z₀)|
        ≤ |W g ω| + |2 * sgn (g z₀) * sgn (dotProduct ω z₀)| := abs_sub _ _
      _ = |W g ω| + 2 := by
          rw [abs_mul, abs_mul, abs_sgn, abs_sgn, mul_one, mul_one, show |(2 : ℤ)| = 2 by decide]
      _ ≤ (2 : ℤ) ^ k + 4 := by linarith [htight ω]
  linarith

/-! ### Theorem 7b: Elimination of Case (IIa) (`8 ∣ W g`) for ALL `k ≥ 4` -/

/-- **Theorem 7b (`g2k_caseIIa_eight_dvd_impossible`, ALL `k ≥ 4`)**:
    No `g : Vec (2*k) → ZMod 2` (`k ≥ 4`) with `8 ∣ W g` everywhere can satisfy
    `|W g (a, 0)| ≤ 4` and `|W g (a, b)| ≤ 2^k + 4`. -/
theorem g2k_caseIIa_eight_dvd_impossible {k : ℕ} (hk : 4 ≤ k)
    (g : Vec (2 * k) → ZMod 2)
    (hg0 : ∀ a : Vec k, |W g ((splitTwoMulEquiv k).symm (a, 0))| ≤ 4)
    (hgnz : ∀ a b : Vec k, b ≠ 0 → |W g ((splitTwoMulEquiv k).symm (a, b))| ≤ (2 : ℤ) ^ k + 4)
    (h8 : ∀ ω : Vec (2 * k), (8 : ℤ) ∣ W g ω) : False := by
  have hall := g2k_all_bound hk g hg0 hgnz
  have hbal : IsBalanced g := by
    have h0 := hg0 0
    have hz : (splitTwoMulEquiv k).symm (0, 0) = 0 := map_zero (splitTwoMulEquiv k).symm
    rw [hz, abs_le] at h0
    rcases h8 0 with ⟨q, hq⟩
    change W g 0 = 0; omega
  rcases balanced_nonlinearity_bound hk g hbal with ⟨ω, hω⟩
  linarith [hall ω]

/-! ### Theorem 7c: Elimination of Case (IIc) (Nonconstant Affine `p`) for ALL `k ≥ 4` -/

set_option maxHeartbeats 800000 in
/-- **Theorem 7c (`g2k_caseIIc_nonconst_p_impossible`, ALL `k ≥ 4`)**:
    For EVERY `k ≥ 4`, if `g : Vec (2*k) → ZMod 2` satisfies `|W g (a, 0)| ≤ 4`,
    `|W g (a, b)| ≤ 2^k + 4` (`b ≠ 0`), `∀ ω, 4 ∣ W g ω`, and `(W g / 4) mod 2` is a
    **nonconstant** affine function `(a, b) ↦ a·α + b·β + c` (`α ≠ 0 ∨ β ≠ 0`),
    we obtain a contradiction! -/
theorem g2k_caseIIc_nonconst_p_impossible {k : ℕ} (hk : 4 ≤ k)
    (g : Vec (2 * k) → ZMod 2)
    (hg0 : ∀ a : Vec k, |W g ((splitTwoMulEquiv k).symm (a, 0))| ≤ 4)
    (hgnz : ∀ a b : Vec k, b ≠ 0 → |W g ((splitTwoMulEquiv k).symm (a, b))| ≤ (2 : ℤ) ^ k + 4)
    (h4 : ∀ ω : Vec (2 * k), (4 : ℤ) ∣ W g ω)
    (α β : Vec k) (c : ZMod 2) (hnc : α ≠ 0 ∨ β ≠ 0)
    (hp : ∀ a b : Vec k,
      ((W g ((splitTwoMulEquiv k).symm (a, b)) / 4 : ℤ) : ZMod 2) =
      dotProduct a α + dotProduct b β + c) : False := by
  have hall := g2k_all_bound hk g hg0 hgnz
  -- Subcase 1: `α ≠ 0 ∨ c = 0` ⇒ ∃ `a₀` with `W g (a₀, 0) = 0` ⇒ balanced shift contradicts Paper 3!
  by_cases hsub1 : α ≠ 0 ∨ c = 0
  · have hex_a0 : ∃ a₀ : Vec k, dotProduct a₀ α + c = 0 := by
      rcases hsub1 with hα | hc0
      · rcases zmod2_cases c with rfl | rfl
        · exact ⟨0, by simp⟩
        · have hex : ∃ i : Fin k, α i = 1 := by
            by_contra h; push Not at h; apply hα; ext i
            rcases zmod2_cases (α i) with hi | hi
            · exact hi
            · exact absurd hi (h i)
          rcases hex with ⟨i₀, hi₀⟩
          refine ⟨Pi.single i₀ 1, ?_⟩
          simp [single_dotProduct, hi₀]; decide
      · exact ⟨0, by simp [hc0]⟩
    rcases hex_a0 with ⟨a₀, ha₀⟩
    have hW_a0 : W g ((splitTwoMulEquiv k).symm (a₀, 0)) = 0 := by
      have hp0 := hp a₀ 0
      rw [zero_dotProduct, add_zero, ha₀] at hp0
      have h2 : (2 : ℤ) ∣ (W g ((splitTwoMulEquiv k).symm (a₀, 0)) / 4) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hp0
      have hdiv4 := Int.mul_ediv_cancel' (h4 ((splitTwoMulEquiv k).symm (a₀, 0)))
      have hb0 := hg0 a₀
      rw [abs_le] at hb0
      rcases h2 with ⟨t, ht⟩
      omega
    let v0 : Vec (2 * k) := (splitTwoMulEquiv k).symm (a₀, 0)
    let g' : Vec (2 * k) → ZMod 2 := fun z => g z + dotProduct v0 z
    have hg'_bal : IsBalanced g' := by
      simp only [IsBalanced, g', W_add_linear, zero_add]; exact hW_a0
    rcases balanced_nonlinearity_bound hk g' hg'_bal with ⟨ω, hω⟩
    have hle : |W g' ω| ≤ (2 : ℤ) ^ k + 4 := by
      simp only [g', W_add_linear]; exact hall (ω + v0)
    linarith
  · -- Subcase 2: `α = 0`, `c = 1`, `β ≠ 0`!
    push Not at hsub1
    have hα0 : α = 0 := hsub1.1
    have hc1 : c = 1 := by
      rcases zmod2_cases c with h | h
      · exact absurd h hsub1.2
      · exact h
    have hβ_ne : β ≠ 0 := by rcases hnc with h | h; exact absurd hα0 h; exact h
    -- Pick `b₀ : Vec k` with `b₀ · β = 1` and shift `gt z := g z + (0, b₀) · z`!
    have hex_b0 : ∃ b₀ : Vec k, dotProduct b₀ β = 1 := by
      have hex : ∃ i : Fin k, β i = 1 := by
        by_contra h; push Not at h; apply hβ_ne; ext i
        rcases zmod2_cases (β i) with hi | hi
        · exact hi
        · exact absurd hi (h i)
      rcases hex with ⟨i₀, hi₀⟩
      exact ⟨Pi.single i₀ 1, by simp [single_dotProduct, hi₀]⟩
    rcases hex_b0 with ⟨b₀, hb₀⟩
    let vShift : Vec (2 * k) := (splitTwoMulEquiv k).symm (0, b₀)
    let gt : Vec (2 * k) → ZMod 2 := fun z => g z + dotProduct vShift z
    let bVec : Vec (2 * k) := (splitTwoMulEquiv k).symm (0, β)
    have hbVec_ne : bVec ≠ 0 := fun h => by
      have hpair := (splitTwoMulEquiv k).symm.injective (by simpa [bVec] using h :
        (splitTwoMulEquiv k).symm (0, β) = (splitTwoMulEquiv k).symm (0, 0))
      exact hβ_ne (congrArg Prod.snd hpair)
    have hgt_bd : ∀ ω : Vec (2 * k), |W gt ω| ≤ (2 : ℤ) ^ k + 4 := fun ω => by
      simp only [gt, W_add_linear]; exact hall (ω + vShift)
    have hgt_mod8 : ∀ ω : Vec (2 * k), (8 : ℤ) ∣ (W gt ω - 4 * ((dotProduct ω bVec).val : ℤ)) := by
      intro ω
      rcases (splitTwoMulEquiv k).symm.surjective ω with ⟨⟨a, b⟩, rfl⟩
      simp only [gt, W_add_linear]
      have hsum_v : (splitTwoMulEquiv k).symm (a, b) + vShift =
          (splitTwoMulEquiv k).symm (a, b + b₀) := by
        simp only [vShift, ← map_add, Prod.mk_add_mk, add_zero]
      rw [hsum_v]
      have hdot : dotProduct ((splitTwoMulEquiv k).symm (a, b)) bVec = dotProduct b β := by
        simp only [bVec, splitTwoMul_dot, dotProduct_zero, zero_add]
      rw [hdot]
      have hp_val := hp a (b + b₀)
      rw [hα0, hc1, dotProduct_zero, zero_add, add_dotProduct, hb₀] at hp_val
      have hsimp : dotProduct b β + 1 + 1 = dotProduct b β := by
        rw [add_assoc, zmod2_add_self, add_zero]
      rw [hsimp] at hp_val
      have hdiv4 := Int.mul_ediv_cancel' (h4 ((splitTwoMulEquiv k).symm (a, b + b₀)))
      set q := W g ((splitTwoMulEquiv k).symm (a, b + b₀)) / 4
      have h2 : (2 : ℤ) ∣ (q - ((dotProduct b β).val : ℤ)) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
        push_cast
        have hval : ((dotProduct b β).val : ZMod 2) = dotProduct b β := by
          rcases zmod2_cases (dotProduct b β) with h | h <;> rw [h] <;> decide
        rw [hval, show (q : ZMod 2) = dotProduct b β from hp_val, sub_self]
      rcases h2 with ⟨t, ht⟩
      exact ⟨t, by linarith⟩
    -- Normalize `bVec` to the last coordinate `Fin.last m1` (following `Balanced2nMain.lean`!)
    let m1 := 2 * k - 1
    have hm1_succ : m1 + 1 = 2 * k := by omega
    let eCast : Vec (m1 + 1) ≃ₗ[ZMod 2] Vec (2 * k) :=
      LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hm1_succ.symm)
    let b1 : Vec (m1 + 1) := eCast.symm bVec
    have hb1_ne : b1 ≠ 0 := fun h => hbVec_ne (by simpa [b1] using congrArg eCast h)
    let e_map : Vec (m1 + 1) ≃ₗ[ZMod 2] Vec (m1 + 1) := linearEquiv_map_last_to b1 hb1_ne
    let f₁ : Vec (m1 + 1) → ZMod 2 := fun x => gt (eCast (e_map x))
    let eFreq : Vec (m1 + 1) ≃ₗ[ZMod 2] Vec (2 * k) :=
      (linearEquivTranspose e_map).symm.trans eCast
    have hf₁_W : ∀ ω : Vec (m1 + 1), W f₁ ω = W gt (eFreq ω) := by
      intro ω
      have h2 : W f₁ ω = W (fun y => gt (eCast y)) ((linearEquivTranspose e_map).symm ω) :=
        W_comp_linearEquiv (fun y => gt (eCast y)) e_map ω
      rw [h2]; simp only [W, walsh, eFreq, LinearEquiv.trans_apply]
      rw [← Equiv.sum_comp eCast.toEquiv]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 2; simp only [dotProduct, eCast, LinearEquiv.coe_toEquiv, LinearEquiv.funCongrLeft_apply]
      exact (Equiv.sum_comp (finCongr hm1_succ.symm)
        (fun j => ((linearEquivTranspose e_map).symm ω) j * y j)).symm
    have hdot_eFreq : ∀ ω : Vec (m1 + 1), dotProduct (eFreq ω) bVec = ω (Fin.last m1) := by
      intro ω
      have hb_eq : bVec = eCast b1 := (eCast.apply_symm_apply bVec).symm
      have hcast_dot : ∀ u v : Vec (m1 + 1), dotProduct (eCast u) (eCast v) = dotProduct u v := by
        intro u v; simp only [dotProduct, eCast, LinearEquiv.funCongrLeft_apply]
        exact Equiv.sum_comp (finCongr hm1_succ.symm) (fun j => u j * v j)
      simp only [eFreq, LinearEquiv.trans_apply]
      rw [hb_eq, hcast_dot, ← linearEquiv_map_last_to_apply b1 hb1_ne]
      change dotProduct ((linearEquivTranspose e_map).symm ω) (e_map.toLinearMap (Pi.single (Fin.last m1) 1)) = _
      have htr := dotProduct_linearTranspose e_map.toLinearMap
        ((linearEquivTranspose e_map).symm ω) (Pi.single (Fin.last m1) 1)
      have happ : linearTranspose e_map.toLinearMap ((linearEquivTranspose e_map).symm ω) = ω :=
        (linearEquivTranspose e_map).apply_symm_apply ω
      rw [happ] at htr; rw [← htr, dotProduct_single, mul_one]
    have hf₁_mod8 : ∀ ω : Vec (m1 + 1), (8 : ℤ) ∣ (W f₁ ω - 4 * ((ω (Fin.last m1)).val : ℤ)) := by
      intro ω; rw [hf₁_W, ← hdot_eFreq ω]; exact hgt_mod8 (eFreq ω)
    -- Mod-16 quadratic quotient `q` on `Vec (m1 + 1)`:
    let q : Vec (m1 + 1) → ZMod 2 := fun ω =>
      (((W f₁ ω - 4 * ((ω (Fin.last m1)).val : ℤ)) / 8 : ℤ) : ZMod 2)
    have hq_quad : IsQuadratic q := by
      intro a u₁ u₂ u₃
      have h16 := W_third_diff_mod_sixteen (by omega : 4 ≤ m1 + 1) f₁ a u₁ u₂ u₃
      have h4c := four_dvd_sum_zmod2_val_cube (a (Fin.last m1)) (u₁ (Fin.last m1))
        (u₂ (Fin.last m1)) (u₃ (Fin.last m1))
      have h16c : (16 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
          4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last m1)).val : ℤ) := by
        rcases h4c with ⟨t, ht⟩; refine ⟨t, ?_⟩
        simp only [← Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
      have h16diff : (16 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
          (W f₁ (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
            4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last m1)).val : ℤ)) := by
        simp_rw [Finset.sum_sub_distrib]; exact dvd_sub h16 h16c
      have h2dvd : (2 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
          ((W f₁ (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
            4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last m1)).val : ℤ)) / 8) := by
        rcases h16diff with ⟨t, ht⟩; refine ⟨t, ?_⟩
        have hmul8 : 8 * ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
            ((W f₁ (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
              4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last m1)).val : ℤ)) / 8) =
            ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
              (W f₁ (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
                4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last m1)).val : ℤ)) := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Int.mul_ediv_cancel' (hf₁_mod8 _)
        linarith
      simp only [q, ← Int.cast_sum]; rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h2dvd
    -- Split `Q₀(a) = q (snoc (a, 0))`, `Q₁(a) = q (snoc (a, 1))`, equalize via affine shift `f₂`!
    let Q₀ : Vec m1 → ZMod 2 := fun a => q (snocEquiv m1 (a, 0))
    let Q₁ : Vec m1 → ZMod 2 := fun a => q (snocEquiv m1 (a, 1))
    have hQ₀_quad : IsQuadratic Q₀ :=
      isQuadratic_comp_linearMap hq_quad
        ((snocEquiv m1).toLinearMap.comp (LinearMap.inl (ZMod 2) (Vec m1) (ZMod 2)))
    have hd_aff : ∀ a u v : Vec m1,
        (Q₀ a + Q₁ a) + (Q₀ (a + u) + Q₁ (a + u)) +
        (Q₀ (a + v) + Q₁ (a + v)) + (Q₀ (a + u + v) + Q₁ (a + u + v)) = 0 := by
      intro a u v
      have h3 := hq_quad (snocEquiv m1 (a, 0)) (snocEquiv m1 (u, 0))
        (snocEquiv m1 (v, 0)) (snocEquiv m1 (0, 1))
      simp_rw [sum_zmod2, zero_smul, one_smul, add_zero, ← map_add] at h3
      simp only [Prod.mk_add_mk, add_zero, zero_add] at h3
      simp only [Q₀, Q₁]; linear_combination h3
    rcases affine_of_second_diff_zero (fun a => Q₀ a + Q₁ a) hd_aff with ⟨αs, c₀, hd_eq⟩
    let f₂ : Vec (m1 + 1) → ZMod 2 := fun z => f₁ (z + snocEquiv m1 (αs, 0)) + c₀
    let u : Vec m1 → ℤ := fun x => (sgn (f₂ (snocEquiv m1 (x, 0))) + sgn (f₂ (snocEquiv m1 (x, 1)))) / 2
    let v : Vec m1 → ℤ := fun x => (sgn (f₂ (snocEquiv m1 (x, 0))) - sgn (f₂ (snocEquiv m1 (x, 1)))) / 2
    have hu_vals : ∀ x : Vec m1, u x = -1 ∨ u x = 0 ∨ u x = 1 := fun x => by
      simp only [u]; rcases zmod2_cases (f₂ (snocEquiv m1 (x, 0))) with h0 | h0 <;>
      rcases zmod2_cases (f₂ (snocEquiv m1 (x, 1))) with h1 | h1 <;> simp [h0, h1, sgn]
    have hv_vals : ∀ x : Vec m1, v x = -1 ∨ v x = 0 ∨ v x = 1 := fun x => by
      simp only [v]; rcases zmod2_cases (f₂ (snocEquiv m1 (x, 0))) with h0 | h0 <;>
      rcases zmod2_cases (f₂ (snocEquiv m1 (x, 1))) with h1 | h1 <;> simp [h0, h1, sgn]
    have huv_sq : ∀ x : Vec m1, (u x) ^ 2 + (v x) ^ 2 = 1 := fun x => by
      simp only [u, v]; rcases zmod2_cases (f₂ (snocEquiv m1 (x, 0))) with h0 | h0 <;>
      rcases zmod2_cases (f₂ (snocEquiv m1 (x, 1))) with h1 | h1 <;> rw [h0, h1] <;> decide
    let A : Vec m1 → ℤ := fun a => 2 * walsh u a
    let B : Vec m1 → ℤ := fun a => 2 * walsh v a
    have hA_W : ∀ a : Vec m1, A a = W f₂ (snocEquiv m1 (a, 0)) := by
      intro a; simp only [A, W, walsh, Finset.mul_sum]
      rw [← Equiv.sum_comp (snocEquiv m1).toEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [sum_zmod2]; simp only [LinearEquiv.coe_toEquiv, dotProduct_snoc, zero_mul, add_zero, u]
      rcases zmod2_cases (f₂ (snocEquiv m1 (x, 0))) with h0 | h0 <;>
      rcases zmod2_cases (f₂ (snocEquiv m1 (x, 1))) with h1 | h1 <;>
        simp only [h0, h1, sgn_zero, sgn_one] <;> ring
    have hB_W : ∀ a : Vec m1, B a = W f₂ (snocEquiv m1 (a, 1)) := by
      intro a; simp only [B, W, walsh, Finset.mul_sum]
      rw [← Equiv.sum_comp (snocEquiv m1).toEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [sum_zmod2]; simp only [LinearEquiv.coe_toEquiv, dotProduct_snoc, one_mul, add_zero, sgn_add, sgn_one, v]
      rcases zmod2_cases (f₂ (snocEquiv m1 (x, 0))) with h0 | h0 <;>
      rcases zmod2_cases (f₂ (snocEquiv m1 (x, 1))) with h1 | h1 <;>
        simp only [h0, h1, sgn_zero, sgn_one] <;> ring
    have hWf₂ : ∀ (a : Vec m1) (c' : ZMod 2),
        W f₂ (snocEquiv m1 (a, c')) = sgn (dotProduct a αs + c₀) * W f₁ (snocEquiv m1 (a, c')) := by
      intro a c'; simp only [f₂]
      rw [W_add_const, W_translate, dotProduct_snoc, mul_zero, add_zero, sgn_add]; ring
    let N : ℤ := (2 : ℤ) ^ k
    have hN_ge16 : 16 ≤ N := by
      calc (16 : ℤ) = (2 : ℤ) ^ 4 := by norm_num
        _ ≤ (2 : ℤ) ^ k := pow_le_pow_right₀ (by decide) hk
    have h16N : (16 : ℤ) ∣ N := by
      have : N = 16 * (2 : ℤ) ^ (k - 4) := by
        simp only [N]; calc (2 : ℤ) ^ k = (2 : ℤ) ^ (4 + (k - 4)) := by rw [Nat.add_sub_of_le hk]
          _ = 16 * (2 : ℤ) ^ (k - 4) := by rw [pow_add]; norm_num
      exact ⟨(2 : ℤ) ^ (k - 4), this⟩
    have hAB_mod : ∀ (a : Vec m1) (c' : ZMod 2),
        |W f₂ (snocEquiv m1 (a, c'))| ≤ N + 4 ∧
        (16 : ℤ) ∣ (W f₂ (snocEquiv m1 (a, c')) - 4 * (c'.val : ℤ) - 8 * ((Q₀ a).val : ℤ)) := by
      intro a c'; rw [hWf₂]
      refine ⟨by rw [abs_mul, abs_sgn, one_mul, hf₁_W]; exact hgt_bd _, ?_⟩
      set ω := snocEquiv m1 (a, c')
      have hω_last : ω (Fin.last m1) = c' := by simp [ω, snocEquiv, Fin.last]
      have h8 := Int.mul_ediv_cancel' (hf₁_mod8 ω); rw [hω_last] at h8
      set qk := (W f₁ ω - 4 * (c'.val : ℤ)) / 8
      have hWf₁ : W f₁ ω = 8 * qk + 4 * (c'.val : ℤ) := by linarith
      have hkq : (qk : ZMod 2) = q ω := by simp [q, qk, hω_last]
      rw [hWf₁]
      rcases zmod2_cases c' with rfl | rfl
      · have hkQ0 : (qk : ZMod 2) = Q₀ a := by simpa [Q₀, ω] using hkq
        have hk_mod : (2 : ℤ) ∣ (qk - ((Q₀ a).val : ℤ)) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp; push_cast; rw [hkQ0]
          rcases zmod2_cases (Q₀ a) with hq0 | hq0 <;> rw [hq0] <;> decide
        rcases hk_mod with ⟨t, ht⟩
        rw [ZMod.val_zero]
        rcases zmod2_cases (dotProduct a αs + c₀) with hs | hs
        · rw [hs, sgn_zero]; exact ⟨t, by simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero, one_mul]; linarith⟩
        · rw [hs, sgn_one]; exact ⟨-t - ((Q₀ a).val : ℤ), by simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero]; linarith⟩
      · have hkQ1 : (qk : ZMod 2) = Q₁ a := by simpa [Q₁, ω] using hkq
        have hda : dotProduct a αs + c₀ = Q₀ a + Q₁ a := (hd_eq a).symm
        rw [hda, ZMod.val_one]
        have hk_mod : (2 : ℤ) ∣ (qk - ((Q₁ a).val : ℤ)) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp; push_cast; rw [hkQ1]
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
    have hA_spec : ∀ a : Vec m1, |A a| ≤ N + 4 ∧ (16 : ℤ) ∣ (A a - 8 * ((Q₀ a).val : ℤ)) := fun a => by
      have hs := hAB_mod a 0; rw [← hA_W a] at hs; simpa using hs
    have hB_spec : ∀ a : Vec m1, |B a| ≤ N + 4 ∧ (16 : ℤ) ∣ (B a - 4 - 8 * ((Q₀ a).val : ℤ)) := fun a => by
      have hs := hAB_mod a 1; rw [← hB_W a, ZMod.val_one] at hs; simpa using hs
    -- Build `h0, L0, L1, S` and prove `h8S_eq` (ZERO `h0 ≥ 1` or `Q₀ 0 = 0` needed!):
    let h0 : ℤ := ((Finset.univ.filter (fun a : Vec m1 => A a = 0)).card : ℤ)
    have hh0_nn : 0 ≤ h0 := Nat.cast_nonneg _
    let L0 : ℤ :=
      (∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q₀ a = 0 ∧ A a ≠ 0), (N ^ 2 - (A a) ^ 2)) +
      (∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q₀ a = 1), ((N - 8) ^ 2 - (A a) ^ 2))
    have hL0_nn : 0 ≤ L0 := by
      refine add_nonneg (Finset.sum_nonneg fun a ha => ?_) (Finset.sum_nonneg fun a ha => ?_)
      · have h1 := (bound_A_mod16 h16N (hA_spec a).1 (hA_spec a).2).1 (Finset.mem_filter.mp ha).2.1
        rw [← sq_abs (A a)]; nlinarith [abs_nonneg (A a)]
      · have h1 := (bound_A_mod16 h16N (hA_spec a).1 (hA_spec a).2).2 (Finset.mem_filter.mp ha).2
        rw [← sq_abs (A a)]; nlinarith [abs_nonneg (A a)]
    let L1 : ℤ := ∑ a : Vec m1, (N ^ 2 - 16 + 8 * (sgn (Q₀ a) * B a) - (sgn (Q₀ a) * B a) ^ 2)
    have hL1_term_nn : ∀ a : Vec m1, 0 ≤ N ^ 2 - 16 + 8 * (sgn (Q₀ a) * B a) - (sgn (Q₀ a) * B a) ^ 2 :=
      fun a => nonneg_L1_term h16N (hB_spec a).1 (hB_spec a).2
    -- **KEY LOWER BOUND `L1 ≥ N^3`**: embed `Vec k` via `a ↦ (snocEquiv m1).symm (eFreq.symm (a, b₀)).1`!
    let emb : Vec k → Vec m1 := fun a => ((snocEquiv m1).symm (eFreq.symm ((splitTwoMulEquiv k).symm (a, b₀)))).1
    have hemb_snd : ∀ a : Vec k,
        ((snocEquiv m1).symm (eFreq.symm ((splitTwoMulEquiv k).symm (a, b₀)))).2 = 1 := by
      intro a
      set ω := eFreq.symm ((splitTwoMulEquiv k).symm (a, b₀))
      have hlast : ω (Fin.last m1) = 1 := by
        rw [← hdot_eFreq ω]; simp only [ω, LinearEquiv.apply_symm_apply, bVec, splitTwoMul_dot,
          dotProduct_zero, zero_add, hb₀]
      simpa [snocEquiv, Fin.last] using hlast
    have hemb_inj : Function.Injective emb := by
      intro a₁ a₂ hEq
      have hpair : (snocEquiv m1).symm (eFreq.symm ((splitTwoMulEquiv k).symm (a₁, b₀))) =
          (snocEquiv m1).symm (eFreq.symm ((splitTwoMulEquiv k).symm (a₂, b₀))) :=
        Prod.ext hEq ((hemb_snd a₁).trans (hemb_snd a₂).symm)
      have h2 := (splitTwoMulEquiv k).symm.injective (eFreq.symm.injective ((snocEquiv m1).symm.injective hpair))
      exact congrArg Prod.fst h2
    have hB_emb_le4 : ∀ a : Vec k, |B (emb a)| ≤ 4 := by
      intro a
      rw [hB_W, hWf₂, abs_mul, abs_sgn, one_mul, hf₁_W]
      have hsnoc : snocEquiv m1 (emb a, 1) = eFreq.symm ((splitTwoMulEquiv k).symm (a, b₀)) := by
        rw [← hemb_snd a]; simp [emb]
      rw [hsnoc, LinearEquiv.apply_symm_apply]
      simp only [gt, W_add_linear]
      have hsum : (splitTwoMulEquiv k).symm (a, b₀) + vShift = (splitTwoMulEquiv k).symm (a, 0) := by
        simp only [vShift, ← map_add, Prod.mk_add_mk, add_zero, vec_add_self]
      rw [hsum]; exact hg0 a
    have hL1_ge_N3 : N ^ 3 ≤ L1 := by
      let S_b0 : Finset (Vec m1) := Finset.univ.image emb
      have hcard_S : (S_b0.card : ℤ) = N := by
        rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, card_vec]; norm_cast
      have hsub := Finset.sum_le_univ_sum_of_nonneg (s := S_b0) hL1_term_nn
      have hS_lb : N ^ 3 ≤ ∑ a ∈ S_b0, (N ^ 2 - 16 + 8 * (sgn (Q₀ a) * B a) - (sgn (Q₀ a) * B a) ^ 2) := by
        calc N ^ 3 = (S_b0.card : ℤ) * N ^ 2 := by rw [hcard_S]; ring
          _ = ∑ _a ∈ S_b0, N ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ a ∈ S_b0, (N ^ 2 - 16 + 8 * (sgn (Q₀ a) * B a) - (sgn (Q₀ a) * B a) ^ 2) := by
              refine Finset.sum_le_sum fun a ha => ?_
              rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
              have hb4 := hB_emb_le4 x
              rcases (hB_spec (emb x)).2 with ⟨t, ht⟩
              rw [abs_le] at hb4
              have hy4 : sgn (Q₀ (emb x)) * B (emb x) = 4 := by
                rcases zmod2_cases (Q₀ (emb x)) with hq0 | hq1
                · rw [hq0, ZMod.val_zero] at ht; rw [hq0, sgn_zero, one_mul]; omega
                · rw [hq1, ZMod.val_one] at ht; rw [hq1, sgn_one]; omega
              rw [hy4]; linarith
      linarith
    -- Exact `hE0_eq`, `hE0_add_E1`, and `h8S_eq`!
    have hE0_eq : ∑ a : Vec m1, (A a) ^ 2 =
        (2 : ℤ) ^ m1 * N ^ 2 - N ^ 2 * h0 - (16 * N - 64) * (wt Q₀ : ℤ) - L0 := by
      have hQ1_ne0 : ∀ a : Vec m1, Q₀ a = 1 → A a ≠ 0 := by
        intro a hq h0a; have h16 := (hA_spec a).2; rw [h0a, hq, ZMod.val_one] at h16; norm_num at h16
      have hfilt0 : Finset.univ.filter (fun a : Vec m1 => A a = 0) =
          Finset.univ.filter (fun a : Vec m1 => Q₀ a = 0 ∧ A a = 0) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ha => ⟨by rcases zmod2_cases (Q₀ a) with h | h; exact h; exact absurd ha (hQ1_ne0 a h), ha⟩,
          fun h => h.2⟩
      have hdiff : ∑ a : Vec m1, (N ^ 2 - (A a) ^ 2) =
          N ^ 2 * h0 + (16 * N - 64) * (wt Q₀ : ℤ) + L0 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Vec m1 => Q₀ a = 0)]
        have hQ1_set : Finset.univ.filter (fun a : Vec m1 => ¬ Q₀ a = 0) =
            Finset.univ.filter (fun a : Vec m1 => Q₀ a = 1) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases zmod2_cases (Q₀ a) with h | h <;> rw [h] <;> decide
        rw [hQ1_set, ← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun a : Vec m1 => Q₀ a = 0)) (fun a => A a = 0)]
        simp only [Finset.filter_filter]
        have hzero_term : ∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q₀ a = 0 ∧ A a = 0), (N ^ 2 - (A a) ^ 2) =
            N ^ 2 * h0 := by
          have hc : ∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q₀ a = 0 ∧ A a = 0), (N ^ 2 - (A a) ^ 2) =
              ∑ _a ∈ Finset.univ.filter (fun a : Vec m1 => Q₀ a = 0 ∧ A a = 0), N ^ 2 :=
            Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2.2]; ring
          rw [hc, Finset.sum_const, nsmul_eq_mul, ← hfilt0]; simp [h0, mul_comm]
        have hone_term : ∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q₀ a = 1), (N ^ 2 - (A a) ^ 2) =
            (16 * N - 64) * (wt Q₀ : ℤ) +
            ∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q₀ a = 1), ((N - 8) ^ 2 - (A a) ^ 2) := by
          have hrew : ∀ a : Vec m1, N ^ 2 - (A a) ^ 2 = (16 * N - 64) + ((N - 8) ^ 2 - (A a) ^ 2) := fun _ => by ring
          simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, wt]; ring
        rw [hzero_term, hone_term]; simp only [L0]; ring
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat] at hdiff
      linarith
    have hE0_add_E1 : (∑ a : Vec m1, (A a) ^ 2) + (∑ a : Vec m1, (B a) ^ 2) = N ^ 4 := by
      have h1 : (∑ a : Vec m1, (A a) ^ 2) + (∑ a : Vec m1, (B a) ^ 2) =
          4 * ((∑ a : Vec m1, (walsh u a) ^ 2) + (∑ a : Vec m1, (walsh v a) ^ 2)) := by
        have hu4 : ∑ a : Vec m1, (A a) ^ 2 = 4 * ∑ a : Vec m1, (walsh u a) ^ 2 := by
          simp only [A, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        have hv4 : ∑ a : Vec m1, (B a) ^ 2 = 4 * ∑ a : Vec m1, (walsh v a) ^ 2 := by
          simp only [B, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hu4, hv4]; ring
      rw [h1, parseval, parseval, ← mul_add, ← Finset.sum_add_distrib]
      simp_rw [huv_sq, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat]
      have h4eq : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
      simp only [N, m1]; rw [h4eq, ← pow_add, ← pow_add, ← pow_mul]; congr 1; omega
    let S : ℤ := ∑ a : Vec m1, B a * sgn (Q₀ a)
    have hS_dual : S = 2 * ∑ x : Vec m1, v x * W Q₀ x := by
      simp only [S, B, W]
      have h1 : (∑ a : Vec m1, 2 * walsh v a * sgn (Q₀ a)) = 2 * ∑ a : Vec m1, sgn (Q₀ a) * walsh v a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, walsh_inner]; congr 1; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have h8S_eq : 8 * S = 8 * N ^ 2 + 8 * (2 * N - 8) * (wt Q₀ : ℤ) + N ^ 2 * h0 + L0 + L1 := by
      have hL1_exp : L1 = (2 : ℤ) ^ m1 * (N ^ 2 - 16) + 8 * S - ∑ a : Vec m1, (B a) ^ 2 := by
        simp only [L1]
        have hterm : ∀ a : Vec m1,
            N ^ 2 - 16 + 8 * (sgn (Q₀ a) * B a) - (sgn (Q₀ a) * B a) ^ 2 =
            (N ^ 2 - 16) + 8 * (B a * sgn (Q₀ a)) - (B a) ^ 2 := fun a => by
          rw [mul_pow, sgn_sq, one_mul]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, card_vec, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_pow, Nat.cast_ofNat]; rfl
      have h2m1 : 2 * (2 : ℤ) ^ m1 = N ^ 2 := by simp only [N, m1]; rw [← pow_succ', ← pow_mul]; congr 1; omega
      have hN4 : N ^ 4 = 2 * (2 : ℤ) ^ m1 * N ^ 2 := by nlinarith
      have h16m1 : 16 * (2 : ℤ) ^ m1 = 8 * N ^ 2 := by linarith
      linarith
    -- Classify `Q' := Q₀ + Q₀ 0` (`Q' 0 = 0`) using `quadratic_classify_odd`!
    let Q' : Vec m1 → ZMod 2 := fun a => Q₀ a + Q₀ 0
    have hQ'_quad : IsQuadratic Q' := by
      intro a u₁ u₂ u₃
      have h := hQ₀_quad a u₁ u₂ u₃
      simp_rw [Q', Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      simp [h, show (2 : ZMod 2) = 0 by decide]
    have hQ'0 : Q' 0 = 0 := by simp [Q', zmod2_add_self]
    rcases quadratic_classify_odd (by omega : 2 ≤ k) Q' hQ'_quad hQ'0 with
      ⟨r, hr_le, hQ'_L1, hQ'_wt_dich, hQ'_split⟩
    have hW_Q0_Q' : ∀ x : Vec m1, W Q₀ x = sgn (Q₀ 0) * W Q' x := fun x => by
      have hfn : Q₀ = fun a => Q' a + Q₀ 0 := funext fun a => by simp [Q', add_assoc, zmod2_add_self]
      conv_lhs => rw [hfn]
      exact W_add_const Q' (Q₀ 0) x
    have hQ0_L1 : (∑ x : Vec m1, |W Q₀ x|) = (2 : ℤ) ^ (m1 + r) := by
      simp_rw [hW_Q0_Q', abs_mul, abs_sgn, one_mul]; exact hQ'_L1
    have hS_ub : S ≤ (2 : ℤ) ^ (2 * k + r) := by
      rw [hS_dual]
      have hle : ∑ x : Vec m1, v x * W Q₀ x ≤ ∑ x : Vec m1, |W Q₀ x| :=
        Finset.sum_le_sum fun x _ => by
          rcases hv_vals x with h | h | h
          · rw [h]; linarith [neg_le_abs (W Q₀ x)]
          · rw [h, zero_mul]; exact abs_nonneg _
          · rw [h, one_mul]; exact le_abs_self _
      have h2pow : 2 * (2 : ℤ) ^ (m1 + r) = (2 : ℤ) ^ (2 * k + r) := by rw [← pow_succ']; congr 1; omega
      linarith [hQ0_L1]
    have hNpos : 0 < N ^ 2 := by positivity
    -- Case split on `r = 0`, `1 ≤ r ≤ k - 2`, `r = k - 1`!
    by_cases hr0 : r = 0
    · subst hr0
      have hS0 : S ≤ N ^ 2 := by simpa [N, pow_mul, mul_comm 2 k] using hS_ub
      have hwt_nn : 0 ≤ (wt Q₀ : ℤ) := Nat.cast_nonneg _
      nlinarith
    · by_cases hr_lt : r ≤ k - 2
      · -- `1 ≤ r ≤ k - 2`: `8 * wt Q₀ ≥ N^2`, so `8 * S ≥ 3 * N^3 > 2 * N^3 ≥ 8 * S`!
        have hW0_le : |W Q₀ 0| ≤ (2 : ℤ) ^ (m1 - 1) := by
          rw [hW_Q0_Q', abs_mul, abs_sgn, one_mul]
          rcases hQ'_wt_dich with h0q | habsq
          · rw [h0q, abs_zero]; positivity
          · rw [habsq]; exact pow_le_pow_right₀ (by decide) (by omega)
        have hwt_lb : N ^ 2 ≤ 8 * (wt Q₀ : ℤ) := by
          have hw := W_zero_eq Q₀
          have hle : W Q₀ 0 ≤ (2 : ℤ) ^ (m1 - 1) := le_trans (le_abs_self _) hW0_le
          have h2m1 : 2 * (2 : ℤ) ^ m1 = N ^ 2 := by
            simp only [N, m1]; rw [← pow_succ', ← pow_mul]; congr 1; omega
          have h4m1 : 4 * (2 : ℤ) ^ (m1 - 1) = N ^ 2 := by
            simp only [N, m1]; have h4 : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
            rw [h4, ← pow_add, ← pow_mul]; congr 1; omega
          linarith
        have hSub2 : 4 * S ≤ N ^ 3 := by
          have hpow : (2 : ℤ) ^ (2 * k + r) ≤ (2 : ℤ) ^ (2 * k + (k - 2)) :=
            pow_le_pow_right₀ (by decide) (by omega)
          have h4eq : 4 * (2 : ℤ) ^ (2 * k + (k - 2)) = N ^ 3 := by
            simp only [N]; have : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
            rw [this, ← pow_add, ← pow_mul]; congr 1; omega
          linarith
        nlinarith
      · -- `r = k - 1` (bent `p` on `Vec (2*(k - 1))`): `hEq4` + `L1 ≥ 8 * M^3` kills ALL `k ≥ 4`!
        have hr_eq : r = k - 1 := by omega
        rcases hQ'_split hr_eq with ⟨eQ, p', lam, _, hp'_bent, hQ'p⟩
        let p : Vec (2 * (k - 1)) → ZMod 2 := fun a => p' a + Q₀ 0
        have hp_bent : IsBent p := fun a => by
          simp only [p, W_add_const, abs_mul, abs_sgn, one_mul]; exact hp'_bent a
        have hQp : ∀ a j, Q₀ (eQ (a, j)) = p a + lam * j := fun a j => by
          have h := hQ'p a j
          have hrel : Q₀ (eQ (a, j)) = Q' (eQ (a, j)) + Q₀ 0 := by
            simp [Q', add_assoc, zmod2_add_self]
          rw [hrel, h]; simp [p]; ring
        let m := k - 1
        let M : ℤ := (2 : ℤ) ^ m
        have hN_eq : N = 2 * M := by simp only [N, M, m]; rw [← pow_succ']; congr 1; omega
        have hM_ge8 : 8 ≤ M := by
          calc (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
            _ ≤ (2 : ℤ) ^ m := pow_le_pow_right₀ (by decide) (by omega)
        -- Adjoint `eAdjQ` of `eQ` (identical to `Balanced2nMain.lean` lines 840–1026)!
        let adjQ : Vec m1 →ₗ[ZMod 2] (Vec (2 * m) × ZMod 2) :=
          { toFun := fun x => (fun i => dotProduct (eQ (Pi.single i 1, 0)) x, dotProduct (eQ (0, 1)) x)
            map_add' := fun _ _ => by ext i <;> simp [dotProduct_add]
            map_smul' := fun _ _ => by ext i <;> simp [dotProduct_smul] }
        have hadjQ_dot : ∀ (a : Vec (2 * m)) (j : ZMod 2) (x : Vec m1),
            dotProduct (eQ (a, j)) x = dotProduct a (adjQ x).1 + j * (adjQ x).2 := by
          intro a j x
          have hsplit : (a, j) = (a, 0) + (0, j) := by ext <;> simp
          have h1 : dotProduct (eQ (a, 0)) x = dotProduct a (adjQ x).1 := by
            have ha : (a, (0 : ZMod 2)) = ∑ i : Fin (2 * m), a i • (Pi.single i (1 : ZMod 2), (0 : ZMod 2)) := by
              ext r' <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
            rw [ha, map_sum, sum_dotProduct]; simp_rw [map_smul, smul_dotProduct, smul_eq_mul]
            simp only [dotProduct, adjQ, LinearMap.coe_mk, AddHom.coe_mk]
          have h2 : dotProduct (eQ (0, j)) x = j * (adjQ x).2 := by
            have hj : ((0 : Vec (2 * m)), j) = j • ((0 : Vec (2 * m)), (1 : ZMod 2)) := by ext <;> simp
            rw [hj, map_smul, smul_dotProduct, smul_eq_mul]; rfl
          rw [hsplit, map_add, add_dotProduct, h1, h2]
        have hadjQ_bij : Function.Bijective adjQ := by
          rw [Fintype.bijective_iff_injective_and_card]
          refine ⟨?_, ?_⟩
          · rw [injective_iff_map_eq_zero]
            intro x hx; ext i
            have hdot : dotProduct (Pi.single i 1) x = 0 := by
              rcases eQ.surjective (Pi.single i 1) with ⟨⟨a, j⟩, haj⟩
              rw [← haj, hadjQ_dot, hx]; simp
            simpa [single_dotProduct] using hdot
          · simp only [Fintype.card_prod, card_vec, ZMod.card]; rw [← pow_succ]; congr 1; omega
        let eAdjQ : Vec m1 ≃ (Vec (2 * m) × ZMod 2) := Equiv.ofBijective adjQ hadjQ_bij
        let vL : Vec (2 * m) → ℤ := fun y => v (eAdjQ.symm (y, lam))
        let vR : Vec (2 * m) → ℤ := fun y => v (eAdjQ.symm (y, lam + 1))
        let ε : Vec (2 * m) → ZMod 2 := fun y => if W p y = M then 0 else 1
        have hWp_ε : ∀ y : Vec (2 * m), W p y = M * sgn (ε y) := by
          intro y
          rcases (abs_eq (by linarith : 0 ≤ M)).mp (hp_bent y) with hpos | hneg
          · simp only [ε, if_pos hpos, sgn_zero, mul_one]; exact hpos
          · have hne : W p y ≠ M := by linarith
            simp only [ε, if_neg hne, sgn_one, mul_neg, mul_one]; exact hneg
        have hwalsh_v_split : ∀ (a : Vec (2 * m)) (j : ZMod 2),
            walsh v (eQ (a, j)) = sgn (j * lam) * (walsh vL a + sgn j * walsh vR a) := by
          intro a j; simp only [walsh]
          rw [← Equiv.sum_comp eAdjQ.symm, Fintype.sum_prod_type]
          have hpair : ∀ y : Vec (2 * m),
              (∑ t : ZMod 2, v (eAdjQ.symm (y, t)) * sgn (dotProduct (eQ (a, j)) (eAdjQ.symm (y, t)))) =
              sgn (j * lam) * (vL y * sgn (dotProduct a y) + sgn j * (vR y * sgn (dotProduct a y))) := by
            intro y
            have hsumk : ∀ φ : ZMod 2 → ℤ, (∑ t : ZMod 2, φ t) = φ lam + φ (lam + 1) := fun φ => by
              rcases zmod2_cases lam with hlam | hlam
              · rw [hlam, sum_zmod2]; simp
              · rw [hlam, sum_zmod2, add_comm]; simp [show (1 : ZMod 2) + 1 = 0 by decide]
            rw [hsumk]
            have ha1 : adjQ (eAdjQ.symm (y, lam)) = (y, lam) := eAdjQ.apply_symm_apply (y, lam)
            have ha2 : adjQ (eAdjQ.symm (y, lam + 1)) = (y, lam + 1) := eAdjQ.apply_symm_apply (y, lam + 1)
            rw [hadjQ_dot, hadjQ_dot, ha1, ha2]
            simp only [vL, vR, mul_add, mul_one, sgn_add]; ring
          simp_rw [hpair, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hS_le : S ≤ 4 * M ^ 3 := by
          have hS_split : S = 4 * M * ∑ y : Vec (2 * m), vL y * sgn (ε y) := by
            simp only [S]; rw [← Equiv.sum_comp eQ.toEquiv]
            simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type, B]
            have hterm : ∀ a : Vec (2 * m),
                (∑ j : ZMod 2, 2 * walsh v (eQ (a, j)) * sgn (Q₀ (eQ (a, j)))) =
                4 * sgn (p a) * walsh vL a := by
              intro a; rw [sum_zmod2, hQp, hQp, hwalsh_v_split, hwalsh_v_split]
              rcases zmod2_cases lam with hlam | hlam <;> simp [hlam, sgn_zero, sgn_one, sgn_add] <;> ring
            simp_rw [hterm]
            have h4mul : ∑ a : Vec (2 * m), 4 * sgn (p a) * walsh vL a =
                4 * ∑ a : Vec (2 * m), sgn (p a) * walsh vL a := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            rw [h4mul, walsh_inner]
            have h2 : ∑ y : Vec (2 * m), walsh (fun a => sgn (p a)) y * vL y =
                M * ∑ y : Vec (2 * m), vL y * sgn (ε y) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
              change W p y * vL y = M * (vL y * sgn (ε y)); rw [hWp_ε y]; ring
            rw [h2]; ring
          rw [hS_split]
          have hinner_le : ∑ y : Vec (2 * m), vL y * sgn (ε y) ≤ M ^ 2 := by
            calc ∑ y : Vec (2 * m), vL y * sgn (ε y)
                ≤ ∑ _y : Vec (2 * m), (1 : ℤ) := Finset.sum_le_sum fun y _ => by
                  rcases hv_vals (eAdjQ.symm (y, lam)) with h | h | h <;>
                  rcases zmod2_cases (ε y) with hε | hε <;> simp [vL, h, hε, sgn]
              _ = M ^ 2 := by
                  rw [Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, mul_one,
                    Nat.cast_pow, Nat.cast_ofNat]
                  simp only [M]; rw [← pow_mul, mul_comm]
          nlinarith
        -- Compute `wt Q₀ = M^2 + σ * M` with `σ ∈ {-1, 0, 1}`!
        have hWQ0_split : W Q₀ 0 = (if lam = 0 then 2 * W p 0 else 0) := by
          simp only [W, walsh, zero_dotProduct, sgn_zero, mul_one]
          rw [← Equiv.sum_comp eQ.toEquiv, Fintype.sum_prod_type]
          have hterm : ∀ a : Vec (2 * m), (∑ j : ZMod 2, sgn (Q₀ (eQ (a, j)))) =
              sgn (p a) * (1 + sgn lam) := fun a => by
            rw [sum_zmod2, hQp, hQp, mul_zero, add_zero, mul_one]
            rw [sgn_add (p a) lam]; ring
          simp only [LinearEquiv.coe_toEquiv]; simp_rw [hterm, ← Finset.sum_mul]
          rcases zmod2_cases lam with hlam | hlam
          · simp only [hlam, sgn_zero, ↓reduceIte]; ring
          · simp [hlam, sgn_one]
        let σ : ℤ := if lam = 0 then -sgn (ε 0) else 0
        have hσ_vals : σ = -1 ∨ σ = 0 ∨ σ = 1 := by
          simp only [σ]; split_ifs
          · rcases zmod2_cases (ε 0) with h | h <;> simp [h, sgn]
          · right; left; rfl
        have hwtQ_σ : (wt Q₀ : ℤ) = M ^ 2 + σ * M := by
          have h0q := W_zero_eq Q₀; rw [hWQ0_split, hWp_ε 0] at h0q
          have h2m1 : (2 : ℤ) ^ m1 = 2 * M ^ 2 := by
            simp only [M, m1, m]; rw [← pow_mul, ← pow_succ']; congr 1; omega
          simp only [σ]; split_ifs at h0q ⊢ <;> nlinarith
        -- Plug `S ≤ 4 * M^3`, `wt Q₀ = M^2 + σ * M`, `N = 2 * M`, and `L1 ≥ 8 * M^3` into `h8S_eq`!
        have hL1_8M3 : 8 * M ^ 3 ≤ L1 := by rw [hN_eq] at hL1_ge_N3; linarith
        rcases hσ_vals with hσ | hσ | hσ <;> rw [hσ] at hwtQ_σ <;> nlinarith

/-! ### Theorem 7d: Master `g_{2k}` Classification, Fiber Rigidity & Rank Lower Bound (ALL `k ≥ 4`) -/

/-- **Theorem 7d (`g2k_lifting_classification_and_rank_bound`, ALL `k ≥ 4`)**:
    For EVERY `k ≥ 4` and EVERY `g : Vec (2*k) → ZMod 2` satisfying Paper 10 Theorem 6's
    lifting target (`|W g (a, 0)| ≤ 4` and `|W g (a, b)| ≤ 2^k + 4` for `b ≠ 0`):
    1. **Case (IIb) Forced**: `∀ ω, 8 ∣ (W g ω - 4)` (`W g ≡ 4 [8]` everywhere!),
    2. **Global Quadratic Mod-16 Quotient**: `q(ω) := (((W g ω - 4)/8 : ℤ) : ZMod 2)` satisfies
       `IsQuadratic q` AND `∀ ω, 16 ∣ (W g ω - 4 * sgn (q ω))`,
    3. **Exact Fiber Rigidity**: Letting `h(a) := q (splitTwoMulEquiv.symm (a, 0))` and
       `F(x) := ∑ y : Vec k, sgn (g (splitTwoMulEquiv.symm (x, y)))`:
       - `∀ a : Vec k, W g (splitTwoMulEquiv.symm (a, 0)) = 4 * sgn (h a)`,
       - `∀ x : Vec k, 2^k * F x = 4 * W h x`,
       - `∑ x : Vec k, (F x)^2 = 16`,
       - `∀ x : Vec k, 2^(k - 1) ∣ W h x` (forcing 1 fiber `|F| = 4` or 4 fibers `|F| = 2`), AND
    4. **Universal Mod-16 Rank Lower Bound**: For any `r : ℕ` with `∑ z, |W q z| ≤ 2^(2*k + r)`,
       `2^(k - 3) + 2 ≤ 2^r` (forcing `k - 2 ≤ r`; sharp at `g₈` with `k = 4, r = 2`!). -/
theorem g2k_lifting_classification_and_rank_bound {k : ℕ} (hk : 4 ≤ k)
    (g : Vec (2 * k) → ZMod 2)
    (hg0 : ∀ a : Vec k, |W g ((splitTwoMulEquiv k).symm (a, 0))| ≤ 4)
    (hgnz : ∀ a b : Vec k, b ≠ 0 → |W g ((splitTwoMulEquiv k).symm (a, b))| ≤ (2 : ℤ) ^ k + 4) :
    let q : Vec (2 * k) → ZMod 2 := fun ω => (((W g ω - 4) / 8 : ℤ) : ZMod 2)
    let h : Vec k → ZMod 2 := fun a => q ((splitTwoMulEquiv k).symm (a, 0))
    let F : Vec k → ℤ := fun x => ∑ y : Vec k, sgn (g ((splitTwoMulEquiv k).symm (x, y)))
    (∀ ω : Vec (2 * k), (8 : ℤ) ∣ (W g ω - 4)) ∧
    IsQuadratic q ∧
    (∀ ω : Vec (2 * k), (16 : ℤ) ∣ (W g ω - 4 * sgn (q ω))) ∧
    (∀ a : Vec k, W g ((splitTwoMulEquiv k).symm (a, 0)) = 4 * sgn (h a)) ∧
    (∀ x : Vec k, (2 : ℤ) ^ k * F x = 4 * W h x) ∧
    ((∑ x : Vec k, (F x) ^ 2) = 16) ∧
    (∀ x : Vec k, (2 : ℤ) ^ (k - 1) ∣ W h x) ∧
    (∀ r : ℕ, (∑ z : Vec (2 * k), |W q z|) ≤ (2 : ℤ) ^ (2 * k + r) →
      (2 : ℤ) ^ (k - 3) + 2 ≤ (2 : ℤ) ^ r) := by
  have hall := g2k_all_bound hk g hg0 hgnz
  -- Step 1: Even weight (Case (I) impossible) ⇒ `∀ ω, 4 ∣ W g ω`!
  have heven : Even (wt g) := by
    by_contra hodd; exact g2k_caseI_odd_weight_impossible hk g hg0 hgnz hodd
  have h4 : ∀ ω : Vec (2 * k), (4 : ℤ) ∣ W g ω := four_dvd_W_of_even_wt (by omega) g heven
  -- Step 2: `p(ω) = (W g ω / 4) mod 2` is affine, and cannot be `0` (Case IIa) or nonconstant (Case IIc), so `p ≡ 1`!
  let p : Vec (2 * k) → ZMod 2 := fun ω => ((W g ω / 4 : ℤ) : ZMod 2)
  have hp_diff : ∀ a u v : Vec (2 * k), p a + p (a + u) + p (a + v) + p (a + u + v) = 0 := by
    intro a u v
    have h8 := W_second_diff_mod_eight (by omega : 3 ≤ 2 * k) g a u v
    have h2 : (2 : ℤ) ∣ (W g a / 4 + W g (a + u) / 4 + W g (a + v) / 4 + W g (a + u + v) / 4) := by
      rcases h8 with ⟨t, ht⟩; refine ⟨t, ?_⟩
      have h1 := Int.mul_ediv_cancel' (h4 a); have h2 := Int.mul_ediv_cancel' (h4 (a + u))
      have h3 := Int.mul_ediv_cancel' (h4 (a + v)); have h4' := Int.mul_ediv_cancel' (h4 (a + u + v))
      linarith
    simp only [p, ← Int.cast_add]; rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h2
  rcases affine_of_second_diff_zero p hp_diff with ⟨v, c, hp_aff⟩
  let α : Vec k := (splitTwoMulEquiv k v).1
  let β : Vec k := (splitTwoMulEquiv k v).2
  have hp_ab : ∀ a b : Vec k,
      ((W g ((splitTwoMulEquiv k).symm (a, b)) / 4 : ℤ) : ZMod 2) =
      dotProduct a α + dotProduct b β + c := by
    intro a b
    have h := hp_aff ((splitTwoMulEquiv k).symm (a, b))
    have hv : v = (splitTwoMulEquiv k).symm (α, β) := ((splitTwoMulEquiv k).symm_apply_apply v).symm
    rw [hv, splitTwoMul_dot] at h; exact h
  have hα0 : α = 0 := by
    by_contra hne; exact g2k_caseIIc_nonconst_p_impossible hk g hg0 hgnz h4 α β c (Or.inl hne) hp_ab
  have hβ0 : β = 0 := by
    by_contra hne; exact g2k_caseIIc_nonconst_p_impossible hk g hg0 hgnz h4 α β c (Or.inr hne) hp_ab
  have hc1 : c = 1 := by
    rcases zmod2_cases c with hc0 | hc1
    · exfalso
      apply g2k_caseIIa_eight_dvd_impossible hk g hg0 hgnz
      intro ω
      rcases (splitTwoMulEquiv k).symm.surjective ω with ⟨⟨a, b⟩, rfl⟩
      have h0 := hp_ab a b
      rw [hα0, hβ0, hc0, dotProduct_zero, dotProduct_zero, add_zero, add_zero] at h0
      have h2 : (2 : ℤ) ∣ (W g ((splitTwoMulEquiv k).symm (a, b)) / 4) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
      rcases h2 with ⟨t, ht⟩
      have hmul := Int.mul_ediv_cancel' (h4 ((splitTwoMulEquiv k).symm (a, b)))
      exact ⟨t, by linarith⟩
    · exact hc1
  have h8_sub4 : ∀ ω : Vec (2 * k), (8 : ℤ) ∣ (W g ω - 4) := by
    intro ω
    rcases (splitTwoMulEquiv k).symm.surjective ω with ⟨⟨a, b⟩, rfl⟩
    have h1 := hp_ab a b
    rw [hα0, hβ0, hc1, dotProduct_zero, dotProduct_zero, add_zero, zero_add] at h1
    have h2 : (2 : ℤ) ∣ (W g ((splitTwoMulEquiv k).symm (a, b)) / 4 - 1) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp; push_cast; rw [h1]; decide
    rcases h2 with ⟨t, ht⟩
    have hmul := Int.mul_ediv_cancel' (h4 ((splitTwoMulEquiv k).symm (a, b)))
    exact ⟨t, by linarith⟩
  -- Step 3: `q(ω) = ((W g ω - 4) / 8) mod 2` is globally quadratic and `16 ∣ (W g ω - 4 * sgn (q ω))`!
  let q : Vec (2 * k) → ZMod 2 := fun ω => (((W g ω - 4) / 8 : ℤ) : ZMod 2)
  have hq_quad : IsQuadratic q := by
    intro a u₁ u₂ u₃
    have h16 := W_third_diff_mod_sixteen (by omega : 4 ≤ 2 * k) g a u₁ u₂ u₃
    have h16_sub : (16 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
        (W g (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) - 4) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      exact dvd_sub h16 (by decide : (16 : ℤ) ∣ 2 * (2 * (2 * 4)))
    have h2 : (2 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
        ((W g (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) - 4) / 8) := by
      rcases h16_sub with ⟨t, ht⟩; refine ⟨t, ?_⟩
      have hmul8 : 8 * ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
          ((W g (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) - 4) / 8) =
          ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
            (W g (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) - 4) := by
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Int.mul_ediv_cancel' (h8_sub4 _)
      linarith
    simp only [q, ← Int.cast_sum]; rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h2
  have h16_sgn : ∀ ω : Vec (2 * k), (16 : ℤ) ∣ (W g ω - 4 * sgn (q ω)) := by
    intro ω
    have hmul8 := Int.mul_ediv_cancel' (h8_sub4 ω)
    set t := (W g ω - 4) / 8
    have hW : W g ω = 8 * t + 4 := by linarith
    rcases zmod2_cases (t : ZMod 2) with ht0 | ht1
    · rcases (ZMod.intCast_zmod_eq_zero_iff_dvd t 2).mp ht0 with ⟨u, hu⟩
      change (16 : ℤ) ∣ (W g ω - 4 * sgn (t : ZMod 2))
      rw [ht0, sgn_zero, hW, hu]; exact ⟨u, by ring⟩
    · have h2t : (2 : ℤ) ∣ (t - 1) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp; push_cast; rw [ht1]; decide
      rcases h2t with ⟨u, hu⟩
      change (16 : ℤ) ∣ (W g ω - 4 * sgn (t : ZMod 2))
      rw [ht1, sgn_one, hW]; exact ⟨u + 1, by linarith⟩
  -- Step 4: Exact Fiber Rigidity on `{b = 0}`!
  let h : Vec k → ZMod 2 := fun a => q ((splitTwoMulEquiv k).symm (a, 0))
  let F : Vec k → ℤ := fun x => ∑ y : Vec k, sgn (g ((splitTwoMulEquiv k).symm (x, y)))
  have hWg_slice : ∀ a : Vec k, W g ((splitTwoMulEquiv k).symm (a, 0)) = 4 * sgn (h a) := by
    intro a
    have hb := hg0 a; rw [abs_le] at hb
    rcases h16_sgn ((splitTwoMulEquiv k).symm (a, 0)) with ⟨t, ht⟩
    change W g ((splitTwoMulEquiv k).symm (a, 0)) - 4 * sgn (h a) = 16 * t at ht
    rcases zmod2_cases (h a) with h0 | h0 <;> rw [h0] at ht ⊢ <;> simp [sgn] at ht ⊢ <;> omega
  have hwalsh_F : ∀ a : Vec k, walsh F a = W g ((splitTwoMulEquiv k).symm (a, 0)) := by
    intro a
    simp only [W, walsh, F]
    rw [← Equiv.sum_comp (splitTwoMulEquiv k).symm.toEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [LinearEquiv.coe_toEquiv, splitTwoMul_dot, zero_dotProduct, add_zero]
  have hF_inv : ∀ x : Vec k, (2 : ℤ) ^ k * F x = 4 * W h x := by
    intro x
    have h1 := walsh_walsh F x
    have h2 : walsh (walsh F) x = 4 * W h x := by
      simp only [W, walsh, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      change walsh F a * sgn (dotProduct x a) = 4 * (sgn (h a) * sgn (dotProduct x a))
      rw [hwalsh_F a, hWg_slice a]; ring
    rw [h2] at h1; exact h1.symm
  have hF_sq : ∑ x : Vec k, (F x) ^ 2 = 16 := by
    have hp := parseval F
    have hsumW : ∑ a : Vec k, (walsh F a) ^ 2 = 16 * (2 : ℤ) ^ k := by
      have hterm : ∀ a : Vec k, (walsh F a) ^ 2 = 16 := fun a => by
        rw [hwalsh_F a, hWg_slice a, mul_pow, sgn_sq]; norm_num
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]; ring
    rw [hsumW] at hp
    have hpos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
    nlinarith
  have hWh_dvd : ∀ x : Vec k, (2 : ℤ) ^ (k - 1) ∣ W h x := by
    intro x
    have hF_even : (2 : ℤ) ∣ F x := by
      have hsub : (2 : ℤ) ∣ ∑ y : Vec k, (sgn (g ((splitTwoMulEquiv k).symm (x, y))) - 1) :=
        Finset.dvd_sum fun y _ => by
          rcases zmod2_cases (g ((splitTwoMulEquiv k).symm (x, y))) with h0 | h0 <;> rw [h0] <;> decide
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
        mul_one, Nat.cast_pow, Nat.cast_ofNat] at hsub
      have h2k : (2 : ℤ) ∣ (2 : ℤ) ^ k := dvd_pow_self 2 (by omega)
      simpa [F] using dvd_add hsub h2k
    rcases hF_even with ⟨t, ht⟩
    have hinv := hF_inv x
    rw [ht] at hinv
    refine ⟨t, ?_⟩
    have hpow : (2 : ℤ) ^ k * 2 = 4 * (2 : ℤ) ^ (k - 1) := by
      have h4eq : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
      rw [← pow_succ, h4eq, ← pow_add]; congr 1; omega
    rw [← mul_assoc, hpow] at hinv
    linarith
  -- Step 5: Universal Mod-16 Rank Lower Bound `2^(k - 3) + 2 ≤ 2^r`!
  refine ⟨h8_sub4, hq_quad, h16_sgn, hWg_slice, hF_inv, hF_sq, hWh_dvd, fun r hL1 => ?_⟩
  let N : ℤ := (2 : ℤ) ^ k
  have h16N : (16 : ℤ) ∣ N := by
    have : N = 16 * (2 : ℤ) ^ (k - 4) := by
      simp only [N]; calc (2 : ℤ) ^ k = (2 : ℤ) ^ (4 + (k - 4)) := by rw [Nat.add_sub_of_le hk]
        _ = 16 * (2 : ℤ) ^ (k - 4) := by rw [pow_add]; norm_num
    exact ⟨(2 : ℤ) ^ (k - 4), this⟩
  let L : Vec (2 * k) → ℤ := fun ω => N ^ 2 - 16 + 8 * (sgn (q ω) * W g ω) - (sgn (q ω) * W g ω) ^ 2
  have hL_nn : ∀ ω : Vec (2 * k), 0 ≤ L ω := by
    intro ω
    have hmod_alt : (16 : ℤ) ∣ (W g ω - 4 - 8 * ((q ω).val : ℤ)) := by
      rcases h16_sgn ω with ⟨t, ht⟩
      rcases zmod2_cases (q ω) with hq0 | hq1
      · rw [hq0, sgn_zero, mul_one] at ht; rw [hq0, ZMod.val_zero]
        exact ⟨t, by simp only [Nat.cast_zero, mul_zero, sub_zero]; linarith⟩
      · rw [hq1, sgn_one] at ht; rw [hq1, ZMod.val_one]
        exact ⟨t - 1, by simp only [Nat.cast_one, mul_one]; linarith⟩
    exact nonneg_L1_term h16N (hall ω) hmod_alt
  -- Lower bound `∑ L ≥ ∑_{b=0} L(a, 0) = N * N^2 = N^3`!
  have hL_lb : N ^ 3 ≤ ∑ ω : Vec (2 * k), L ω := by
    let emb : Vec k → Vec (2 * k) := fun a => (splitTwoMulEquiv k).symm (a, 0)
    have hemb_inj : Function.Injective emb := fun a₁ a₂ hEq =>
      congrArg Prod.fst ((splitTwoMulEquiv k).symm.injective hEq)
    let S0 : Finset (Vec (2 * k)) := Finset.univ.image emb
    have hcard : (S0.card : ℤ) = N := by
      rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, card_vec]; norm_cast
    have hsub := Finset.sum_le_univ_sum_of_nonneg (s := S0) hL_nn
    have hS0 : N ^ 3 = ∑ ω ∈ S0, L ω := by
      calc N ^ 3 = (S0.card : ℤ) * N ^ 2 := by rw [hcard]; ring
        _ = ∑ _ω ∈ S0, N ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ ω ∈ S0, L ω := by
            refine Finset.sum_congr rfl fun ω hω => ?_
            rcases Finset.mem_image.mp hω with ⟨a, _, rfl⟩
            have hW := hWg_slice a
            have hy4 : sgn (q (emb a)) * W g (emb a) = 4 := by
              change sgn (h a) * W g ((splitTwoMulEquiv k).symm (a, 0)) = 4
              rw [hW]; have := sgn_sq (h a); linear_combination 4 * this
            simp only [L, hy4]; ring
    linarith
  -- Upper bound `∑ L = 8 * ∑ sgn(q) * W g - 16 * N^2 ≤ 8 * 2^(2*k + r) - 16 * N^2`!
  have hL_eq : ∑ ω : Vec (2 * k), L ω = 8 * (∑ z : Vec (2 * k), sgn (g z) * W q z) - 16 * N ^ 2 := by
    have hterm : ∀ ω : Vec (2 * k), L ω = (N ^ 2 - 16) + 8 * (sgn (q ω) * W g ω) - (W g ω) ^ 2 := fun ω => by
      simp only [L]; rw [mul_pow, sgn_sq, one_mul]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      card_vec, nsmul_eq_mul, ← Finset.mul_sum, parseval_W, Nat.cast_pow, Nat.cast_ofNat]
    have hdual : ∑ ω : Vec (2 * k), sgn (q ω) * W g ω = ∑ z : Vec (2 * k), sgn (g z) * W q z := by
      change ∑ ω : Vec (2 * k), sgn (q ω) * walsh (fun z => sgn (g z)) ω = _
      rw [walsh_inner]
      refine Finset.sum_congr rfl fun z _ => mul_comm _ _
    have hN2 : (2 : ℤ) ^ (2 * k) = N ^ 2 := by simp only [N]; rw [← pow_mul, mul_comm]
    have hN4 : (2 : ℤ) ^ (2 * (2 * k)) = N ^ 4 := by simp only [N]; rw [← pow_mul]; congr 1; ring
    rw [hdual, hN2, hN4]; ring
  have hdual_ub : ∑ z : Vec (2 * k), sgn (g z) * W q z ≤ (2 : ℤ) ^ (2 * k + r) := by
    calc ∑ z : Vec (2 * k), sgn (g z) * W q z
        ≤ |∑ z : Vec (2 * k), sgn (g z) * W q z| := le_abs_self _
      _ ≤ ∑ z : Vec (2 * k), |sgn (g z) * W q z| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z : Vec (2 * k), |W q z| :=
          Finset.sum_congr rfl fun z _ => by rw [abs_mul, abs_sgn, one_mul]
      _ ≤ (2 : ℤ) ^ (2 * k + r) := hL1
  have hN2_eq : (2 : ℤ) ^ (2 * k) = N ^ 2 := by simp only [N]; rw [← pow_mul, mul_comm]
  have hpow_r : (2 : ℤ) ^ (2 * k + r) = N ^ 2 * (2 : ℤ) ^ r := by rw [pow_add, hN2_eq]
  have h8_k3 : 8 * (2 : ℤ) ^ (k - 3) = N := by
    have h8 : (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
    simp only [N]; rw [h8, ← pow_add]; congr 1; omega
  have hN2_pos : 0 < N ^ 2 := by positivity
  nlinarith

/-! ### Theorem 7e: Mod-32 & 4-Flat Rigidity for `g₁₀` Case (IIb) at `r = 3` -/

/-- Precomposing any quadratic function with an affine embedding preserves `IsQuadratic`. -/
private lemma isQuadratic_comp_affine {m d : ℕ} (q : Vec m → ZMod 2) (hq : IsQuadratic q)
    (a₀ : Vec m) (Lmap : Vec d →ₗ[ZMod 2] Vec m) :
    IsQuadratic (fun u : Vec d => q (a₀ + Lmap u)) := by
  intro a v₁ v₂ v₃
  have h := hq (a₀ + Lmap a) (Lmap v₁) (Lmap v₂) (Lmap v₃)
  convert h using 2 with c₁; congr 1; ext c₂; congr 1; ext c₃
  simp [map_add, map_smul, add_assoc]

/-- **Theorem 7e (`g10_caseIIb_r3_mod32_rigidity`)**:
    For EVERY `g : Vec 10 → ZMod 2` satisfying Paper 10's `g₁₀` lifting target
    (`|W g (a, 0)| ≤ 4` and `|W g (a, b)| ≤ 36` for `b ≠ 0`) whose quadratic mod-16 quotient
    `q(ω) = ((W g ω - 4)/8) mod 2` has half-rank `r = 3` (`∑ |W q| ≤ 2^(10 + 3)`):
    1. **`∀ ω : Vec 10, 32 ∣ (W g ω - 4 * sgn (q ω))`** everywhere on `Vec 10`!
    2. Letting `Z'_s(ω) := if (splitTwoMulEquiv 5 ω).2 ≠ 0 ∧ W g ω = 4 * sgn (q ω) then 1 else 0`,
       EITHER **`∀ ω : Vec 10, Z'_s ω = 0`** (perfectly two-valued `±32` shift on `{b ≠ 0}`)
       OR **`wt Z'_s = 16 ∧ IsAffineFlat 4 Z'_s`**! -/
theorem g10_caseIIb_r3_mod32_rigidity
    (g : Vec 10 → ZMod 2)
    (hg0 : ∀ a : Vec 5, |W g ((splitTwoMulEquiv 5).symm (a, 0))| ≤ 4)
    (hgnz : ∀ a b : Vec 5, b ≠ 0 → |W g ((splitTwoMulEquiv 5).symm (a, b))| ≤ 36)
    (hL1 : (∑ z : Vec 10, |W (fun ω : Vec 10 => (((W g ω - 4) / 8 : ℤ) : ZMod 2)) z|) ≤
      (2 : ℤ) ^ (10 + 3)) :
    let q : Vec 10 → ZMod 2 := fun ω => (((W g ω - 4) / 8 : ℤ) : ZMod 2)
    let Z'_s : Vec 10 → ZMod 2 := fun ω =>
      if (splitTwoMulEquiv 5 ω).2 ≠ 0 ∧ W g ω = 4 * sgn (q ω) then 1 else 0
    (∀ ω : Vec 10, (32 : ℤ) ∣ (W g ω - 4 * sgn (q ω))) ∧
    ((∀ ω : Vec 10, Z'_s ω = 0) ∨ (wt Z'_s = 16 ∧ IsAffineFlat 4 Z'_s)) := by
  have hcl := g2k_lifting_classification_and_rank_bound (k := 5) (by decide) g hg0 (by simpa using hgnz)
  have hq_quad : IsQuadratic (fun ω : Vec 10 => (((W g ω - 4) / 8 : ℤ) : ZMod 2)) := hcl.2.1
  have h16_sgn : ∀ ω : Vec 10,
      (16 : ℤ) ∣ (W g ω - 4 * sgn ((((W g ω - 4) / 8 : ℤ) : ZMod 2))) := hcl.2.2.1
  have hWg_slice : ∀ a : Vec 5,
      W g ((splitTwoMulEquiv 5).symm (a, 0)) =
      4 * sgn ((((W g ((splitTwoMulEquiv 5).symm (a, 0)) - 4) / 8 : ℤ) : ZMod 2)) := hcl.2.2.2.1
  let q : Vec 10 → ZMod 2 := fun ω => (((W g ω - 4) / 8 : ℤ) : ZMod 2)
  let G : Vec 10 → ℤ := fun ω => W g ω - 4 * sgn (q ω)
  let Z'_s : Vec 10 → ZMod 2 := fun ω =>
    if (splitTwoMulEquiv 5 ω).2 ≠ 0 ∧ W g ω = 4 * sgn (q ω) then 1 else 0
  have hall := g2k_all_bound (k := 5) (by decide) g hg0 (by simpa using hgnz)
  -- Step 1: Slack bound `∑_{b ≠ 0} L(ω) ≤ 16 * 1024`!
  let L : Vec 10 → ℤ := fun ω => 1024 - 16 + 8 * (sgn (q ω) * W g ω) - (sgn (q ω) * W g ω) ^ 2
  have hL_in_G : ∀ ω : Vec 10, L ω = 1024 - (G ω) ^ 2 := by
    intro ω
    have hsq := sgn_sq (q ω)
    simp only [L, G]
    have h1 : (sgn (q ω) * W g ω) ^ 2 = (W g ω) ^ 2 := by rw [mul_pow, hsq, one_mul]
    rw [h1]
    linear_combination 16 * hsq
  have hG_bd : ∀ ω : Vec 10, |G ω| ≤ 32 := by
    intro ω
    have hmod_alt : (16 : ℤ) ∣ (W g ω - 4 - 8 * ((q ω).val : ℤ)) := by
      rcases h16_sgn ω with ⟨t, ht⟩
      change W g ω - 4 * sgn (q ω) = 16 * t at ht
      rcases zmod2_cases (q ω) with hq0 | hq1
      · rw [hq0, sgn_zero, mul_one] at ht; rw [hq0, ZMod.val_zero]
        exact ⟨t, by simp only [Nat.cast_zero, mul_zero, sub_zero]; linarith⟩
      · rw [hq1, sgn_one] at ht; rw [hq1, ZMod.val_one]
        exact ⟨t - 1, by simp only [Nat.cast_one, mul_one]; linarith⟩
    have hnn := nonneg_L1_term (N := 32) (by decide) (by simpa using hall ω) hmod_alt
    have hL_eq := hL_in_G ω
    have hsq : (G ω) ^ 2 ≤ 32 ^ 2 := by
      have : L ω = 32 ^ 2 - 16 + 8 * (sgn (q ω) * W g ω) - (sgn (q ω) * W g ω) ^ 2 := by simp [L]
      linarith
    rw [← sq_abs (G ω)] at hsq
    nlinarith [abs_nonneg (G ω)]
  have hL_nn : ∀ ω : Vec 10, 0 ≤ L ω := fun ω => by
    rw [hL_in_G ω, show (1024 : ℤ) = 32 ^ 2 by norm_num, ← sq_abs (G ω)]
    have := pow_le_pow_left₀ (abs_nonneg _) (hG_bd ω) 2; linarith
  have hL_tot_ub : ∑ ω : Vec 10, L ω ≤ 48 * 1024 := by
    have hL_eq : ∑ ω : Vec 10, L ω = 8 * (∑ z : Vec 10, sgn (g z) * W q z) - 16 * 1024 := by
      have hterm : ∀ ω : Vec 10, L ω = (1024 - 16) + 8 * (sgn (q ω) * W g ω) - (W g ω) ^ 2 := fun ω => by
        simp only [L]; rw [mul_pow, sgn_sq, one_mul]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        card_vec, nsmul_eq_mul, ← Finset.mul_sum, parseval_W]
      have hdual : ∑ ω : Vec 10, sgn (q ω) * W g ω = ∑ z : Vec 10, sgn (g z) * W q z := by
        change ∑ ω : Vec 10, sgn (q ω) * walsh (fun z => sgn (g z)) ω = _
        rw [walsh_inner]; exact Finset.sum_congr rfl fun z _ => mul_comm _ _
      rw [hdual]; norm_num; ring
    have hdual_ub : ∑ z : Vec 10, sgn (g z) * W q z ≤ (2 : ℤ) ^ (10 + 3) := by
      calc ∑ z : Vec 10, sgn (g z) * W q z
          ≤ |∑ z : Vec 10, sgn (g z) * W q z| := le_abs_self _
        _ ≤ ∑ z : Vec 10, |sgn (g z) * W q z| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ z : Vec 10, |W q z| := Finset.sum_congr rfl fun z _ => by rw [abs_mul, abs_sgn, one_mul]
        _ ≤ (2 : ℤ) ^ (10 + 3) := hL1
    norm_num at hdual_ub; linarith
  have hL_slice : ∑ ω ∈ Finset.univ.filter (fun ω : Vec 10 => (splitTwoMulEquiv 5 ω).2 = 0), L ω = 32 * 1024 := by
    have hpt : ∀ ω ∈ Finset.univ.filter (fun ω : Vec 10 => (splitTwoMulEquiv 5 ω).2 = 0), L ω = 1024 := by
      intro ω hω
      have hb0 : (splitTwoMulEquiv 5 ω).2 = 0 := (Finset.mem_filter.mp hω).2
      have hrec : ω = (splitTwoMulEquiv 5).symm ((splitTwoMulEquiv 5 ω).1, 0) := by
        rw [← hb0, Prod.mk.eta, LinearEquiv.symm_apply_apply]
      rw [hL_in_G ω]
      have hG0 : G ω = 0 := by
        simp only [G]; conv_lhs => rw [hrec]
        rw [hWg_slice]; simp [q]
      rw [hG0]; norm_num
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun ω : Vec 10 => (splitTwoMulEquiv 5 ω).2 = 0)).card = 32 := by
      have hbij : (Finset.univ.filter (fun ω : Vec 10 => (splitTwoMulEquiv 5 ω).2 = 0)).card =
          (Finset.univ : Finset (Vec 5)).card := by
        refine Finset.card_bij (fun ω _ => (splitTwoMulEquiv 5 ω).1) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro ω₁ h₁ ω₂ h₂ hEq
          apply (splitTwoMulEquiv 5).injective
          exact Prod.ext hEq ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
        · intro a _; exact ⟨(splitTwoMulEquiv 5).symm (a, 0), by simp, by simp⟩
      rw [hbij, Finset.card_univ, card_vec]; decide
    rw [hcard]; norm_num
  have hL_off_ub :
      ∑ ω ∈ Finset.univ.filter (fun ω : Vec 10 => (splitTwoMulEquiv 5 ω).2 ≠ 0), L ω ≤ 16 * 1024 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ω : Vec 10 => (splitTwoMulEquiv 5 ω).2 = 0) L
    linarith
  -- Step 2: Flat-sum divisibility for `G` on `Vec 10` (`d = 5` gives `32 ∣ ∑ G`, `d = 7` gives `64 ∣ ∑ G`)!
  have hflat_G : ∀ (d rAx : ℕ), d < 10 → 2 * rAx < d → rAx + 3 ≤ d + 1 →
      ∀ (a₀ : Vec 10) (Lmap : Vec d →ₗ[ZMod 2] Vec 10), Function.Injective Lmap →
      (2 : ℤ) ^ (rAx + 3) ∣ ∑ u : Vec d, G (a₀ + Lmap u) := by
    intro d rAx hd hAx hle a₀ Lmap hLmap
    have hd_le : d ≤ 10 := Nat.le_of_lt hd
    have hW_dvd : (2 : ℤ) ^ (d + 1) ∣ ∑ u : Vec d, W g (a₀ + Lmap u) := by
      have hpoiss := walsh_sum_over_flat hd_le (W g) a₀ Lmap hLmap
      have hwf : ∀ x : Vec 10, walsh (W g) x = (2 : ℤ) ^ 10 * sgn (g x) :=
        fun x => walsh_walsh (fun z => sgn (g z)) x
      simp_rw [hwf] at hpoiss
      have hcard_ann : (Finset.univ.filter (fun x : Vec 10 => x ∈ annihilator Lmap)).card = 2 ^ (10 - d) := by
        have hp2 := walsh_sum_over_flat hd_le
          (fun z : Vec 10 => if z = 0 then (1 : ℤ) else 0) 0 Lmap hLmap
        have hwd : ∀ x : Vec 10, walsh (fun z : Vec 10 => if z = 0 then (1 : ℤ) else 0) x = 1 :=
          fun x => by simp [walsh, sgn_zero]
        simp_rw [hwd, dotProduct_zero, sgn_zero, mul_one] at hp2
        have hlhs : ∑ u : Vec d, (if (0 : Vec 10) + Lmap u = 0 then (1 : ℤ) else 0) = 1 := by
          have hiff : ∀ u : Vec d, ((0 : Vec 10) + Lmap u = 0) ↔ u = 0 := fun u => by
            rw [zero_add]; exact ⟨fun h => hLmap (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩
          simp_rw [hiff]; simp
        rw [hlhs, mul_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hp2
        exact_mod_cast hp2.symm
      have heven : (2 : ℤ) ∣
          ∑ x ∈ Finset.univ.filter (fun x : Vec 10 => x ∈ annihilator Lmap),
            sgn (dotProduct x a₀) * sgn (g x) := by
        have hsub : (2 : ℤ) ∣
            ∑ x ∈ Finset.univ.filter (fun x : Vec 10 => x ∈ annihilator Lmap),
              (sgn (dotProduct x a₀) * sgn (g x) - 1) :=
          Finset.dvd_sum fun x _ => by
            rcases zmod2_cases (dotProduct x a₀) with h1 | h1 <;> rcases zmod2_cases (g x) with h2 | h2 <;>
              rw [h1, h2] <;> decide
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_ann] at hsub
        have h2a : (2 : ℤ) ∣ ((2 ^ (10 - d) : ℕ) : ℤ) :=
          by exact_mod_cast (dvd_pow_self 2 (by omega : 10 - d ≠ 0))
        simpa using dvd_add hsub h2a
      rcases heven with ⟨t, ht⟩
      have hrhs_rew :
          (∑ x ∈ Finset.univ.filter (fun x : Vec 10 => x ∈ annihilator Lmap),
            sgn (dotProduct x a₀) * ((2 : ℤ) ^ 10 * sgn (g x))) =
          (2 : ℤ) ^ 10 * (2 * t) := by
        rw [← ht, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hrhs_rew] at hpoiss
      refine ⟨t, ?_⟩
      have hpow : (2 : ℤ) ^ 10 * (2 * t) = (2 : ℤ) ^ (10 - d) * ((2 : ℤ) ^ (d + 1) * t) := by
        have h1 : (2 : ℤ) ^ 10 * 2 = (2 : ℤ) ^ (10 - d) * (2 : ℤ) ^ (d + 1) := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        calc (2 : ℤ) ^ 10 * (2 * t) = ((2 : ℤ) ^ 10 * 2) * t := by ring
          _ = ((2 : ℤ) ^ (10 - d) * (2 : ℤ) ^ (d + 1)) * t := by rw [h1]
          _ = (2 : ℤ) ^ (10 - d) * ((2 : ℤ) ^ (d + 1) * t) := by ring
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (10 - d) := by positivity
      nlinarith
    have hW_r : (2 : ℤ) ^ (rAx + 3) ∣ ∑ u : Vec d, W g (a₀ + Lmap u) :=
      dvd_trans (pow_dvd_pow 2 hle) hW_dvd
    have hsgn_eq : ∀ b : ZMod 2, 4 * sgn b = 4 - 8 * (b.val : ℤ) := fun b => by
      rcases zmod2_cases b with rfl | rfl <;> decide
    have hq_aff : IsQuadratic (fun u : Vec d => q (a₀ + Lmap u)) :=
      isQuadratic_comp_affine q hq_quad a₀ Lmap
    have hwt_dvd : (2 : ℕ) ^ rAx ∣ wt (fun u : Vec d => q (a₀ + Lmap u)) :=
      ax_pow_two_dvd_wt (by decide : 1 ≤ 2) (by omega : rAx * 2 < d) _
        (algDegLe_two_of_isQuadratic _ hq_aff)
    have h4sgn_dvd : (2 : ℤ) ^ (rAx + 3) ∣ ∑ u : Vec d, 4 * sgn (q (a₀ + Lmap u)) := by
      simp_rw [hsgn_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec,
        nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_pow, Nat.cast_ofNat]
      have h1 : (2 : ℤ) ^ d * 4 = (2 : ℤ) ^ (d + 2) := by
        have h4 : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
        rw [h4, ← pow_add]
      have h2 : ∑ u : Vec d, ((q (a₀ + Lmap u)).val : ℤ) = (wt (fun u : Vec d => q (a₀ + Lmap u)) : ℤ) := by
        have hcard : (wt (fun u : Vec d => q (a₀ + Lmap u)) : ℤ) =
            ∑ u : Vec d, if q (a₀ + Lmap u) = 1 then (1 : ℤ) else 0 := by
          simp [wt, Finset.sum_boole]
        rw [hcard]; refine Finset.sum_congr rfl fun u _ => ?_
        rcases zmod2_cases (q (a₀ + Lmap u)) with h | h <;> rw [h] <;> decide
      rw [h1, h2]
      refine dvd_sub (pow_dvd_pow 2 (by omega)) ?_
      rcases hwt_dvd with ⟨t, ht⟩; refine ⟨t, ?_⟩
      have ht_int : (wt (fun u : Vec d => q (a₀ + Lmap u)) : ℤ) = (2 : ℤ) ^ rAx * t := by exact_mod_cast ht
      rw [ht_int]
      have h8 : (8 : ℤ) * (2 : ℤ) ^ rAx = (2 : ℤ) ^ (rAx + 3) := by
        have : (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
        rw [this, ← pow_add]; congr 1; omega
      calc (8 : ℤ) * ((2 : ℤ) ^ rAx * t) = (8 * (2 : ℤ) ^ rAx) * t := by ring
        _ = (2 : ℤ) ^ (rAx + 3) * t := by rw [h8]
    simp only [G, Finset.sum_sub_distrib]
    exact dvd_sub hW_r h4sgn_dvd
  -- Step 3: `EvenOnFlats 5 (m mod 2)` forces `32 ∣ G ω` everywhere!
  let m : Vec 10 → ZMod 2 := fun ω => ((G ω / 16 : ℤ) : ZMod 2)
  have heven_m : EvenOnFlats 5 m := by
    intro a₀ Lmap hLmap
    have h32 := hflat_G 5 2 (by decide) (by decide) (by decide) a₀ Lmap hLmap
    norm_num at h32
    have h2 : (2 : ℤ) ∣ ∑ u : Vec 5, (G (a₀ + Lmap u) / 16) := by
      rcases h32 with ⟨t, ht⟩; refine ⟨t, ?_⟩
      have hmul : 16 * ∑ u : Vec 5, (G (a₀ + Lmap u) / 16) = ∑ u : Vec 5, G (a₀ + Lmap u) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => Int.mul_ediv_cancel' (h16_sgn _)
      linarith
    simp only [m, ← Int.cast_sum]; rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h2
  have h32_G : ∀ ω : Vec 10, (32 : ℤ) ∣ G ω := by
    have hm0 : ∀ ω : Vec 10, m ω = 0 := by
      by_contra hnot; push Not at hnot; rcases hnot with ⟨ω₁, hω₁⟩
      have h1 : m ω₁ = 1 := by
        rcases zmod2_cases (m ω₁) with h | h
        · exact absurd h hω₁
        · exact h
      have hwt_m := wt_ge_of_even_on_flats 10 5 (by decide) (by decide) m heven_m ⟨ω₁, h1⟩
      norm_num at hwt_m
      -- Every `ω` with `m ω = 1` lies in `{b ≠ 0}` and contributes `1024 - 16^2 = 768` to `∑_{b ≠ 0} L`!
      let T := Finset.univ.filter (fun ω : Vec 10 => m ω = 1)
      have hT_sub : T ⊆ Finset.univ.filter (fun ω : Vec 10 => (splitTwoMulEquiv 5 ω).2 ≠ 0) := by
        intro ω hω
        have hm1 : m ω = 1 := (Finset.mem_filter.mp hω).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hb0
        have hrec : ω = (splitTwoMulEquiv 5).symm ((splitTwoMulEquiv 5 ω).1, 0) := by
          rw [← hb0, Prod.mk.eta, LinearEquiv.symm_apply_apply]
        have hG0 : G ω = 0 := by
          simp only [G]; conv_lhs => rw [hrec]; rw [hWg_slice]; simp [q]
        have : m ω = 0 := by simp [m, hG0]
        rw [this] at hm1; exact absurd hm1 (by decide)
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg hT_sub (fun ω _ _ => hL_nn ω)
      have hT_lb : (wt m : ℤ) * 768 ≤ ∑ ω ∈ T, L ω := by
        calc (wt m : ℤ) * 768 = ∑ _ω ∈ T, (768 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, wt]
          _ ≤ ∑ ω ∈ T, L ω := by
              refine Finset.sum_le_sum fun ω hω => ?_
              have hm1 : m ω = 1 := (Finset.mem_filter.mp hω).2
              rcases h16_sgn ω with ⟨k, hk⟩
              have hb := hG_bd ω
              change |G ω| ≤ 32 at hb
              have hGk : G ω = 16 * k := hk
              rw [hGk, abs_mul, show |(16 : ℤ)| = 16 by decide] at hb
              have hk_odd : ¬ (2 : ℤ) ∣ k := by
                intro h2
                have : m ω = 0 := by
                  simp only [m, hGk, show 16 * k / 16 = k by omega]
                  exact (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mpr h2
                rw [this] at hm1; exact absurd hm1 (by decide)
              have hk_pm1 : k = -1 ∨ k = 1 := by
                have hk_abs : |k| ≤ 2 := by linarith
                rw [abs_le] at hk_abs
                have : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
                rcases this with rfl | rfl | rfl | rfl | rfl
                · exact absurd (by decide) hk_odd
                · left; rfl
                · exact absurd (by decide) hk_odd
                · right; rfl
                · exact absurd (by decide) hk_odd
              rw [hL_in_G ω, hGk]
              rcases hk_pm1 with rfl | rfl <;> norm_num
      omega
    intro ω
    have h2 : (2 : ℤ) ∣ (G ω / 16) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (hm0 ω)
    rcases h2 with ⟨t, ht⟩
    have hmul := Int.mul_ediv_cancel' (h16_sgn ω)
    exact ⟨t, by linarith⟩
  -- Step 4: `EvenOnFlats 7 Z_s` and `EvenOnFlats 7 1_{b = 0}` ⇒ `EvenOnFlats 7 Z'_s`!
  let Z_s : Vec 10 → ZMod 2 := fun ω => if G ω = 0 then 1 else 0
  let Z_b0 : Vec 10 → ZMod 2 := fun ω => if (splitTwoMulEquiv 5 ω).2 = 0 then 1 else 0
  have hZ'_eq : ∀ ω : Vec 10, Z'_s ω = Z_s ω + Z_b0 ω := by
    intro ω
    by_cases hb0 : (splitTwoMulEquiv 5 ω).2 = 0
    · have hrec : ω = (splitTwoMulEquiv 5).symm ((splitTwoMulEquiv 5 ω).1, 0) := by
        rw [← hb0, Prod.mk.eta, LinearEquiv.symm_apply_apply]
      have hG0 : G ω = 0 := by simp only [G]; conv_lhs => rw [hrec]; rw [hWg_slice]; simp [q]
      simp [Z'_s, Z_s, Z_b0, hb0, hG0]; decide
    · have hiff : (W g ω = 4 * sgn (q ω)) ↔ G ω = 0 := by simp only [G, sub_eq_zero]
      simp only [Z'_s, Z_s, Z_b0, if_neg hb0, add_zero, hiff]
      by_cases hG : G ω = 0
      · rw [if_pos ⟨hb0, hG⟩, if_pos hG]
      · rw [if_neg (fun h => hG h.2), if_neg hG]
  have heven_Zs : EvenOnFlats 7 Z_s := by
    intro a₀ Lmap hLmap
    have h64 := hflat_G 7 3 (by decide) (by decide) (by decide) a₀ Lmap hLmap
    norm_num at h64
    let sv : Vec 10 → ℤ := fun ω => G ω / 32
    have hsv_mod2 : ∀ ω : Vec 10, (sv ω : ZMod 2) = 1 + Z_s ω := by
      intro ω
      rcases h32_G ω with ⟨t, ht⟩
      have hb := hG_bd ω; rw [ht, abs_mul, show |(32 : ℤ)| = 32 by decide] at hb
      have ht_cases : t = -1 ∨ t = 0 ∨ t = 1 := by
        have ht_abs : |t| ≤ 1 := by linarith
        rw [abs_le] at ht_abs; omega
      have hst : sv ω = t := by simp only [sv, ht]; omega
      rcases ht_cases with rfl | rfl | rfl
      · simp [hst, Z_s, ht]
      · simp [hst, Z_s, ht]; decide
      · simp [hst, Z_s, ht]
    have h2 : (2 : ℤ) ∣ ∑ u : Vec 7, sv (a₀ + Lmap u) := by
      rcases h64 with ⟨t, ht⟩; refine ⟨t, ?_⟩
      have hmul : 32 * ∑ u : Vec 7, sv (a₀ + Lmap u) = ∑ u : Vec 7, G (a₀ + Lmap u) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => Int.mul_ediv_cancel' (h32_G _)
      linarith
    have hs0 : ((∑ u : Vec 7, sv (a₀ + Lmap u) : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2
    rw [Int.cast_sum] at hs0
    simp_rw [hsv_mod2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_vec,
      nsmul_eq_mul, mul_one] at hs0
    have h128z : ((2 ^ 7 : ℕ) : ZMod 2) = 0 := by decide
    rw [h128z, zero_add] at hs0
    exact hs0
  -- `Z_b0` is a 5-subspace indicator, so `AlgDegLe 5 (Z_b0 ∘ (a₀ + Lmap))`, hence by Ax (`1 * 5 < 7`), `EvenOnFlats 7 Z_b0`!
  have heven_Zb0 : EvenOnFlats 7 Z_b0 := by
    intro a₀ Lmap _
    have hdeg_pull : AlgDegLe 5 (fun u : Vec 7 => Z_b0 (a₀ + Lmap u)) := by
      have hprod : (fun u : Vec 7 => Z_b0 (a₀ + Lmap u)) =
          fun u => ∏ i : Fin 5, ((1 + (splitTwoMulEquiv 5 a₀).2 i) + (splitTwoMulEquiv 5 (Lmap u)).2 i) := by
        ext u; simp only [Z_b0, map_add, Prod.snd_add]
        by_cases h0 : (splitTwoMulEquiv 5 a₀).2 + (splitTwoMulEquiv 5 (Lmap u)).2 = 0
        · rw [if_pos h0]
          exact (Finset.prod_eq_one fun i _ => by
            have hi : (splitTwoMulEquiv 5 a₀).2 i + (splitTwoMulEquiv 5 (Lmap u)).2 i = 0 := congrFun h0 i
            rw [add_assoc, hi, add_zero]).symm
        · rw [if_neg h0]
          have hex : ∃ i : Fin 5, (splitTwoMulEquiv 5 a₀).2 i + (splitTwoMulEquiv 5 (Lmap u)).2 i = 1 := by
            by_contra hall; push Not at hall; apply h0; ext i
            rcases zmod2_cases ((splitTwoMulEquiv 5 a₀).2 i + (splitTwoMulEquiv 5 (Lmap u)).2 i) with hi | hi
            · exact hi
            · exact absurd hi (hall i)
          rcases hex with ⟨i₀, hi₀⟩
          exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [add_assoc, hi₀]; decide)).symm
      rw [hprod]
      have hprod_deg := algDegLe_prod (s := (Finset.univ : Finset (Fin 5)))
        (fun i u => (1 + (splitTwoMulEquiv 5 a₀).2 i) + (splitTwoMulEquiv 5 (Lmap u)).2 i)
        fun i _ => algDegLe_add (algDegLe_const _)
          (algDegLe_comp_linearMap (algDegLe_coord le_rfl i)
            (((LinearMap.snd (ZMod 2) (Vec 5) (Vec 5)).comp (splitTwoMulEquiv 5).toLinearMap).comp Lmap))
      rw [show (Finset.univ : Finset (Fin 5)).card = 5 by decide] at hprod_deg
      exact hprod_deg
    have h2wt := ax_pow_two_dvd_wt (m := 7) (d := 5) (r := 1) (by decide) (by decide) _ hdeg_pull
    have hsum_eq : (∑ u : Vec 7, Z_b0 (a₀ + Lmap u)) = ((wt (fun u : Vec 7 => Z_b0 (a₀ + Lmap u)) : ℕ) : ZMod 2) := by
      unfold wt
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only
      split_ifs with h1
      · rw [Nat.cast_one]; exact h1
      · rw [Nat.cast_zero]
        rcases zmod2_cases (Z_b0 (a₀ + Lmap u)) with h | h
        · exact h
        · exact absurd h h1
    rw [hsum_eq, ZMod.natCast_eq_zero_iff]
    rw [pow_one] at h2wt
    exact h2wt
  have heven_Z' : EvenOnFlats 7 Z'_s := by
    intro a₀ Lmap hLmap
    simp_rw [hZ'_eq, Finset.sum_add_distrib, heven_Zs a₀ Lmap hLmap, heven_Zb0 a₀ Lmap hLmap, add_zero]
  -- Step 5: Exact `∑_{b ≠ 0} L = 1024 * wt Z'_s ≤ 16 * 1024` ⇒ `Z'_s ≡ 0` or `wt = 16 ∧ 4-flat`!
  have hL_off_eq :
      ∑ ω ∈ Finset.univ.filter (fun ω : Vec 10 => (splitTwoMulEquiv 5 ω).2 ≠ 0), L ω =
      1024 * (wt Z'_s : ℤ) := by
    have hpt : ∀ ω : Vec 10,
        (if (splitTwoMulEquiv 5 ω).2 ≠ 0 then L ω else 0) =
        if Z'_s ω = 1 then 1024 else 0 := by
      intro ω
      rcases h32_G ω with ⟨t, ht⟩
      have hb := hG_bd ω; rw [ht, abs_mul, show |(32 : ℤ)| = 32 by decide] at hb
      have ht_cases : t = -1 ∨ t = 0 ∨ t = 1 := by
        have ht_abs : |t| ≤ 1 := by linarith
        rw [abs_le] at ht_abs; omega
      have hiff : (W g ω = 4 * sgn (q ω)) ↔ G ω = 0 := by simp only [G, sub_eq_zero]
      by_cases hbnz : (splitTwoMulEquiv 5 ω).2 ≠ 0
      · rw [if_pos hbnz, hL_in_G ω]
        rcases ht_cases with rfl | rfl | rfl <;> simp [Z'_s, hbnz, hiff, ht]
      · rw [if_neg hbnz]; simp [Z'_s, hbnz]
    rw [Finset.sum_filter]
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, wt]
  refine ⟨h32_G, ?_⟩
  by_cases hZ0 : ∀ ω : Vec 10, Z'_s ω = 0
  · left; exact hZ0
  · right
    push Not at hZ0; rcases hZ0 with ⟨ω₁, hω₁⟩
    have h1 : Z'_s ω₁ = 1 := by
      rcases zmod2_cases (Z'_s ω₁) with h | h
      · exact absurd h hω₁
      · exact h
    have hge := wt_ge_of_even_on_flats 10 7 (by decide) (by decide) Z'_s heven_Z' ⟨ω₁, h1⟩
    norm_num at hge
    have hwt16 : wt Z'_s = 16 := by omega
    have hflat := wt_min_is_flat_of_even_on_flats 10 7 (by decide) (by decide) Z'_s heven_Z' hwt16
    exact ⟨hwt16, hflat⟩

end NLB12Degree7
