import E9Elimination.Walsh
import E9Elimination.Quadratic
import E9Elimination.Balanced2nMain
import NLB12Unrestricted.PoissonRM
import NLB12Unrestricted.Mod32Shifted

/-!
# Unrestricted Case A Eliminations and Exact Counterexample Lifting (Theorems 5 & 6)

This module proves:
1. `caseA_normalization`: Mod-16 normalization of ANY balanced `f : Vec (2*n) → ZMod 2` in Case A
   (`∃ ω, ¬ 8 ∣ W f ω`), with NO `|W f| ≤ 2^n + 4` restriction.
2. **Theorem 5a (`caseA_Q_zero_impossible`)**: For EVERY `n ≥ 4`, Case A with `Q ≡ 0` is
   incompatible with `|W f| ≤ 2^n + 8`.
3. **Theorem 5b & 5c (`caseA_linearQ_rigidity` and `caseA_linearQ_flat_impossible`)**:
   For EVERY `n ≥ 4`, Case A with linear `Q a = a · s` (`s ≠ 0`) forces `|supp(u)| ≥ 2^(2n-2)`;
   and for EVERY `n ≥ 5`, if `|supp(u)| = 2^(2n-2)` and `supp(u)` is a `(2n-2)`-dimensional
   affine flat, `f` is IMPOSSIBLE by direct reduction to `E9Elimination.balanced_nonlinearity_bound`
   (sharp: explicitly realized at `2n = 8`!).
4. **Theorem 5d (`caseA_linearQ_mod32_low_rank_impossible`)**: For EVERY `n ≥ 4`, in Case A with
   linear `Q a = a · s` (`s ≠ 0`) and arbitrary `|supp(u)| ≥ 2^(2n-2)`, if the mod-32 bit
   on `{c = 0, a · s = 1}` has Walsh L¹ norm `≤ 2^(2*n - 2 + r_3)`, then `2^(n - 1) + 16 ≤ 16 * 2^(r_3)`
   — eliminating `r_3 = 0` for ALL `n ≥ 4` and **`r_3 = 1` for ALL `n ≥ 6` (`2n ≥ 12`)**!
5. **Theorem 6 (`lift_unbalanced_to_balanced_delta8` and `lift_g10_to_balanced_nl2012`)**:
   For EVERY `n ≥ 4`, any unbalanced `(2n-2)`-variable `g` with `|W g (a, 0)| ≤ 4` and
   `|W g (a, b)| ≤ 2^(n-1) + 4` (`b ≠ 0`) lifts explicitly to a balanced `2n`-variable `f`
   with `|W f ω| ≤ 2^n + 8` everywhere.
-/

open Finset BigOperators
open E9Elimination

namespace NLB12Unrestricted

/-! ### Part 1: General Case A Mod-16 Normalization (for ANY `Δ`, e.g. `Δ = 8`) -/

/-- General Case A normalization (works for ANY bound `B : ℤ`):
    Any balanced `f : Vec (2*n) → ZMod 2` (`n ≥ 3`) with `∀ ω, |W f ω| ≤ B` and
    `∃ ω, ¬ 8 ∣ W f ω` normalizes linearly/affinely to `f₂ : Vec ((2*n - 1) + 1) → ZMod 2`
    and a quadratic `Q : Vec (2*n - 1) → ZMod 2` (`Q 0 = 0`) with:
    - `IsBalanced f₂`,
    - `∀ ω, |W f₂ ω| ≤ B`,
    - `∀ a c, 16 ∣ (W f₂ (snocEquiv (2*n - 1) (a, c)) - 4 * c.val - 8 * (Q a).val)`. -/
theorem caseA_normalization {n : ℕ} (hn : 3 ≤ n) {B : ℤ}
    (f : Vec (2 * n) → ZMod 2) (hbal : IsBalanced f)
    (hW : ∀ ω : Vec (2 * n), |W f ω| ≤ B)
    (hCaseA : ∃ ω : Vec (2 * n), ¬ (8 : ℤ) ∣ W f ω) :
    ∃ (f₂ : Vec ((2 * n - 1) + 1) → ZMod 2) (Q : Vec (2 * n - 1) → ZMod 2),
      IsQuadratic Q ∧ Q 0 = 0 ∧ IsBalanced f₂ ∧
      (∀ ω : Vec ((2 * n - 1) + 1), |W f₂ ω| ≤ B) ∧
      (∀ (a : Vec (2 * n - 1)) (c : ZMod 2),
        (16 : ℤ) ∣ (W f₂ (snocEquiv (2 * n - 1) (a, c)) - 4 * (c.val : ℤ) - 8 * ((Q a).val : ℤ))) := by
  have h4dvd : ∀ ω : Vec (2 * n), (4 : ℤ) ∣ W f ω := four_dvd_W_of_balanced (by omega) f hbal
  let p_lin : Vec (2 * n) → ZMod 2 := fun ω => ((W f ω / 4 : ℤ) : ZMod 2)
  have hp_diff : ∀ a u v : Vec (2 * n),
      p_lin a + p_lin (a + u) + p_lin (a + v) + p_lin (a + u + v) = 0 := by
    intro a u v
    have h8 := W_second_diff_mod_eight (by omega) f a u v
    have ha := Int.mul_ediv_cancel' (h4dvd a)
    have hau := Int.mul_ediv_cancel' (h4dvd (a + u))
    have hav := Int.mul_ediv_cancel' (h4dvd (a + v))
    have hauv := Int.mul_ediv_cancel' (h4dvd (a + u + v))
    have hdiv2 : (2 : ℤ) ∣
        (W f a / 4 + W f (a + u) / 4 + W f (a + v) / 4 + W f (a + u + v) / 4) := by
      rcases h8 with ⟨t, ht⟩; exact ⟨t, by linarith⟩
    simp only [p_lin, ← Int.cast_add]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hdiv2
  rcases affine_of_second_diff_zero p_lin hp_diff with ⟨b, c_lin, hp_eq⟩
  have hc_lin : c_lin = 0 := by
    have h0 := hp_eq 0
    simp only [p_lin, show W f 0 = 0 from hbal, zero_dotProduct, zero_add] at h0
    norm_num at h0; exact h0.symm
  have hp_lin : ∀ ω : Vec (2 * n), p_lin ω = dotProduct ω b := fun ω => by
    rw [hp_eq, hc_lin, add_zero]
  have hb_ne : b ≠ 0 := by
    intro hb0
    rcases hCaseA with ⟨ω, hnot8⟩
    apply hnot8
    have hp0 : p_lin ω = 0 := by rw [hp_lin, hb0, dotProduct_zero]
    have h2 : (2 : ℤ) ∣ (W f ω / 4) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hp0
    rcases h2 with ⟨t, ht⟩
    have h4 := Int.mul_ediv_cancel' (h4dvd ω)
    exact ⟨t, by linarith⟩
  let m1 := 2 * n - 1
  have hm1_succ : m1 + 1 = 2 * n := by omega
  let eCast : Vec (m1 + 1) ≃ₗ[ZMod 2] Vec (2 * n) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hm1_succ.symm)
  let b1 : Vec (m1 + 1) := eCast.symm b
  have hb1_ne : b1 ≠ 0 := fun h => hb_ne (by simpa [b1] using congrArg eCast h)
  let e_map : Vec (m1 + 1) ≃ₗ[ZMod 2] Vec (m1 + 1) := linearEquiv_map_last_to b1 hb1_ne
  let f₁ : Vec (m1 + 1) → ZMod 2 := fun x => f (eCast (e_map x))
  have hf₁_W : ∀ ω : Vec (m1 + 1),
      W f₁ ω = W f (eCast ((linearEquivTranspose e_map).symm ω)) := by
    intro ω
    have h2 : W f₁ ω = W (fun y => f (eCast y)) ((linearEquivTranspose e_map).symm ω) :=
      W_comp_linearEquiv (fun y => f (eCast y)) e_map ω
    rw [h2]
    simp only [W, walsh]
    rw [← Equiv.sum_comp eCast.toEquiv]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 2
    simp only [dotProduct, eCast, LinearEquiv.coe_toEquiv, LinearEquiv.funCongrLeft_apply]
    exact (Equiv.sum_comp (finCongr hm1_succ.symm)
      (fun j => ((linearEquivTranspose e_map).symm ω) j * y j)).symm
  have hf₁_bal : IsBalanced f₁ := by simp only [IsBalanced, hf₁_W, map_zero]; exact hbal
  have hf₁_bd : ∀ ω : Vec (m1 + 1), |W f₁ ω| ≤ B := fun ω => by rw [hf₁_W]; exact hW _
  have hf₁_mod8 : ∀ ω : Vec (m1 + 1), (8 : ℤ) ∣ (W f₁ ω - 4 * ((ω (Fin.last m1)).val : ℤ)) := by
    intro ω
    rw [hf₁_W]
    set ω' := eCast ((linearEquivTranspose e_map).symm ω)
    have h4 := Int.mul_ediv_cancel' (h4dvd ω')
    have hp := hp_lin ω'
    have hdot_eq : dotProduct ω' b = ω (Fin.last m1) := by
      have hb_eq : b = eCast b1 := (eCast.apply_symm_apply b).symm
      rw [hb_eq]
      have hcast_dot : dotProduct (eCast ((linearEquivTranspose e_map).symm ω)) (eCast b1) =
          dotProduct ((linearEquivTranspose e_map).symm ω) b1 := by
        simp only [dotProduct, eCast, LinearEquiv.funCongrLeft_apply]
        exact Equiv.sum_comp (finCongr hm1_succ.symm)
          (fun j => ((linearEquivTranspose e_map).symm ω) j * b1 j)
      rw [hcast_dot, ← linearEquiv_map_last_to_apply b1 hb1_ne]
      change dotProduct ((linearEquivTranspose e_map).symm ω) (e_map.toLinearMap (Pi.single (Fin.last m1) 1)) = _
      have htr := dotProduct_linearTranspose e_map.toLinearMap
        ((linearEquivTranspose e_map).symm ω) (Pi.single (Fin.last m1) 1)
      have happ : linearTranspose e_map.toLinearMap ((linearEquivTranspose e_map).symm ω) = ω :=
        (linearEquivTranspose e_map).apply_symm_apply ω
      rw [happ] at htr
      rw [← htr, dotProduct_single, mul_one]
    rw [hdot_eq] at hp
    set q := W f ω' / 4
    have hWf : W f ω' = 4 * q := by linarith
    rw [hWf]
    have hdiff_mod2 : ((q - ((ω (Fin.last m1)).val : ℤ) : ℤ) : ZMod 2) = 0 := by
      push_cast
      have hval : ((ω (Fin.last m1)).val : ZMod 2) = ω (Fin.last m1) := by
        rcases zmod2_cases (ω (Fin.last m1)) with h | h <;> rw [h] <;> decide
      rw [hval, show (q : ZMod 2) = p_lin ω' from rfl, hp, sub_self]
    have hdvd2 : (2 : ℤ) ∣ (q - ((ω (Fin.last m1)).val : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hdiff_mod2
    rcases hdvd2 with ⟨t, ht⟩
    exact ⟨t, by linarith⟩
  let q : Vec (m1 + 1) → ZMod 2 := fun ω =>
    (((W f₁ ω - 4 * ((ω (Fin.last m1)).val : ℤ)) / 8 : ℤ) : ZMod 2)
  have hq_quad : IsQuadratic q := by
    intro a u₁ u₂ u₃
    have h16 := W_third_diff_mod_sixteen (by omega : 4 ≤ m1 + 1) f₁ a u₁ u₂ u₃
    have h4c := four_dvd_sum_zmod2_val_cube (a (Fin.last m1)) (u₁ (Fin.last m1))
      (u₂ (Fin.last m1)) (u₃ (Fin.last m1))
    have h16c : (16 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
        4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last m1)).val : ℤ) := by
      rcases h4c with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      simp only [← Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
    have h16diff : (16 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
        (W f₁ (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
          4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last m1)).val : ℤ)) := by
      simp_rw [Finset.sum_sub_distrib]; exact dvd_sub h16 h16c
    have hdiv8 : ∀ ω : Vec (m1 + 1),
        8 * ((W f₁ ω - 4 * ((ω (Fin.last m1)).val : ℤ)) / 8) =
          W f₁ ω - 4 * ((ω (Fin.last m1)).val : ℤ) := fun ω => Int.mul_ediv_cancel' (hf₁_mod8 ω)
    have h2dvd : (2 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
        ((W f₁ (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
          4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last m1)).val : ℤ)) / 8) := by
      rcases h16diff with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hmul8 : 8 * ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
          ((W f₁ (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
            4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last m1)).val : ℤ)) / 8) =
          ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
            (W f₁ (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
              4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last m1)).val : ℤ)) := by
        simp_rw [Finset.mul_sum, hdiv8]
      linarith
    simp only [q, ← Int.cast_sum]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h2dvd
  let Q₀ : Vec m1 → ZMod 2 := fun a => q (snocEquiv m1 (a, 0))
  let Q₁ : Vec m1 → ZMod 2 := fun a => q (snocEquiv m1 (a, 1))
  have hQ₀_quad : IsQuadratic Q₀ :=
    isQuadratic_comp_linearMap hq_quad
      ((snocEquiv m1).toLinearMap.comp (LinearMap.inl (ZMod 2) (Vec m1) (ZMod 2)))
  have hQ₀_zero : Q₀ 0 = 0 := by
    have hsnoc0 : snocEquiv m1 (0, 0) = 0 := map_zero (snocEquiv m1)
    simp only [Q₀, hsnoc0, q, show W f₁ 0 = 0 from hf₁_bal, Pi.zero_apply, ZMod.val_zero]; decide
  let d_aff : Vec m1 → ZMod 2 := fun a => Q₀ a + Q₁ a
  have hd_aff : ∀ a u v : Vec m1,
      d_aff a + d_aff (a + u) + d_aff (a + v) + d_aff (a + u + v) = 0 := by
    intro a u v
    have h3 := hq_quad (snocEquiv m1 (a, 0)) (snocEquiv m1 (u, 0))
      (snocEquiv m1 (v, 0)) (snocEquiv m1 (0, 1))
    simp_rw [sum_zmod2, zero_smul, one_smul, add_zero, ← map_add] at h3
    simp only [Prod.mk_add_mk, add_zero, zero_add] at h3
    simp only [d_aff, Q₀, Q₁]; linear_combination h3
  rcases affine_of_second_diff_zero d_aff hd_aff with ⟨α, c₀, hd_eq⟩
  let f₂ : Vec (m1 + 1) → ZMod 2 := fun z => f₁ (z + snocEquiv m1 (α, 0)) + c₀
  have hWf₂ : ∀ (a : Vec m1) (c : ZMod 2),
      W f₂ (snocEquiv m1 (a, c)) = sgn (dotProduct a α + c₀) * W f₁ (snocEquiv m1 (a, c)) := by
    intro a c
    simp only [f₂]
    rw [W_add_const, W_translate, dotProduct_snoc, mul_zero, add_zero, sgn_add]; ring
  refine ⟨f₂, Q₀, hQ₀_quad, hQ₀_zero, ?_, ?_, ?_⟩
  · have hsnoc0 : snocEquiv m1 (0, 0) = 0 := map_zero (snocEquiv m1)
    change W f₂ 0 = 0
    rw [← hsnoc0, hWf₂, hsnoc0, show W f₁ 0 = 0 from hf₁_bal, mul_zero]
  · intro ω
    rcases (snocEquiv m1).surjective ω with ⟨⟨a, c⟩, rfl⟩
    rw [hWf₂, abs_mul, abs_sgn, one_mul]; exact hf₁_bd _
  · intro a c
    rw [hWf₂]
    set ω := snocEquiv m1 (a, c)
    have hω_last : ω (Fin.last m1) = c := by simp [ω, snocEquiv, Fin.last]
    have h8 := Int.mul_ediv_cancel' (hf₁_mod8 ω)
    rw [hω_last] at h8
    set k := (W f₁ ω - 4 * (c.val : ℤ)) / 8
    have hWf₁ : W f₁ ω = 8 * k + 4 * (c.val : ℤ) := by linarith
    have hkq : (k : ZMod 2) = q ω := by simp [q, k, hω_last]
    rw [hWf₁]
    rcases zmod2_cases c with hc | hc
    · have hkQ0 : (k : ZMod 2) = Q₀ a := by simpa [Q₀, ω, hc] using hkq
      have hk_mod : (2 : ℤ) ∣ (k - ((Q₀ a).val : ℤ)) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd (k - ((Q₀ a).val : ℤ)) 2).mp
        push_cast; rw [hkQ0]; rcases zmod2_cases (Q₀ a) with hq0 | hq0 <;> rw [hq0] <;> decide
      rcases hk_mod with ⟨t, ht⟩
      rw [hc, ZMod.val_zero]
      rcases zmod2_cases (dotProduct a α + c₀) with hs | hs
      · rw [hs, sgn_zero]; exact ⟨t, by simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero, one_mul]; linarith⟩
      · rw [hs, sgn_one]; exact ⟨-t - ((Q₀ a).val : ℤ), by simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero]; linarith⟩
    · have hkQ1 : (k : ZMod 2) = Q₁ a := by simpa [Q₁, ω, hc] using hkq
      have hda : dotProduct a α + c₀ = Q₀ a + Q₁ a := (hd_eq a).symm
      rw [hda, hc, ZMod.val_one]
      have hk_mod : (2 : ℤ) ∣ (k - ((Q₁ a).val : ℤ)) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd (k - ((Q₁ a).val : ℤ)) 2).mp
        push_cast; rw [hkQ1]; rcases zmod2_cases (Q₁ a) with hq1 | hq1 <;> rw [hq1] <;> decide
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

/-- Key automatic sharpening on `c = 1` in Case A at `Δ = 8`:
    if `16 ∣ M`, `|B| ≤ M + 8`, and `16 ∣ (B - 4 - 8 * q.val)`, then AUTOMATICALLY `|B| ≤ M + 4`! -/
lemma caseA_c1_auto_sharpen {M B : ℤ} {q : ZMod 2} (h16M : (16 : ℤ) ∣ M)
    (hbd : |B| ≤ M + 8) (hmod : (16 : ℤ) ∣ (B - 4 - 8 * (q.val : ℤ))) :
    |B| ≤ M + 4 := by
  rcases h16M with ⟨kM, hkM⟩
  rcases hmod with ⟨kB, hkB⟩
  rw [abs_le] at hbd ⊢
  rcases zmod2_cases q with rfl | rfl
  · simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, sub_zero] at hkB; omega
  · simp only [ZMod.val_one, Nat.cast_one, mul_one] at hkB; omega

/-! ### Helper: `u, v` splitting of a normalized `f₂ : Vec ((2*n - 1) + 1) → ZMod 2` -/

private def uOf {m1 : ℕ} (f₂ : Vec (m1 + 1) → ZMod 2) (y : Vec m1) : ℤ :=
  (sgn (f₂ (snocEquiv m1 (y, 0))) + sgn (f₂ (snocEquiv m1 (y, 1)))) / 2

private def vOf {m1 : ℕ} (f₂ : Vec (m1 + 1) → ZMod 2) (y : Vec m1) : ℤ :=
  (sgn (f₂ (snocEquiv m1 (y, 0))) - sgn (f₂ (snocEquiv m1 (y, 1)))) / 2

private lemma uOf_vals {m1 : ℕ} (f₂ : Vec (m1 + 1) → ZMod 2) (y : Vec m1) :
    uOf f₂ y = -1 ∨ uOf f₂ y = 0 ∨ uOf f₂ y = 1 := by
  simp only [uOf]
  rcases zmod2_cases (f₂ (snocEquiv m1 (y, 0))) with h0 | h0 <;>
  rcases zmod2_cases (f₂ (snocEquiv m1 (y, 1))) with h1 | h1 <;> simp [h0, h1, sgn]

private lemma vOf_vals {m1 : ℕ} (f₂ : Vec (m1 + 1) → ZMod 2) (y : Vec m1) :
    vOf f₂ y = -1 ∨ vOf f₂ y = 0 ∨ vOf f₂ y = 1 := by
  simp only [vOf]
  rcases zmod2_cases (f₂ (snocEquiv m1 (y, 0))) with h0 | h0 <;>
  rcases zmod2_cases (f₂ (snocEquiv m1 (y, 1))) with h1 | h1 <;> simp [h0, h1, sgn]

private lemma uvOf_sq {m1 : ℕ} (f₂ : Vec (m1 + 1) → ZMod 2) (y : Vec m1) :
    (uOf f₂ y) ^ 2 + (vOf f₂ y) ^ 2 = 1 := by
  simp only [uOf, vOf]
  rcases zmod2_cases (f₂ (snocEquiv m1 (y, 0))) with h0 | h0 <;>
  rcases zmod2_cases (f₂ (snocEquiv m1 (y, 1))) with h1 | h1 <;> rw [h0, h1] <;> decide

private lemma W_snoc_zero {m1 : ℕ} (f₂ : Vec (m1 + 1) → ZMod 2) (a : Vec m1) :
    W f₂ (snocEquiv m1 (a, 0)) = 2 * walsh (uOf f₂) a := by
  simp only [W, walsh, Finset.mul_sum]
  rw [← Equiv.sum_comp (snocEquiv m1).toEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sum_zmod2]
  simp only [LinearEquiv.coe_toEquiv, dotProduct_snoc, zero_mul, add_zero, uOf]
  rcases zmod2_cases (f₂ (snocEquiv m1 (y, 0))) with h0 | h0 <;>
  rcases zmod2_cases (f₂ (snocEquiv m1 (y, 1))) with h1 | h1 <;>
    (simp only [h0, h1, sgn_zero, sgn_one]; ring)

private lemma W_snoc_one {m1 : ℕ} (f₂ : Vec (m1 + 1) → ZMod 2) (a : Vec m1) :
    W f₂ (snocEquiv m1 (a, 1)) = 2 * walsh (vOf f₂) a := by
  simp only [W, walsh, Finset.mul_sum]
  rw [← Equiv.sum_comp (snocEquiv m1).toEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sum_zmod2]
  simp only [LinearEquiv.coe_toEquiv, dotProduct_snoc, one_mul, add_zero, sgn_add, sgn_one, vOf]
  rcases zmod2_cases (f₂ (snocEquiv m1 (y, 0))) with h0 | h0 <;>
  rcases zmod2_cases (f₂ (snocEquiv m1 (y, 1))) with h1 | h1 <;>
    (simp only [h0, h1, sgn_zero, sgn_one]; ring)

/-! ### Part 2: Theorem 5a (Case A `Q ≡ 0` Impossible for ALL `n ≥ 4`) -/

/-- **Theorem 5a (`caseA_Q_zero_impossible`)**:
    For every `n ≥ 4`, no balanced normalized Case A function `f₂ : Vec ((2*n - 1) + 1) → ZMod 2`
    with `|W f₂| ≤ 2^n + 8` can have `Q ≡ 0` (`16 ∣ W f₂ (a, 0)` and `16 ∣ W f₂ (a, 1) - 4`). -/
theorem caseA_Q_zero_impossible {n : ℕ} (hn : 4 ≤ n)
    (f₂ : Vec ((2 * n - 1) + 1) → ZMod 2) (hbal : IsBalanced f₂)
    (hbd : ∀ ω, |W f₂ ω| ≤ (2 : ℤ) ^ n + 8)
    (hmod0 : ∀ a : Vec (2 * n - 1), (16 : ℤ) ∣ W f₂ (snocEquiv (2 * n - 1) (a, 0)))
    (hmod1 : ∀ a : Vec (2 * n - 1), (16 : ℤ) ∣ (W f₂ (snocEquiv (2 * n - 1) (a, 1)) - 4)) :
    False := by
  let m1 := 2 * n - 1
  let M : ℤ := (2 : ℤ) ^ n
  have h16M : (16 : ℤ) ∣ M := by
    have : M = 16 * (2 : ℤ) ^ (n - 4) := by
      calc M = (2 : ℤ) ^ (4 + (n - 4)) := by rw [Nat.add_sub_of_le hn]
        _ = 16 * (2 : ℤ) ^ (n - 4) := by rw [pow_add]; norm_num
    exact ⟨(2 : ℤ) ^ (n - 4), this⟩
  -- On `c = 0`: `|W f₂ (a, 0)| ≤ M` and `W f₂ (0, 0) = 0`, so `|supp(u)| < 2^(2n-2)`!
  have hA_le : ∀ a : Vec m1, |W f₂ (snocEquiv m1 (a, 0))| ≤ M := by
    intro a
    rcases h16M with ⟨q, hq⟩
    rcases hmod0 a with ⟨k, hk⟩
    have h1 := hbd (snocEquiv m1 (a, 0))
    simp only [M] at hq ⊢
    rw [hk, hq, abs_le] at h1 ⊢; omega
  have hA0 : W f₂ (snocEquiv m1 (0, 0)) = 0 := by
    have hz : snocEquiv m1 (0, 0) = 0 := map_zero (snocEquiv m1)
    rw [hz]; exact hbal
  let supp_u : ℤ := ((Finset.univ.filter (fun y : Vec m1 => uOf f₂ y ≠ 0)).card : ℤ)
  let supp_v : ℤ := ((Finset.univ.filter (fun y : Vec m1 => vOf f₂ y ≠ 0)).card : ℤ)
  have hsupp_sum : supp_u + supp_v = (2 : ℤ) ^ m1 := by
    have h1 : (∑ y : Vec m1, ((uOf f₂ y) ^ 2 + (vOf f₂ y) ^ 2)) = (2 : ℤ) ^ m1 := by
      simp_rw [uvOf_sq, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.sum_add_distrib, sum_sq_ternary (uOf f₂) (uOf_vals f₂),
      sum_sq_ternary (vOf f₂) (vOf_vals f₂)] at h1
    exact h1
  have hE0_parseval : ∑ a : Vec m1, (W f₂ (snocEquiv m1 (a, 0))) ^ 2 = 2 * M ^ 2 * supp_u := by
    have hW0 : ∀ a : Vec m1, W f₂ (snocEquiv m1 (a, 0)) = 2 * walsh (uOf f₂) a := W_snoc_zero f₂
    simp_rw [hW0]
    have h4 : ∑ a : Vec m1, (2 * walsh (uOf f₂) a) ^ 2 = 4 * ∑ a : Vec m1, (walsh (uOf f₂) a) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [h4, parseval, sum_sq_ternary (uOf f₂) (uOf_vals f₂)]
    have hpow : (4 : ℤ) * (2 : ℤ) ^ m1 = 2 * M ^ 2 := by
      have h4eq : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
      simp only [M, m1]; rw [h4eq, ← pow_add, ← pow_mul, ← pow_succ']; congr 1; omega
    rw [← mul_assoc, hpow]
  have hE0_lt : ∑ a : Vec m1, (W f₂ (snocEquiv m1 (a, 0))) ^ 2 ≤ ((2 : ℤ) ^ m1 - 1) * M ^ 2 := by
    have hsplit := (Finset.add_sum_erase Finset.univ
      (fun a : Vec m1 => (W f₂ (snocEquiv m1 (a, 0))) ^ 2) (Finset.mem_univ 0)).symm
    rw [hsplit, hA0, zero_pow (by decide), zero_add]
    calc ∑ a ∈ Finset.univ.erase (0 : Vec m1), (W f₂ (snocEquiv m1 (a, 0))) ^ 2
        ≤ ∑ _a ∈ Finset.univ.erase (0 : Vec m1), M ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA_le a) 2
      _ = ((2 : ℤ) ^ m1 - 1) * M ^ 2 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
            Finset.card_univ, card_vec, nsmul_eq_mul]
          have h1 : 1 ≤ 2 ^ m1 := Nat.one_le_pow _ _ (by decide)
          rw [Nat.cast_sub h1]; simp
  -- On `c = 1`: `0 ≤ L1 = 2^m1 * (M^2 - 16) + 8 * S - E1`, with `S = M^2 * v 0 ≤ M^2`!
  have hL1_nn : 0 ≤ ∑ a : Vec m1,
      (M ^ 2 - 16 + 8 * (sgn (0 : ZMod 2) * W f₂ (snocEquiv m1 (a, 1))) -
        (sgn (0 : ZMod 2) * W f₂ (snocEquiv m1 (a, 1))) ^ 2) := by
    refine Finset.sum_nonneg fun a _ => ?_
    have hsh := caseA_c1_auto_sharpen (q := 0) h16M (hbd (snocEquiv m1 (a, 1))) (by simpa using hmod1 a)
    exact nonneg_L1_term (q := 0) h16M hsh (by simpa using hmod1 a)
  have hS_eq : ∑ a : Vec m1, W f₂ (snocEquiv m1 (a, 1)) = M ^ 2 * vOf f₂ 0 := by
    have hW1 : ∀ a : Vec m1, W f₂ (snocEquiv m1 (a, 1)) = 2 * walsh (vOf f₂) a := W_snoc_one f₂
    simp_rw [hW1, ← Finset.mul_sum]
    have hinv := walsh_walsh (vOf f₂) 0
    rw [walsh] at hinv
    simp only [zero_dotProduct, sgn_zero, mul_one] at hinv
    rw [hinv]
    have hpow : 2 * (2 : ℤ) ^ m1 = M ^ 2 := by
      simp only [M, m1]; rw [← pow_succ', ← pow_mul]; congr 1; omega
    calc 2 * ((2 : ℤ) ^ m1 * vOf f₂ 0) = (2 * (2 : ℤ) ^ m1) * vOf f₂ 0 := by ring
      _ = M ^ 2 * vOf f₂ 0 := by rw [hpow]
  have hE1_parseval : ∑ a : Vec m1, (W f₂ (snocEquiv m1 (a, 1))) ^ 2 = 2 * M ^ 2 * supp_v := by
    have hW1 : ∀ a : Vec m1, W f₂ (snocEquiv m1 (a, 1)) = 2 * walsh (vOf f₂) a := W_snoc_one f₂
    simp_rw [hW1]
    have h4 : ∑ a : Vec m1, (2 * walsh (vOf f₂) a) ^ 2 = 4 * ∑ a : Vec m1, (walsh (vOf f₂) a) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [h4, parseval, sum_sq_ternary (vOf f₂) (vOf_vals f₂)]
    have hpow : (4 : ℤ) * (2 : ℤ) ^ m1 = 2 * M ^ 2 := by
      have h4eq : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
      simp only [M, m1]; rw [h4eq, ← pow_add, ← pow_mul, ← pow_succ']; congr 1; omega
    rw [← mul_assoc, hpow]
  simp only [sgn_zero, one_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, card_vec, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_pow, Nat.cast_ofNat] at hL1_nn
  rw [hS_eq, hE1_parseval] at hL1_nn
  have hv0_le : vOf f₂ 0 ≤ 1 := by rcases vOf_vals f₂ 0 with h | h | h <;> omega
  have h2m1 : 2 * (2 : ℤ) ^ m1 = M ^ 2 := by
    simp only [M, m1]; rw [← pow_succ', ← pow_mul]; congr 1; omega
  have hM2_pos : 0 < M ^ 2 := by positivity
  nlinarith

/-! ### Part 3: Theorems 5b & 5c (Case A Linear `Q`: Rigidity + Hyperplane Flat Elimination via Paper 3!) -/

/-- **Theorem 5b (`caseA_linearQ_rigidity`)**:
    In normalized Case A (`n ≥ 4`, `|W f₂| ≤ 2^n + 8`) with linear `Q a = dotProduct a s`,
    we ALWAYS have `2^(2n - 2) ≤ |supp(u)|` (equivalently `|supp(v)| ≤ 2^(2n - 2)`). -/
theorem caseA_linearQ_rigidity {n : ℕ} (hn : 4 ≤ n)
    (f₂ : Vec ((2 * n - 1) + 1) → ZMod 2)
    (hbd : ∀ ω, |W f₂ ω| ≤ (2 : ℤ) ^ n + 8)
    (s : Vec (2 * n - 1))
    (hmod1 : ∀ a : Vec (2 * n - 1),
      (16 : ℤ) ∣ (W f₂ (snocEquiv (2 * n - 1) (a, 1)) - 4 - 8 * ((dotProduct a s).val : ℤ))) :
    (2 : ℤ) ^ (2 * n - 2) ≤
      ((Finset.univ.filter (fun y : Vec (2 * n - 1) => uOf f₂ y ≠ 0)).card : ℤ) := by
  let m1 := 2 * n - 1
  let M : ℤ := (2 : ℤ) ^ n
  have h16M : (16 : ℤ) ∣ M := by
    have : M = 16 * (2 : ℤ) ^ (n - 4) := by
      calc M = (2 : ℤ) ^ (4 + (n - 4)) := by rw [Nat.add_sub_of_le hn]
        _ = 16 * (2 : ℤ) ^ (n - 4) := by rw [pow_add]; norm_num
    exact ⟨(2 : ℤ) ^ (n - 4), this⟩
  have hL1_nn : 0 ≤ ∑ a : Vec m1,
      (M ^ 2 - 16 + 8 * (sgn (dotProduct a s) * W f₂ (snocEquiv m1 (a, 1))) -
        (sgn (dotProduct a s) * W f₂ (snocEquiv m1 (a, 1))) ^ 2) := by
    refine Finset.sum_nonneg fun a _ => ?_
    have hsh := caseA_c1_auto_sharpen (q := dotProduct a s) h16M (hbd (snocEquiv m1 (a, 1))) (hmod1 a)
    exact nonneg_L1_term (q := dotProduct a s) h16M hsh (hmod1 a)
  have hS_eq : ∑ a : Vec m1, sgn (dotProduct a s) * W f₂ (snocEquiv m1 (a, 1)) = M ^ 2 * vOf f₂ s := by
    have hrew : ∑ a : Vec m1, sgn (dotProduct a s) * W f₂ (snocEquiv m1 (a, 1)) =
        2 * walsh (walsh (vOf f₂)) s := by
      rw [walsh, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [W_snoc_one, dotProduct_comm_vec s a]; ring
    rw [hrew, walsh_walsh]
    have hpow : 2 * (2 : ℤ) ^ m1 = M ^ 2 := by
      simp only [M, m1]; rw [← pow_succ', ← pow_mul]; congr 1; omega
    calc 2 * ((2 : ℤ) ^ m1 * vOf f₂ s) = (2 * (2 : ℤ) ^ m1) * vOf f₂ s := by ring
      _ = M ^ 2 * vOf f₂ s := by rw [hpow]
  let supp_u : ℤ := ((Finset.univ.filter (fun y : Vec m1 => uOf f₂ y ≠ 0)).card : ℤ)
  let supp_v : ℤ := ((Finset.univ.filter (fun y : Vec m1 => vOf f₂ y ≠ 0)).card : ℤ)
  have hsupp_sum : supp_u + supp_v = (2 : ℤ) ^ m1 := by
    have h1 : (∑ y : Vec m1, ((uOf f₂ y) ^ 2 + (vOf f₂ y) ^ 2)) = (2 : ℤ) ^ m1 := by
      simp_rw [uvOf_sq, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.sum_add_distrib, sum_sq_ternary (uOf f₂) (uOf_vals f₂),
      sum_sq_ternary (vOf f₂) (vOf_vals f₂)] at h1
    exact h1
  have hE1_parseval : ∑ a : Vec m1, (sgn (dotProduct a s) * W f₂ (snocEquiv m1 (a, 1))) ^ 2 =
      2 * M ^ 2 * supp_v := by
    have hsq : ∀ a : Vec m1, (sgn (dotProduct a s) * W f₂ (snocEquiv m1 (a, 1))) ^ 2 =
        4 * (walsh (vOf f₂) a) ^ 2 := fun a => by
      rw [mul_pow, sgn_sq, one_mul, W_snoc_one]; ring
    simp_rw [hsq]
    rw [← Finset.mul_sum, parseval, sum_sq_ternary (vOf f₂) (vOf_vals f₂)]
    have hpow : (4 : ℤ) * (2 : ℤ) ^ m1 = 2 * M ^ 2 := by
      have h4eq : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
      simp only [M, m1]; rw [h4eq, ← pow_add, ← pow_mul, ← pow_succ']; congr 1; omega
    rw [← mul_assoc, hpow]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    card_vec, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_pow, Nat.cast_ofNat,
    hS_eq, hE1_parseval] at hL1_nn
  have hvs_le : vOf f₂ s ≤ 1 := by rcases vOf_vals f₂ s with h | h | h <;> omega
  have h2m1 : (2 : ℤ) ^ m1 = 2 * (2 : ℤ) ^ (2 * n - 2) := by
    rw [← pow_succ']; congr 1; omega
  have h2m1M : 2 * (2 : ℤ) ^ m1 = M ^ 2 := by
    simp only [M, m1]; rw [← pow_succ', ← pow_mul]; congr 1; omega
  have hM2_pos : 0 < M ^ 2 := by positivity
  nlinarith

/-- **Theorem 5c (`caseA_linearQ_flat_impossible`)**:
    For EVERY `n ≥ 5` (`2n ≥ 10`), no balanced normalized Case A function with `|W f₂| ≤ 2^n + 8`
    can have `supp(u)` equal to a `(2n - 2)`-dimensional affine flat!
    (Direct reduction to `E9Elimination.balanced_nonlinearity_bound` at dimension `2*(n - 1) ≥ 8`;
    sharp at `n = 4` (`2n = 8`), where an explicit `g_6 → f_8` solution exists!) -/
theorem caseA_linearQ_flat_impossible {n : ℕ} (hn : 5 ≤ n)
    (f₂ : Vec ((2 * n - 1) + 1) → ZMod 2) (hbal : IsBalanced f₂)
    (hbd : ∀ ω, |W f₂ ω| ≤ (2 : ℤ) ^ n + 8)
    (x₀ : Vec (2 * n - 1))
    (L : Vec (2 * (n - 1)) →ₗ[ZMod 2] Vec (2 * n - 1)) (hL : Function.Injective L)
    (hsupp_flat : ∀ y : Vec (2 * n - 1), uOf f₂ y ≠ 0 ↔ ∃ t : Vec (2 * (n - 1)), y = x₀ + L t) :
    False := by
  classical
  let m1 := 2 * n - 1
  let m0 := 2 * (n - 1)
  -- Define Boolean `h : Vec m0 → ZMod 2` encoding `uOf f₂` on the affine flat `x₀ + L(Vec m0)`!
  let h : Vec m0 → ZMod 2 := fun t => if uOf f₂ (x₀ + L t) = 1 then 0 else 1
  have hsgn_h : ∀ t : Vec m0, sgn (h t) = uOf f₂ (x₀ + L t) := by
    intro t
    have hne : uOf f₂ (x₀ + L t) ≠ 0 := (hsupp_flat (x₀ + L t)).mpr ⟨t, rfl⟩
    rcases uOf_vals f₂ (x₀ + L t) with hv | hv | hv
    · simp [h, hv, sgn_one]
    · exact absurd hv hne
    · simp [h, hv, sgn_zero]
  -- `h` is balanced because `W h 0 = walsh (uOf f₂) 0 = W f₂ 0 / 2 = 0`!
  have hh_bal : IsBalanced h := by
    have hA0 : W f₂ (snocEquiv m1 (0, 0)) = 0 := by
      have hz : snocEquiv m1 (0, 0) = 0 := map_zero (snocEquiv m1)
      rw [hz]; exact hbal
    rw [W_snoc_zero] at hA0
    have hu0 : walsh (uOf f₂) 0 = 0 := by linarith
    simp only [walsh, zero_dotProduct, sgn_zero, mul_one] at hu0
    have hsum_eq : ∑ y : Vec m1, uOf f₂ y = ∑ t : Vec m0, sgn (h t) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Vec m1 => uOf f₂ y ≠ 0)]
      have hz : ∑ y ∈ Finset.univ.filter (fun y : Vec m1 => ¬ uOf f₂ y ≠ 0), uOf f₂ y = 0 :=
        Finset.sum_eq_zero fun y hy => by simpa using (Finset.mem_filter.mp hy).2
      rw [hz, add_zero]
      symm
      refine Finset.sum_bij (fun t _ => x₀ + L t) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsupp_flat _).mpr ⟨t, rfl⟩⟩
      · intro t₁ _ t₂ _ heq
        have hL_eq : L t₁ = L t₂ := by
          calc L t₁ = (x₀ + x₀) + L t₁ := by rw [vec_add_self, zero_add]
            _ = x₀ + (x₀ + L t₁) := by abel
            _ = x₀ + (x₀ + L t₂) := by rw [heq]
            _ = (x₀ + x₀) + L t₂ := by abel
            _ = L t₂ := by rw [vec_add_self, zero_add]
        exact hL hL_eq
      · intro y hy
        rcases (hsupp_flat y).mp (Finset.mem_filter.mp hy).2 with ⟨t, rfl⟩
        exact ⟨t, Finset.mem_univ _, rfl⟩
      · intro t _; exact hsgn_h t
    change ∑ t : Vec m0, sgn (h t) * sgn (dotProduct 0 t) = 0
    simp only [zero_dotProduct, sgn_zero, mul_one]
    linarith
  -- Apply Paper 3's universal theorem `balanced_nonlinearity_bound` at `n - 1 ≥ 4`!
  rcases balanced_nonlinearity_bound (n := n - 1) (by omega) h hh_bal with ⟨ω', hω'⟩
  -- Lift `ω' : Vec m0` to `a : Vec m1` satisfying `dotProduct a (L t) = dotProduct ω' t` via surjectivity of `L^T`!
  let LT : Vec m1 →ₗ[ZMod 2] Vec m0 :=
    { toFun := fun a i => dotProduct a (L (Pi.single i 1))
      map_add' := fun a₁ a₂ => by ext i; simp [add_dotProduct]
      map_smul' := fun c a => by ext i; simp [smul_dotProduct] }
  have hLT_dot : ∀ (a : Vec m1) (t : Vec m0), dotProduct (LT a) t = dotProduct a (L t) := by
    intro a t
    have ht : t = ∑ i : Fin m0, t i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [ht, map_sum, dotProduct_sum]
    simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, LT, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- Prove `LT` is surjective: `annihilator L = ker LT` has dim `m1 - m0 = 1`, so `range LT = ⊤`!
  have hLT_surj : Function.Surjective LT := by
    have hker : LinearMap.ker LT = annihilator L := by
      ext a; rw [LinearMap.mem_ker, mem_annihilator_iff]
      constructor
      · intro ha t; rw [← hLT_dot, ha, zero_dotProduct]
      · intro ha; ext i; simpa [LT] using ha (Pi.single i 1)
    have hcard_ann : (Finset.univ.filter (fun x : Vec m1 => x ∈ annihilator L)).card = 2 ^ 1 := by
      have hp := walsh_sum_over_flat (by omega : m0 ≤ m1)
        (fun z : Vec m1 => if z = 0 then (1 : ℤ) else 0) 0 L hL
      have hwd0 : ∀ x : Vec m1, walsh (fun z : Vec m1 => if z = 0 then (1 : ℤ) else 0) x = 1 :=
        fun x => by simp [walsh, sgn_zero]
      simp_rw [hwd0, dotProduct_zero, sgn_zero, mul_one] at hp
      have hlhs : ∑ t : Vec m0, (if (0 : Vec m1) + L t = 0 then (1 : ℤ) else 0) = 1 := by
        have hiff : ∀ t : Vec m0, ((0 : Vec m1) + L t = 0) ↔ t = 0 := fun t => by
          rw [zero_add]; exact ⟨fun h => hL (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩
        simp_rw [hiff]; simp
      rw [hlhs, mul_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hp
      have hsub : m1 - m0 = 1 := by omega
      rw [hsub] at hp; exact_mod_cast hp.symm
    have hfin_ker : Module.finrank (ZMod 2) (LinearMap.ker LT) = 1 := by
      have hck : Fintype.card (LinearMap.ker LT) = 2 ^ 1 := by
        rw [hker, ← hcard_ann, Fintype.card_subtype]
      have hpow : Fintype.card (LinearMap.ker LT) =
          (Fintype.card (ZMod 2)) ^ Module.finrank (ZMod 2) (LinearMap.ker LT) :=
        Module.card_eq_pow_finrank (K := ZMod 2)
      rw [ZMod.card, hck] at hpow
      exact (Nat.pow_right_injective (by decide : 1 < 2) hpow).symm
    have hrn := LinearMap.finrank_range_add_finrank_ker LT
    have hdom : Module.finrank (ZMod 2) (Vec m1) = m1 := by simp [Vec]
    have hcod : Module.finrank (ZMod 2) (Vec m0) = m0 := by simp [Vec]
    rw [hfin_ker, hdom] at hrn
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))
  rcases hLT_surj ω' with ⟨a, ha⟩
  -- Compute `|W f₂ (snoc (a, 0))| = 2 * |W h ω'| ≥ 2 * (2^(n-1) + 8) = 2^n + 16 > 2^n + 8`!
  have hWalsh_eq : walsh (uOf f₂) a = sgn (dotProduct a x₀) * W h ω' := by
    simp only [walsh, W]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Vec m1 => uOf f₂ y ≠ 0)]
    have hz : ∑ y ∈ Finset.univ.filter (fun y : Vec m1 => ¬ uOf f₂ y ≠ 0),
        uOf f₂ y * sgn (dotProduct a y) = 0 :=
      Finset.sum_eq_zero fun y hy => by
        have hy0 : uOf f₂ y = 0 := by simpa using (Finset.mem_filter.mp hy).2
        simp [hy0]
    rw [hz, add_zero, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun t _ => x₀ + L t) ?_ ?_ ?_ ?_
    · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsupp_flat _).mpr ⟨t, rfl⟩⟩
    · intro t₁ _ t₂ _ heq
      have hL_eq : L t₁ = L t₂ := by
        calc L t₁ = (x₀ + x₀) + L t₁ := by rw [vec_add_self, zero_add]
          _ = x₀ + (x₀ + L t₁) := by abel
          _ = x₀ + (x₀ + L t₂) := by rw [heq]
          _ = (x₀ + x₀) + L t₂ := by abel
          _ = L t₂ := by rw [vec_add_self, zero_add]
      exact hL hL_eq
    · intro y hy
      rcases (hsupp_flat y).mp (Finset.mem_filter.mp hy).2 with ⟨t, rfl⟩
      exact ⟨t, Finset.mem_univ _, rfl⟩
    · intro t _
      rw [hsgn_h t, dotProduct_add, sgn_add, ← ha, hLT_dot]; ring
  have hbd_a := hbd (snocEquiv m1 (a, 0))
  rw [W_snoc_zero, hWalsh_eq, abs_mul, abs_mul, abs_sgn, one_mul, show |(2 : ℤ)| = 2 by decide] at hbd_a
  have hpow : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  linarith

/-! ### Part 4: Theorem 5d (Case A Linear `Q` Mod-32 Low-Rank `R3` Elimination, ALL `n ≥ 4` / `n ≥ 6`) -/

/-- **Theorem 5d (`caseA_linearQ_mod32_low_rank_impossible`)**:
    For EVERY `n ≥ 4` and EVERY balanced normalized Case A function `f₂ : Vec ((2*n - 1) + 1) → ZMod 2`
    with `|W f₂| ≤ 2^n + 8` and linear `Q a = dotProduct a s` (`s ≠ 0`):
    splitting `Vec (2*n - 1)` via `e_s : (Vec (2*n - 2) × ZMod 2) ≃ₗ Vec (2*n - 1)` with
    `dotProduct (e_s (b, d)) s = d`, define the mod-32 bit on `{c = 0, a · s = 1}` by
    `q3 b := (((W f₂ (snoc (e_s (b, 1), 0)) / 8 - 1) / 2 : ℤ) : ZMod 2)`.
    If `∑ y, |W q3 y| ≤ 2^(2*n - 2 + r_3)` and `16 * 2^(r_3) < 2^(n - 1) + 16`, we obtain a contradiction!
    In particular:
    - `r_3 = 0` is IMPOSSIBLE for ALL `n ≥ 4`,
    - **`r_3 = 1` is IMPOSSIBLE for ALL `n ≥ 6` (`2n ≥ 12`)**! -/
theorem caseA_linearQ_mod32_low_rank_impossible {n r_3 : ℕ} (hn : 4 ≤ n)
    (f₂ : Vec ((2 * n - 1) + 1) → ZMod 2) (hbal : IsBalanced f₂)
    (hbd : ∀ ω, |W f₂ ω| ≤ (2 : ℤ) ^ n + 8)
    (s : Vec (2 * n - 1))
    (hmod0 : ∀ a : Vec (2 * n - 1),
      (16 : ℤ) ∣ (W f₂ (snocEquiv (2 * n - 1) (a, 0)) - 8 * ((dotProduct a s).val : ℤ)))
    (hmod1 : ∀ a : Vec (2 * n - 1),
      (16 : ℤ) ∣ (W f₂ (snocEquiv (2 * n - 1) (a, 1)) - 4 - 8 * ((dotProduct a s).val : ℤ)))
    (e_s : (Vec (2 * n - 2) × ZMod 2) ≃ₗ[ZMod 2] Vec (2 * n - 1))
    (hes : ∀ b d, dotProduct (e_s (b, d)) s = d)
    (hR3_L1 : (∑ y : Vec (2 * n - 2),
      |W (fun b => (((W f₂ (snocEquiv (2 * n - 1) (e_s (b, 1), 0)) / 8 - 1) / 2 : ℤ) : ZMod 2)) y|) ≤
      (2 : ℤ) ^ (2 * n - 2 + r_3))
    (hr3_small : 16 * (2 : ℤ) ^ r_3 < (2 : ℤ) ^ (n - 1) + 16) : False := by
  let m1 := 2 * n - 1
  let m0 := 2 * n - 2
  let M : ℤ := (2 : ℤ) ^ n
  let q3 : Vec m0 → ZMod 2 := fun b =>
    (((W f₂ (snocEquiv m1 (e_s (b, 1), 0)) / 8 - 1) / 2 : ℤ) : ZMod 2)
  have h16M : (16 : ℤ) ∣ M := by
    have : M = 16 * (2 : ℤ) ^ (n - 4) := by
      calc M = (2 : ℤ) ^ (4 + (n - 4)) := by rw [Nat.add_sub_of_le hn]
        _ = 16 * (2 : ℤ) ^ (n - 4) := by rw [pow_add]; norm_num
    exact ⟨(2 : ℤ) ^ (n - 4), this⟩
  -- Step 1: By Theorem 5b (`caseA_linearQ_rigidity`), `|supp(u)| ≥ 2^(2n-2)`, so `∑ a, A(a)^2 ≥ 2^(4n-1)`!
  have hsupp_u := caseA_linearQ_rigidity hn f₂ hbd s hmod1
  let supp_u : ℤ := ((Finset.univ.filter (fun y : Vec m1 => uOf f₂ y ≠ 0)).card : ℤ)
  have hE0_tot : ∑ a : Vec m1, (W f₂ (snocEquiv m1 (a, 0))) ^ 2 = 2 * (2 : ℤ) ^ (2 * n) * supp_u := by
    have hW0 : ∀ a : Vec m1, W f₂ (snocEquiv m1 (a, 0)) = 2 * walsh (uOf f₂) a := W_snoc_zero f₂
    simp_rw [hW0]
    have h4 : ∑ a : Vec m1, (2 * walsh (uOf f₂) a) ^ 2 = 4 * ∑ a : Vec m1, (walsh (uOf f₂) a) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [h4, parseval, sum_sq_ternary (uOf f₂) (uOf_vals f₂)]
    have hpow : (4 : ℤ) * (2 : ℤ) ^ m1 = 2 * (2 : ℤ) ^ (2 * n) := by
      have h4eq : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
      rw [h4eq, ← pow_add, ← pow_succ']; congr 1; omega
    rw [← mul_assoc, hpow]
  -- Step 2: Reindex `c = 0` via `e_s` into `d = 0` (`V`) and `d = 1` (`V^c`)!
  have hE0_split :
      (∑ b : Vec m0, (W f₂ (snocEquiv m1 (e_s (b, 0), 0))) ^ 2) +
      (∑ b : Vec m0, (W f₂ (snocEquiv m1 (e_s (b, 1), 0))) ^ 2) =
      ∑ a : Vec m1, (W f₂ (snocEquiv m1 (a, 0))) ^ 2 := by
    rw [← Equiv.sum_comp e_s.toEquiv, Fintype.sum_prod_type]
    simp_rw [sum_zmod2, Finset.sum_add_distrib]
    rfl
  -- Step 3: On `V = {d = 0}`, apply Theorem 2B (`caseB_subspace_deficit`, codim `r = 2`)!
  have hm_eq : m1 + 1 = 2 * n := by omega
  let eCast : Vec (m1 + 1) ≃ₗ[ZMod 2] Vec (2 * n) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hm_eq.symm)
  let f2c : Vec (2 * n) → ZMod 2 := fun x => f₂ (eCast.symm x)
  have hf2c_W : ∀ ω : Vec (m1 + 1), W f2c (eCast ω) = W f₂ ω := by
    intro ω
    simp only [W, walsh, f2c]
    rw [← Equiv.sum_comp eCast.toEquiv]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [LinearEquiv.coe_toEquiv, LinearEquiv.symm_apply_apply]
    congr 2
    simp only [dotProduct, eCast, LinearEquiv.funCongrLeft_apply]
    exact Equiv.sum_comp (finCongr hm_eq.symm) (fun j => ω j * y j)
  have hf2c_bal : IsBalanced f2c := by
    have h0 : W f2c 0 = W f₂ 0 := by simpa using hf2c_W 0
    show W f2c 0 = 0
    rw [h0]; exact hbal
  let L_V : Vec (2 * n - 2) →ₗ[ZMod 2] Vec (2 * n) :=
    eCast.toLinearMap.comp
      ((snocEquiv m1).toLinearMap.comp
        ((LinearMap.inl (ZMod 2) (Vec m1) (ZMod 2)).comp
          (e_s.toLinearMap.comp (LinearMap.inl (ZMod 2) (Vec m0) (ZMod 2)))))
  have hLV_inj : Function.Injective L_V := by
    intro b₁ b₂ heq
    simp only [L_V, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearMap.inl_apply] at heq
    have h1 := eCast.injective heq
    have h2 := (snocEquiv m1).injective h1
    have h3 := e_s.injective (congrArg Prod.fst h2)
    exact congrArg Prod.fst h3
  have hLV_eval : ∀ b : Vec m0, W f2c (L_V b) = W f₂ (snocEquiv m1 (e_s (b, 0), 0)) := fun b =>
    hf2c_W (snocEquiv m1 (e_s (b, 0), 0))
  have hLV_bd : ∀ b : Vec m0, |W f2c (L_V b)| ≤ (2 : ℤ) ^ n := by
    intro b
    rw [hLV_eval b]
    have h16 : (16 : ℤ) ∣ W f₂ (snocEquiv m1 (e_s (b, 0), 0)) := by
      have hm := hmod0 (e_s (b, 0))
      rw [hes b 0, ZMod.val_zero] at hm; simpa using hm
    rcases h16M with ⟨q, hq⟩
    rcases h16 with ⟨k, hk⟩
    have h1 := hbd (snocEquiv m1 (e_s (b, 0), 0))
    simp only [M] at hq
    rw [hk, hq, abs_le] at h1 ⊢; omega
  have hD0_V : (2 : ℤ) ^ (n - 1) * (2 : ℤ) ^ (2 * n) ≤
      ∑ b : Vec m0, ((2 : ℤ) ^ (2 * n) - (W f₂ (snocEquiv m1 (e_s (b, 0), 0))) ^ 2) := by
    have hd := caseB_subspace_deficit (r := 2) (by omega) (by decide) (by omega) f2c hf2c_bal L_V hLV_inj hLV_bd
    simp_rw [hLV_eval] at hd
    have hexp : n - 2 + 1 = n - 1 := by omega
    rwa [hexp] at hd
  -- Step 4: Pointwise shifted-`M` bound on `V^c = {d = 1}`!
  have hVc_pt : ∀ b : Vec m0,
      |W f₂ (snocEquiv m1 (e_s (b, 1), 0)) - 8 * sM n * sgn (q3 b)| ≤ (2 : ℤ) ^ n := by
    intro b
    have hm := hmod0 (e_s (b, 1))
    rw [hes b 1, ZMod.val_one] at hm
    rcases hm with ⟨k, hk⟩
    have hW_eq : W f₂ (snocEquiv m1 (e_s (b, 1), 0)) = 16 * k + 8 := by norm_num at hk; linarith
    have hq3_eq : q3 b = (k : ZMod 2) := by
      simp only [q3, hW_eq]
      have hdiv : ((16 * k + 8) / 8 - 1) / 2 = k := by omega
      rw [hdiv]
    have habd := hbd (snocEquiv m1 (e_s (b, 1), 0))
    rw [hW_eq, hq3_eq]
    rw [hW_eq] at habd
    by_cases hn4 : n = 4
    · subst hn4
      simp only [sM, ↓reduceIte]
      rw [abs_le] at habd
      rcases zmod2_cases (k : ZMod 2) with hk0 | hk1
      · rcases (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mp hk0 with ⟨t, ht⟩
        rw [hk0, sgn_zero, abs_le]; norm_num at habd ⊢; omega
      · have h2k : (2 : ℤ) ∣ (k - 1) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd (k - 1) 2).mp; push_cast; rw [hk1]; decide
        rcases h2k with ⟨t, ht⟩
        rw [hk1, sgn_one, abs_le]; norm_num at habd ⊢; omega
    · have hn5 : 5 ≤ n := by omega
      have h32 : (32 : ℤ) ∣ (2 : ℤ) ^ n := by
        have : (2 : ℤ) ^ n = 32 * (2 : ℤ) ^ (n - 5) := by
          calc (2 : ℤ) ^ n = (2 : ℤ) ^ (5 + (n - 5)) := by rw [Nat.add_sub_of_le hn5]
            _ = 32 * (2 : ℤ) ^ (n - 5) := by rw [pow_add]; norm_num
        exact ⟨(2 : ℤ) ^ (n - 5), this⟩
      rcases h32 with ⟨q, hq⟩
      simp only [sM, hn4, ↓reduceIte]
      rw [hq, abs_le] at habd ⊢
      rcases zmod2_cases (k : ZMod 2) with hk0 | hk1
      · rcases (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mp hk0 with ⟨t, ht⟩
        rw [hk0, sgn_zero]; omega
      · have h2k : (2 : ℤ) ∣ (k - 1) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd (k - 1) 2).mp; push_cast; rw [hk1]; decide
        rcases h2k with ⟨t, ht⟩
        rw [hk1, sgn_one]; omega
  -- Step 5: Expand `∑_b (A(b, 1) - 8 * sM n * sgn (q3 b))^2 ≤ 2^m0 * 2^(2n)`!
  have hVc_sq :
      (∑ b : Vec m0, (W f₂ (snocEquiv m1 (e_s (b, 1), 0))) ^ 2) -
      16 * sM n * (∑ b : Vec m0, W f₂ (snocEquiv m1 (e_s (b, 1), 0)) * sgn (q3 b)) +
      64 * (2 : ℤ) ^ m0 ≤ (2 : ℤ) ^ m0 * (2 : ℤ) ^ (2 * n) := by
    have hsum_le :
        ∑ b : Vec m0, (W f₂ (snocEquiv m1 (e_s (b, 1), 0)) - 8 * sM n * sgn (q3 b)) ^ 2 ≤
        (2 : ℤ) ^ m0 * (2 : ℤ) ^ (2 * n) := by
      calc ∑ b : Vec m0, (W f₂ (snocEquiv m1 (e_s (b, 1), 0)) - 8 * sM n * sgn (q3 b)) ^ 2
          ≤ ∑ _b : Vec m0, (2 : ℤ) ^ (2 * n) := by
            refine Finset.sum_le_sum fun b _ => ?_
            rw [← sq_abs]
            calc |W f₂ (snocEquiv m1 (e_s (b, 1), 0)) - 8 * sM n * sgn (q3 b)| ^ 2
                ≤ ((2 : ℤ) ^ n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hVc_pt b) 2
              _ = (2 : ℤ) ^ (2 * n) := by rw [← pow_mul, mul_comm]
        _ = (2 : ℤ) ^ m0 * (2 : ℤ) ^ (2 * n) := by
            rw [Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hexp :
        ∑ b : Vec m0, (W f₂ (snocEquiv m1 (e_s (b, 1), 0)) - 8 * sM n * sgn (q3 b)) ^ 2 =
        (∑ b : Vec m0, (W f₂ (snocEquiv m1 (e_s (b, 1), 0))) ^ 2) -
        16 * sM n * (∑ b : Vec m0, W f₂ (snocEquiv m1 (e_s (b, 1), 0)) * sgn (q3 b)) +
        64 * (2 : ℤ) ^ m0 := by
      have hterm : ∀ b : Vec m0,
          (W f₂ (snocEquiv m1 (e_s (b, 1), 0)) - 8 * sM n * sgn (q3 b)) ^ 2 =
          (W f₂ (snocEquiv m1 (e_s (b, 1), 0))) ^ 2 -
          16 * sM n * (W f₂ (snocEquiv m1 (e_s (b, 1), 0)) * sgn (q3 b)) + 64 := by
        intro b
        have h1 := sM_sq n
        have h2 := sgn_sq (q3 b)
        linear_combination 64 * (sM n) ^ 2 * h2 + 64 * h1
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    linarith
  -- Step 6: Upper bound `|∑_b W f₂ (snoc (e_s (b, 1), 0)) * sgn (q3 b)| ≤ 4 * ∑_y |W q3 y|`!
  -- Build adjoint of `e_s` to express `walsh (uOf f₂) (e_s (b, 1)) = walsh (u₀ - u₁) b`!
  let adjS : Vec m1 →ₗ[ZMod 2] (Vec m0 × ZMod 2) :=
    { toFun := fun y =>
        (fun i => dotProduct (e_s (Pi.single i 1, 0)) y,
         dotProduct (e_s (0, 1)) y)
      map_add' := fun y₁ y₂ => by ext i <;> simp [dotProduct_add]
      map_smul' := fun c y => by ext i <;> simp [dotProduct_smul] }
  have hadjS_dot : ∀ (b : Vec m0) (d : ZMod 2) (y : Vec m1),
      dotProduct (e_s (b, d)) y = dotProduct b (adjS y).1 + d * (adjS y).2 := by
    intro b d y
    have hsplit : (b, d) = (b, 0) + (0, d) := by ext <;> simp
    have h1 : dotProduct (e_s (b, 0)) y = dotProduct b (adjS y).1 := by
      have hb : (b, (0 : ZMod 2)) = ∑ i : Fin m0, b i • (Pi.single i (1 : ZMod 2), (0 : ZMod 2)) := by
        ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hb, map_sum, sum_dotProduct]
      simp_rw [map_smul, smul_dotProduct, smul_eq_mul]
      simp only [dotProduct, adjS, LinearMap.coe_mk, AddHom.coe_mk]
    have h2 : dotProduct (e_s (0, d)) y = d * (adjS y).2 := by
      have hd : ((0 : Vec m0), d) = d • ((0 : Vec m0), (1 : ZMod 2)) := by ext <;> simp
      rw [hd, map_smul, smul_dotProduct, smul_eq_mul]; rfl
    rw [hsplit, map_add, add_dotProduct, h1, h2]
  have hadjS_bij : Function.Bijective adjS := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro y hy; ext i
      have hdot : dotProduct (Pi.single i 1) y = 0 := by
        rcases e_s.surjective (Pi.single i 1) with ⟨⟨b, d⟩, hbd'⟩
        rw [← hbd', hadjS_dot, hy]; simp
      simpa [single_dotProduct] using hdot
    · simp only [Fintype.card_prod, card_vec, ZMod.card]
      rw [← pow_succ]; congr 1; omega
  let eAdjS : Vec m1 ≃ (Vec m0 × ZMod 2) := Equiv.ofBijective adjS hadjS_bij
  let uDiff : Vec m0 → ℤ := fun x => uOf f₂ (eAdjS.symm (x, 0)) - uOf f₂ (eAdjS.symm (x, 1))
  have huDiff_bd : ∀ x : Vec m0, |uDiff x| ≤ 2 := fun x => by
    simp only [uDiff]
    rcases uOf_vals f₂ (eAdjS.symm (x, 0)) with h0 | h0 | h0 <;>
    rcases uOf_vals f₂ (eAdjS.symm (x, 1)) with h1 | h1 | h1 <;> rw [h0, h1] <;> decide
  have hwalsh_diff : ∀ b : Vec m0, walsh (uOf f₂) (e_s (b, 1)) = walsh uDiff b := by
    intro b
    simp only [walsh]
    rw [← Equiv.sum_comp eAdjS.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_zmod2]
    have ha0 : adjS (eAdjS.symm (x, 0)) = (x, 0) := eAdjS.apply_symm_apply (x, 0)
    have ha1 : adjS (eAdjS.symm (x, 1)) = (x, 1) := eAdjS.apply_symm_apply (x, 1)
    rw [hadjS_dot, hadjS_dot, ha0, ha1]
    simp only [one_mul, add_zero, sgn_add, sgn_one, uDiff]; ring
  have hcorr_ub :
      sM n * (∑ b : Vec m0, W f₂ (snocEquiv m1 (e_s (b, 1), 0)) * sgn (q3 b)) ≤
      (2 : ℤ) ^ (2 * n) * (2 : ℤ) ^ r_3 := by
    have hrew :
        ∑ b : Vec m0, W f₂ (snocEquiv m1 (e_s (b, 1), 0)) * sgn (q3 b) =
        2 * ∑ x : Vec m0, uDiff x * W q3 x := by
      have h1 :
          ∑ b : Vec m0, W f₂ (snocEquiv m1 (e_s (b, 1), 0)) * sgn (q3 b) =
          2 * ∑ b : Vec m0, sgn (q3 b) * walsh uDiff b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [W_snoc_zero, hwalsh_diff]; ring
      rw [h1, walsh_inner]
      congr 1; refine Finset.sum_congr rfl fun x _ => by rw [mul_comm]; rfl
    rw [hrew]
    have habs : |∑ x : Vec m0, uDiff x * W q3 x| ≤ 2 * (2 : ℤ) ^ (m0 + r_3) := by
      calc |∑ x : Vec m0, uDiff x * W q3 x|
          ≤ ∑ x : Vec m0, |uDiff x * W q3 x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : Vec m0, 2 * |W q3 x| := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (huDiff_bd x) (abs_nonneg _)
        _ = 2 * ∑ x : Vec m0, |W q3 x| := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * (2 : ℤ) ^ (m0 + r_3) := by linarith [hR3_L1]
    have hle1 : sM n * (2 * ∑ x : Vec m0, uDiff x * W q3 x) ≤ 4 * (2 : ℤ) ^ (m0 + r_3) := by
      calc sM n * (2 * ∑ x : Vec m0, uDiff x * W q3 x)
          ≤ |sM n * (2 * ∑ x : Vec m0, uDiff x * W q3 x)| := le_abs_self _
        _ = 2 * |∑ x : Vec m0, uDiff x * W q3 x| := by
            rw [abs_mul, abs_sM, one_mul, abs_mul, show |(2 : ℤ)| = 2 by decide]
        _ ≤ 4 * (2 : ℤ) ^ (m0 + r_3) := by linarith
    have hpow : 4 * (2 : ℤ) ^ (m0 + r_3) = (2 : ℤ) ^ (2 * n) * (2 : ℤ) ^ r_3 := by
      have h4eq : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
      rw [h4eq, ← pow_add, ← pow_add]; congr 1; omega
    linarith
  -- Step 7: Combine Steps 1–6 to get `(2^(n-1) + 16) * 2^(2n) ≤ 16 * 2^(r_3) * 2^(2n)`!
  have hD0_exp :
      ∑ b : Vec m0, ((2 : ℤ) ^ (2 * n) - (W f₂ (snocEquiv m1 (e_s (b, 0), 0))) ^ 2) =
      (2 : ℤ) ^ m0 * (2 : ℤ) ^ (2 * n) - ∑ b : Vec m0, (W f₂ (snocEquiv m1 (e_s (b, 0), 0))) ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  have h64 : 64 * (2 : ℤ) ^ m0 = 16 * (2 : ℤ) ^ (2 * n) := by
    have h4eq : 4 * (2 : ℤ) ^ m0 = (2 : ℤ) ^ (2 * n) := by
      have : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
      rw [this, ← pow_add]; congr 1; omega
    linarith
  have hE0_lb : 2 * (2 : ℤ) ^ m0 * (2 : ℤ) ^ (2 * n) ≤
      ∑ a : Vec m1, (W f₂ (snocEquiv m1 (a, 0))) ^ 2 := by
    rw [hE0_tot]
    have hpos : (0 : ℤ) ≤ 2 * (2 : ℤ) ^ (2 * n) := by positivity
    nlinarith
  have hposN : (0 : ℤ) < (2 : ℤ) ^ (2 * n) := by positivity
  nlinarith

/-! ### Part 5: Theorem 6 (Exact Unbalanced `(2n - 2)`-Var → Balanced `2n`-Var Lifting!) -/

/-- **Theorem 6 (`lift_unbalanced_to_balanced_delta8`, ALL `n ≥ 4`)**:
    If there exists a `(2*(n - 1))`-variable Boolean function `g` with
    `|W g (a, 0)| ≤ 4` for all `a : Vec (n - 1)` and `|W g (a, b)| ≤ 2^(n - 1) + 4` for all
    `b ≠ 0`, then there explicitly exists a **balanced** `2n`-variable Boolean function
    `f : Vec (2*n) → ZMod 2` satisfying `∀ ω, |W f ω| ≤ 2^n + 8`! -/
theorem lift_unbalanced_to_balanced_delta8 {n : ℕ} (hn : 4 ≤ n)
    (g : Vec (2 * (n - 1)) → ZMod 2)
    (hg0 : ∀ a : Vec (n - 1), |W g ((splitTwoMulEquiv (n - 1)).symm (a, 0))| ≤ 4)
    (hgnz : ∀ a b : Vec (n - 1), b ≠ 0 →
      |W g ((splitTwoMulEquiv (n - 1)).symm (a, b))| ≤ (2 : ℤ) ^ (n - 1) + 4) :
    ∃ f : Vec (2 * n) → ZMod 2,
      IsBalanced f ∧ ∀ ω : Vec (2 * n), |W f ω| ≤ (2 : ℤ) ^ n + 8 := by
  let k := n - 1
  have hdim : 2 * k + 1 + 1 = 2 * n := by omega
  -- Explicit coordinate equivalence `eFull : (Vec k × Vec k × ZMod 2 × ZMod 2) ≃ₗ Vec (2*n)`:
  -- `(x, y, y_last, c) ↦ (splitTwoMulEquiv.symm (x, y), y_last, c)`!
  let e1 : (Vec (2 * k) × ZMod 2) ≃ₗ[ZMod 2] Vec (2 * k + 1) := snocEquiv (2 * k)
  let e2 : (Vec (2 * k + 1) × ZMod 2) ≃ₗ[ZMod 2] Vec (2 * k + 1 + 1) := snocEquiv (2 * k + 1)
  let eCast : Vec (2 * k + 1 + 1) ≃ₗ[ZMod 2] Vec (2 * n) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hdim.symm)
  let toVec : (Vec k × Vec k × ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] Vec (2 * n) :=
    { toFun := fun p => eCast (e2 (e1 ((splitTwoMulEquiv k).symm (p.1, p.2.1), p.2.2.1), p.2.2.2))
      invFun := fun v =>
        let p2 := e2.symm (eCast.symm v)
        let p1 := e1.symm p2.1
        let xy := splitTwoMulEquiv k p1.1
        (xy.1, xy.2, p1.2, p2.2)
      left_inv := fun ⟨x, y, yl, c⟩ => by simp
      right_inv := fun v => by simp
      map_add' := fun p q => by
        rw [← map_add eCast]; congr 1
        rw [← map_add e2]; congr 1
        apply Prod.ext
        · dsimp only [Prod.fst_add]
          rw [← map_add e1]; congr 1
          apply Prod.ext
          · dsimp only [Prod.fst_add]
            rw [← map_add (splitTwoMulEquiv k).symm]; rfl
          · rfl
        · rfl
      map_smul' := fun c p => by
        rw [← map_smul eCast]; congr 1
        rw [← map_smul e2]; congr 1
        apply Prod.ext
        · dsimp only [Prod.smul_fst, RingHom.id_apply]
          rw [← map_smul e1]; congr 1
          apply Prod.ext
          · dsimp only [Prod.smul_fst]
            rw [← map_smul (splitTwoMulEquiv k).symm]; rfl
          · rfl
        · rfl }
  have hsplit_dot : ∀ u₁ u₂ v₁ v₂ : Vec k,
      dotProduct ((splitTwoMulEquiv k).symm (u₁, u₂)) ((splitTwoMulEquiv k).symm (v₁, v₂)) =
      dotProduct u₁ v₁ + dotProduct u₂ v₂ := by
    intro u₁ u₂ v₁ v₂
    simp only [dotProduct, splitTwoMulEquiv, LinearEquiv.coe_symm_mk]
    let eAdd : Fin (k + k) ≃ Fin (2 * k) := finCongr (by omega)
    rw [← Equiv.sum_comp eAdd, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by simp [eAdd, Fin.castAdd, i.2]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hnot : ¬ (k + i.1 < k) := by omega
      simp only [eAdd, finCongr_apply, Fin.cast_mk, Fin.natAdd, hnot, ↓reduceDIte]
      congr 1 <;> (congr 1; ext; dsimp; omega)
  have hdot_toVec : ∀ (a b x y : Vec k) (al yl c d : ZMod 2),
      dotProduct (toVec (a, b, al, c)) (toVec (x, y, yl, d)) =
      dotProduct a x + dotProduct b y + al * yl + c * d := by
    intro a b x y al yl c d
    have hcast_dot : ∀ u v : Vec (2 * k + 1 + 1), dotProduct (eCast u) (eCast v) = dotProduct u v := by
      intro u v
      simp only [dotProduct, eCast, LinearEquiv.funCongrLeft_apply]
      exact Equiv.sum_comp (finCongr hdim.symm) (fun j => u j * v j)
    simp only [toVec, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hcast_dot, dotProduct_snoc, dotProduct_snoc, hsplit_dot]
  -- Define `f : Vec (2*n) → ZMod 2` explicitly!
  let fBase : (Vec k × Vec k × ZMod 2 × ZMod 2) → ZMod 2 := fun ⟨x, y, yl, d⟩ =>
    if yl = 0 then
      g ((splitTwoMulEquiv k).symm (x, y)) + d
    else if x = 0 then
      d
    else
      dotProduct x y
  let f : Vec (2 * n) → ZMod 2 := fun z => fBase (toVec.symm z)
  -- Compute `W f (toVec (a, b, al, c))` in closed form!
  have hWf_eval : ∀ (a b : Vec k) (al c : ZMod 2),
      W f (toVec (a, b, al, c)) =
      if c = 0 then
        2 * sgn al * (if b = 0 then 0 else (2 : ℤ) ^ k * sgn (dotProduct a b))
      else
        2 * W g ((splitTwoMulEquiv k).symm (a, b)) +
          2 * sgn al * (if b = 0 then (2 : ℤ) ^ k else 0) := by
    intro a b al c
    simp only [W, walsh]
    rw [← Equiv.sum_comp toVec.toEquiv]
    simp only [f, LinearEquiv.coe_toEquiv, LinearEquiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    -- Sum over `d : ZMod 2` first, then `yl : ZMod 2`!
    have hinner : ∀ (x y : Vec k),
        (∑ yl : ZMod 2, ∑ d : ZMod 2,
          sgn (fBase (x, y, yl, d)) * sgn (dotProduct (toVec (a, b, al, c)) (toVec (x, y, yl, d)))) =
        if c = 0 then
          2 * sgn al * (if x = 0 then 0 else sgn (dotProduct x y) * sgn (dotProduct a x + dotProduct b y))
        else
          2 * sgn (g ((splitTwoMulEquiv k).symm (x, y))) * sgn (dotProduct a x + dotProduct b y) +
          2 * sgn al * (if x = 0 then sgn (dotProduct b y) else 0) := by
      intro x y
      rw [sum_zmod2, sum_zmod2, sum_zmod2]
      simp_rw [hdot_toVec]
      rcases zmod2_cases c with rfl | rfl
      · simp only [↓reduceIte, add_zero, mul_zero, mul_one, fBase, sgn_one, sgn_add]
        by_cases hx : x = 0
        · simp [hx, sgn_zero, sgn_one]
        · simp [hx]; ring
      · simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, mul_zero, mul_one, add_zero,
          fBase, sgn_one, sgn_add]
        by_cases hx : x = 0
        · simp [hx, sgn_zero, sgn_one]; ring
        · simp [hx]; ring
    simp_rw [hinner]
    rcases zmod2_cases c with rfl | rfl
    · simp only [↓reduceIte, ← Finset.mul_sum]
      congr 1
      -- `∑ x, ∑ y, (if x = 0 then 0 else sgn(x·y) * sgn(a·x + b·y)) = ∑ x, ∑ y, sgn(x·y + a·x + b·y) - ∑ y, sgn(b·y)`!
      have hsplit_x :
          (∑ x : Vec k, ∑ y : Vec k,
            if x = 0 then (0 : ℤ) else sgn (dotProduct x y) * sgn (dotProduct a x + dotProduct b y)) =
          (∑ x : Vec k, ∑ y : Vec k, sgn (dotProduct x y + dotProduct a x + dotProduct b y)) -
          (∑ y : Vec k, sgn (dotProduct b y)) := by
        have hadd := (Finset.add_sum_erase Finset.univ
          (fun x : Vec k => ∑ y : Vec k, sgn (dotProduct x y + dotProduct a x + dotProduct b y))
          (Finset.mem_univ 0)).symm
        have h0term : ∑ y : Vec k, sgn (dotProduct (0 : Vec k) y + dotProduct a 0 + dotProduct b y) =
            ∑ y : Vec k, sgn (dotProduct b y) := by simp
        have hrest :
            (∑ x : Vec k, ∑ y : Vec k,
              if x = 0 then (0 : ℤ) else sgn (dotProduct x y) * sgn (dotProduct a x + dotProduct b y)) =
            ∑ x ∈ Finset.univ.erase (0 : Vec k),
              ∑ y : Vec k, sgn (dotProduct x y + dotProduct a x + dotProduct b y) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
          simp only [↓reduceIte, Finset.sum_const_zero, zero_add]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne : x ≠ 0 := (Finset.mem_erase.mp hx).1
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [hne, ↓reduceIte, ← sgn_add, add_assoc]
        linarith
      rw [hsplit_x, sum_sgn_hyperbolic, sum_sgn_dotProduct_right]
      by_cases hb : b = 0
      · simp [hb, sgn_zero]
      · simp [hb]
    · simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · -- First sum is `2 * W g (splitTwoMulEquiv.symm (a, b))`!
        have hWg :
            (∑ x : Vec k, ∑ y : Vec k,
              2 * sgn (g ((splitTwoMulEquiv k).symm (x, y))) * sgn (dotProduct a x + dotProduct b y)) =
            2 * W g ((splitTwoMulEquiv k).symm (a, b)) := by
          simp only [W, walsh, Finset.mul_sum]
          rw [← Equiv.sum_comp (splitTwoMulEquiv k).symm.toEquiv, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          simp only [LinearEquiv.coe_toEquiv, hsplit_dot]; ring
        exact hWg
      · -- Second sum is `2 * sgn al * ∑ y, sgn (b · y)`!
        have h2 :
            (∑ x : Vec k, ∑ y : Vec k,
              if x = 0 then sgn (dotProduct b y) else (0 : ℤ)) =
            ∑ y : Vec k, sgn (dotProduct b y) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
          have hz : ∑ x ∈ Finset.univ.erase (0 : Vec k), ∑ y : Vec k,
              (if x = 0 then sgn (dotProduct b y) else (0 : ℤ)) = 0 :=
            Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => by
              simp [(Finset.mem_erase.mp hx).1]
          rw [hz, add_zero]
          refine Finset.sum_congr rfl fun y _ => by simp
        rw [h2, sum_sgn_dotProduct_right]
  refine ⟨f, ?_, ?_⟩
  · -- Balanced: `W f 0 = 0`!
    have h0 := hWf_eval 0 0 0 0
    have hz : toVec (0, 0, 0, 0) = 0 := map_zero toVec
    rw [hz] at h0
    simpa [IsBalanced] using h0
  · -- Universal `|W f ω| ≤ 2^n + 8`!
    intro ω
    rcases toVec.surjective ω with ⟨⟨a, b, al, c⟩, rfl⟩
    rw [hWf_eval a b al c]
    have h2n : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ k := by rw [← pow_succ']; congr 1; omega
    rcases zmod2_cases c with rfl | rfl
    · simp only [↓reduceIte]
      by_cases hb : b = 0
      · simp only [hb, ↓reduceIte, mul_zero, abs_zero]; positivity
      · simp only [hb, ↓reduceIte, abs_mul, abs_sgn, mul_one, show |(2 : ℤ)| = 2 by decide,
          abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ k)]
        linarith
    · simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
      by_cases hb : b = 0
      · subst hb
        simp only [↓reduceIte]
        calc |2 * W g ((splitTwoMulEquiv k).symm (a, 0)) + 2 * sgn al * (2 : ℤ) ^ k|
            ≤ |2 * W g ((splitTwoMulEquiv k).symm (a, 0))| + |2 * sgn al * (2 : ℤ) ^ k| := abs_add_le _ _
          _ = 2 * |W g ((splitTwoMulEquiv k).symm (a, 0))| + 2 * (2 : ℤ) ^ k := by
              have hposk : (0 : ℤ) ≤ (2 : ℤ) ^ k := by positivity
              rw [abs_mul, show |(2 : ℤ)| = 2 by decide, abs_mul, abs_mul, show |(2 : ℤ)| = 2 by decide,
                abs_sgn, mul_one, abs_of_nonneg hposk]
          _ ≤ 2 * 4 + (2 : ℤ) ^ n := by linarith [hg0 a]
          _ = (2 : ℤ) ^ n + 8 := by ring
      · simp only [hb, ↓reduceIte, mul_zero, add_zero, abs_mul, show |(2 : ℤ)| = 2 by decide]
        linarith [hgnz a b hb]

/-- **Corollary (`lift_g10_to_balanced_nl2012`)**:
    Any 10-variable Boolean function `g : Vec 10 → ZMod 2` with `|W g (a, 0)| ≤ 4` for all `a : Vec 5`
    and `|W g (a, b)| ≤ 36` for all `b ≠ 0` lifts to a balanced 12-variable Boolean function
    `f : Vec 12 → ZMod 2` with `∀ ω, |W f ω| ≤ 72` (i.e. `NL(f) ≥ 2012`, violating Dobbertin's bound `2010`)! -/
theorem lift_g10_to_balanced_nl2012
    (g : Vec 10 → ZMod 2)
    (hg0 : ∀ a : Vec 5, |W g ((splitTwoMulEquiv 5).symm (a, 0))| ≤ 4)
    (hgnz : ∀ a b : Vec 5, b ≠ 0 → |W g ((splitTwoMulEquiv 5).symm (a, b))| ≤ 36) :
    ∃ f : Vec 12 → ZMod 2,
      IsBalanced f ∧ ∀ ω : Vec 12, |W f ω| ≤ 72 := by
  have h := lift_unbalanced_to_balanced_delta8 (n := 6) (by decide) g hg0 (by simpa using hgnz)
  simpa using h

end NLB12Unrestricted
