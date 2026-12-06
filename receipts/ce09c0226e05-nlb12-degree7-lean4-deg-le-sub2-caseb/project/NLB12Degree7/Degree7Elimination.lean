import E9Elimination.Walsh
import E9Elimination.Quadratic
import E9Elimination.Balanced2nMain
import NLB12Unrestricted.AxDivisibility
import NLB12Unrestricted.PoissonRM
import NLB12Unrestricted.Mod32Shifted
import NLB12Unrestricted.CaseAUnrestricted
import NLB12Degree7.DegreeStratification
import NLB12Degree7.KasamiTokura

/-!
# Unrestricted Codimension-5 Degree Barrier (`deg(f) ≤ 2n - 5`), 12-Var `deg ≤ 7` Dobbertin Bound,
# and Case A / Case B Frontier Rigidity Theorems

This module proves:
1. **`deg_le_sub4_forces_max_rank_and_plateaued`**: For EVERY `n ≥ 6` and EVERY unrestricted
   balanced `f : Vec (2*n) → ZMod 2` with `AlgDegLe (2*n - 4) f` and `∀ ω, |W f ω| ≤ 2^n + 8`:
   - `Q_B f` is nonzero linear (`e_lin`),
   - `R3_B f` restricted to `Q_B = 1` has **maximal symplectic half-rank `r_q = n - 1`**
     (eliminating ALL `r_q ≤ n - 2`),
   - `∀ a, 2^n ∣ (W f (e_lin (a, 1)) - 8 * sgn (R3_B f (e_lin (a, 1))))`, AND
   - the shifted zero set `Z1` is either empty or a 5-dimensional affine flat (`wt Z1 = 32`).
2. **FLAGSHIP THEOREM (`balanced_deg_le_2n_sub5_nonlinearity_bound`)**: For EVERY `n ≥ 6`
   (`2n ≥ 12`) and EVERY unrestricted balanced `f : Vec (2*n) → ZMod 2` with `AlgDegLe (2*n - 5) f`,
   `∃ ω, 2^n + 12 ≤ |W f ω|` (equivalently `NL(f) ≤ 2^(2n-1) - 2^(n-1) - 6`).
3. **FLAGSHIP COROLLARY (`balanced_12var_deg7_dobbertin`)**: For EVERY unrestricted balanced
   12-variable Boolean function `f : Vec 12 → ZMod 2` with `AlgDegLe 7 f`,
   `∃ ω c, distH f (fun x => dotProduct ω x + c) ≤ 2010`!
4. **`caseB_linearQ_r3_12var_rigidity`**: At `2n = 12` (zero degree assumption), Case B linear-`Q`
   with quadratic `R3|_{Q=1}` of half-rank `r_q = 3` forces `64 ∣ W f|_{Q=0}`, `wt Z0 ∈ {64, 96}`,
   `64 ∣ (W f|_{Q=1} - 8 * sgn R3)`, and `Z1 ∈ {∅, 5-flat}` (with `Z1 = ∅` if `wt Z0 = 96`).
5. **`caseB_affineR3_general_r_impossible`**: General Case B affine-`R3` elimination across ALL
   3 types (`0+, 0-, 1`) for arbitrary half-rank `r ≥ 1`, `r + 1 ≤ n`, `n ≥ 5` whenever
   `8 * 2^(2*r) < 2^n + 24 * 2^r` (eliminating all `n ≥ 2*r + 3`, plus `r = 1, 2` at `n ≥ 5, 6`).
6. **`caseA_linearQ_r3_2_12var_rigidity`**: At `2n = 12` (zero degree assumption), Case A linear-`Q`
   with quadratic mod-32 bit `q3` of half-rank `r_3 = 2` forces `64 ∣ (W f₂|_{V^c} - 8 * sgn q3)`
   and `Z_{V^c} ∈ {∅, 4-flat}` (`wt ∈ {0, 16}`).
-/

open Finset BigOperators
open E9Elimination NLB12Unrestricted

namespace NLB12Degree7

/-! ### Part 1: Exact Case B Linear-`Q` Shifted-Slack Master Identity -/

/-- Exact Case B linear-`Q` shifted-slack inequality for `n ≥ 5` (`sM n = 1`):
    `D0 + 32 * 2^(2n) + S ≤ 16 * 2^(r_q) * 2^(2n)`,
    where `D0 = ∑_a (2^(2n) - (W f (e_lin (a, 0)))^2)` and
    `S = ∑_a (2^(2n) - (W f (e_lin (a, 1)) - 8 * sgn (R3_B f (e_lin (a, 1))))^2)`. -/
lemma caseB_linearQ_exact_slack_bound {n r_q : ℕ} (hn : 5 ≤ n)
    (f : Vec (2 * n) → ZMod 2)
    (e_lin : (Vec (2 * n - 1) × ZMod 2) ≃ₗ[ZMod 2] Vec (2 * n))
    (hR3_L1 : (∑ y : Vec (2 * n - 1), |W (fun a => R3_B f (e_lin (a, 1))) y|) ≤
      (2 : ℤ) ^ (2 * n - 1 + r_q)) :
    let m1 := 2 * n - 1
    let q1 : Vec m1 → ZMod 2 := fun a => R3_B f (e_lin (a, 1))
    let D0 : ℤ := ∑ a : Vec m1, ((2 : ℤ) ^ (2 * n) - (W f (e_lin (a, 0))) ^ 2)
    let S : ℤ := ∑ a : Vec m1, ((2 : ℤ) ^ (2 * n) - (W f (e_lin (a, 1)) - 8 * sgn (q1 a)) ^ 2)
    D0 + 32 * (2 : ℤ) ^ (2 * n) + S ≤ 16 * (2 : ℤ) ^ r_q * (2 : ℤ) ^ (2 * n) := by
  let m1 := 2 * n - 1
  let q1 : Vec m1 → ZMod 2 := fun a => R3_B f (e_lin (a, 1))
  let D0 : ℤ := ∑ a : Vec m1, ((2 : ℤ) ^ (2 * n) - (W f (e_lin (a, 0))) ^ 2)
  let S : ℤ := ∑ a : Vec m1, ((2 : ℤ) ^ (2 * n) - (W f (e_lin (a, 1)) - 8 * sgn (q1 a)) ^ 2)
  -- Step 1: Parseval split along `e_lin`: `∑ W0^2 + ∑ W1^2 = 2^(4n)`.
  have hPars_split :
      (∑ a : Vec m1, (W f (e_lin (a, 0))) ^ 2) + (∑ a : Vec m1, (W f (e_lin (a, 1))) ^ 2) =
      (2 : ℤ) ^ (2 * (2 * n)) := by
    have hp := parseval_W f
    rw [← Equiv.sum_comp e_lin.toEquiv, Fintype.sum_prod_type] at hp
    simp_rw [LinearEquiv.coe_toEquiv, sum_zmod2, Finset.sum_add_distrib] at hp
    exact hp
  -- Step 2: Exact identity `D0 + 32 * 2^(2n) + S = 16 * ∑_a W1(a) * sgn (q1 a)`!
  have hExact :
      D0 + 32 * (2 : ℤ) ^ (2 * n) + S =
      16 * ∑ a : Vec m1, W f (e_lin (a, 1)) * sgn (q1 a) := by
    have hD0_exp : D0 = (2 : ℤ) ^ m1 * (2 : ℤ) ^ (2 * n) - ∑ a : Vec m1, (W f (e_lin (a, 0))) ^ 2 := by
      simp only [D0, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hS_exp : S = (2 : ℤ) ^ m1 * (2 : ℤ) ^ (2 * n) -
        (∑ a : Vec m1, (W f (e_lin (a, 1))) ^ 2) +
        16 * (∑ a : Vec m1, W f (e_lin (a, 1)) * sgn (q1 a)) -
        64 * (2 : ℤ) ^ m1 := by
      have hterm : ∀ a : Vec m1,
          (2 : ℤ) ^ (2 * n) - (W f (e_lin (a, 1)) - 8 * sgn (q1 a)) ^ 2 =
          ((2 : ℤ) ^ (2 * n) - 64) - (W f (e_lin (a, 1))) ^ 2 +
            16 * (W f (e_lin (a, 1)) * sgn (q1 a)) := fun a => by
        have hsq := sgn_sq (q1 a)
        linear_combination -64 * hsq
      simp only [S]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    have h2m1 : 2 * (2 : ℤ) ^ m1 = (2 : ℤ) ^ (2 * n) := by rw [← pow_succ']; congr 1; omega
    have h4n : (2 : ℤ) ^ (2 * (2 * n)) = (2 : ℤ) ^ (2 * n) * (2 : ℤ) ^ (2 * n) := by
      rw [← pow_add]; congr 1; ring
    have h4eq : 2 * ((2 : ℤ) ^ m1 * (2 : ℤ) ^ (2 * n)) = (2 : ℤ) ^ (2 * (2 * n)) := by
      rw [← mul_assoc, h2m1, h4n]
    linarith
  -- Step 3: Upper-bound `∑_a W f (e_lin (a, 1)) * sgn (q1 a) ≤ 2^r_q * 2^(2n)` via adjoint `eAdj`!
  let adj : Vec (2 * n) →ₗ[ZMod 2] (Vec m1 × ZMod 2) :=
    { toFun := fun x =>
        (fun i => dotProduct (e_lin (Pi.single i 1, 0)) x,
         dotProduct (e_lin (0, 1)) x)
      map_add' := fun x₁ x₂ => by ext i <;> simp [dotProduct_add]
      map_smul' := fun c x => by ext i <;> simp [dotProduct_smul] }
  have hadj_dot : ∀ (a : Vec m1) (c : ZMod 2) (x : Vec (2 * n)),
      dotProduct (e_lin (a, c)) x = dotProduct a (adj x).1 + c * (adj x).2 := by
    intro a c x
    have hsplit : (a, c) = (a, 0) + (0, c) := by ext <;> simp
    have h1 : dotProduct (e_lin (a, 0)) x = dotProduct a (adj x).1 := by
      have ha : (a, (0 : ZMod 2)) = ∑ i : Fin m1, a i • (Pi.single i (1 : ZMod 2), (0 : ZMod 2)) := by
        ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [ha, map_sum, sum_dotProduct]
      simp_rw [map_smul, smul_dotProduct, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
    have h2 : dotProduct (e_lin (0, c)) x = c * (adj x).2 := by
      have hc : ((0 : Vec m1), c) = c • ((0 : Vec m1), (1 : ZMod 2)) := by ext <;> simp
      rw [hc, map_smul, smul_dotProduct, smul_eq_mul]; rfl
    rw [hsplit, map_add, add_dotProduct, h1, h2]
  have hadj_bij : Function.Bijective adj := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx; ext i
      have hdot : dotProduct (Pi.single i 1) x = 0 := by
        rcases e_lin.surjective (Pi.single i 1) with ⟨⟨a, c⟩, hac⟩
        rw [← hac, hadj_dot, hx]; simp
      simpa [single_dotProduct] using hdot
    · simp only [Fintype.card_prod, card_vec, ZMod.card]
      rw [← pow_succ]; congr 1; omega
  let eAdj : Vec (2 * n) ≃ (Vec m1 × ZMod 2) := Equiv.ofBijective adj hadj_bij
  let v : Vec m1 → ℤ := fun y => (sgn (f (eAdj.symm (y, 0))) - sgn (f (eAdj.symm (y, 1)))) / 2
  have hv_vals : ∀ y : Vec m1, v y = -1 ∨ v y = 0 ∨ v y = 1 := fun y => by
    simp only [v]
    rcases zmod2_cases (f (eAdj.symm (y, 0))) with h0 | h0 <;>
    rcases zmod2_cases (f (eAdj.symm (y, 1))) with h1 | h1 <;> simp [h0, h1, sgn]
  have hW1_eq : ∀ a : Vec m1, W f (e_lin (a, 1)) = 2 * walsh v a := by
    intro a
    simp only [W, walsh, Finset.mul_sum]
    rw [← Equiv.sum_comp eAdj.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sum_zmod2]
    have ha0 : adj (eAdj.symm (y, 0)) = (y, 0) := eAdj.apply_symm_apply (y, 0)
    have ha1 : adj (eAdj.symm (y, 1)) = (y, 1) := eAdj.apply_symm_apply (y, 1)
    rw [hadj_dot, hadj_dot, ha0, ha1]
    simp only [one_mul, add_zero, sgn_add, sgn_one, v]
    rcases zmod2_cases (f (eAdj.symm (y, 0))) with h0 | h0 <;>
    rcases zmod2_cases (f (eAdj.symm (y, 1))) with h1 | h1 <;>
      simp only [h0, h1, sgn_zero, sgn_one] <;> ring
  have hrhs_ub : ∑ a : Vec m1, W f (e_lin (a, 1)) * sgn (q1 a) ≤ (2 : ℤ) ^ r_q * (2 : ℤ) ^ (2 * n) := by
    have hrew : ∑ a : Vec m1, W f (e_lin (a, 1)) * sgn (q1 a) = 2 * ∑ y : Vec m1, v y * W q1 y := by
      have h1 : ∑ a : Vec m1, W f (e_lin (a, 1)) * sgn (q1 a) =
          2 * ∑ a : Vec m1, sgn (q1 a) * walsh v a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [hW1_eq a]; ring
      rw [h1, walsh_inner]
      congr 1; refine Finset.sum_congr rfl fun y _ => by simp [W, mul_comm]
    rw [hrew]
    have habs : |∑ y : Vec m1, v y * W q1 y| ≤ ∑ y : Vec m1, |W q1 y| := by
      calc |∑ y : Vec m1, v y * W q1 y|
          ≤ ∑ y : Vec m1, |v y * W q1 y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y : Vec m1, |W q1 y| := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [abs_mul]; rcases hv_vals y with h | h | h <;> simp [h]
    have hle : ∑ y : Vec m1, v y * W q1 y ≤ (2 : ℤ) ^ (m1 + r_q) :=
      le_trans (le_abs_self _) (le_trans habs hR3_L1)
    have hpow : 2 * (2 : ℤ) ^ (m1 + r_q) = (2 : ℤ) ^ r_q * (2 : ℤ) ^ (2 * n) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    linarith
  linarith

/-- Helper: given any nonzero `β : Vec (2*n)` (`n ≥ 1`), build an explicit linear equivalence
    `e_lin : (Vec (2*n - 1) × ZMod 2) ≃ₗ Vec (2*n)` satisfying `dotProduct (e_lin (a, c)) β = c`. -/
lemma exists_linearEquiv_dot_eq_snd {n : ℕ} (hn : 1 ≤ n) (β : Vec (2 * n)) (hβ : β ≠ 0) :
    ∃ e_lin : (Vec (2 * n - 1) × ZMod 2) ≃ₗ[ZMod 2] Vec (2 * n),
      ∀ (a : Vec (2 * n - 1)) (c : ZMod 2), dotProduct (e_lin (a, c)) β = c := by
  let m1 := 2 * n - 1
  have hcast : m1 + 1 = 2 * n := by omega
  let eCast : Vec (m1 + 1) ≃ₗ[ZMod 2] Vec (2 * n) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hcast.symm)
  let β1 : Vec (m1 + 1) := eCast.symm β
  have hβ1_ne : β1 ≠ 0 := fun h => hβ (by simpa [β1] using congrArg eCast h)
  let e_map : Vec (m1 + 1) ≃ₗ[ZMod 2] Vec (m1 + 1) := linearEquiv_map_last_to β1 hβ1_ne
  let eT : Vec (m1 + 1) ≃ₗ[ZMod 2] Vec (m1 + 1) := (linearEquivTranspose e_map).symm
  let e_lin : (Vec m1 × ZMod 2) ≃ₗ[ZMod 2] Vec (2 * n) :=
    (snocEquiv m1).trans (eT.trans eCast)
  refine ⟨e_lin, fun a c => ?_⟩
  have hdot_cast : ∀ u v : Vec (m1 + 1), dotProduct (eCast u) (eCast v) = dotProduct u v := by
    intro u v
    simp only [dotProduct, eCast, LinearEquiv.funCongrLeft_apply]
    exact Equiv.sum_comp (finCongr hcast.symm) (fun j => u j * v j)
  have hβeq : β = eCast β1 := (eCast.apply_symm_apply β).symm
  simp only [e_lin, LinearEquiv.trans_apply]
  rw [hβeq, hdot_cast, ← linearEquiv_map_last_to_apply β1 hβ1_ne]
  change dotProduct (eT (snocEquiv m1 (a, c))) (e_map.toLinearMap (Pi.single (Fin.last m1) 1)) = c
  have htr := dotProduct_linearTranspose e_map.toLinearMap
    (eT (snocEquiv m1 (a, c))) (Pi.single (Fin.last m1) 1)
  have happ : linearTranspose e_map.toLinearMap (eT (snocEquiv m1 (a, c))) = snocEquiv m1 (a, c) :=
    (linearEquivTranspose e_map).apply_symm_apply (snocEquiv m1 (a, c))
  rw [happ] at htr
  rw [← htr, dotProduct_single, mul_one]
  simp [snocEquiv, Fin.last]

/-! ### Part 2: Degree-`(2n - 4)` Maximal-Rank & Shifted-Plateaued Rigidity Theorem -/

/-- **Theorem 3a (`deg_le_sub4_forces_max_rank_and_plateaued`, ALL `n ≥ 6`)**:
    For EVERY `n ≥ 6` (`2n ≥ 12`) and EVERY unrestricted balanced `f : Vec (2*n) → ZMod 2`
    with `AlgDegLe (2*n - 4) f` and `∀ ω, |W f ω| ≤ 2^n + 8`:
    1. `∀ ω, 8 ∣ W f ω` and `Q_B f` is nonzero linear: `∃ e_lin, ∀ a c, Q_B f (e_lin (a, c)) = c`,
    2. `q0(a) = R3_B f (e_lin (a, 0))` and `q1(a) = R3_B f (e_lin (a, 1))` are BOTH quadratic,
       differ by an affine function `q1 a = q0 a + α·a + c`, and have **maximal symplectic
       half-rank `r_q = n - 1`** (`e0 : (Vec (n-1) × Vec (n-1) × Vec 1) ≃ₗ Vec (2*n - 1)`
       normalizing `q0`),
    3. **`∀ a, 2^n ∣ (W f (e_lin (a, 1)) - 8 * sgn (q1 a))`** (full shifted-plateaued rigidity!), AND
    4. the zero set `Z1(a) := if W f (e_lin (a, 1)) = 8 * sgn (q1 a) then 1 else 0` satisfies
       **`(∀ a, Z1 a = 0) ∨ (wt Z1 = 32 ∧ IsAffineFlat 5 Z1)`**! -/
theorem deg_le_sub4_forces_max_rank_and_plateaued {n : ℕ} (hn : 6 ≤ n)
    (f : Vec (2 * n) → ZMod 2) (hbal : IsBalanced f)
    (hdeg : AlgDegLe (2 * n - 4) f)
    (hbd : ∀ ω : Vec (2 * n), |W f ω| ≤ (2 : ℤ) ^ n + 8) :
    (∀ ω : Vec (2 * n), (8 : ℤ) ∣ W f ω) ∧
    ∃ (e_lin : (Vec (2 * n - 1) × ZMod 2) ≃ₗ[ZMod 2] Vec (2 * n))
      (e0 : (Vec (n - 1) × Vec (n - 1) × Vec (2 * n - 1 - 2 * (n - 1))) ≃ₗ[ZMod 2] Vec (2 * n - 1))
      (α0 β0 : Vec (n - 1)) (γ0 : Vec (2 * n - 1 - 2 * (n - 1)))
      (α : Vec (2 * n - 1)) (c : ZMod 2),
      (∀ a c', Q_B f (e_lin (a, c')) = c') ∧
      (∀ x y z, R3_B f (e_lin (e0 (x, y, z), 0)) =
        dotProduct x y + dotProduct α0 x + dotProduct β0 y + dotProduct γ0 z) ∧
      (∀ a, R3_B f (e_lin (a, 1)) = R3_B f (e_lin (a, 0)) + dotProduct a α + c) ∧
      (∀ a : Vec (2 * n - 1), (2 : ℤ) ^ n ∣
        (W f (e_lin (a, 1)) - 8 * sgn (R3_B f (e_lin (a, 1))))) ∧
      (let Z1 : Vec (2 * n - 1) → ZMod 2 := fun a =>
        if W f (e_lin (a, 1)) - 8 * sgn (R3_B f (e_lin (a, 1))) = 0 then 1 else 0
       (∀ a, Z1 a = 0) ∨ (wt Z1 = 32 ∧ IsAffineFlat 5 Z1)) := by
  rcases deg_le_sub4_R3_quadratic (by omega) f hbal hdeg with ⟨h8, ⟨β, hQlin⟩, hR3_glob⟩
  -- `β ≠ 0` by Paper 10 Theorem 4a (`caseB_Q_zero_impossible`)!
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    apply caseB_Q_zero_impossible (by omega) f hbal ?_ hbd
    intro ω
    have hQ0 : Q_B f ω = 0 := by rw [hQlin, hβ0, dotProduct_zero]
    exact ((caseB_mod32_pointwise (by omega) f h8 hbd ω).1 hQ0).1
  rcases exists_linearEquiv_dot_eq_snd (by omega) β hβ_ne with ⟨e_lin, he_dot⟩
  have he_Q : ∀ a c', Q_B f (e_lin (a, c')) = c' := fun a c' => by rw [hQlin, he_dot]
  let m1 := 2 * n - 1
  have hm1_succ : m1 + 1 = 2 * n := by omega
  let eCast : Vec (m1 + 1) ≃ₗ[ZMod 2] Vec (2 * n) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hm1_succ.symm)
  let R' : Vec (m1 + 1) → ZMod 2 := fun v => R3_B f (eCast v)
  have hR'_quad : IsQuadratic R' := isQuadratic_comp_linearMap hR3_glob eCast.toLinearMap
  let e_lin' : (Vec m1 × ZMod 2) ≃ₗ[ZMod 2] Vec (m1 + 1) := e_lin.trans eCast.symm
  have hslice := global_quadratic_slice_affine_diff hR'_quad e_lin'
  have hR'_apply : ∀ a c', R' (e_lin' (a, c')) = R3_B f (e_lin (a, c')) := fun a c' => by
    simp [R', e_lin']
  simp_rw [hR'_apply] at hslice
  rcases hslice with ⟨hq0_quad, hq1_quad, ⟨α, c, hq1_rel⟩, hL1_eq⟩
  let q0 : Vec m1 → ZMod 2 := fun a => R3_B f (e_lin (a, 0))
  let q1 : Vec m1 → ZMod 2 := fun a => R3_B f (e_lin (a, 1))
  have hq0_zero : q0 0 = 0 := by
    have hz : e_lin (0, 0) = 0 := map_zero e_lin
    simp [q0, R3_B, Q_B, hz, show W f 0 = 0 from hbal]
  rcases quadratic_normal_form m1 q0 hq0_quad hq0_zero with ⟨r_q, hr_le, e0, α0, β0, γ0, hnf0⟩
  have hq0_L1 : (∑ y : Vec m1, |W q0 y|) = (2 : ℤ) ^ (m1 + r_q) := by
    have hnf' : ∀ x y z, q0 (e0 (x, y, z)) =
        dotProduct x y + dotProduct α0 x + dotProduct β0 y + dotProduct γ0 z + 0 := fun x y z => by
      rw [add_zero]; exact hnf0 x y z
    exact quadratic_l1_of_normal_form hr_le q0 e0 α0 β0 γ0 0 hnf'
  have hq1_L1 : (∑ y : Vec m1, |W q1 y|) ≤ (2 : ℤ) ^ (m1 + r_q) := by
    rw [hL1_eq, hq0_L1]
  -- Eliminate all `r_q ≤ n - 2`!
  have hrq_eq : r_q = n - 1 := by
    by_contra hne
    have hrq_le : r_q ≤ n - 2 := by omega
    by_cases hr0 : r_q = 0
    · subst hr0
      apply caseB_linearQ_quadR3_low_rank_impossible (by omega) f hbal h8 hbd e_lin he_Q hq1_L1
      have h2ge : (32 : ℤ) ≤ (2 : ℤ) ^ (n - 1) := by
        calc (32 : ℤ) = (2 : ℤ) ^ 5 := by norm_num
          _ ≤ (2 : ℤ) ^ (n - 1) := pow_le_pow_right₀ (by decide) (by omega)
      norm_num; linarith
    · -- `1 ≤ r_q ≤ n - 2`: `q0` MUST be nonzero (since `∑ |W q0| = 2^(m1 + r_q) > 2^m1`)!
      have hq0_nz : ∃ a : Vec m1, q0 a = 1 := by
        by_contra hall; push Not at hall
        have hq0_all0 : ∀ a : Vec m1, q0 a = 0 := fun a => by
          rcases zmod2_cases (q0 a) with h | h
          · exact h
          · exact absurd h (hall a)
        have hW0_sum : (∑ y : Vec m1, |W q0 y|) = (2 : ℤ) ^ m1 := by
          have hW0 : ∀ y : Vec m1, W q0 y = if y = 0 then (2 : ℤ) ^ m1 else 0 := fun y => by
            simp only [W, walsh, hq0_all0, sgn_zero, one_mul]
            exact sum_sgn_dotProduct_right y
          simp_rw [hW0]
          rw [Finset.sum_eq_single (0 : Vec m1)]
          · simp [abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ m1)]
          · intro y _ hy; simp [hy]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hW0_sum] at hq0_L1
        have hlt : (2 : ℤ) ^ m1 < (2 : ℤ) ^ (m1 + r_q) :=
          pow_lt_pow_right₀ (by decide : 1 < (2 : ℤ)) (by omega)
        linarith
      exact caseB_linearQ_nonzero_R3_0_impossible (by omega) hrq_le f hbal h8 hbd
        e_lin he_Q hq0_quad hq0_nz hq1_L1
  subst hrq_eq
  -- Compute exact lower bound on `wt q0`: `2 * wt q0 = 2^(2n-1) - W q0 0 ≥ 2^(2n-1) - 2^n`!
  have hWq0_0 : |W q0 0| ≤ (2 : ℤ) ^ n := by
    have hW0_val : W q0 0 = (2 : ℤ) ^ (n - 1) * sgn (dotProduct α0 β0) *
        (if γ0 = 0 then (2 : ℤ) ^ (m1 - 2 * (n - 1)) else 0) := by
      simp only [W, walsh, zero_dotProduct, sgn_zero, mul_one]
      rw [← Equiv.sum_comp e0.toEquiv, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, LinearEquiv.coe_toEquiv]
      have hterm : ∀ x y z, sgn (q0 (e0 (x, y, z))) =
          sgn (dotProduct x y + dotProduct α0 x + dotProduct β0 y) * sgn (dotProduct γ0 z) := by
        intro x y z; rw [hnf0, sgn_add]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [sum_sgn_hyperbolic, sum_sgn_dotProduct_right]
    rw [hW0_val, abs_mul, abs_mul, abs_sgn, mul_one,
      abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ (n - 1))]
    split_ifs
    · rw [abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ (m1 - 2 * (n - 1))), ← pow_add]
      have : n - 1 + (m1 - 2 * (n - 1)) = n := by omega
      rw [this]
    · simp
  have hwt_q0_lb : (2 : ℤ) ^ (2 * n - 2) - (2 : ℤ) ^ (n - 1) ≤ (wt q0 : ℤ) := by
    have hw := W_zero_eq q0
    have hle : W q0 0 ≤ (2 : ℤ) ^ n := le_trans (le_abs_self _) hWq0_0
    have h2m1 : (2 : ℤ) ^ m1 = 2 * (2 : ℤ) ^ (2 * n - 2) := by rw [← pow_succ']; congr 1; omega
    have h2n : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    linarith
  -- Lower bound `D0 ≥ 2^(2n) + wt q0 * (32 * 2^n - 256)`!
  let D0 : ℤ := ∑ a : Vec m1, ((2 : ℤ) ^ (2 * n) - (W f (e_lin (a, 0))) ^ 2)
  let S : ℤ := ∑ a : Vec m1, ((2 : ℤ) ^ (2 * n) - (W f (e_lin (a, 1)) - 8 * sgn (q1 a)) ^ 2)
  have hD0_lb : (2 : ℤ) ^ (2 * n) + ((2 : ℤ) ^ (2 * n - 2) - (2 : ℤ) ^ (n - 1)) * (32 * (2 : ℤ) ^ n - 256) ≤ D0 := by
    have hbd_h1 : ∀ a : Vec m1, q0 a = 1 → |W f (e_lin (a, 0))| ≤ (2 : ℤ) ^ n - 16 := by
      intro a ha
      have hpt := (caseB_mod32_pointwise (by omega) f h8 hbd (e_lin (a, 0))).1 (he_Q a 0)
      have h32_2n : (32 : ℤ) ∣ (2 : ℤ) ^ n := by
        have : (2 : ℤ) ^ n = 32 * (2 : ℤ) ^ (n - 5) := by
          calc (2 : ℤ) ^ n = (2 : ℤ) ^ (5 + (n - 5)) := by rw [Nat.add_sub_of_le (by omega)]
            _ = 32 * (2 : ℤ) ^ (n - 5) := by rw [pow_add]; norm_num
        exact ⟨(2 : ℤ) ^ (n - 5), this⟩
      rcases hpt.1 with ⟨k, hk⟩
      rcases h32_2n with ⟨q, hq⟩
      have hk_odd : ¬ (2 : ℤ) ∣ k := by
        intro h2k
        have h0 : q0 a = 0 := by
          simp only [q0, R3_B, he_Q a 0, ZMod.val_zero, Nat.cast_zero, sub_zero, hk]
          have hdiv : (16 * k) / 8 / 2 = k := by omega
          rw [hdiv]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mpr h2k
        rw [h0] at ha; exact absurd ha (by decide)
      have hle := hpt.2
      rw [hk, hq, abs_le] at hle ⊢
      rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact absurd ⟨t, by omega⟩ hk_odd
      · omega
    have hterm_nn : ∀ a : Vec m1, 0 ≤ (2 : ℤ) ^ (2 * n) - (W f (e_lin (a, 0))) ^ 2 := by
      intro a
      have hle := ((caseB_mod32_pointwise (by omega) f h8 hbd (e_lin (a, 0))).1 (he_Q a 0)).2
      have h2n : (2 : ℤ) ^ (2 * n) = ((2 : ℤ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [h2n, ← sq_abs (W f (e_lin (a, 0)))]
      have := pow_le_pow_left₀ (abs_nonneg _) hle 2; linarith
    let T := Finset.univ.filter (fun a : Vec m1 => q0 a = 1)
    have h0not : (0 : Vec m1) ∉ T := by simp [T, hq0_zero]
    have hsub := Finset.sum_le_univ_sum_of_nonneg (s := insert 0 T) hterm_nn
    have hz : e_lin (0, 0) = 0 := map_zero e_lin
    rw [Finset.sum_insert h0not, hz, show W f 0 = 0 from hbal, zero_pow (by decide), sub_zero] at hsub
    have hT_lb : (wt q0 : ℤ) * (32 * (2 : ℤ) ^ n - 256) ≤
        ∑ a ∈ T, ((2 : ℤ) ^ (2 * n) - (W f (e_lin (a, 0))) ^ 2) := by
      calc (wt q0 : ℤ) * (32 * (2 : ℤ) ^ n - 256)
          = ∑ _a ∈ T, (32 * (2 : ℤ) ^ n - 256) := by rw [Finset.sum_const, nsmul_eq_mul, wt]
        _ ≤ ∑ a ∈ T, ((2 : ℤ) ^ (2 * n) - (W f (e_lin (a, 0))) ^ 2) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have h1 := hbd_h1 a (Finset.mem_filter.mp ha).2
            have h2n : (2 : ℤ) ^ (2 * n) = ((2 : ℤ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
            rw [h2n, ← sq_abs (W f (e_lin (a, 0)))]
            have hsq : |W f (e_lin (a, 0))| ^ 2 ≤ ((2 : ℤ) ^ n - 16) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h1 2
            have hexp : ((2 : ℤ) ^ n - 16) ^ 2 = ((2 : ℤ) ^ n) ^ 2 - 32 * (2 : ℤ) ^ n + 256 := by ring
            linarith
    have h2n_ge64 : (64 : ℤ) ≤ (2 : ℤ) ^ n := by
      calc (64 : ℤ) = (2 : ℤ) ^ 6 := by norm_num
        _ ≤ (2 : ℤ) ^ n := pow_le_pow_right₀ (by decide) hn
    have hmul : ((2 : ℤ) ^ (2 * n - 2) - (2 : ℤ) ^ (n - 1)) * (32 * (2 : ℤ) ^ n - 256) ≤
        (wt q0 : ℤ) * (32 * (2 : ℤ) ^ n - 256) :=
      mul_le_mul_of_nonneg_right hwt_q0_lb (by linarith)
    change (2 : ℤ) ^ (2 * n) + _ ≤ D0
    linarith
  -- Combine `hD0_lb` with `caseB_linearQ_exact_slack_bound` to get `S < 48 * 2^(2n)`!
  have hslack := caseB_linearQ_exact_slack_bound (by omega) f e_lin hq1_L1
  have hS_lt48 : S < 48 * (2 : ℤ) ^ (2 * n) := by
    have h4pow : 4 * (2 : ℤ) ^ (2 * n - 2) = (2 : ℤ) ^ (2 * n) := by
      have h4 : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
      rw [h4, ← pow_add]; congr 1; omega
    have h2n_eq : 2 * (2 : ℤ) ^ (n - 1) = (2 : ℤ) ^ n := by rw [← pow_succ']; congr 1; omega
    have h2n_sq : (2 : ℤ) ^ (2 * n) = (2 : ℤ) ^ n * (2 : ℤ) ^ n := by
      rw [← pow_add]; congr 1; omega
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * n) := by positivity
    have hposn : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
    nlinarith
  have hS_lt96 : S < 96 * (2 : ℤ) ^ (2 * n) := by
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * n) := by positivity
    linarith
  have hind := shifted_two_pow_and_zero_flat hn f h8 hbd e_lin he_Q hq1_quad hS_lt96
  exact ⟨h8, e_lin, e0, α0, β0, γ0, α, c, he_Q, hnf0, hq1_rel, hind.1, hind.2 hS_lt48⟩

/-! ### Part 3: Flagship Unrestricted Codimension-5 Degree Barrier (`deg(f) ≤ 2n - 5`, ALL `n ≥ 6`) -/

/-- Exact mod-4 weight of every 4-variable bent quadratic `c₁*c₂ + c₃*c₄ + affine` is `2 (mod 4)`. -/
private lemma bent4_weight_mod_four (k₁ k₂ k₃ k₄ c : ZMod 2) :
    (∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2, ∑ c₄ : ZMod 2,
      ((c₁ * c₂ + c₃ * c₄ + k₁ * c₁ + k₂ * c₂ + k₃ * c₃ + k₄ * c₄ + c).val : ℤ)) % 4 = 2 := by
  fin_cases k₁ <;> fin_cases k₂ <;> fin_cases k₃ <;> fin_cases k₄ <;> fin_cases c <;> decide

/-- **FLAGSHIP THEOREM (`balanced_deg_le_2n_sub5_nonlinearity_bound`, ALL `n ≥ 6`)**:
    For EVERY `n ≥ 6` (`2n ≥ 12`) and EVERY completely unrestricted balanced Boolean function
    `f : Vec (2*n) → ZMod 2` of algebraic degree at most `2*n - 5`,
    there exists `ω : Vec (2*n)` such that `|W f ω| ≥ 2^n + 12`
    (equivalently, `NL(f) ≤ 2^(2n-1) - 2^(n-1) - 6`, improving Paper 10's `deg ≤ n - 1`
    from slope `1` to slope `2` and reaching `deg ≤ 7` at `2n = 12`!). -/
theorem balanced_deg_le_2n_sub5_nonlinearity_bound {n : ℕ} (hn : 6 ≤ n)
    (f : Vec (2 * n) → ZMod 2) (hbal : IsBalanced f)
    (hdeg : AlgDegLe (2 * n - 5) f) :
    ∃ ω : Vec (2 * n), (2 : ℤ) ^ n + 12 ≤ |W f ω| := by
  by_contra hno
  push Not at hno
  have h8 : ∀ ω : Vec (2 * n), (8 : ℤ) ∣ W f ω :=
    deg_le_sub2_caseB (by omega) f hbal (algDegLe_mono (by omega) hdeg)
  have h8_2n : (8 : ℤ) ∣ (2 : ℤ) ^ n := by
    have : (2 : ℤ) ^ n = 8 * (2 : ℤ) ^ (n - 3) := by
      calc (2 : ℤ) ^ n = (2 : ℤ) ^ (3 + (n - 3)) := by rw [Nat.add_sub_of_le (by omega)]
        _ = 8 * (2 : ℤ) ^ (n - 3) := by rw [pow_add]; norm_num
    exact ⟨(2 : ℤ) ^ (n - 3), this⟩
  have hbd : ∀ ω : Vec (2 * n), |W f ω| ≤ (2 : ℤ) ^ n + 8 := by
    intro ω
    have hlt := hno ω
    rcases h8 ω with ⟨k, hk⟩
    rcases h8_2n with ⟨q, hq⟩
    rw [hk, hq, abs_mul, show |(8 : ℤ)| = 8 by decide] at hlt ⊢
    omega
  -- Apply `deg_le_sub4_forces_max_rank_and_plateaued`!
  rcases deg_le_sub4_forces_max_rank_and_plateaued hn f hbal
      (algDegLe_mono (by omega) hdeg) hbd with
    ⟨_, e_lin, e0, α0, β0, γ0, α, c, _, hnf0, hq1_rel, h2n_G, _⟩
  let q1 : Vec (2 * n - 1) → ZMod 2 := fun a => R3_B f (e_lin (a, 1))
  -- Since `n ≥ 6`, `64 = 2^6 ∣ 2^n ∣ G a`, so `64 ∣ (W f (e_lin (a, 1)) - 8 * sgn (q1 a))`!
  have h64_G : ∀ a : Vec (2 * n - 1), (64 : ℤ) ∣ (W f (e_lin (a, 1)) - 8 * sgn (q1 a)) := by
    intro a
    have hpow : (64 : ℤ) ∣ (2 : ℤ) ^ n := by
      have : (64 : ℤ) = (2 : ℤ) ^ 6 := by norm_num
      rw [this]; exact pow_dvd_pow 2 hn
    exact dvd_trans hpow (h2n_G a)
  -- Pick 2 hyperbolic pairs (`4` directions in `Vec (2*n - 1)`) since `n - 1 ≥ 5 ≥ 2`!
  let i0 : Fin (n - 1) := ⟨0, by omega⟩
  let i1 : Fin (n - 1) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let u₁ : Vec (2 * n - 1) := e0 (Pi.single i0 1, 0, 0)
  let u₂ : Vec (2 * n - 1) := e0 (0, Pi.single i0 1, 0)
  let u₃ : Vec (2 * n - 1) := e0 (Pi.single i1 1, 0, 0)
  let u₄ : Vec (2 * n - 1) := e0 (0, Pi.single i1 1, 0)
  -- Evaluate `q1` on the 4-flat `c₁•u₁ + c₂•u₂ + c₃•u₃ + c₄•u₄`:
  let k₁ : ZMod 2 := α0 i0 + dotProduct u₁ α
  let k₂ : ZMod 2 := β0 i0 + dotProduct u₂ α
  let k₃ : ZMod 2 := α0 i1 + dotProduct u₃ α
  let k₄ : ZMod 2 := β0 i1 + dotProduct u₄ α
  have hq1_eval : ∀ c₁ c₂ c₃ c₄ : ZMod 2,
      q1 (c₁ • u₁ + c₂ • u₂ + c₃ • u₃ + c₄ • u₄) =
      c₁ * c₂ + c₃ * c₄ + k₁ * c₁ + k₂ * c₂ + k₃ * c₃ + k₄ * c₄ + c := by
    intro c₁ c₂ c₃ c₄
    have hcomb : c₁ • u₁ + c₂ • u₂ + c₃ • u₃ + c₄ • u₄ =
        e0 (c₁ • Pi.single i0 1 + c₃ • Pi.single i1 1,
            c₂ • Pi.single i0 1 + c₄ • Pi.single i1 1, 0) := by
      simp only [u₁, u₂, u₃, u₄, ← map_smul, ← map_add, Prod.smul_mk, smul_zero,
        Prod.mk_add_mk, add_zero, zero_add]
    have hq0_val : R3_B f (e_lin (c₁ • u₁ + c₂ • u₂ + c₃ • u₃ + c₄ • u₄, 0)) =
        c₁ * c₂ + c₃ * c₄ + α0 i0 * c₁ + β0 i0 * c₂ + α0 i1 * c₃ + β0 i1 * c₄ := by
      rw [hcomb, hnf0]
      have hxy : dotProduct (c₁ • Pi.single i0 (1 : ZMod 2) + c₃ • Pi.single i1 1)
          (c₂ • Pi.single i0 1 + c₄ • Pi.single i1 1) = c₁ * c₂ + c₃ * c₄ := by
        simp [dotProduct_add, dotProduct_smul, hi01, hi01.symm]; ring
      have hαx : dotProduct α0 (c₁ • Pi.single i0 (1 : ZMod 2) + c₃ • Pi.single i1 1) =
          α0 i0 * c₁ + α0 i1 * c₃ := by
        simp [dotProduct_add, dotProduct_smul, dotProduct_single]; ring
      have hβy : dotProduct β0 (c₂ • Pi.single i0 (1 : ZMod 2) + c₄ • Pi.single i1 1) =
          β0 i0 * c₂ + β0 i1 * c₄ := by
        simp [dotProduct_add, dotProduct_smul, dotProduct_single]; ring
      rw [hxy, hαx, hβy, dotProduct_zero, add_zero]; ring
    have hα_val : dotProduct (c₁ • u₁ + c₂ • u₂ + c₃ • u₃ + c₄ • u₄) α =
        dotProduct u₁ α * c₁ + dotProduct u₂ α * c₂ + dotProduct u₃ α * c₃ + dotProduct u₄ α * c₄ := by
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    change R3_B f (e_lin (c₁ • u₁ + c₂ • u₂ + c₃ • u₃ + c₄ • u₄, 1)) = _
    rw [hq1_rel, hq0_val, hα_val]
    simp only [k₁, k₂, k₃, k₄]; ring
  -- Lift to `Vec (2*n)` and apply `deg_le_sub5_four_flat_mod64`!
  let a₀ : Vec (2 * n) := e_lin (0, 1)
  let v₁ : Vec (2 * n) := e_lin (u₁, 0)
  let v₂ : Vec (2 * n) := e_lin (u₂, 0)
  let v₃ : Vec (2 * n) := e_lin (u₃, 0)
  let v₄ : Vec (2 * n) := e_lin (u₄, 0)
  have h64_W := deg_le_sub5_four_flat_mod64 (by omega) f hdeg a₀ v₁ v₂ v₃ v₄
  have harg : ∀ c₁ c₂ c₃ c₄ : ZMod 2,
      a₀ + c₁ • v₁ + c₂ • v₂ + c₃ • v₃ + c₄ • v₄ =
      e_lin (c₁ • u₁ + c₂ • u₂ + c₃ • u₃ + c₄ • u₄, 1) := by
    intro c₁ c₂ c₃ c₄
    simp only [a₀, v₁, v₂, v₃, v₄, ← map_smul, ← map_add, Prod.smul_mk, smul_zero,
      Prod.mk_add_mk, zero_add, add_zero]
  simp_rw [harg] at h64_W
  -- Subtract `64 ∣ ∑ G(...)` to get `64 ∣ ∑ 8 * sgn (q1 (...))`!
  have h64_Gsum : (64 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2, ∑ c₄ : ZMod 2,
      (W f (e_lin (c₁ • u₁ + c₂ • u₂ + c₃ • u₃ + c₄ • u₄, 1)) -
        8 * sgn (q1 (c₁ • u₁ + c₂ • u₂ + c₃ • u₃ + c₄ • u₄))) :=
    Finset.dvd_sum fun _ _ => Finset.dvd_sum fun _ _ => Finset.dvd_sum fun _ _ =>
      Finset.dvd_sum fun _ _ => h64_G _
  have h64_8sgn : (64 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2, ∑ c₄ : ZMod 2,
      8 * sgn (q1 (c₁ • u₁ + c₂ • u₂ + c₃ • u₃ + c₄ • u₄)) := by
    have hdiff := dvd_sub h64_W h64_Gsum
    have hrew :
        (∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2, ∑ c₄ : ZMod 2,
          W f (e_lin (c₁ • u₁ + c₂ • u₂ + c₃ • u₃ + c₄ • u₄, 1))) -
        (∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2, ∑ c₄ : ZMod 2,
          (W f (e_lin (c₁ • u₁ + c₂ • u₂ + c₃ • u₃ + c₄ • u₄, 1)) -
            8 * sgn (q1 (c₁ • u₁ + c₂ • u₂ + c₃ • u₃ + c₄ • u₄)))) =
        ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2, ∑ c₄ : ZMod 2,
          8 * sgn (q1 (c₁ • u₁ + c₂ • u₂ + c₃ • u₃ + c₄ • u₄)) := by
      simp_rw [← Finset.sum_sub_distrib, sub_sub_cancel]
    rwa [hrew] at hdiff
  -- Evaluate `∑ 8 * sgn (q1 (...)) = 128 - 16 * S_bent`, where `S_bent % 4 = 2`!
  have hsgn_eq : ∀ b : ZMod 2, 8 * sgn b = 8 - 16 * (b.val : ℤ) := fun b => by
    rcases zmod2_cases b with rfl | rfl <;> decide
  simp_rw [hq1_eval, hsgn_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, ← Finset.mul_sum] at h64_8sgn
  set S_bent : ℤ := ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2, ∑ c₄ : ZMod 2,
    ((c₁ * c₂ + c₃ * c₄ + k₁ * c₁ + k₂ * c₂ + k₃ * c₃ + k₄ * c₄ + c).val : ℤ)
  have hmod4 : S_bent % 4 = 2 := bent4_weight_mod_four k₁ k₂ k₃ k₄ c
  rcases h64_8sgn with ⟨t, ht⟩
  norm_num at ht
  omega

/-- **FLAGSHIP COROLLARY (`balanced_12var_deg7_dobbertin`)**:
    For EVERY completely unrestricted balanced 12-variable Boolean function
    `f : Vec 12 → ZMod 2` of algebraic degree at most `7` (`AlgDegLe 7 f`),
    there exist `ω : Vec 12` and `c : ZMod 2` such that
    `distH f (fun x => dotProduct ω x + c) ≤ 2010`!
    (Proves Dobbertin's 12-variable Conjecture unconditionally for ALL `deg(f) ≤ 7`!) -/
theorem balanced_12var_deg7_dobbertin (f : Vec 12 → ZMod 2)
    (hbal : IsBalanced f) (hdeg : AlgDegLe 7 f) :
    ∃ (ω : Vec 12) (c : ZMod 2), distH f (fun x => dotProduct ω x + c) ≤ 2010 := by
  rcases balanced_deg_le_2n_sub5_nonlinearity_bound (n := 6) (by decide) f hbal
      (by simpa using hdeg) with ⟨ω, hω⟩
  norm_num at hω
  have hW_dist : W f ω = 4096 - 2 * (distH f (fun x => dotProduct ω x) : ℤ) := by
    have hpt : ∀ x : Vec 12,
        sgn (f x) * sgn (dotProduct ω x) = 1 - 2 * (if f x ≠ dotProduct ω x then (1 : ℤ) else 0) := by
      intro x
      rcases zmod2_cases (f x) with h1 | h1 <;> rcases zmod2_cases (dotProduct ω x) with h2 | h2 <;>
        rw [h1, h2] <;> decide
    simp only [W, walsh]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole]
    norm_num [distH]
  have hcomp : distH f (fun x => dotProduct ω x + 1) + distH f (fun x => dotProduct ω x) = 4096 := by
    simp only [distH]
    have hdisj : Disjoint
        (Finset.univ.filter (fun x : Vec 12 => f x ≠ dotProduct ω x + 1))
        (Finset.univ.filter (fun x : Vec 12 => f x ≠ dotProduct ω x)) := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      rcases zmod2_cases (f x) with hf | hf <;> rcases zmod2_cases (dotProduct ω x) with hd | hd <;>
        simp_all [show (1 : ZMod 2) + 1 = 0 by decide]
    have hunion :
        (Finset.univ.filter (fun x : Vec 12 => f x ≠ dotProduct ω x + 1)) ∪
        (Finset.univ.filter (fun x : Vec 12 => f x ≠ dotProduct ω x)) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases zmod2_cases (f x) with hf | hf <;> rcases zmod2_cases (dotProduct ω x) with hd | hd <;>
        simp [hf, hd]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_vec]
    norm_num
  rcases abs_cases (W f ω) with ⟨hpos, _⟩ | ⟨hneg, _⟩
  · refine ⟨ω, 0, ?_⟩
    simp only [add_zero]; omega
  · refine ⟨ω, 1, ?_⟩
    omega

/-! ### Part 4: Case B Linear-`Q` `r_q = 3` Rigidity at `2n = 12` (Zero Degree Assumption!) -/

/-- **Theorem 4 (`caseB_linearQ_r3_12var_rigidity`)**:
    At `2n = 12`, for EVERY unrestricted balanced `f : Vec 12 → ZMod 2` in Case B (`8 ∣ W f`,
    `|W f| ≤ 72`) with linear `Q_B f (e_lin (a, c)) = c` and quadratic `q1(a) = R3_B f (e_lin (a, 1))`
    of half-rank `r_q = 3` (`∑ |W q1| ≤ 2^(11 + 3)`):
    1. `∀ a, 64 ∣ W f (e_lin (a, 0))` (purely plateaued on `Q = 0`),
    2. `wt Z0 = 64 ∨ wt Z0 = 96` (where `Z0 a := if W f (e_lin (a, 0)) = 0 then 1 else 0`,
       corresponding to `k ∈ {32, 48}`; and `wt Z0 = 64 → IsAffineFlat 6 Z0`),
    3. `∀ a, 64 ∣ (W f (e_lin (a, 1)) - 8 * sgn (q1 a))` (purely shifted-plateaued on `Q = 1`),
    4. `Z1 ≡ 0 ∨ (wt Z1 = 32 ∧ IsAffineFlat 5 Z1)`, AND
    5. if `wt Z0 = 96` then `∀ a, Z1 a = 0` (`S = 0`)! -/
theorem caseB_linearQ_r3_12var_rigidity
    (f : Vec 12 → ZMod 2) (hbal : IsBalanced f)
    (h8 : ∀ ω : Vec 12, (8 : ℤ) ∣ W f ω)
    (hbd : ∀ ω : Vec 12, |W f ω| ≤ 72)
    (e_lin : (Vec 11 × ZMod 2) ≃ₗ[ZMod 2] Vec 12)
    (he_Q : ∀ a c, Q_B f (e_lin (a, c)) = c)
    (hq1_quad : IsQuadratic (fun a => R3_B f (e_lin (a, 1))))
    (hR3_L1 : (∑ y : Vec 11, |W (fun a => R3_B f (e_lin (a, 1))) y|) ≤ (2 : ℤ) ^ (11 + 3)) :
    let q1 : Vec 11 → ZMod 2 := fun a => R3_B f (e_lin (a, 1))
    let Z0 : Vec 11 → ZMod 2 := fun a => if W f (e_lin (a, 0)) = 0 then 1 else 0
    let Z1 : Vec 11 → ZMod 2 := fun a => if W f (e_lin (a, 1)) - 8 * sgn (q1 a) = 0 then 1 else 0
    (∀ a : Vec 11, (64 : ℤ) ∣ W f (e_lin (a, 0))) ∧
    ((wt Z0 = 64 ∧ IsAffineFlat 6 Z0) ∨ wt Z0 = 96) ∧
    (∀ a : Vec 11, (64 : ℤ) ∣ (W f (e_lin (a, 1)) - 8 * sgn (q1 a))) ∧
    ((∀ a, Z1 a = 0) ∨ (wt Z1 = 32 ∧ IsAffineFlat 5 Z1)) ∧
    (wt Z0 = 96 → ∀ a, Z1 a = 0) := by
  let q1 : Vec 11 → ZMod 2 := fun a => R3_B f (e_lin (a, 1))
  let G : Vec 11 → ℤ := fun a => W f (e_lin (a, 1)) - 8 * sgn (q1 a)
  let Z0 : Vec 11 → ZMod 2 := fun a => if W f (e_lin (a, 0)) = 0 then 1 else 0
  let Z1 : Vec 11 → ZMod 2 := fun a => if G a = 0 then 1 else 0
  -- Step 1: `∀ a, 64 ∣ W f (e_lin (a, 0))` by Paper 10 Theorem 4b non-plateaued elimination!
  have hplat0 : ∀ a : Vec 11, (64 : ℤ) ∣ W f (e_lin (a, 0)) := by
    by_contra hnonplat
    exact caseB_linearQ_nonplateaued_r3_12var_impossible (n := 6) (r_q := 3) (by decide)
      f hbal h8 (by simpa using hbd) e_lin he_Q hR3_L1 (by simpa using hnonplat) (by norm_num)
  -- Step 2: Build ternary `u : Vec 11 → {-1, 0, +1}` with `W f (e_lin (a, 0)) = 2 * walsh u a`!
  let adj : Vec 12 →ₗ[ZMod 2] (Vec 11 × ZMod 2) :=
    { toFun := fun x => (fun i => dotProduct (e_lin (Pi.single i 1, 0)) x, dotProduct (e_lin (0, 1)) x)
      map_add' := fun x₁ x₂ => by ext i <;> simp [dotProduct_add]
      map_smul' := fun c x => by ext i <;> simp [dotProduct_smul] }
  have hadj_dot : ∀ (a : Vec 11) (c : ZMod 2) (x : Vec 12),
      dotProduct (e_lin (a, c)) x = dotProduct a (adj x).1 + c * (adj x).2 := by
    intro a c x
    have hsplit : (a, c) = (a, 0) + (0, c) := by ext <;> simp
    have h1 : dotProduct (e_lin (a, 0)) x = dotProduct a (adj x).1 := by
      have ha : (a, (0 : ZMod 2)) = ∑ i : Fin 11, a i • (Pi.single i (1 : ZMod 2), (0 : ZMod 2)) := by
        ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [ha, map_sum, sum_dotProduct]; simp_rw [map_smul, smul_dotProduct, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
    have h2 : dotProduct (e_lin (0, c)) x = c * (adj x).2 := by
      have hc : ((0 : Vec 11), c) = c • ((0 : Vec 11), (1 : ZMod 2)) := by ext <;> simp
      rw [hc, map_smul, smul_dotProduct, smul_eq_mul]; rfl
    rw [hsplit, map_add, add_dotProduct, h1, h2]
  have hadj_bij : Function.Bijective adj := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx; ext i
      have hdot : dotProduct (Pi.single i 1) x = 0 := by
        rcases e_lin.surjective (Pi.single i 1) with ⟨⟨a, c⟩, hac⟩
        rw [← hac, hadj_dot, hx]; simp
      simpa [single_dotProduct] using hdot
    · simp [Fintype.card_prod, ZMod.card]
  let eAdj : Vec 12 ≃ (Vec 11 × ZMod 2) := Equiv.ofBijective adj hadj_bij
  let u : Vec 11 → ℤ := fun y => (sgn (f (eAdj.symm (y, 0))) + sgn (f (eAdj.symm (y, 1)))) / 2
  have hu_vals : ∀ y : Vec 11, u y = -1 ∨ u y = 0 ∨ u y = 1 := fun y => by
    simp only [u]
    rcases zmod2_cases (f (eAdj.symm (y, 0))) with h0 | h0 <;>
    rcases zmod2_cases (f (eAdj.symm (y, 1))) with h1 | h1 <;> simp [h0, h1, sgn]
  have hW0_eq : ∀ a : Vec 11, W f (e_lin (a, 0)) = 2 * walsh u a := by
    intro a
    simp only [W, walsh, Finset.mul_sum]
    rw [← Equiv.sum_comp eAdj.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sum_zmod2]
    have ha0 : adj (eAdj.symm (y, 0)) = (y, 0) := eAdj.apply_symm_apply (y, 0)
    have ha1 : adj (eAdj.symm (y, 1)) = (y, 1) := eAdj.apply_symm_apply (y, 1)
    rw [hadj_dot, hadj_dot, ha0, ha1]
    simp only [zero_mul, add_zero, u]
    rcases zmod2_cases (f (eAdj.symm (y, 0))) with h0 | h0 <;>
    rcases zmod2_cases (f (eAdj.symm (y, 1))) with h1 | h1 <;>
      simp only [h0, h1, sgn_zero, sgn_one] <;> ring
  have hu0 : walsh u 0 = 0 := by
    have hz : e_lin (0, 0) = 0 := map_zero e_lin
    have h0 := hW0_eq 0; rw [hz, show W f 0 = 0 from hbal] at h0; linarith
  have hubd : ∀ a : Vec 11, |walsh u a| ≤ 32 := by
    intro a
    have hle := ((caseB_mod32_pointwise (n := 6) (by decide) f h8 (by simpa using hbd) (e_lin (a, 0))).1 (he_Q a 0)).2
    rw [hW0_eq a, abs_mul, show |(2 : ℤ)| = 2 by decide] at hle
    norm_num at hle; linarith
  -- Compute `D0 = 4096 * wt Z0` AND `wt Z0 = 2 * k`!
  let D0 : ℤ := ∑ a : Vec 11, ((2 : ℤ) ^ 12 - (W f (e_lin (a, 0))) ^ 2)
  let S : ℤ := ∑ a : Vec 11, ((2 : ℤ) ^ 12 - (G a) ^ 2)
  have hD0_eq : D0 = 4096 * (wt Z0 : ℤ) := by
    have hpt : ∀ a : Vec 11, (2 : ℤ) ^ 12 - (W f (e_lin (a, 0))) ^ 2 =
        if Z0 a = 1 then 4096 else 0 := by
      intro a
      rcases hplat0 a with ⟨q, hq⟩
      have hle := ((caseB_mod32_pointwise (n := 6) (by decide) f h8 (by simpa using hbd) (e_lin (a, 0))).1 (he_Q a 0)).2
      rw [hq, abs_mul, show |(64 : ℤ)| = 64 by decide] at hle
      norm_num at hle
      have hq_cases : q = -1 ∨ q = 0 ∨ q = 1 := by rw [abs_le] at hle; omega
      rcases hq_cases with rfl | rfl | rfl <;> simp [Z0, hq]
    simp only [D0]; simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, wt]
  have hS_nn : 0 ≤ S := by
    refine Finset.sum_nonneg fun a _ => ?_
    have hpt := (caseB_mod32_pointwise (n := 6) (by decide) f h8 (by simpa using hbd) (e_lin (a, 1))).2 (he_Q a 1)
    have hsM6 : sM 6 = 1 := by decide
    simp only [hsM6, mul_one] at hpt
    change |G a| ≤ (2 : ℤ) ^ 6 at hpt
    rw [show (2 : ℤ) ^ 12 = ((2 : ℤ) ^ 6) ^ 2 by norm_num, ← sq_abs (G a)]
    have := pow_le_pow_left₀ (abs_nonneg _) hpt 2; linarith
  have hslack := caseB_linearQ_exact_slack_bound (n := 6) (r_q := 3) (by decide) f e_lin hR3_L1
  -- Apply `ternary_deficit_gap` to `u`!
  have hgap := ternary_deficit_gap (n := 6) (by decide) u hu_vals hu0 (by simpa using hubd)
  -- Relate `wt Z0 = 2 * k`!
  have hwtZ0_2k : (wt Z0 : ℤ) = 2 * ((2 : ℤ) ^ 10 - ((Finset.univ.filter (fun x : Vec 11 => u x ≠ 0)).card : ℤ)) := by
    have hsq_u : (∑ x : Vec 11, (u x) ^ 2) = ((Finset.univ.filter (fun x : Vec 11 => u x ≠ 0)).card : ℤ) := by
      have hpt : ∀ x : Vec 11, (u x) ^ 2 = if u x ≠ 0 then (1 : ℤ) else 0 := fun x => by
        rcases hu_vals x with h | h | h <;> rw [h] <;> decide
      simp_rw [hpt, Finset.sum_boole]
    have hD0_pars : D0 = 8192 * ((2 : ℤ) ^ 10 - ((Finset.univ.filter (fun x : Vec 11 => u x ≠ 0)).card : ℤ)) := by
      have h4 : ∑ a : Vec 11, (W f (e_lin (a, 0))) ^ 2 = 4 * ∑ a : Vec 11, (walsh u a) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [hW0_eq a]; ring
      simp only [D0]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, h4, parseval, hsq_u]
      norm_num; ring
    linarith
  have hZ0_eq_u : Z0 = fun a => if walsh u a = 0 then (1 : ZMod 2) else 0 := by
    ext a; simp only [Z0, hW0_eq a]
    split_ifs with h1 h2
    · rfl
    · exfalso; exact h2 (by linarith)
    · exfalso; exact h1 (by linarith)
    · rfl
  have hZ0_cases : (wt Z0 = 64 ∧ IsAffineFlat 6 Z0) ∨ wt Z0 = 96 := by
    have hslack' : D0 + 32 * (2 : ℤ) ^ 12 + S ≤ 16 * (2 : ℤ) ^ 3 * (2 : ℤ) ^ 12 := hslack
    rw [hD0_eq] at hslack'
    have hgap' :
        ((2 : ℤ) ^ 10 - ((Finset.univ.filter (fun x : Vec 11 => u x ≠ 0)).card : ℤ) = 32 ∧
          (∀ a : Vec 11, (32 : ℤ) ∣ walsh u a) ∧
          IsAffineFlat 6 (fun a => if walsh u a = 0 then (1 : ZMod 2) else 0)) ∨
        48 ≤ (2 : ℤ) ^ 10 - ((Finset.univ.filter (fun x : Vec 11 => u x ≠ 0)).card : ℤ) := by
      simpa using hgap
    rcases hgap' with ⟨hk32, _, hflat⟩ | hk48
    · left
      refine ⟨by omega, ?_⟩
      rwa [hZ0_eq_u]
    · right; omega
  have hS_lt48 : S < 48 * (2 : ℤ) ^ 12 := by
    have hslack' : D0 + 32 * (2 : ℤ) ^ 12 + S ≤ 16 * (2 : ℤ) ^ 3 * (2 : ℤ) ^ 12 := hslack
    rw [hD0_eq] at hslack'
    rcases hZ0_cases with ⟨h64, _⟩ | h96 <;> omega
  have hS_lt96 : S < 96 * (2 : ℤ) ^ 12 := by linarith
  have hind := shifted_two_pow_and_zero_flat (n := 6) (by decide) f h8 (by simpa using hbd)
    e_lin he_Q hq1_quad hS_lt96
  have h64_G : ∀ a : Vec 11, (64 : ℤ) ∣ G a := by simpa using hind.1
  have hZ1_cases := hind.2 hS_lt48
  refine ⟨hplat0, hZ0_cases, h64_G, hZ1_cases, fun h96 => ?_⟩
  -- If `wt Z0 = 96`, then `S = 0`, so `∀ a, G a ≠ 0`, hence `∀ a, Z1 a = 0`!
  have hS0 : S = 0 := by
    have hslack' : D0 + 32 * (2 : ℤ) ^ 12 + S ≤ 16 * (2 : ℤ) ^ 3 * (2 : ℤ) ^ 12 := hslack
    rw [hD0_eq] at hslack'
    have h96' : wt Z0 = 96 := h96
    omega
  intro a
  have hterm0 : (2 : ℤ) ^ 12 - (G a) ^ 2 = 0 := by
    have hnn : ∀ b ∈ (Finset.univ : Finset (Vec 11)), 0 ≤ (2 : ℤ) ^ 12 - (G b) ^ 2 := fun b _ => by
      have hpt := (caseB_mod32_pointwise (n := 6) (by decide) f h8 (by simpa using hbd) (e_lin (b, 1))).2 (he_Q b 1)
      have hsM6 : sM 6 = 1 := by decide
      simp only [hsM6, mul_one] at hpt
      change |G b| ≤ (2 : ℤ) ^ 6 at hpt
      rw [show (2 : ℤ) ^ 12 = ((2 : ℤ) ^ 6) ^ 2 by norm_num, ← sq_abs (G b)]
      have := pow_le_pow_left₀ (abs_nonneg _) hpt 2; linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hS0 a (Finset.mem_univ a)
  have hGne : G a ≠ 0 := by intro h0; rw [h0] at hterm0; norm_num at hterm0
  change (if G a = 0 then (1 : ZMod 2) else 0) = 0
  simp [hGne]

/-! ### Part 5: General Case B Affine-`R3` Elimination for Arbitrary Half-Rank `r ≥ 1` -/

/-- Helper: given any nonzero `v : Vec k`, build an injective linear embedding
    `ι : Vec (k - 1) →ₗ[ZMod 2] Vec k` into `ker (dotProduct v)`. -/
private lemma exists_ker_dot_embedding {k : ℕ} (hk : 1 ≤ k) (v : Vec k) (hv : v ≠ 0) :
    ∃ ι : Vec (k - 1) →ₗ[ZMod 2] Vec k,
      Function.Injective ι ∧ ∀ u : Vec (k - 1), dotProduct v (ι u) = 0 := by
  classical
  let φ : Vec k →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => dotProduct v x
      map_add' := fun x y => dotProduct_add v x y
      map_smul' := fun c x => by simp [dotProduct_smul] }
  have hsurj : LinearMap.range φ = ⊤ := by
    have hex : ∃ i : Fin k, v i = 1 := by
      by_contra hall; push Not at hall; apply hv; ext i
      rcases zmod2_cases (v i) with h | h
      · exact h
      · exact absurd h (hall i)
    rcases hex with ⟨i₀, hi₀⟩
    rw [Submodule.eq_top_iff']
    intro c
    exact ⟨c • Pi.single i₀ 1, by simp [φ, dotProduct_single, hi₀]⟩
  have hfin_ker : Module.finrank (ZMod 2) (LinearMap.ker φ) = k - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top] at hrn
    have hdom : Module.finrank (ZMod 2) (Vec k) = k := by simp [Vec]
    have hcod : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self (ZMod 2)
    omega
  let b := Module.finBasis (ZMod 2) (LinearMap.ker φ)
  let eCast : Vec (k - 1) ≃ₗ[ZMod 2] Vec (Module.finrank (ZMod 2) (LinearMap.ker φ)) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hfin_ker)
  let ι : Vec (k - 1) →ₗ[ZMod 2] Vec k :=
    (LinearMap.ker φ).subtype.comp (b.equivFun.symm.toLinearMap.comp eCast.toLinearMap)
  refine ⟨ι, Subtype.val_injective.comp (b.equivFun.symm.injective.comp eCast.injective), fun u => ?_⟩
  exact (b.equivFun.symm (eCast u)).2

/-- **Theorem 5 (`caseB_affineR3_general_r_impossible`)**:
    For EVERY `n ≥ 5`, EVERY half-rank `r ≥ 1` with `r + 1 ≤ n`, and EVERY balanced
    `f : Vec (2*n) → ZMod 2` in Case B (`8 ∣ W f`, `|W f| ≤ 2^n + 8`) whose mod-32 bit
    `R3_B f` agrees with an affine function on `Q_B f = 1`:
    if `8 * 2^(2*r) < 2^n + 24 * 2^r` (which holds for ALL `n ≥ 2*r + 3`, and also
    for `r = 1 (n ≥ 5)` and `r = 2 (n ≥ 6)`), then ALL THREE types (`0+`, `0-`, `1`)
    are IMPOSSIBLE! -/
theorem caseB_affineR3_general_r_impossible {n r : ℕ} (hn : 5 ≤ n) (hr1 : 1 ≤ r)
    (hrn : r + 1 ≤ n)
    (f : Vec (2 * n) → ZMod 2) (hbal : IsBalanced f)
    (h8 : ∀ ω, (8 : ℤ) ∣ W f ω) (hbd : ∀ ω, |W f ω| ≤ (2 : ℤ) ^ n + 8)
    (α : Vec (2 * n)) (c : ZMod 2)
    (hR3_aff : ∀ ω, Q_B f ω = 1 → R3_B f ω = dotProduct α ω + c)
    (e0 : (Vec r × Vec r × Vec (2 * n - 2 * r)) ≃ₗ[ZMod 2] Vec (2 * n))
    (αQ βQ : Vec r) (γQ : Vec (2 * n - 2 * r))
    (hQ_eq : ∀ x y z, Q_B f (e0 (x, y, z)) =
      dotProduct x y + dotProduct αQ x + dotProduct βQ y + dotProduct γQ z)
    (hbound : 8 * (2 : ℤ) ^ (2 * r) < (2 : ℤ) ^ n + 24 * (2 : ℤ) ^ r) : False := by
  let Q := Q_B f
  have hQ_l1 : (∑ x : Vec (2 * n), |W Q x|) = (2 : ℤ) ^ (2 * n + r) := by
    have hq' : ∀ x y z, Q (e0 (x, y, z)) =
        dotProduct x y + dotProduct αQ x + dotProduct βQ y + dotProduct γQ z + 0 := fun x y z => by
      rw [add_zero]; exact hQ_eq x y z
    exact quadratic_l1_of_normal_form (by omega) Q e0 αQ βQ γQ 0 hq'
  have hWQ0 : W Q 0 = (2 : ℤ) ^ r * sgn (dotProduct αQ βQ) *
      (if γQ = 0 then (2 : ℤ) ^ (2 * n - 2 * r) else 0) := by
    simp only [W, walsh, zero_dotProduct, sgn_zero, mul_one]
    rw [← Equiv.sum_comp e0.toEquiv, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, LinearEquiv.coe_toEquiv]
    have hterm : ∀ x y z, sgn (Q (e0 (x, y, z))) =
        sgn (dotProduct x y + dotProduct αQ x + dotProduct βQ y) * sgn (dotProduct γQ z) := by
      intro x y z; simp only [Q, hQ_eq, sgn_add]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_sgn_hyperbolic, sum_sgn_dotProduct_right]
  let D0 := ∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q ω = 0),
      ((2 : ℤ) ^ (2 * n) - (W f ω) ^ 2)
  have hth3 := caseB_mod32_phase_correlation (by omega) f h8 hbd
  -- Master inequality `D0 + 64 * wt Q ≤ 8 * 2^(2n) * (1 + 2^r)`:
  have hMaster : D0 + 64 * (wt Q : ℤ) ≤ 8 * (2 : ℤ) ^ (2 * n) * (1 + (2 : ℤ) ^ r) := by
    have hcorr_ub :
        2 * (∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q ω = 1),
          W f ω * sM n * sgn (R3_B f ω)) ≤ (2 : ℤ) ^ (2 * n) * (1 + (2 : ℤ) ^ r) := by
      have hind : ∀ ω : Vec (2 * n),
          2 * (if Q ω = 1 then W f ω * sgn (dotProduct α ω + c) else 0) =
          sgn c * ((1 - sgn (Q ω)) * (W f ω * sgn (dotProduct α ω))) := by
        intro ω; rcases zmod2_cases (Q ω) with h | h
        · simp [h, sgn_zero]
        · simp [h, sgn_one, sgn_add]; ring
      have hsum_id :
          2 * (∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q ω = 1),
            W f ω * sgn (dotProduct α ω + c)) =
          sgn c * (walsh (W f) α - ∑ ω : Vec (2 * n), W f ω * sgn (Q ω + dotProduct α ω)) := by
        rw [Finset.sum_filter, Finset.mul_sum]
        simp_rw [hind, ← Finset.mul_sum]
        congr 1
        have hterm : ∀ ω : Vec (2 * n),
            (1 - sgn (Q ω)) * (W f ω * sgn (dotProduct α ω)) =
            W f ω * sgn (dotProduct α ω) - W f ω * sgn (Q ω + dotProduct α ω) := fun ω => by
          rw [sgn_add]; ring
        simp_rw [hterm, Finset.sum_sub_distrib]; rfl
      have hinner_Q :
          ∑ ω : Vec (2 * n), W f ω * sgn (Q ω + dotProduct α ω) =
          ∑ x : Vec (2 * n), sgn (f x) * W Q (x + α) := by
        have h1 : ∑ ω : Vec (2 * n), W f ω * sgn (Q ω + dotProduct α ω) =
            ∑ ω : Vec (2 * n), (sgn (Q ω) * sgn (dotProduct α ω)) * W f ω :=
          Finset.sum_congr rfl fun ω _ => by rw [sgn_add]; ring
        rw [h1]
        change ∑ ω : Vec (2 * n), (sgn (Q ω) * sgn (dotProduct α ω)) * walsh (fun x => sgn (f x)) ω = _
        rw [walsh_inner]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_comm]; congr 1; simp only [walsh, W]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [mul_assoc, ← sgn_add, dotProduct_comm_vec x ω, dotProduct_comm_vec α ω, ← dotProduct_add,
          add_comm α x, dotProduct_comm_vec ω (x + α)]
      have habs_inner : |∑ x : Vec (2 * n), sgn (f x) * W Q (x + α)| ≤ (2 : ℤ) ^ (2 * n + r) := by
        calc |∑ x : Vec (2 * n), sgn (f x) * W Q (x + α)|
            ≤ ∑ x : Vec (2 * n), |sgn (f x) * W Q (x + α)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ x : Vec (2 * n), |W Q (x + α)| :=
              Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_sgn, one_mul]
          _ = ∑ x : Vec (2 * n), |W Q x| := Equiv.sum_comp (Equiv.addRight α) (fun y => |W Q y|)
          _ = (2 : ℤ) ^ (2 * n + r) := hQ_l1
      have hrew_R3 :
          ∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q ω = 1),
            W f ω * sM n * sgn (R3_B f ω) =
          sM n * ∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q ω = 1),
            W f ω * sgn (dotProduct α ω + c) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω hω => ?_
        rw [hR3_aff ω (Finset.mem_filter.mp hω).2]; ring
      rw [hrew_R3]
      have h1 : |2 * (sM n * ∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q ω = 1),
          W f ω * sgn (dotProduct α ω + c))| ≤ (2 : ℤ) ^ (2 * n) * (1 + (2 : ℤ) ^ r) := by
        have hfac : 2 * (sM n * ∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q ω = 1),
            W f ω * sgn (dotProduct α ω + c)) =
          sM n * (2 * ∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q ω = 1),
            W f ω * sgn (dotProduct α ω + c)) := by ring
        have hwalsh_eval : walsh (W f) α = (2 : ℤ) ^ (2 * n) * sgn (f α) := walsh_walsh _ α
        rw [hfac, hsum_id, hwalsh_eval, hinner_Q, abs_mul, abs_sM, one_mul, abs_mul, abs_sgn, one_mul]
        calc |(2 : ℤ) ^ (2 * n) * sgn (f α) - ∑ x : Vec (2 * n), sgn (f x) * W Q (x + α)|
            ≤ |(2 : ℤ) ^ (2 * n) * sgn (f α)| + |∑ x : Vec (2 * n), sgn (f x) * W Q (x + α)| :=
              abs_sub _ _
          _ ≤ (2 : ℤ) ^ (2 * n) + (2 : ℤ) ^ (2 * n + r) := by
              rw [abs_mul, abs_sgn, mul_one, abs_of_nonneg (by positivity)]; linarith [habs_inner]
          _ = (2 : ℤ) ^ (2 * n) * (1 + (2 : ℤ) ^ r) := by rw [pow_add]; ring
      exact le_trans (le_abs_self _) h1
    linarith [hth3, hcorr_ub]
  -- Helper: any injective `L : Vec (2*n - s) →ₗ Vec (2*n)` (`1 ≤ s ≤ n`) into `Q⁻¹(0)` gives `2^(n - s + 1) * 2^(2n) ≤ D0`!
  have hD0_of_iso : ∀ (s : ℕ), 1 ≤ s → s ≤ n →
      ∀ (L : Vec (2 * n - s) →ₗ[ZMod 2] Vec (2 * n)), Function.Injective L →
      (∀ u, Q (L u) = 0) → (2 : ℤ) ^ (n - s + 1) * (2 : ℤ) ^ (2 * n) ≤ D0 := by
    intro s hs1 hsn L hL hQL
    have hbdL : ∀ u, |W f (L u)| ≤ (2 : ℤ) ^ n := fun u =>
      ((caseB_mod32_pointwise (by omega) f h8 hbd (L u)).1 (hQL u)).2
    have hdef := caseB_subspace_deficit (by omega) hs1 hsn f hbal L hL hbdL
    have hterm_nn : ∀ ω : Vec (2 * n), Q ω = 0 → 0 ≤ (2 : ℤ) ^ (2 * n) - (W f ω) ^ 2 := by
      intro ω hω
      have hle := ((caseB_mod32_pointwise (by omega) f h8 hbd ω).1 hω).2
      have h2n : (2 : ℤ) ^ (2 * n) = ((2 : ℤ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [h2n, ← sq_abs (W f ω)]; have := pow_le_pow_left₀ (abs_nonneg _) hle 2; linarith
    have himg : ∑ ω ∈ Finset.univ.image L, ((2 : ℤ) ^ (2 * n) - (W f ω) ^ 2) =
        ∑ u : Vec (2 * n - s), ((2 : ℤ) ^ (2 * n) - (W f (L u)) ^ 2) :=
      Finset.sum_image (fun _ _ _ _ h => hL h)
    have hle_D0 : ∑ ω ∈ Finset.univ.image L, ((2 : ℤ) ^ (2 * n) - (W f ω) ^ 2) ≤ D0 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun ω hω => by rcases Finset.mem_image.mp hω with ⟨u, _, rfl⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQL u⟩)
        (fun ω hω _ => hterm_nn ω (Finset.mem_filter.mp hω).2)
    linarith
  have hwt_rel : 2 * (wt Q : ℤ) = (2 : ℤ) ^ (2 * n) - W Q 0 := by have := W_zero_eq Q; linarith
  have hposN : (0 : ℤ) < (2 : ℤ) ^ (2 * n) := by positivity
  have hposr : (0 : ℤ) < (2 : ℤ) ^ r := by positivity
  have h2r_eq : (2 : ℤ) ^ r * (2 : ℤ) ^ r = (2 : ℤ) ^ (2 * r) := by rw [← pow_add]; congr 1; omega
  -- Helper: split `Vec (a + b) ≃ₗ Vec a × Vec b`!
  let splitSum : ∀ (a b : ℕ), Vec (a + b) ≃ₗ[ZMod 2] (Vec a × Vec b) := fun a b =>
    { toFun := fun v => (fun i => v ⟨i.1, by omega⟩, fun j => v ⟨a + j.1, by omega⟩)
      invFun := fun p i => if h : i.1 < a then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - a, by omega⟩
      left_inv := fun v => by
        ext i; dsimp only; by_cases h : i.1 < a
        · rw [dif_pos h]
        · rw [dif_neg h]; congr 1; ext; dsimp; omega
      right_inv := fun ⟨x, y⟩ => by
        apply Prod.ext
        · ext i; simp [i.2]
        · ext j; dsimp only; rw [dif_neg (by omega)]; congr 1; ext; dsimp; omega
      map_add' := fun _ _ => by ext <;> simp
      map_smul' := fun _ _ => by ext <;> simp }
  by_cases hγ : γQ = 0
  · rw [if_pos hγ] at hWQ0
    have hpow_r : (2 : ℤ) ^ r * (2 : ℤ) ^ (2 * n - 2 * r) = (2 : ℤ) ^ (2 * n - r) := by
      rw [← pow_add]; congr 1; omega
    have hmul_r : (2 : ℤ) ^ r * (2 : ℤ) ^ (2 * n - r) = (2 : ℤ) ^ (2 * n) := by
      rw [← pow_add]; congr 1; omega
    rcases zmod2_cases (dotProduct αQ βQ) with hab | hab
    · -- **Type `0+`**: codim-`r` isotropic subspace!
      rw [hab, sgn_zero, mul_one, hpow_r] at hWQ0
      have hD0_lb : (2 : ℤ) ^ (n - r + 1) * (2 : ℤ) ^ (2 * n) ≤ D0 := by
        have hcast : 2 * n - r = r + (2 * n - 2 * r) := by omega
        let eS : Vec (2 * n - r) ≃ₗ[ZMod 2] (Vec r × Vec (2 * n - 2 * r)) :=
          (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hcast.symm)).trans (splitSum r (2 * n - 2 * r))
        by_cases hα : αQ = 0
        · let L : Vec (2 * n - r) →ₗ[ZMod 2] Vec (2 * n) :=
            { toFun := fun u => e0 ((eS u).1, 0, (eS u).2)
              map_add' := fun u v => by rw [← map_add]; congr 1
              map_smul' := fun c u => by rw [← map_smul]; congr 1 }
          have hL : Function.Injective L := fun u v huv => by
            have h1 := e0.injective huv
            have hfst : (eS u).1 = (eS v).1 := (Prod.mk.inj h1).1
            have hsnd : (eS u).2 = (eS v).2 := (Prod.mk.inj (Prod.mk.inj h1).2).2
            exact eS.injective (Prod.ext hfst hsnd)
          have hQL : ∀ u, Q (L u) = 0 := fun u => by simp [L, Q, hQ_eq, hα, hγ]
          exact hD0_of_iso r hr1 (by omega) L hL hQL
        · -- `αQ ≠ 0` and `αQ · βQ = 0`: `{(ι w, c • αQ, z)}` has dim `(r - 1) + 1 + (2n - 2r) = 2n - r`!
          rcases exists_ker_dot_embedding hr1 αQ hα with ⟨ι, hι_inj, hι_ker⟩
          have hcast2 : r = (r - 1) + 1 := by omega
          let eR : Vec r ≃ₗ[ZMod 2] (Vec (r - 1) × ZMod 2) :=
            (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hcast2.symm)).trans (snocEquiv (r - 1)).symm
          let L : Vec (2 * n - r) →ₗ[ZMod 2] Vec (2 * n) :=
            { toFun := fun u =>
                let p := eR (eS u).1
                e0 (ι p.1, p.2 • αQ, (eS u).2)
              map_add' := fun u v => by
                dsimp only; rw [map_add eS, Prod.fst_add, Prod.snd_add, map_add eR,
                  Prod.fst_add, Prod.snd_add, map_add ι, add_smul, ← map_add e0]; rfl
              map_smul' := fun c u => by
                dsimp only; rw [map_smul eS, Prod.smul_fst, Prod.smul_snd, map_smul eR,
                  Prod.smul_fst, Prod.smul_snd, map_smul ι, smul_assoc, ← map_smul e0]; rfl }
          have hL : Function.Injective L := by
            intro u v huv
            have h1 := e0.injective huv
            have hx := hι_inj (congrArg Prod.fst h1)
            have hy : (eR (eS u).1).2 • αQ = (eR (eS v).1).2 • αQ := congrArg (fun p => p.2.1) h1
            have hc : (eR (eS u).1).2 = (eR (eS v).1).2 := by
              rcases zmod2_cases (eR (eS u).1).2 with hcu | hcu <;>
              rcases zmod2_cases (eR (eS v).1).2 with hcv | hcv
              · rw [hcu, hcv]
              · rw [hcu, hcv, zero_smul, one_smul] at hy; exact absurd hy.symm hα
              · rw [hcu, hcv, one_smul, zero_smul] at hy; exact absurd hy hα
              · rw [hcu, hcv]
            have hz : (eS u).2 = (eS v).2 := congrArg (fun p => p.2.2) h1
            exact eS.injective (Prod.ext (eR.injective (Prod.ext hx hc)) hz)
          have hQL : ∀ u, Q (L u) = 0 := by
            intro u
            simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Q, hQ_eq, hγ, zero_dotProduct, add_zero]
            rw [dotProduct_smul, smul_eq_mul, dotProduct_comm_vec (ι _) αQ, hι_ker,
              dotProduct_smul, smul_eq_mul, dotProduct_comm_vec βQ αQ, hab]
            ring
          exact hD0_of_iso r hr1 (by omega) L hL hQL
      -- Multiply `hMaster` by `2^r`: `(2^(n + 1) + 32 * 2^r - 32) * 2^(2n) ≤ (8 * 2^r + 8 * 2^(2r)) * 2^(2n)`!
      have hpow_n1 : (2 : ℤ) ^ r * (2 : ℤ) ^ (n - r + 1) = 2 * (2 : ℤ) ^ n := by
        rw [← pow_add, ← pow_succ']; congr 1; omega
      have h2n_ge32 : (32 : ℤ) ≤ (2 : ℤ) ^ n := by
        calc (32 : ℤ) = (2 : ℤ) ^ 5 := by norm_num
          _ ≤ (2 : ℤ) ^ n := pow_le_pow_right₀ (by decide) hn
      -- `2^r * (D0 + 64 * wt Q) ≥ (2 * 2^n + 32 * 2^r - 32) * 2^(2n) ≥ (2^n + 32 * 2^r) * 2^(2n)`!
      nlinarith
    · -- **Type `0-`**: `αQ · βQ = 1` (hence `αQ ≠ 0`), codim-`(r + 1)` isotropic subspace `{(ι w, 0, z)}`!
      rw [hab, sgn_one] at hWQ0
      have hneg_r : (2 : ℤ) ^ r * -1 * (2 : ℤ) ^ (2 * n - 2 * r) = -(2 : ℤ) ^ (2 * n - r) := by
        rw [← hpow_r]; ring
      rw [hneg_r] at hWQ0
      have hα_ne : αQ ≠ 0 := by intro h0; rw [h0, zero_dotProduct] at hab; exact absurd hab (by decide)
      rcases exists_ker_dot_embedding hr1 αQ hα_ne with ⟨ι, hι_inj, hι_ker⟩
      have hcast : 2 * n - (r + 1) = (r - 1) + (2 * n - 2 * r) := by omega
      let eS : Vec (2 * n - (r + 1)) ≃ₗ[ZMod 2] (Vec (r - 1) × Vec (2 * n - 2 * r)) :=
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hcast.symm)).trans
          (splitSum (r - 1) (2 * n - 2 * r))
      let L : Vec (2 * n - (r + 1)) →ₗ[ZMod 2] Vec (2 * n) :=
        { toFun := fun u => e0 (ι (eS u).1, 0, (eS u).2)
          map_add' := fun u v => by rw [map_add eS, Prod.fst_add, Prod.snd_add, map_add ι, ← map_add e0]; rfl
          map_smul' := fun c u => by rw [map_smul eS, Prod.smul_fst, Prod.smul_snd, map_smul ι, ← map_smul e0]; rfl }
      have hL : Function.Injective L := fun u v huv => by
        have h1 := e0.injective huv
        have hfst : (eS u).1 = (eS v).1 := hι_inj (Prod.mk.inj h1).1
        have hsnd : (eS u).2 = (eS v).2 := (Prod.mk.inj (Prod.mk.inj h1).2).2
        exact eS.injective (Prod.ext hfst hsnd)
      have hQL : ∀ u, Q (L u) = 0 := fun u => by
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Q, hQ_eq, hγ, dotProduct_zero, zero_dotProduct,
          add_zero, hι_ker]
      have hD0_lb := hD0_of_iso (r + 1) (by omega) hrn L hL hQL
      have hpow_n : (2 : ℤ) ^ r * (2 : ℤ) ^ (n - (r + 1) + 1) = (2 : ℤ) ^ n := by
        rw [← pow_add]; congr 1; omega
      nlinarith
  · -- **Type `1`** (`γQ ≠ 0`): `W Q 0 = 0`, codim-`(r + 1)` isotropic subspace `{(x, 0, z) : αQ·x + γQ·z = 0}`!
    rw [if_neg hγ, mul_zero] at hWQ0
    have hcast_tot : r + (2 * n - 2 * r) = 2 * n - r := by omega
    let eTot : (Vec r × Vec (2 * n - 2 * r)) ≃ₗ[ZMod 2] Vec (2 * n - r) :=
      (splitSum r (2 * n - 2 * r)).symm.trans
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hcast_tot.symm))
    let v : Vec (2 * n - r) := eTot (αQ, γQ)
    have hv_ne : v ≠ 0 := by
      intro h0
      have hpair : (αQ, γQ) = (0, 0) := eTot.injective (by simpa [v] using h0)
      exact hγ (congrArg Prod.snd hpair)
    have hdot_eTot : ∀ (x₁ x₂ : Vec r) (z₁ z₂ : Vec (2 * n - 2 * r)),
        dotProduct (eTot (x₁, z₁)) (eTot (x₂, z₂)) = dotProduct x₁ x₂ + dotProduct z₁ z₂ := by
      intro x₁ x₂ z₁ z₂
      have h1 : ∀ u w : Vec (r + (2 * n - 2 * r)),
          dotProduct (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hcast_tot.symm) u)
            (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hcast_tot.symm) w) = dotProduct u w := by
        intro u w
        simp only [dotProduct, LinearEquiv.funCongrLeft_apply]
        exact Equiv.sum_comp (finCongr hcast_tot.symm) (fun j => u j * w j)
      simp only [eTot, LinearEquiv.trans_apply]
      rw [h1]
      simp only [dotProduct, splitSum, LinearEquiv.coe_symm_mk, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by simp [Fin.castAdd, i.2]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hnot : ¬ (r + j.1 < r) := by omega
        simp only [Fin.natAdd, hnot, ↓reduceDIte]
        congr 1 <;> (congr 1; ext; dsimp; omega)
    rcases exists_ker_dot_embedding (by omega : 1 ≤ 2 * n - r) v hv_ne with ⟨ι, hι_inj, hι_ker⟩
    have hcast_s : 2 * n - (r + 1) = (2 * n - r) - 1 := by omega
    let eIdx : Vec (2 * n - (r + 1)) ≃ₗ[ZMod 2] Vec ((2 * n - r) - 1) :=
      LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hcast_s.symm)
    let L : Vec (2 * n - (r + 1)) →ₗ[ZMod 2] Vec (2 * n) :=
      { toFun := fun u =>
          let xz := eTot.symm (ι (eIdx u))
          e0 (xz.1, 0, xz.2)
        map_add' := fun u w => by
          dsimp only; rw [map_add eIdx, map_add ι, map_add eTot.symm, Prod.fst_add, Prod.snd_add,
            ← map_add e0]; rfl
        map_smul' := fun c u => by
          dsimp only; rw [map_smul eIdx, map_smul ι, map_smul eTot.symm, Prod.smul_fst, Prod.smul_snd,
            ← map_smul e0]; rfl }
    have hL : Function.Injective L := fun u w huw => by
      have h1 := e0.injective huw
      have hfst : (eTot.symm (ι (eIdx u))).1 = (eTot.symm (ι (eIdx w))).1 := (Prod.mk.inj h1).1
      have hsnd : (eTot.symm (ι (eIdx u))).2 = (eTot.symm (ι (eIdx w))).2 := (Prod.mk.inj (Prod.mk.inj h1).2).2
      have hxz : eTot.symm (ι (eIdx u)) = eTot.symm (ι (eIdx w)) := Prod.ext hfst hsnd
      exact eIdx.injective (hι_inj (eTot.symm.injective hxz))
    have hQL : ∀ u, Q (L u) = 0 := by
      intro u
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Q, hQ_eq, dotProduct_zero, zero_add, add_zero]
      have hk := hι_ker (eIdx u)
      have hrec : ι (eIdx u) = eTot (eTot.symm (ι (eIdx u))) := (eTot.apply_symm_apply _).symm
      rw [hrec, hdot_eTot] at hk
      exact hk
    have hD0_lb := hD0_of_iso (r + 1) (by omega) hrn L hL hQL
    have hpow_n : (2 : ℤ) ^ r * (2 : ℤ) ^ (n - (r + 1) + 1) = (2 : ℤ) ^ n := by
      rw [← pow_add]; congr 1; omega
    nlinarith

/-! ### Part 6: Case A Linear-`Q` `r_3 = 2` Mod-64 & Flat Rigidity at `2n = 12` -/

private lemma isQuadratic_comp_affine_deg7 {m d : ℕ} (q : Vec m → ZMod 2) (hq : IsQuadratic q)
    (b₀ : Vec m) (L : Vec d →ₗ[ZMod 2] Vec m) :
    IsQuadratic (fun u : Vec d => q (b₀ + L u)) := by
  intro a v₁ v₂ v₃
  have h := hq (b₀ + L a) (L v₁) (L v₂) (L v₃)
  convert h using 2 with c₁; congr 1; ext c₂; congr 1; ext c₃
  simp [map_add, map_smul, add_assoc]

/-- **Theorem 6 (`caseA_linearQ_r3_2_12var_rigidity`)**:
    At `2n = 12`, for EVERY unrestricted balanced normalized Case A function
    `f₂ : Vec 12 → ZMod 2` (`|W f₂| ≤ 72`, `W f₂ (a, c) ≡ 4*c + 8*(a·s) [ZMOD 16]`, `s ≠ 0`),
    with linear splitting `e_s : (Vec 10 × ZMod 2) ≃ₗ Vec 11` (`e_s (b, d) · s = d`)
    and quadratic mod-32 bit `q3(b) := ((W f₂ (snoc (e_s (b, 1), 0)) - 8) / 16) mod 2`
    of half-rank `r_3 = 2` (`∑ |W q3| ≤ 2^(10 + 2)`):
    1. `∀ b : Vec 10, 64 ∣ (W f₂ (snoc (e_s (b, 1), 0)) - 8 * sgn (q3 b))` (purely shifted-plateaued!), AND
    2. letting `Z_Vc b := if W f₂ (snoc (e_s (b, 1), 0)) - 8 * sgn (q3 b) = 0 then 1 else 0`,
       EITHER `∀ b, Z_Vc b = 0` OR `wt Z_Vc = 16 ∧ IsAffineFlat 4 Z_Vc`! -/
theorem caseA_linearQ_r3_2_12var_rigidity
    (f₂ : Vec 12 → ZMod 2) (hbal : IsBalanced f₂)
    (hbd : ∀ ω : Vec 12, |W f₂ ω| ≤ 72)
    (s : Vec 11) (_hs : s ≠ 0)
    (hmod : ∀ (a : Vec 11) (c : ZMod 2),
      (16 : ℤ) ∣ (W f₂ (snocEquiv 11 (a, c)) - 4 * (c.val : ℤ) - 8 * ((dotProduct a s).val : ℤ)))
    (e_s : (Vec 10 × ZMod 2) ≃ₗ[ZMod 2] Vec 11)
    (hes : ∀ b d, dotProduct (e_s (b, d)) s = d)
    (hq3_quad : IsQuadratic (fun b : Vec 10 =>
      (((W f₂ (snocEquiv 11 (e_s (b, 1), 0)) - 8) / 16 : ℤ) : ZMod 2)))
    (hR3_L1 : (∑ y : Vec 10,
      |W (fun b : Vec 10 => (((W f₂ (snocEquiv 11 (e_s (b, 1), 0)) - 8) / 16 : ℤ) : ZMod 2)) y|) ≤
      (2 : ℤ) ^ (10 + 2)) :
    let q3 : Vec 10 → ZMod 2 := fun b =>
      (((W f₂ (snocEquiv 11 (e_s (b, 1), 0)) - 8) / 16 : ℤ) : ZMod 2)
    let G : Vec 10 → ℤ := fun b => W f₂ (snocEquiv 11 (e_s (b, 1), 0)) - 8 * sgn (q3 b)
    let Z_Vc : Vec 10 → ZMod 2 := fun b => if G b = 0 then 1 else 0
    (∀ b : Vec 10, (64 : ℤ) ∣ G b) ∧
    ((∀ b : Vec 10, Z_Vc b = 0) ∨ (wt Z_Vc = 16 ∧ IsAffineFlat 4 Z_Vc)) := by
  let q3 : Vec 10 → ZMod 2 := fun b =>
    (((W f₂ (snocEquiv 11 (e_s (b, 1), 0)) - 8) / 16 : ℤ) : ZMod 2)
  let G : Vec 10 → ℤ := fun b => W f₂ (snocEquiv 11 (e_s (b, 1), 0)) - 8 * sgn (q3 b)
  let Z_Vc : Vec 10 → ZMod 2 := fun b => if G b = 0 then 1 else 0
  -- Local `uA, vA : Vec 11 → {-1, 0, +1}` with `W f₂ (snoc (a, 0)) = 2 * walsh uA a` and `W f₂ (snoc (a, 1)) = 2 * walsh vA a`!
  let uA : Vec 11 → ℤ := fun y => (sgn (f₂ (snocEquiv 11 (y, 0))) + sgn (f₂ (snocEquiv 11 (y, 1)))) / 2
  let vA : Vec 11 → ℤ := fun y => (sgn (f₂ (snocEquiv 11 (y, 0))) - sgn (f₂ (snocEquiv 11 (y, 1)))) / 2
  have huA_vals : ∀ y : Vec 11, uA y = -1 ∨ uA y = 0 ∨ uA y = 1 := fun y => by
    simp only [uA]; rcases zmod2_cases (f₂ (snocEquiv 11 (y, 0))) with h0 | h0 <;>
    rcases zmod2_cases (f₂ (snocEquiv 11 (y, 1))) with h1 | h1 <;> simp [h0, h1, sgn]
  have hvA_vals : ∀ y : Vec 11, vA y = -1 ∨ vA y = 0 ∨ vA y = 1 := fun y => by
    simp only [vA]; rcases zmod2_cases (f₂ (snocEquiv 11 (y, 0))) with h0 | h0 <;>
    rcases zmod2_cases (f₂ (snocEquiv 11 (y, 1))) with h1 | h1 <;> simp [h0, h1, sgn]
  have huvA_sq : ∀ y : Vec 11, (uA y) ^ 2 + (vA y) ^ 2 = 1 := fun y => by
    simp only [uA, vA]; rcases zmod2_cases (f₂ (snocEquiv 11 (y, 0))) with h0 | h0 <;>
    rcases zmod2_cases (f₂ (snocEquiv 11 (y, 1))) with h1 | h1 <;> rw [h0, h1] <;> decide
  have hW_snoc0 : ∀ a : Vec 11, W f₂ (snocEquiv 11 (a, 0)) = 2 * walsh uA a := by
    intro a; simp only [W, walsh, Finset.mul_sum]
    rw [← Equiv.sum_comp (snocEquiv 11).toEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sum_zmod2]; simp only [LinearEquiv.coe_toEquiv, dotProduct_snoc, zero_mul, add_zero, uA]
    rcases zmod2_cases (f₂ (snocEquiv 11 (y, 0))) with h0 | h0 <;>
    rcases zmod2_cases (f₂ (snocEquiv 11 (y, 1))) with h1 | h1 <;>
      simp only [h0, h1, sgn_zero, sgn_one] <;> ring
  have hW_snoc1 : ∀ a : Vec 11, W f₂ (snocEquiv 11 (a, 1)) = 2 * walsh vA a := by
    intro a; simp only [W, walsh, Finset.mul_sum]
    rw [← Equiv.sum_comp (snocEquiv 11).toEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sum_zmod2]; simp only [LinearEquiv.coe_toEquiv, dotProduct_snoc, one_mul, add_zero, sgn_add, sgn_one, vA]
    rcases zmod2_cases (f₂ (snocEquiv 11 (y, 0))) with h0 | h0 <;>
    rcases zmod2_cases (f₂ (snocEquiv 11 (y, 1))) with h1 | h1 <;>
      simp only [h0, h1, sgn_zero, sgn_one] <;> ring
  -- Step 1: Self-contained proof of `|supp(uA)| ≥ 1024` (via `L1 ≥ 0` on `c = 1`)!
  have hsupp : (1024 : ℤ) ≤ ((Finset.univ.filter (fun y : Vec 11 => uA y ≠ 0)).card : ℤ) := by
    have hL1_nn : 0 ≤ ∑ a : Vec 11,
        ((64 : ℤ) ^ 2 - 16 + 8 * (sgn (dotProduct a s) * W f₂ (snocEquiv 11 (a, 1))) -
          (sgn (dotProduct a s) * W f₂ (snocEquiv 11 (a, 1))) ^ 2) := by
      refine Finset.sum_nonneg fun a _ => ?_
      have hm1 : (16 : ℤ) ∣ (W f₂ (snocEquiv 11 (a, 1)) - 4 - 8 * ((dotProduct a s).val : ℤ)) := by
        simpa [ZMod.val_one] using hmod a 1
      have hsh : |W f₂ (snocEquiv 11 (a, 1))| ≤ 68 := by
        rcases hm1 with ⟨k, hk⟩
        have hb := hbd (snocEquiv 11 (a, 1))
        rw [abs_le] at hb ⊢
        rcases zmod2_cases (dotProduct a s) with h0 | h1
        · rw [h0, ZMod.val_zero] at hk; simp at hk; omega
        · rw [h1, ZMod.val_one] at hk; simp at hk; omega
      exact nonneg_L1_term (N := 64) (by decide) hsh hm1
    have hS_eq : ∑ a : Vec 11, sgn (dotProduct a s) * W f₂ (snocEquiv 11 (a, 1)) = 4096 * vA s := by
      have hrew : ∑ a : Vec 11, sgn (dotProduct a s) * W f₂ (snocEquiv 11 (a, 1)) =
          2 * walsh (walsh vA) s := by
        rw [walsh, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [hW_snoc1, dotProduct_comm_vec s a]; ring
      rw [hrew, walsh_walsh]; norm_num; ring
    have hE1_eq : ∑ a : Vec 11, (W f₂ (snocEquiv 11 (a, 1))) ^ 2 =
        8192 * ((Finset.univ.filter (fun y : Vec 11 => vA y ≠ 0)).card : ℤ) := by
      have h4 : ∑ a : Vec 11, (W f₂ (snocEquiv 11 (a, 1))) ^ 2 = 4 * ∑ a : Vec 11, (walsh vA a) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [hW_snoc1]; ring
      rw [h4, parseval, sum_sq_ternary vA hvA_vals]; norm_num; ring
    have hsupp_sum : ((Finset.univ.filter (fun y : Vec 11 => uA y ≠ 0)).card : ℤ) +
        ((Finset.univ.filter (fun y : Vec 11 => vA y ≠ 0)).card : ℤ) = 2048 := by
      have h1 : (∑ y : Vec 11, ((uA y) ^ 2 + (vA y) ^ 2)) = 2048 := by
        simp_rw [huvA_sq, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, mul_one]; norm_num
      rw [Finset.sum_add_distrib, sum_sq_ternary uA huA_vals, sum_sq_ternary vA hvA_vals] at h1; exact h1
    have hL1_exp :
        ∑ a : Vec 11, ((64 : ℤ) ^ 2 - 16 + 8 * (sgn (dotProduct a s) * W f₂ (snocEquiv 11 (a, 1))) -
          (sgn (dotProduct a s) * W f₂ (snocEquiv 11 (a, 1))) ^ 2) =
        2048 * (4096 - 16) + 8 * (4096 * vA s) -
          8192 * ((Finset.univ.filter (fun y : Vec 11 => vA y ≠ 0)).card : ℤ) := by
      have hpt : ∀ a : Vec 11,
          (64 : ℤ) ^ 2 - 16 + 8 * (sgn (dotProduct a s) * W f₂ (snocEquiv 11 (a, 1))) -
            (sgn (dotProduct a s) * W f₂ (snocEquiv 11 (a, 1))) ^ 2 =
          (4096 - 16) + 8 * (sgn (dotProduct a s) * W f₂ (snocEquiv 11 (a, 1))) -
            (W f₂ (snocEquiv 11 (a, 1))) ^ 2 := fun a => by
        rw [mul_pow, sgn_sq, one_mul]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, card_vec, nsmul_eq_mul, ← Finset.mul_sum, hS_eq, hE1_eq]; norm_num
    have hv_le : vA s ≤ 1 := by rcases hvA_vals s with h | h | h <;> omega
    linarith
  have hD0_V : 32 * (2 : ℤ) ^ 12 ≤ ∑ b : Vec 10, ((2 : ℤ) ^ 12 - (W f₂ (snocEquiv 11 (e_s (b, 0), 0))) ^ 2) := by
    let L : Vec 10 →ₗ[ZMod 2] Vec 12 :=
      (snocEquiv 11).toLinearMap.comp
        ((LinearMap.inl (ZMod 2) (Vec 11) (ZMod 2)).comp
          (e_s.toLinearMap.comp (LinearMap.inl (ZMod 2) (Vec 10) (ZMod 2))))
    have hL : Function.Injective L :=
      (snocEquiv 11).injective.comp (LinearMap.inl_injective.comp (e_s.injective.comp LinearMap.inl_injective))
    have hbdL : ∀ b : Vec 10, |W f₂ (L b)| ≤ (2 : ℤ) ^ 6 := by
      intro b
      have hm := hmod (e_s (b, 0)) 0
      rw [hes b 0, ZMod.val_zero] at hm; simp only [Nat.cast_zero, mul_zero, sub_zero] at hm
      rcases hm with ⟨k, hk⟩
      have hb := hbd (snocEquiv 11 (e_s (b, 0), 0))
      rw [hk] at hb; rw [abs_le] at hb
      change |W f₂ (snocEquiv 11 (e_s (b, 0), 0))| ≤ (2 : ℤ) ^ 6
      rw [hk, abs_le]; norm_num; omega
    have hdef := caseB_subspace_deficit (n := 6) (r := 2) (by decide) (by decide) (by decide) f₂ hbal L hL hbdL
    simpa [L] using hdef
  have hG_bd : ∀ b : Vec 10, |G b| ≤ 64 ∧ (32 : ℤ) ∣ G b := by
    intro b
    have hm := hmod (e_s (b, 1)) 0
    rw [hes b 1, ZMod.val_zero, ZMod.val_one] at hm
    simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, sub_zero] at hm
    rcases hm with ⟨k, hk⟩
    have hW_eq : W f₂ (snocEquiv 11 (e_s (b, 1), 0)) = 16 * k + 8 := by linarith
    have hq3_eq : q3 b = (k : ZMod 2) := by
      simp only [q3, hW_eq]; have : (16 * k + 8 - 8) / 16 = k := by omega
      rw [this]
    have hb := hbd (snocEquiv 11 (e_s (b, 1), 0))
    rw [hW_eq, abs_le] at hb
    rw [show G b = 16 * k + 8 - 8 * sgn (k : ZMod 2) by rw [← hW_eq, ← hq3_eq]]
    rcases zmod2_cases (k : ZMod 2) with hk0 | hk1
    · rcases (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mp hk0 with ⟨t, ht⟩
      rw [hk0, sgn_zero, ht]; exact ⟨by rw [abs_le]; omega, ⟨t, by ring⟩⟩
    · have h2k : (2 : ℤ) ∣ (k - 1) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd (k - 1) 2).mp; push_cast; rw [hk1]; decide
      rcases h2k with ⟨t, ht⟩
      rw [hk1, sgn_one]; exact ⟨by rw [abs_le]; omega, ⟨t + 1, by linarith⟩⟩
  -- Compute exact `S_Vc ≤ 16 * 4096` via Parseval on `{c = 0}` + `walsh_inner` on `uDiff`!
  let S_Vc : ℤ := ∑ b : Vec 10, ((2 : ℤ) ^ 12 - (G b) ^ 2)
  have hS_Vc_ub : S_Vc ≤ 16 * (2 : ℤ) ^ 12 := by
    -- `∑_a W(a, 0)^2 = ∑_b W(b, 0, 0)^2 + ∑_b W(b, 1, 0)^2 = 2 * 4096 * |supp(uOf f₂)| ≥ 2 * 1024 * 4096`!
    have hE0_tot : ∑ a : Vec 11, (W f₂ (snocEquiv 11 (a, 0))) ^ 2 =
        2 * (2 : ℤ) ^ 12 * ((Finset.univ.filter (fun x : Vec 11 => uA x ≠ 0)).card : ℤ) := by
      have h4 : ∑ a : Vec 11, (W f₂ (snocEquiv 11 (a, 0))) ^ 2 =
          4 * ∑ a : Vec 11, (walsh uA a) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [hW_snoc0]; ring
      rw [h4, parseval, sum_sq_ternary uA huA_vals]; norm_num; ring
    have hE0_split : ∑ a : Vec 11, (W f₂ (snocEquiv 11 (a, 0))) ^ 2 =
        (∑ b : Vec 10, (W f₂ (snocEquiv 11 (e_s (b, 0), 0))) ^ 2) +
        (∑ b : Vec 10, (W f₂ (snocEquiv 11 (e_s (b, 1), 0))) ^ 2) := by
      rw [← Equiv.sum_comp e_s.toEquiv, Fintype.sum_prod_type]
      simp_rw [LinearEquiv.coe_toEquiv, sum_zmod2, Finset.sum_add_distrib]
    -- Upper bound `∑_b W(b, 1, 0) * sgn(q3 b) ≤ 4 * 4096` via adjoint `eAdjS`!
    let adjS : Vec 11 →ₗ[ZMod 2] (Vec 10 × ZMod 2) :=
      { toFun := fun y => (fun i => dotProduct (e_s (Pi.single i 1, 0)) y, dotProduct (e_s (0, 1)) y)
        map_add' := fun y₁ y₂ => by ext i <;> simp [dotProduct_add]
        map_smul' := fun c y => by ext i <;> simp [dotProduct_smul] }
    have hadjS_dot : ∀ (b : Vec 10) (d : ZMod 2) (y : Vec 11),
        dotProduct (e_s (b, d)) y = dotProduct b (adjS y).1 + d * (adjS y).2 := by
      intro b d y
      have hsplit : (b, d) = (b, 0) + (0, d) := by ext <;> simp
      have h1 : dotProduct (e_s (b, 0)) y = dotProduct b (adjS y).1 := by
        have hb : (b, (0 : ZMod 2)) = ∑ i : Fin 10, b i • (Pi.single i (1 : ZMod 2), (0 : ZMod 2)) := by
          ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
        rw [hb, map_sum, sum_dotProduct]; simp_rw [map_smul, smul_dotProduct, smul_eq_mul]
        simp only [dotProduct, adjS, LinearMap.coe_mk, AddHom.coe_mk]
      have h2 : dotProduct (e_s (0, d)) y = d * (adjS y).2 := by
        have hd : ((0 : Vec 10), d) = d • ((0 : Vec 10), (1 : ZMod 2)) := by ext <;> simp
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
      · simp [Fintype.card_prod, ZMod.card]
    let eAdjS : Vec 11 ≃ (Vec 10 × ZMod 2) := Equiv.ofBijective adjS hadjS_bij
    let uDiff : Vec 10 → ℤ := fun x => uA (eAdjS.symm (x, 0)) - uA (eAdjS.symm (x, 1))
    have huDiff_bd : ∀ x : Vec 10, |uDiff x| ≤ 2 := fun x => by
      simp only [uDiff]
      rcases huA_vals (eAdjS.symm (x, 0)) with h0 | h0 | h0 <;>
      rcases huA_vals (eAdjS.symm (x, 1)) with h1 | h1 | h1 <;> rw [h0, h1] <;> decide
    have hwalsh_diff : ∀ b : Vec 10, walsh uA (e_s (b, 1)) = walsh uDiff b := by
      intro b; simp only [walsh]
      rw [← Equiv.sum_comp eAdjS.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [sum_zmod2]
      have ha0 : adjS (eAdjS.symm (x, 0)) = (x, 0) := eAdjS.apply_symm_apply (x, 0)
      have ha1 : adjS (eAdjS.symm (x, 1)) = (x, 1) := eAdjS.apply_symm_apply (x, 1)
      rw [hadjS_dot, hadjS_dot, ha0, ha1]
      simp only [one_mul, add_zero, sgn_add, sgn_one, uDiff]; ring
    have hcorr : ∑ b : Vec 10, W f₂ (snocEquiv 11 (e_s (b, 1), 0)) * sgn (q3 b) ≤ 4 * (2 : ℤ) ^ 12 := by
      have hrew : ∑ b : Vec 10, W f₂ (snocEquiv 11 (e_s (b, 1), 0)) * sgn (q3 b) =
          2 * ∑ x : Vec 10, uDiff x * W q3 x := by
        have h1 : ∑ b : Vec 10, W f₂ (snocEquiv 11 (e_s (b, 1), 0)) * sgn (q3 b) =
            2 * ∑ b : Vec 10, sgn (q3 b) * walsh uDiff b := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by rw [hW_snoc0, hwalsh_diff]; ring
        rw [h1, walsh_inner]; congr 1; refine Finset.sum_congr rfl fun x _ => by rw [mul_comm]; rfl
      rw [hrew]
      have habs : |∑ x : Vec 10, uDiff x * W q3 x| ≤ 2 * (2 : ℤ) ^ (10 + 2) := by
        calc |∑ x : Vec 10, uDiff x * W q3 x|
            ≤ ∑ x : Vec 10, |uDiff x * W q3 x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x : Vec 10, 2 * |W q3 x| :=
              Finset.sum_le_sum fun x _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (huDiff_bd x) (abs_nonneg _)
          _ = 2 * ∑ x : Vec 10, |W q3 x| := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * (2 : ℤ) ^ (10 + 2) := by linarith [hR3_L1]
      have hle := le_trans (le_abs_self _) habs
      norm_num at hle ⊢; linarith
    have hS_exp : S_Vc = (2 : ℤ) ^ 10 * (2 : ℤ) ^ 12 -
        (∑ b : Vec 10, (W f₂ (snocEquiv 11 (e_s (b, 1), 0))) ^ 2) +
        16 * (∑ b : Vec 10, W f₂ (snocEquiv 11 (e_s (b, 1), 0)) * sgn (q3 b)) -
        64 * (2 : ℤ) ^ 10 := by
      have hterm : ∀ b : Vec 10, (2 : ℤ) ^ 12 - (G b) ^ 2 =
          ((2 : ℤ) ^ 12 - 64) - (W f₂ (snocEquiv 11 (e_s (b, 1), 0))) ^ 2 +
            16 * (W f₂ (snocEquiv 11 (e_s (b, 1), 0)) * sgn (q3 b)) := fun b => by
        have hsq := sgn_sq (q3 b); simp only [G]; linear_combination -64 * hsq
      simp only [S_Vc]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    have hD0_exp : ∑ b : Vec 10, ((2 : ℤ) ^ 12 - (W f₂ (snocEquiv 11 (e_s (b, 0), 0))) ^ 2) =
        (2 : ℤ) ^ 10 * (2 : ℤ) ^ 12 - ∑ b : Vec 10, (W f₂ (snocEquiv 11 (e_s (b, 0), 0))) ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
    norm_num at hsupp hD0_V hE0_tot hcorr hS_exp hD0_exp ⊢
    nlinarith
  -- Step 2: Flat-sum divisibility for `G` on `Vec 10` (`d = 5` gives `64 ∣ ∑ G`, `d = 7` gives `128 ∣ ∑ G`)!
  have hflat_G : ∀ (d rAx : ℕ), d ≤ 10 → 2 * rAx < d → rAx + 4 ≤ d + 1 →
      ∀ (b₀ : Vec 10) (L : Vec d →ₗ[ZMod 2] Vec 10), Function.Injective L →
      (2 : ℤ) ^ (rAx + 4) ∣ ∑ u : Vec d, G (b₀ + L u) := by
    intro d rAx hd hAx hle b₀ L hL
    -- `2^(d + 1) ∣ ∑ u, W f₂ (snoc (e_s (b₀ + L u, 1), 0))`!
    let L' : Vec d →ₗ[ZMod 2] Vec 12 :=
      (snocEquiv 11).toLinearMap.comp
        ((LinearMap.inl (ZMod 2) (Vec 11) (ZMod 2)).comp
          (e_s.toLinearMap.comp ((LinearMap.inl (ZMod 2) (Vec 10) (ZMod 2)).comp L)))
    have hL' : Function.Injective L' :=
      (snocEquiv 11).injective.comp (LinearMap.inl_injective.comp
        (e_s.injective.comp (LinearMap.inl_injective.comp hL)))
    have hW_dvd : (2 : ℤ) ^ (d + 1) ∣ ∑ u : Vec d, W f₂ (snocEquiv 11 (e_s (b₀ + L u, 1), 0)) := by
      have hpoiss := walsh_sum_over_flat (by omega : d ≤ 12) (W f₂)
        (snocEquiv 11 (e_s (b₀, 1), 0)) L' hL'
      have harg : ∀ u : Vec d, snocEquiv 11 (e_s (b₀, 1), 0) + L' u =
          snocEquiv 11 (e_s (b₀ + L u, 1), 0) := fun u => by
        simp only [L', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.inl_apply,
          ← map_add, Prod.mk_add_mk, add_zero]
      simp_rw [harg] at hpoiss
      have hwf : ∀ x : Vec 12, walsh (W f₂) x = (2 : ℤ) ^ 12 * sgn (f₂ x) :=
        fun x => walsh_walsh (fun z => sgn (f₂ z)) x
      simp_rw [hwf] at hpoiss
      have hcard_ann : (Finset.univ.filter (fun x : Vec 12 => x ∈ annihilator L')).card = 2 ^ (12 - d) := by
        have hp2 := walsh_sum_over_flat (by omega : d ≤ 12)
          (fun z : Vec 12 => if z = 0 then (1 : ℤ) else 0) 0 L' hL'
        have hwd : ∀ x : Vec 12, walsh (fun z : Vec 12 => if z = 0 then (1 : ℤ) else 0) x = 1 :=
          fun x => by simp [walsh, sgn_zero]
        simp_rw [hwd, dotProduct_zero, sgn_zero, mul_one] at hp2
        have hlhs : ∑ u : Vec d, (if (0 : Vec 12) + L' u = 0 then (1 : ℤ) else 0) = 1 := by
          have hiff : ∀ u : Vec d, ((0 : Vec 12) + L' u = 0) ↔ u = 0 := fun u => by
            rw [zero_add]; exact ⟨fun h => hL' (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩
          simp_rw [hiff]; simp
        rw [hlhs, mul_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hp2
        exact_mod_cast hp2.symm
      have heven : (2 : ℤ) ∣
          ∑ x ∈ Finset.univ.filter (fun x : Vec 12 => x ∈ annihilator L'),
            sgn (f₂ x) * sgn (dotProduct (snocEquiv 11 (e_s (b₀, 1), 0)) x) := by
        have hsub : (2 : ℤ) ∣
            ∑ x ∈ Finset.univ.filter (fun x : Vec 12 => x ∈ annihilator L'),
              (sgn (f₂ x) * sgn (dotProduct (snocEquiv 11 (e_s (b₀, 1), 0)) x) - 1) := by
          refine Finset.dvd_sum fun x _ => ?_
          rcases zmod2_cases (f₂ x) with h1 | h1 <;>
          rcases zmod2_cases (dotProduct (snocEquiv 11 (e_s (b₀, 1), 0)) x) with h2 | h2 <;>
            rw [h1, h2] <;> decide
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_ann] at hsub
        have h2a : (2 : ℤ) ∣ ((2 ^ (12 - d) : ℕ) : ℤ) := by
          exact_mod_cast (dvd_pow_self 2 (by omega : 12 - d ≠ 0))
        simpa using dvd_add hsub h2a
      rcases heven with ⟨t, ht⟩
      have hrhs_rew :
          (∑ x ∈ Finset.univ.filter (fun x : Vec 12 => x ∈ annihilator L'),
            sgn (dotProduct x (snocEquiv 11 (e_s (b₀, 1), 0))) * ((2 : ℤ) ^ 12 * sgn (f₂ x))) =
          (2 : ℤ) ^ 12 * (2 * t) := by
        rw [← ht, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by rw [dotProduct_comm]; ring
      rw [hrhs_rew] at hpoiss
      refine ⟨t, ?_⟩
      have hpow : (2 : ℤ) ^ 12 * (2 * t) = (2 : ℤ) ^ (12 - d) * ((2 : ℤ) ^ (d + 1) * t) := by
        have h1 : (2 : ℤ) ^ 12 * 2 = (2 : ℤ) ^ (12 - d) * (2 : ℤ) ^ (d + 1) := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        calc (2 : ℤ) ^ 12 * (2 * t) = ((2 : ℤ) ^ 12 * 2) * t := by ring
          _ = ((2 : ℤ) ^ (12 - d) * (2 : ℤ) ^ (d + 1)) * t := by rw [h1]
          _ = (2 : ℤ) ^ (12 - d) * ((2 : ℤ) ^ (d + 1) * t) := by ring
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (12 - d) := by positivity
      nlinarith
    have hW_r : (2 : ℤ) ^ (rAx + 4) ∣ ∑ u : Vec d, W f₂ (snocEquiv 11 (e_s (b₀ + L u, 1), 0)) :=
      dvd_trans (pow_dvd_pow 2 hle) hW_dvd
    have hsgn_eq : ∀ b : ZMod 2, 8 * sgn b = 8 - 16 * (b.val : ℤ) := fun b => by
      rcases zmod2_cases b with rfl | rfl <;> decide
    have hq3_aff : IsQuadratic (fun u : Vec d => q3 (b₀ + L u)) :=
      isQuadratic_comp_affine_deg7 q3 hq3_quad b₀ L
    have hwt_dvd : (2 : ℕ) ^ rAx ∣ wt (fun u : Vec d => q3 (b₀ + L u)) :=
      ax_pow_two_dvd_wt (by decide : 1 ≤ 2) (by omega : rAx * 2 < d) _
        (algDegLe_two_of_isQuadratic _ hq3_aff)
    have h8sgn_dvd : (2 : ℤ) ^ (rAx + 4) ∣ ∑ u : Vec d, 8 * sgn (q3 (b₀ + L u)) := by
      simp_rw [hsgn_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec,
        nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_pow, Nat.cast_ofNat]
      have h1 : (2 : ℤ) ^ d * 8 = (2 : ℤ) ^ (d + 3) := by
        have h8 : (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
        rw [h8, ← pow_add]
      have h2 : ∑ u : Vec d, ((q3 (b₀ + L u)).val : ℤ) = (wt (fun u : Vec d => q3 (b₀ + L u)) : ℤ) := by
        have hcard : (wt (fun u : Vec d => q3 (b₀ + L u)) : ℤ) =
            ∑ u : Vec d, if q3 (b₀ + L u) = 1 then (1 : ℤ) else 0 := by
          simp [wt, Finset.sum_boole]
        rw [hcard]
        refine Finset.sum_congr rfl fun u _ => ?_
        rcases zmod2_cases (q3 (b₀ + L u)) with h | h <;> rw [h] <;> decide
      rw [h1, h2]
      refine dvd_sub (pow_dvd_pow 2 (by omega)) ?_
      rcases hwt_dvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have ht_int : (wt (fun u : Vec d => q3 (b₀ + L u)) : ℤ) = (2 : ℤ) ^ rAx * t := by exact_mod_cast ht
      rw [ht_int]
      have h16 : (16 : ℤ) * (2 : ℤ) ^ rAx = (2 : ℤ) ^ (rAx + 4) := by
        have : (16 : ℤ) = (2 : ℤ) ^ 4 := by norm_num
        rw [this, ← pow_add]; congr 1; omega
      calc (16 : ℤ) * ((2 : ℤ) ^ rAx * t) = (16 * (2 : ℤ) ^ rAx) * t := by ring
        _ = (2 : ℤ) ^ (rAx + 4) * t := by rw [h16]
    simp only [G, Finset.sum_sub_distrib]
    exact dvd_sub hW_r h8sgn_dvd
  -- Step 3: `EvenOnFlats 5 (m mod 2)` forces `64 ∣ G b` everywhere!
  let m : Vec 10 → ZMod 2 := fun b => ((G b / 32 : ℤ) : ZMod 2)
  have heven_m : EvenOnFlats 5 m := by
    intro b₀ L hL
    have h64 := hflat_G 5 2 (by decide) (by decide) (by decide) b₀ L hL
    norm_num at h64
    have h2 : (2 : ℤ) ∣ ∑ u : Vec 5, (G (b₀ + L u) / 32) := by
      rcases h64 with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hmul : 32 * ∑ u : Vec 5, (G (b₀ + L u) / 32) = ∑ u : Vec 5, G (b₀ + L u) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => Int.mul_ediv_cancel' (hG_bd _).2
      linarith
    simp only [m, ← Int.cast_sum]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h2
  have h64_G : ∀ b : Vec 10, (64 : ℤ) ∣ G b := by
    have hm0 : ∀ b : Vec 10, m b = 0 := by
      by_contra hnot; push Not at hnot; rcases hnot with ⟨b₁, hb₁⟩
      have hb1 : m b₁ = 1 := by rcases zmod2_cases (m b₁) with h | h <;> simp_all
      have hwt_m := wt_ge_of_even_on_flats 10 5 (by decide) (by decide) m heven_m ⟨b₁, hb1⟩
      norm_num at hwt_m
      -- Every odd `m b` has `G b = ±32`, so `4096 - (G b)^2 = 3072`, giving `S_Vc ≥ 64 * 3072 = 48 * 4096 > 16 * 4096`!
      have hnn : ∀ b : Vec 10, 0 ≤ (2 : ℤ) ^ 12 - (G b) ^ 2 := fun b => by
        have h1 := (hG_bd b).1
        rw [show (2 : ℤ) ^ 12 = 64 ^ 2 by norm_num, ← sq_abs (G b)]
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2; linarith
      let T := Finset.univ.filter (fun b : Vec 10 => m b = 1)
      have hsub := Finset.sum_le_univ_sum_of_nonneg (s := T) hnn
      have hT_lb : (wt m : ℤ) * 3072 ≤ ∑ b ∈ T, ((2 : ℤ) ^ 12 - (G b) ^ 2) := by
        calc (wt m : ℤ) * 3072 = ∑ _b ∈ T, (3072 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, wt]
          _ ≤ ∑ b ∈ T, ((2 : ℤ) ^ 12 - (G b) ^ 2) := by
              refine Finset.sum_le_sum fun b hb => ?_
              have hmb : m b = 1 := (Finset.mem_filter.mp hb).2
              rcases (hG_bd b).2 with ⟨k, hk⟩
              have h1 := (hG_bd b).1
              rw [hk, abs_mul, show |(32 : ℤ)| = 32 by decide] at h1
              have hk_odd : ¬ (2 : ℤ) ∣ k := by
                intro h2
                have : m b = 0 := by
                  simp only [m, hk, show 32 * k / 32 = k by omega]
                  exact (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mpr h2
                rw [this] at hmb; exact absurd hmb (by decide)
              have hk_cases : k = -1 ∨ k = 1 := by
                have hk_abs : |k| ≤ 2 := by linarith
                rw [abs_le] at hk_abs
                have : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
                rcases this with rfl | rfl | rfl | rfl | rfl
                · exact absurd (by decide) hk_odd
                · left; rfl
                · exact absurd (by decide) hk_odd
                · right; rfl
                · exact absurd (by decide) hk_odd
              rcases hk_cases with rfl | rfl <;> rw [hk] <;> norm_num
      change _ ≤ S_Vc at hsub
      norm_num at hS_Vc_ub
      omega
    intro b
    have h2 : (2 : ℤ) ∣ (G b / 32) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (hm0 b)
    rcases h2 with ⟨t, ht⟩
    have hmul := Int.mul_ediv_cancel' (hG_bd b).2
    exact ⟨t, by linarith⟩
  -- Step 4: `EvenOnFlats 7 Z_Vc` + `S_Vc = 4096 * wt Z_Vc ≤ 16 * 4096` forces `Z_Vc ≡ 0` or `wt = 16 ∧ 4-flat`!
  have hS_eq : S_Vc = 4096 * (wt Z_Vc : ℤ) := by
    have hpt : ∀ b : Vec 10, (2 : ℤ) ^ 12 - (G b) ^ 2 = if Z_Vc b = 1 then 4096 else 0 := by
      intro b
      rcases h64_G b with ⟨q, hq⟩
      have h1 := (hG_bd b).1
      rw [hq, abs_mul, show |(64 : ℤ)| = 64 by decide] at h1
      have hq_cases : q = -1 ∨ q = 0 ∨ q = 1 := by
        have hq_abs : |q| ≤ 1 := by linarith
        rw [abs_le] at hq_abs; omega
      rcases hq_cases with rfl | rfl | rfl <;> simp [Z_Vc, hq]
    simp only [S_Vc]; simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, wt]
  have heven_Z : EvenOnFlats 7 Z_Vc := by
    intro b₀ L hL
    have h128 := hflat_G 7 3 (by decide) (by decide) (by decide) b₀ L hL
    norm_num at h128
    let sv : Vec 10 → ℤ := fun b => G b / 64
    have hsv_mod2 : ∀ b : Vec 10, (sv b : ZMod 2) = 1 + Z_Vc b := by
      intro b
      rcases h64_G b with ⟨q, hq⟩
      have h1 := (hG_bd b).1
      rw [hq, abs_mul, show |(64 : ℤ)| = 64 by decide] at h1
      have hq_cases : q = -1 ∨ q = 0 ∨ q = 1 := by
        have hq_abs : |q| ≤ 1 := by linarith
        rw [abs_le] at hq_abs; omega
      have hsq : sv b = q := by simp only [sv, hq]; omega
      rcases hq_cases with rfl | rfl | rfl
      · simp [hsq, Z_Vc, hq]
      · simp [hsq, Z_Vc, hq]; decide
      · simp [hsq, Z_Vc, hq]
    have h2 : (2 : ℤ) ∣ ∑ u : Vec 7, sv (b₀ + L u) := by
      rcases h128 with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hmul : 64 * ∑ u : Vec 7, sv (b₀ + L u) = ∑ u : Vec 7, G (b₀ + L u) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => Int.mul_ediv_cancel' (h64_G _)
      linarith
    have hs0 : ((∑ u : Vec 7, sv (b₀ + L u) : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2
    rw [Int.cast_sum] at hs0
    simp_rw [hsv_mod2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_vec,
      nsmul_eq_mul, mul_one] at hs0
    have h128z : ((2 ^ 7 : ℕ) : ZMod 2) = 0 := by decide
    rw [h128z, zero_add] at hs0
    exact hs0
  refine ⟨h64_G, ?_⟩
  by_cases hZ0 : ∀ b : Vec 10, Z_Vc b = 0
  · left; exact hZ0
  · right
    push Not at hZ0; rcases hZ0 with ⟨b₁, hb₁⟩
    have hb1 : Z_Vc b₁ = 1 := by
      rcases zmod2_cases (Z_Vc b₁) with h | h
      · exact absurd h hb₁
      · exact h
    have hge := wt_ge_of_even_on_flats 10 7 (by decide) (by decide) Z_Vc heven_Z ⟨b₁, hb1⟩
    norm_num at hge hS_Vc_ub
    have hwt16 : wt Z_Vc = 16 := by omega
    have hflat := wt_min_is_flat_of_even_on_flats 10 7 (by decide) (by decide) Z_Vc heven_Z hwt16
    exact ⟨hwt16, hflat⟩

end NLB12Degree7
