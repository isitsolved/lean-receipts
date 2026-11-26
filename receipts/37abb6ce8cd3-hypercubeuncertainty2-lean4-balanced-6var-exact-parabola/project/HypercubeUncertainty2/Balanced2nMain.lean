import HypercubeUncertainty2.Walsh
import HypercubeUncertainty2.Rigidity
import HypercubeUncertainty2.Quadratic

/-!
# Main Theorem: Universal Upper Bound for Even-Variable Balanced Boolean Functions

Formalizes Theorem 1 of `iis:2611.00032` (v2, incorporating the exact `(3/16) q^2` rank bound
from peer audit `iis:2611.00030`):

  For every integer `n ≥ 4` and every balanced Boolean function `f : Vec (2 * n) → ZMod 2`,
  there exists `ω : Vec (2 * n)` such that `|W f ω| ≥ 2^n + 8`
  (equivalently `NL(f) ≤ 2^{2n-1} - 2^{n-1} - 4`).
-/

open Finset BigOperators

namespace HypercubeUncertainty2

/-! ### Helper: splitting `Vec (k + 1) ≃ₗ (Vec k × ZMod 2)` -/

/-- Canonical linear equivalence `Vec (k + 1) ≃ₗ[ZMod 2] (Vec k × ZMod 2)` separating the last coordinate. -/
def snocEquiv (k : ℕ) : (Vec k × ZMod 2) ≃ₗ[ZMod 2] Vec (k + 1) where
  toFun p i := if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2
  invFun v := (fun i => v ⟨i.1, by omega⟩, v ⟨k, by omega⟩)
  left_inv p := by
    ext i
    · simp [i.2]
    · simp
  right_inv v := by
    ext i
    by_cases h : i.1 < k
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  map_add' p q := by ext i; by_cases h : i.1 < k <;> simp [h]
  map_smul' c p := by ext i; by_cases h : i.1 < k <;> simp [h]

lemma dotProduct_snoc {k : ℕ} (a x : Vec k) (c y : ZMod 2) :
    dotProduct (snocEquiv k (a, c)) (snocEquiv k (x, y)) = dotProduct a x + c * y := by
  simp only [dotProduct, snocEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => by simp [Fin.castSucc, i.2]
  · simp [Fin.last]

/-- Given any nonzero `b : Vec (k + 1)`, there is an explicit `LinearEquiv` mapping `e_last` to `b`. -/
noncomputable def linearEquiv_map_last_to {k : ℕ} (b : Vec (k + 1)) (hb : b ≠ 0) :
    Vec (k + 1) ≃ₗ[ZMod 2] Vec (k + 1) := by
  classical
  -- Pick an index `i₀` where `b i₀ = 1`
  have hex : ∃ i : Fin (k + 1), b i = 1 := by
    by_contra hall
    push Not at hall
    apply hb
    ext i
    rcases zmod2_cases (b i) with hbi | hbi
    · exact hbi
    · exact absurd hbi (hall i)
  let i₀ : Fin (k + 1) := Classical.choose hex
  have hi₀ : b i₀ = 1 := Classical.choose_spec hex
  -- Involution 1: swap coordinates `i₀` and `Fin.last k`
  let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap i₀ (Fin.last k)
  let e₁ : Vec (k + 1) ≃ₗ[ZMod 2] Vec (k + 1) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ
  let b' : Vec (k + 1) := e₁ b
  have hb'_last : b' (Fin.last k) = 1 := by
    simp [b', e₁, σ, hi₀]
  -- Involution 2: `x ↦ x + (x (Fin.last k)) • (b' + Pi.single (Fin.last k) 1)`
  let d : Vec (k + 1) := b' + Pi.single (Fin.last k) 1
  have hd_last : d (Fin.last k) = 0 := by
    simp [d, hb'_last, zmod2_add_self]
  let e₂ : Vec (k + 1) ≃ₗ[ZMod 2] Vec (k + 1) :=
    { toFun := fun x => x + x (Fin.last k) • d
      invFun := fun x => x + x (Fin.last k) • d
      left_inv := fun x => by
        dsimp only
        have hlast : (x + x (Fin.last k) • d) (Fin.last k) = x (Fin.last k) := by
          simp [hd_last]
        rw [hlast, add_assoc, vec_add_self, add_zero]
      right_inv := fun x => by
        dsimp only
        have hlast : (x + x (Fin.last k) • d) (Fin.last k) = x (Fin.last k) := by
          simp [hd_last]
        rw [hlast, add_assoc, vec_add_self, add_zero]
      map_add' := fun x y => by
        simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  exact e₂.trans e₁

lemma linearEquiv_map_last_to_apply {k : ℕ} (b : Vec (k + 1)) (hb : b ≠ 0) :
    linearEquiv_map_last_to b hb (Pi.single (Fin.last k) 1) = b := by
  classical
  simp only [linearEquiv_map_last_to, LinearEquiv.trans_apply, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same, one_smul]
  -- Evaluate `e₁ (Pi.single last 1 + (e₁ b + Pi.single last 1)) = e₁ (e₁ b) = b`
  have hcancel : ∀ v : Vec (k + 1), Pi.single (Fin.last k) (1 : ZMod 2) + (v + Pi.single (Fin.last k) 1) = v := by
    intro v
    calc Pi.single (Fin.last k) (1 : ZMod 2) + (v + Pi.single (Fin.last k) 1)
        = v + (Pi.single (Fin.last k) (1 : ZMod 2) + Pi.single (Fin.last k) 1) := by abel
      _ = v := by rw [vec_add_self, add_zero]
  rw [hcancel]
  ext i
  simp [LinearEquiv.funCongrLeft_apply]

/-! ### Section 3.1: Self-Contained Mod-16 Normalization -/

/-- Helper: sum of `(a + c₁ u₁ + c₂ u₂ + c₃ u₃).val` over `(c₁, c₂, c₃) ∈ 𝔽₂³` is always divisible by 4. -/
lemma four_dvd_sum_zmod2_val_cube (a u₁ u₂ u₃ : ZMod 2) :
    (4 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
      ((a + c₁ * u₁ + c₂ * u₂ + c₃ * u₃).val : ℤ) := by
  fin_cases a <;> fin_cases u₁ <;> fin_cases u₂ <;> fin_cases u₃ <;> decide

/-- Lou–Xu–Wang Proposition 1 (self-contained for all `n ≥ 4`):
    Any balanced `f : Vec (2*n) → ZMod 2` with `|W f ω| ≤ 2^n + 4` normalizes to a balanced
    `g : Vec (2*n - 1) × ZMod 2 → ZMod 2` with `|W g| ≤ 2^n + 4` and a quadratic
    `Q : Vec (2*n - 1) → ZMod 2` (`Q 0 = 0`) satisfying `W g (a, c) ≡ 4*c + 8*Q(a) [ZMOD 16]`. -/
lemma section_3_1_normalization {n : ℕ} (hn : 3 ≤ n)
    (f : Vec (2 * n) → ZMod 2) (hbal : IsBalanced f)
    (hW : ∀ ω : Vec (2 * n), |W f ω| ≤ (2 : ℤ) ^ n + 4) :
    ∃ (g : Vec (2 * n - 1) → ZMod 2 → ZMod 2) (Q : Vec (2 * n - 1) → ZMod 2),
      IsQuadratic Q ∧ Q 0 = 0 ∧
      (∑ x : Vec (2 * n - 1), (sgn (g x 0) + sgn (g x 1))) = 0 ∧
      (∀ (a : Vec (2 * n - 1)) (c : ZMod 2),
        let Wg := ∑ x : Vec (2 * n - 1), (sgn (g x 0) + sgn c * sgn (g x 1)) * sgn (dotProduct a x)
        |Wg| ≤ (2 : ℤ) ^ n + 4 ∧
        (16 : ℤ) ∣ (Wg - 4 * (c.val : ℤ) - 8 * ((Q a).val : ℤ))) := by
  have h2n_ge2 : 2 ≤ 2 * n := by omega
  have h2n_ge3 : 3 ≤ 2 * n := by omega
  have h2n_ge4 : 4 ≤ 2 * n := by omega
  have h8_dvd_2n : (8 : ℤ) ∣ (2 : ℤ) ^ n := by
    have : (2 : ℤ) ^ n = 8 * (2 : ℤ) ^ (n - 3) := by
      calc (2 : ℤ) ^ n = (2 : ℤ) ^ (3 + (n - 3)) := by rw [Nat.add_sub_of_le (by omega)]
        _ = 8 * (2 : ℤ) ^ (n - 3) := by rw [pow_add]; norm_num
    exact ⟨(2 : ℤ) ^ (n - 3), this⟩
  -- Step 1: `p_lin(ω) = (W f ω / 4) mod 2` is linear: `p_lin ω = ω · b` with `b ≠ 0`!
  have h4dvd : ∀ ω : Vec (2 * n), (4 : ℤ) ∣ W f ω := four_dvd_W_of_balanced h2n_ge2 f hbal
  let p_lin : Vec (2 * n) → ZMod 2 := fun ω => ((W f ω / 4 : ℤ) : ZMod 2)
  have hp_diff : ∀ a u v : Vec (2 * n),
      p_lin a + p_lin (a + u) + p_lin (a + v) + p_lin (a + u + v) = 0 := by
    intro a u v
    have h8 := W_second_diff_mod_eight h2n_ge3 f a u v
    have ha := Int.mul_ediv_cancel' (h4dvd a)
    have hau := Int.mul_ediv_cancel' (h4dvd (a + u))
    have hav := Int.mul_ediv_cancel' (h4dvd (a + v))
    have hauv := Int.mul_ediv_cancel' (h4dvd (a + u + v))
    have hdiv2 : (2 : ℤ) ∣
        (W f a / 4 + W f (a + u) / 4 + W f (a + v) / 4 + W f (a + u + v) / 4) := by
      rcases h8 with ⟨t, ht⟩
      exact ⟨t, by linarith⟩
    simp only [p_lin, ← Int.cast_add]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hdiv2
  rcases affine_of_second_diff_zero p_lin hp_diff with ⟨b, c_lin, hp_eq⟩
  have hc_lin : c_lin = 0 := by
    have h0 := hp_eq 0
    simp only [p_lin, show W f 0 = 0 from hbal, zero_dotProduct, zero_add] at h0
    norm_num at h0
    exact h0.symm
  have hp_lin : ∀ ω : Vec (2 * n), p_lin ω = dotProduct ω b := by
    intro ω; rw [hp_eq, hc_lin, add_zero]
  -- Prove `b ≠ 0` (otherwise `8 ∣ W f` forces `|W f| ≤ 2^n`, contradicting Parseval with `W f 0 = 0`)
  have hb_ne : b ≠ 0 := by
    intro hb0
    have hle : ∀ ω : Vec (2 * n), |W f ω| ≤ (2 : ℤ) ^ n := by
      intro ω
      have hp0 : p_lin ω = 0 := by rw [hp_lin, hb0, dotProduct_zero]
      have h2dvd : (2 : ℤ) ∣ (W f ω / 4) := by
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (W f ω / 4) 2).mp hp0
      have h8 : (8 : ℤ) ∣ W f ω := by
        rcases h2dvd with ⟨t, ht⟩
        have h4 := Int.mul_ediv_cancel' (h4dvd ω)
        exact ⟨t, by linarith⟩
      rcases h8 with ⟨k, hk⟩
      rcases h8_dvd_2n with ⟨q, hq⟩
      have hbd := hW ω
      rw [hk, hq] at hbd ⊢
      have hqpos : 0 ≤ q := by
        have : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
        linarith
      rw [abs_le] at hbd ⊢
      omega
    have hsum_le : ∑ ω : Vec (2 * n), (W f ω) ^ 2 ≤ ((2 : ℤ) ^ (2 * n) - 1) * (2 : ℤ) ^ (2 * n) := by
      have hsplit : ∑ ω : Vec (2 * n), (W f ω) ^ 2 =
          (W f 0) ^ 2 + ∑ ω ∈ Finset.univ.erase 0, (W f ω) ^ 2 :=
        (Finset.add_sum_erase Finset.univ (fun ω => (W f ω) ^ 2) (Finset.mem_univ 0)).symm
      rw [hsplit, hbal, zero_pow (by decide), zero_add]
      calc ∑ ω ∈ Finset.univ.erase 0, (W f ω) ^ 2
          ≤ ∑ _ω ∈ Finset.univ.erase (0 : Vec (2 * n)), (2 : ℤ) ^ (2 * n) := by
            refine Finset.sum_le_sum fun ω _ => ?_
            rw [← sq_abs]
            calc |W f ω| ^ 2 ≤ ((2 : ℤ) ^ n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hle ω) 2
              _ = (2 : ℤ) ^ (2 * n) := by rw [← pow_mul, mul_comm]
        _ = ((2 : ℤ) ^ (2 * n) - 1) * (2 : ℤ) ^ (2 * n) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
              Finset.card_univ, card_vec, nsmul_eq_mul]
            have h1 : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow _ _ (by decide)
            rw [Nat.cast_sub h1]; simp
    have hp := parseval_W f
    have h4n : (2 : ℤ) ^ (2 * (2 * n)) = (2 : ℤ) ^ (2 * n) * (2 : ℤ) ^ (2 * n) := by
      rw [← pow_add]; congr 1; ring
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * n) := by positivity
    nlinarith
  -- Step 2: Reindex `Vec (2 * n)` as `Vec ((2 * n - 1) + 1)` and apply `linearEquiv_map_last_to`!
  let m1 := 2 * n - 1
  have hm1_succ : m1 + 1 = 2 * n := by omega
  let eCast : Vec (m1 + 1) ≃ₗ[ZMod 2] Vec (2 * n) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hm1_succ.symm)
  let b1 : Vec (m1 + 1) := eCast.symm b
  have hb1_ne : b1 ≠ 0 := by
    intro h; exact hb_ne (by simpa [b1] using congrArg eCast h)
  -- `e_map` maps `Pi.single last 1` to `b1`; its transpose `e_map^T` puts `(e_map^T)⁻¹` in `W (f₁ ∘ e_map)`!
  -- Wait: for `f₁(x) = f (eCast (e_map x))`, `W f₁ ω = W (f ∘ eCast) ((e_map^T)⁻¹ ω)`.
  -- We want `((e_map^T)⁻¹ ω) · b1 = ω last`, i.e., `ω · (e_map⁻¹ b1) = ω last`, which holds
  -- since `e_map (Pi.single last 1) = b1 ⟹ e_map⁻¹ b1 = Pi.single last 1`!!
  let e_map : Vec (m1 + 1) ≃ₗ[ZMod 2] Vec (m1 + 1) := linearEquiv_map_last_to b1 hb1_ne
  let f₁ : Vec (m1 + 1) → ZMod 2 := fun x => f (eCast (e_map x))
  have hf₁_W : ∀ ω : Vec (m1 + 1),
      W f₁ ω = W f (eCast ((linearEquivTranspose e_map).symm ω)) := by
    intro ω
    have h1 : f₁ = (fun y => f (eCast y)) ∘ e_map := rfl
    have h2 : W f₁ ω = W (fun y => f (eCast y)) ((linearEquivTranspose e_map).symm ω) :=
      W_comp_linearEquiv (fun y => f (eCast y)) e_map ω
    rw [h2]
    -- Also push `eCast` out of `W`: `dotProduct (eCast v) (eCast y) = dotProduct v y`!
    simp only [W, walsh]
    rw [← Equiv.sum_comp eCast.toEquiv]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 2
    simp only [dotProduct, eCast, LinearEquiv.coe_toEquiv, LinearEquiv.funCongrLeft_apply]
    exact (Equiv.sum_comp (finCongr hm1_succ.symm)
      (fun j => ((linearEquivTranspose e_map).symm ω) j * y j)).symm
  have hf₁_bal : IsBalanced f₁ := by
    simp only [IsBalanced, hf₁_W, map_zero]; exact hbal
  have hf₁_bd : ∀ ω : Vec (m1 + 1), |W f₁ ω| ≤ (2 : ℤ) ^ n + 4 := by
    intro ω; rw [hf₁_W]; exact hW _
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
  -- Step 3: `q(ω) = ((W f₁ ω - 4 * (ω last).val) / 8) mod 2` is quadratic on `Vec (m1 + 1)`!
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
      simp only [← Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have h16diff : (16 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
        (W f₁ (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
          4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last m1)).val : ℤ)) := by
      simp_rw [Finset.sum_sub_distrib]
      exact dvd_sub h16 h16c
    have hdiv8 : ∀ ω : Vec (m1 + 1),
        8 * ((W f₁ ω - 4 * ((ω (Fin.last m1)).val : ℤ)) / 8) =
          W f₁ ω - 4 * ((ω (Fin.last m1)).val : ℤ) := fun ω =>
      Int.mul_ediv_cancel' (hf₁_mod8 ω)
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
  -- Step 4: Split into `Q₀(a) = q (snoc (a, 0))` and `Q₁(a) = q (snoc (a, 1))`;
  -- their difference `Q₀ + Q₁` is affine `a · α + c₀`! Translate `f₁` by `(α, 0)` and add `c₀`!
  let Q₀ : Vec m1 → ZMod 2 := fun a => q (snocEquiv m1 (a, 0))
  let Q₁ : Vec m1 → ZMod 2 := fun a => q (snocEquiv m1 (a, 1))
  have hQ₀_quad : IsQuadratic Q₀ :=
    isQuadratic_comp_linearMap hq_quad
      ((snocEquiv m1).toLinearMap.comp (LinearMap.inl (ZMod 2) (Vec m1) (ZMod 2)))
  have hQ₀_zero : Q₀ 0 = 0 := by
    have hsnoc0 : snocEquiv m1 (0, 0) = 0 := map_zero (snocEquiv m1)
    simp only [Q₀, hsnoc0, q, show W f₁ 0 = 0 from hf₁_bal, Pi.zero_apply, ZMod.val_zero]
    decide
  let d_aff : Vec m1 → ZMod 2 := fun a => Q₀ a + Q₁ a
  have hd_aff : ∀ a u v : Vec m1,
      d_aff a + d_aff (a + u) + d_aff (a + v) + d_aff (a + u + v) = 0 := by
    intro a u v
    have h3 := hq_quad (snocEquiv m1 (a, 0)) (snocEquiv m1 (u, 0))
      (snocEquiv m1 (v, 0)) (snocEquiv m1 (0, 1))
    simp_rw [sum_zmod2, zero_smul, one_smul, add_zero, ← map_add] at h3
    simp only [Prod.mk_add_mk, add_zero, zero_add] at h3
    simp only [d_aff, Q₀, Q₁]
    linear_combination h3
  rcases affine_of_second_diff_zero d_aff hd_aff with ⟨α, c₀, hd_eq⟩
  -- Define `f₂(z) := f₁(z + snoc(α, 0)) + c₀` and `g x y := f₂ (snoc (x, y))`!
  let f₂ : Vec (m1 + 1) → ZMod 2 := fun z => f₁ (z + snocEquiv m1 (α, 0)) + c₀
  let g : Vec m1 → ZMod 2 → ZMod 2 := fun x y => f₂ (snocEquiv m1 (x, y))
  have hWg_eq : ∀ (a : Vec m1) (c : ZMod 2),
      (∑ x : Vec m1, (sgn (g x 0) + sgn c * sgn (g x 1)) * sgn (dotProduct a x)) =
      W f₂ (snocEquiv m1 (a, c)) := by
    intro a c
    simp only [W, walsh]
    rw [← Equiv.sum_comp (snocEquiv m1).toEquiv]
    simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_zmod2]
    simp only [dotProduct_snoc, mul_zero, mul_one, add_zero, sgn_add, g]
    ring
  have hWf₂ : ∀ (a : Vec m1) (c : ZMod 2),
      W f₂ (snocEquiv m1 (a, c)) = sgn (dotProduct a α + c₀) * W f₁ (snocEquiv m1 (a, c)) := by
    intro a c
    simp only [f₂]
    rw [W_add_const, W_translate, dotProduct_snoc, mul_zero, add_zero, sgn_add]
    ring
  refine ⟨g, Q₀, hQ₀_quad, hQ₀_zero, ?_, fun a c => ?_⟩
  · -- Balancedness:
    have h0 := hWg_eq 0 0
    have hsnoc0 : snocEquiv m1 (0, 0) = 0 := map_zero (snocEquiv m1)
    rw [hWf₂, hsnoc0, show W f₁ 0 = 0 from hf₁_bal, mul_zero] at h0
    simpa [sgn_zero, dotProduct_zero] using h0
  · -- Magnitude bound and exact mod-16 congruence `W g (a, c) ≡ 4*c + 8*Q₀(a) [ZMOD 16]`!
    dsimp only
    rw [hWg_eq, hWf₂]
    refine ⟨?_, ?_⟩
    · rw [abs_mul, abs_sgn, one_mul]
      exact hf₁_bd _
    · set ω := snocEquiv m1 (a, c)
      have hω_last : ω (Fin.last m1) = c := by simp [ω, snocEquiv, Fin.last]
      have h8 := Int.mul_ediv_cancel' (hf₁_mod8 ω)
      rw [hω_last] at h8
      set k := (W f₁ ω - 4 * (c.val : ℤ)) / 8
      have hWf₁ : W f₁ ω = 8 * k + 4 * (c.val : ℤ) := by linarith
      have hkq : (k : ZMod 2) = q ω := by simp [q, k, hω_last]
      rw [hWf₁]
      rcases zmod2_cases c with hc | hc
      · -- c = 0: `W f₁ = 8k`, multiplying by `±1` preserves `8k mod 16`!
        have hkQ0 : (k : ZMod 2) = Q₀ a := by simpa [Q₀, ω, hc] using hkq
        have hk_mod : (2 : ℤ) ∣ (k - ((Q₀ a).val : ℤ)) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd (k - ((Q₀ a).val : ℤ)) 2).mp
          push_cast; rw [hkQ0]
          rcases zmod2_cases (Q₀ a) with hq0 | hq0 <;> rw [hq0] <;> decide
        rcases hk_mod with ⟨t, ht⟩
        rw [hc, ZMod.val_zero]
        rcases zmod2_cases (dotProduct a α + c₀) with hs | hs
        · rw [hs, sgn_zero]; exact ⟨t, by simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero, one_mul]; linarith⟩
        · rw [hs, sgn_one]; exact ⟨-t - ((Q₀ a).val : ℤ), by simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero]; linarith⟩
      · -- c = 1: `W f₁ = 8k + 4`, multiplying by `sgn (Q₀ a + Q₁ a)` flips `Q₁ a` to `Q₀ a`!
        have hkQ1 : (k : ZMod 2) = Q₁ a := by simpa [Q₁, ω, hc] using hkq
        have hda : dotProduct a α + c₀ = Q₀ a + Q₁ a := (hd_eq a).symm
        rw [hda, hc, ZMod.val_one]
        have hk_mod : (2 : ℤ) ∣ (k - ((Q₁ a).val : ℤ)) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd (k - ((Q₁ a).val : ℤ)) 2).mp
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

/-! ### Sections 3.2–3.4: Rank Elimination, Radical Splitting, and Theorem 1 -/

/-- Helper: if `A : ℤ` satisfies `|A| ≤ N + 4` and `16 ∣ (A - 8*Q)` (with `16 ∣ N`),
    then `Q = 0 → |A| ≤ N` and `Q = 1 → |A| ≤ N - 8`. -/
lemma bound_A_mod16 {N A : ℤ} {q : ZMod 2} (h16N : (16 : ℤ) ∣ N)
    (hbd : |A| ≤ N + 4) (hmod : (16 : ℤ) ∣ (A - 8 * (q.val : ℤ))) :
    (q = 0 → |A| ≤ N) ∧ (q = 1 → |A| ≤ N - 8) := by
  rcases h16N with ⟨kN, hkN⟩
  rcases hmod with ⟨kA, hkA⟩
  rw [abs_le] at hbd
  constructor
  · intro hq0
    rw [hq0] at hkA; simp at hkA
    rw [abs_le]; omega
  · intro hq1
    rw [hq1, ZMod.val_one] at hkA; norm_num at hkA
    rw [abs_le]; omega

/-- Helper: if `B : ℤ` satisfies `|B| ≤ N + 4` and `16 ∣ (B - 4 - 8*Q)` (with `16 ∣ N`),
    then `y := sgn Q * B` lies in `[-(N - 4), N + 4]`, so `N^2 - 16 + 8*y - y^2 ≥ 0`! -/
lemma nonneg_L1_term {N B : ℤ} {q : ZMod 2} (h16N : (16 : ℤ) ∣ N)
    (hbd : |B| ≤ N + 4) (hmod : (16 : ℤ) ∣ (B - 4 - 8 * (q.val : ℤ))) :
    0 ≤ N ^ 2 - 16 + 8 * (sgn q * B) - (sgn q * B) ^ 2 := by
  rcases h16N with ⟨kN, hkN⟩
  rcases hmod with ⟨kB, hkB⟩
  rw [abs_le] at hbd
  have hy_lo : -(N - 4) ≤ sgn q * B := by
    rcases zmod2_cases q with rfl | rfl
    · simp only [sgn_zero, one_mul, ZMod.val_zero, Nat.cast_zero, mul_zero, sub_zero] at hkB ⊢
      omega
    · simp only [sgn_one, neg_mul, one_mul, ZMod.val_one, Nat.cast_one, mul_one] at hkB ⊢
      omega
  have hy_hi : sgn q * B ≤ N + 4 := by
    rcases zmod2_cases q with rfl | rfl
    · simp only [sgn_zero, one_mul]; linarith
    · simp only [sgn_one, neg_mul, one_mul]; linarith
  have hfac : N ^ 2 - 16 + 8 * (sgn q * B) - (sgn q * B) ^ 2 =
      (N + 4 - sgn q * B) * (sgn q * B + (N - 4)) := by ring
  rw [hfac]
  exact mul_nonneg (by linarith) (by linarith)

/-- Helper: if `F : Vec m → ℤ` has values in `{-1, 0, 1}`, then `∑ x, (F x)^2 = #{x : F x ≠ 0}`. -/
lemma sum_sq_ternary {m : ℕ} (F : Vec m → ℤ) (hF : ∀ x, F x = -1 ∨ F x = 0 ∨ F x = 1) :
    (∑ x : Vec m, (F x) ^ 2) = ((Finset.univ.filter (fun x => F x ≠ 0)).card : ℤ) := by
  have hterm : ∀ x : Vec m, (F x) ^ 2 = if F x ≠ 0 then (1 : ℤ) else 0 := by
    intro x
    rcases hF x with h | h | h <;> rw [h] <;> decide
  simp_rw [hterm, Finset.sum_boole]

/-- Helper: if `F : Vec m → ℤ` has values in `{-1, 0, 1}` and `4 ∣ walsh F a` for all `a`,
    then `z = #{x : F x ≠ 0}` is even and `z ≠ 2`! -/
lemma four_dvd_walsh_ternary_card {m : ℕ} (F : Vec m → ℤ)
    (hF : ∀ x, F x = -1 ∨ F x = 0 ∨ F x = 1)
    (h4 : ∀ a : Vec m, (4 : ℤ) ∣ walsh F a) :
    Even (Finset.univ.filter (fun x => F x ≠ 0)).card ∧
    (Finset.univ.filter (fun x => F x ≠ 0)).card ≠ 2 := by
  let S := Finset.univ.filter (fun x => F x ≠ 0)
  have h0 : walsh F 0 = ∑ x ∈ S, F x := by
    simp only [walsh, zero_dotProduct, sgn_zero, mul_one, S]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => F x ≠ 0)]
    have hzero : ∑ x ∈ Finset.univ.filter (fun x => ¬ F x ≠ 0), F x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
      exact hx
    rw [hzero, add_zero]
  constructor
  · -- Even cardinality: `2 ∣ walsh F 0 = ∑_{x ∈ S} F x`, and every `F x ≡ 1 [ZMOD 2]` on `S`!
    have h2 : (2 : ℤ) ∣ ∑ x ∈ S, F x := by
      rw [← h0]; exact dvd_trans (by decide) (h4 0)
    have hsub : (2 : ℤ) ∣ ∑ x ∈ S, (F x - 1) := by
      refine Finset.dvd_sum fun x hx => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hF x with h | h | h
      · rw [h]; decide
      · exact absurd h hx
      · rw [h]; decide
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsub
    have hcard2 : (2 : ℤ) ∣ (S.card : ℤ) := by
      have := dvd_sub h2 hsub
      simpa using this
    rcases hcard2 with ⟨k, hk⟩
    refine ⟨k.toNat, ?_⟩
    have hS : ((Finset.univ.filter (fun x => F x ≠ 0)).card : ℤ) = 2 * k := hk
    omega
  · -- `S.card ≠ 2`: if `S = {x₁, x₂}` (`x₁ ≠ x₂`), choose `a` so `F x₁ * sgn(a·x₁) = F x₂ * sgn(a·x₂)`!
    intro hcard2
    rcases Finset.card_eq_two.mp hcard2 with ⟨x₁, x₂, hne, hSeq'⟩
    have hSeq : S = {x₁, x₂} := hSeq'
    have hx₁ : F x₁ = -1 ∨ F x₁ = 1 := by
      have hm : x₁ ∈ S := by rw [hSeq]; simp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rcases hF x₁ with h | h | h
      · left; exact h
      · exact absurd h hm
      · right; exact h
    have hx₂ : F x₂ = -1 ∨ F x₂ = 1 := by
      have hm : x₂ ∈ S := by rw [hSeq]; simp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rcases hF x₂ with h | h | h
      · left; exact h
      · exact absurd h hm
      · right; exact h
    have hwalsh_pair : ∀ a : Vec m,
        walsh F a = F x₁ * sgn (dotProduct a x₁) + F x₂ * sgn (dotProduct a x₂) := by
      intro a
      simp only [walsh]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => F x ≠ 0)]
      have hzero : ∑ x ∈ Finset.univ.filter (fun x => ¬ F x ≠ 0), F x * sgn (dotProduct a x) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
        simp [hx]
      rw [hzero, add_zero]
      change ∑ x ∈ S, F x * sgn (dotProduct a x) = _
      rw [hSeq, Finset.sum_pair hne]
    by_cases hsame : F x₁ = F x₂
    · -- At `a = 0`, `walsh F 0 = 2 * F x₁ = ±2`, not divisible by 4!
      have h40 := h4 0
      simp only [hwalsh_pair 0, zero_dotProduct, sgn_zero, mul_one, hsame] at h40
      rcases hx₂ with h | h <;> rw [h] at h40 <;> omega
    · -- `F x₁ = - F x₂`; pick coordinate `i` where `x₁ i ≠ x₂ i` and take `a = Pi.single i 1`!
      have hex : ∃ i : Fin m, x₁ i ≠ x₂ i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rcases hex with ⟨i, hi⟩
      let a : Vec m := Pi.single i 1
      have h4a := h4 a
      rw [hwalsh_pair a] at h4a
      simp only [a, single_dotProduct, one_mul] at h4a
      rcases hx₁ with h1 | h1 <;> rcases hx₂ with h2 | h2
      · exact absurd (by rw [h1, h2]) hsame
      · rcases zmod2_cases (x₁ i) with hx1i | hx1i<;> rcases zmod2_cases (x₂ i) with hx2i | hx2i
        · exact absurd (by rw [hx1i, hx2i]) hi
        · rw [h1, h2, hx1i, hx2i] at h4a; norm_num [sgn] at h4a
        · rw [h1, h2, hx1i, hx2i] at h4a; norm_num [sgn] at h4a
        · exact absurd (by rw [hx1i, hx2i]) hi
      · rcases zmod2_cases (x₁ i) with hx1i | hx1i<;> rcases zmod2_cases (x₂ i) with hx2i | hx2i
        · exact absurd (by rw [hx1i, hx2i]) hi
        · rw [h1, h2, hx1i, hx2i] at h4a; norm_num [sgn] at h4a
        · rw [h1, h2, hx1i, hx2i] at h4a; norm_num [sgn] at h4a
        · exact absurd (by rw [hx1i, hx2i]) hi
      · exact absurd (by rw [h1, h2]) hsame

set_option maxHeartbeats 800000 in
/-- **Theorem 1 (Universal Upper Bound for Even-Variable Balanced Boolean Functions)**:
    For every `n ≥ 4` and every balanced Boolean function `f : Vec (2 * n) → ZMod 2`,
    there exists `ω : Vec (2 * n)` such that `|W f ω| ≥ 2^n + 8`
    (equivalently, `NL(f) ≤ 2^{2n-1} - 2^{n-1} - 4`). -/
theorem balanced_nonlinearity_bound {n : ℕ} (hn : 4 ≤ n)
    (f : Vec (2 * n) → ZMod 2) (hbal : IsBalanced f) :
    ∃ ω : Vec (2 * n), (2 : ℤ) ^ n + 8 ≤ |W f ω| := by
  -- Since `4 ∣ W f ω` and `4 ∣ 2^n`, it suffices to derive `False` from `∀ ω, |W f ω| ≤ 2^n + 4`!
  by_contra hno
  push Not at hno
  have h4_2n : (4 : ℤ) ∣ (2 : ℤ) ^ n := by
    have : (2 : ℤ) ^ n = 4 * (2 : ℤ) ^ (n - 2) := by
      calc (2 : ℤ) ^ n = (2 : ℤ) ^ (2 + (n - 2)) := by rw [Nat.add_sub_of_le (by omega)]
        _ = 4 * (2 : ℤ) ^ (n - 2) := by rw [pow_add]; norm_num
    exact ⟨(2 : ℤ) ^ (n - 2), this⟩
  have h16_2n : (16 : ℤ) ∣ (2 : ℤ) ^ n := by
    have : (2 : ℤ) ^ n = 16 * (2 : ℤ) ^ (n - 4) := by
      calc (2 : ℤ) ^ n = (2 : ℤ) ^ (4 + (n - 4)) := by rw [Nat.add_sub_of_le hn]
        _ = 16 * (2 : ℤ) ^ (n - 4) := by rw [pow_add]; norm_num
    exact ⟨(2 : ℤ) ^ (n - 4), this⟩
  have hW : ∀ ω : Vec (2 * n), |W f ω| ≤ (2 : ℤ) ^ n + 4 := by
    intro ω
    have hlt := hno ω
    have h4 := four_dvd_W_of_balanced (by omega) f hbal ω
    rcases h4 with ⟨k, hk⟩
    rcases h4_2n with ⟨q, hq⟩
    rw [hk, hq] at hlt ⊢
    rw [abs_mul, show |(4 : ℤ)| = 4 by decide] at hlt ⊢
    omega
  -- Apply Section 3.1 normalization!
  rcases section_3_1_normalization (by omega) f hbal hW with ⟨g, Q, hQ_quad, hQ0, hg_bal, hg_spec⟩
  let m1 := 2 * n - 1
  let N : ℤ := (2 : ℤ) ^ n
  have hN_ge16 : 16 ≤ N := by
    have : (2 : ℤ) ^ 4 ≤ (2 : ℤ) ^ n := pow_le_pow_right₀ (by decide) hn
    linarith
  have h16N : (16 : ℤ) ∣ N := h16_2n
  -- Define `u, v : Vec m1 → ℤ` in `{-1, 0, 1}`!
  let u : Vec m1 → ℤ := fun x => (sgn (g x 0) + sgn (g x 1)) / 2
  let v : Vec m1 → ℤ := fun x => (sgn (g x 0) - sgn (g x 1)) / 2
  have hu_vals : ∀ x : Vec m1, u x = -1 ∨ u x = 0 ∨ u x = 1 := by
    intro x; simp only [u]; rcases zmod2_cases (g x 0) with h0 | h0 <;> rcases zmod2_cases (g x 1) with h1 | h1 <;> simp [h0, h1, sgn]
  have hv_vals : ∀ x : Vec m1, v x = -1 ∨ v x = 0 ∨ v x = 1 := by
    intro x; simp only [v]; rcases zmod2_cases (g x 0) with h0 | h0 <;> rcases zmod2_cases (g x 1) with h1 | h1 <;> simp [h0, h1, sgn]
  have huv_sq : ∀ x : Vec m1, (u x) ^ 2 + (v x) ^ 2 = 1 := by
    intro x; simp only [u, v]; rcases zmod2_cases (g x 0) with h0 | h0 <;> rcases zmod2_cases (g x 1) with h1 | h1 <;> rw [h0, h1] <;> decide
  -- Define `A(a) = W g (a, 0) = 2 * walsh u a` and `B(a) = W g (a, 1) = 2 * walsh v a`!
  let A : Vec m1 → ℤ := fun a => 2 * walsh u a
  let B : Vec m1 → ℤ := fun a => 2 * walsh v a
  have hA_eq : ∀ a : Vec m1,
      A a = ∑ x : Vec m1, (sgn (g x 0) + sgn (0 : ZMod 2) * sgn (g x 1)) * sgn (dotProduct a x) := by
    intro a
    simp only [A, walsh, Finset.mul_sum, sgn_zero, one_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [u]; rcases zmod2_cases (g x 0) with h0 | h0 <;> rcases zmod2_cases (g x 1) with h1 | h1 <;> simp [h0, h1, sgn]
  have hB_eq : ∀ a : Vec m1,
      B a = ∑ x : Vec m1, (sgn (g x 0) + sgn (1 : ZMod 2) * sgn (g x 1)) * sgn (dotProduct a x) := by
    intro a
    simp only [B, walsh, Finset.mul_sum, sgn_one]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [v]; rcases zmod2_cases (g x 0) with h0 | h0 <;> rcases zmod2_cases (g x 1) with h1 | h1 <;> simp [h0, h1, sgn]
  have hA_zero : A 0 = 0 := by
    rw [hA_eq]; simpa [sgn_zero, dotProduct_zero] using hg_bal
  have hA_spec : ∀ a : Vec m1, |A a| ≤ N + 4 ∧ (16 : ℤ) ∣ (A a - 8 * ((Q a).val : ℤ)) := by
    intro a
    have hs := hg_spec a 0
    rw [← hA_eq a] at hs
    simpa [N] using hs
  have hB_spec : ∀ a : Vec m1, |B a| ≤ N + 4 ∧ (16 : ℤ) ∣ (B a - 4 - 8 * ((Q a).val : ℤ)) := by
    intro a
    have hs := hg_spec a 1
    rw [← hB_eq a] at hs
    simp only [ZMod.val_one, Nat.cast_one, mul_one] at hs
    exact hs
  have hA_bd0 : ∀ a : Vec m1, Q a = 0 → |A a| ≤ N := fun a hq =>
    (bound_A_mod16 h16N (hA_spec a).1 (hA_spec a).2).1 hq
  have hA_bd1 : ∀ a : Vec m1, Q a = 1 → |A a| ≤ N - 8 := fun a hq =>
    (bound_A_mod16 h16N (hA_spec a).1 (hA_spec a).2).2 hq
  -- Energy sums `E0, E1`, zero count `h0`, deficits `L0, L1`, and inner product `S`:
  let h0 : ℤ := ((Finset.univ.filter (fun a : Vec m1 => A a = 0)).card : ℤ)
  have hh0_ge1 : 1 ≤ h0 := by
    have hmem : (0 : Vec m1) ∈ Finset.univ.filter (fun a : Vec m1 => A a = 0) := by
      simp [hA_zero]
    have hpos := Finset.card_pos.mpr ⟨0, hmem⟩
    omega
  let L0 : ℤ :=
    (∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q a = 0 ∧ A a ≠ 0), (N ^ 2 - (A a) ^ 2)) +
    (∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q a = 1), ((N - 8) ^ 2 - (A a) ^ 2))
  have hL0_nonneg : 0 ≤ L0 := by
    refine add_nonneg (Finset.sum_nonneg fun a ha => ?_) (Finset.sum_nonneg fun a ha => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have h1 := hA_bd0 a ha.1
      rw [← sq_abs (A a)]; nlinarith only [h1, hN_ge16, abs_nonneg (A a)]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have h1 := hA_bd1 a ha
      rw [← sq_abs (A a)]; nlinarith only [h1, hN_ge16, abs_nonneg (A a)]
  let L1 : ℤ := ∑ a : Vec m1, (N ^ 2 - 16 + 8 * (sgn (Q a) * B a) - (sgn (Q a) * B a) ^ 2)
  have hL1_nonneg : 0 ≤ L1 := Finset.sum_nonneg fun a _ =>
    nonneg_L1_term h16N (hB_spec a).1 (hB_spec a).2
  -- Equation (2): exact Parseval formula for `E0 = ∑ (A a)^2`!
  have hE0_parseval : ∑ a : Vec m1, (A a) ^ 2 = 2 * N ^ 2 * ((Finset.univ.filter (fun x : Vec m1 => u x ≠ 0)).card : ℤ) := by
    have h1 : ∑ a : Vec m1, (A a) ^ 2 = 4 * ∑ a : Vec m1, (walsh u a) ^ 2 := by
      simp only [A, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [h1, parseval, sum_sq_ternary u hu_vals]
    have h2 : (4 : ℤ) * (2 : ℤ) ^ m1 = 2 * N ^ 2 := by
      simp only [N, m1]
      rw [← pow_mul, show 2 * (2 : ℤ) ^ (n * 2) = (2 : ℤ) ^ (2 * n + 1) by
        rw [pow_succ, mul_comm n 2, mul_comm]]
      have h4 : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
      rw [h4, ← pow_add]; congr 1; omega
    rw [← mul_assoc, h2]
  have hE0_eq : ∑ a : Vec m1, (A a) ^ 2 =
      (2 : ℤ) ^ m1 * N ^ 2 - N ^ 2 * h0 - (16 * N - 64) * (wt Q : ℤ) - L0 := by
    -- Partition `Vec m1` into: `{Q=0 ∧ A=0}`, `{Q=0 ∧ A≠0}`, `{Q=1}` (note `Q=1 ⇒ A≠0` since `A ≡ 8 [16]`!).
    have hQ1_ne0 : ∀ a : Vec m1, Q a = 1 → A a ≠ 0 := by
      intro a hq h0a
      have h16 := (hA_spec a).2
      rw [h0a, hq, ZMod.val_one] at h16; norm_num at h16
    have hfilt0 : Finset.univ.filter (fun a : Vec m1 => A a = 0) =
        Finset.univ.filter (fun a : Vec m1 => Q a = 0 ∧ A a = 0) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ha; refine ⟨?_, ha⟩
        rcases zmod2_cases (Q a) with hqa | hqa
        · exact hqa
        · exact absurd ha (hQ1_ne0 a hqa)
      · exact fun h => h.2
    -- Express `∑ (N^2 - (A a)^2)` over all `a : Vec m1`:
    have hdiff : ∑ a : Vec m1, (N ^ 2 - (A a) ^ 2) =
        N ^ 2 * h0 + (16 * N - 64) * (wt Q : ℤ) + L0 := by
      -- Split `univ` by `Q a = 0` vs `Q a = 1`, then split `Q a = 0` by `A a = 0` vs `A a ≠ 0`!
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Vec m1 => Q a = 0)]
      have hQ1_set : Finset.univ.filter (fun a : Vec m1 => ¬ Q a = 0) =
          Finset.univ.filter (fun a : Vec m1 => Q a = 1) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_cases (Q a) with hqa | hqa <;> rw [hqa] <;> decide
      rw [hQ1_set]
      have hpart0 : ∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q a = 0), (N ^ 2 - (A a) ^ 2) =
          (∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q a = 0 ∧ A a = 0), (N ^ 2 - (A a) ^ 2)) +
          (∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q a = 0 ∧ A a ≠ 0), (N ^ 2 - (A a) ^ 2)) := by
        rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun a : Vec m1 => Q a = 0)) (fun a => A a = 0)]
        simp only [Finset.filter_filter]
      rw [hpart0]
      have hzero_term : ∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q a = 0 ∧ A a = 0), (N ^ 2 - (A a) ^ 2) =
          N ^ 2 * h0 := by
        have hcongr : ∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q a = 0 ∧ A a = 0), (N ^ 2 - (A a) ^ 2) =
            ∑ _a ∈ Finset.univ.filter (fun a : Vec m1 => Q a = 0 ∧ A a = 0), N ^ 2 :=
          Finset.sum_congr rfl fun a ha => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            rw [ha.2]; ring
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← hfilt0]; simp [h0, mul_comm]
      have hone_term : ∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q a = 1), (N ^ 2 - (A a) ^ 2) =
          (16 * N - 64) * (wt Q : ℤ) +
          ∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q a = 1), ((N - 8) ^ 2 - (A a) ^ 2) := by
        have hrew : ∀ a : Vec m1, N ^ 2 - (A a) ^ 2 = (16 * N - 64) + ((N - 8) ^ 2 - (A a) ^ 2) := fun a => by ring
        simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, wt]
        ring
      rw [hzero_term, hone_term]; simp only [L0]; ring
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat] at hdiff
    linarith
  -- Parseval on `E0 + E1 = N^4`:
  have hE0_add_E1 : (∑ a : Vec m1, (A a) ^ 2) + (∑ a : Vec m1, (B a) ^ 2) = N ^ 4 := by
    have h1 : (∑ a : Vec m1, (A a) ^ 2) + (∑ a : Vec m1, (B a) ^ 2) =
        4 * ((∑ a : Vec m1, (walsh u a) ^ 2) + (∑ a : Vec m1, (walsh v a) ^ 2)) := by
      have hu4 : ∑ a : Vec m1, (A a) ^ 2 = 4 * ∑ a : Vec m1, (walsh u a) ^ 2 := by
        simp only [A, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      have hv4 : ∑ a : Vec m1, (B a) ^ 2 = 4 * ∑ a : Vec m1, (walsh v a) ^ 2 := by
        simp only [B, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hu4, hv4]; ring
    rw [h1, parseval, parseval, ← mul_add, ← Finset.sum_add_distrib]
    simp_rw [huv_sq, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
    have h4 : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
    simp only [N, m1]
    rw [h4, ← pow_add, ← pow_add, ← pow_mul]
    congr 1; omega
  -- Equation (3): `S := ∑ a, B a * sgn (Q a) = 2 * ∑ x, v x * W Q x`!
  let S : ℤ := ∑ a : Vec m1, B a * sgn (Q a)
  have hS_dual : S = 2 * ∑ x : Vec m1, v x * W Q x := by
    simp only [S, B, W]
    have h1 : (∑ a : Vec m1, 2 * walsh v a * sgn (Q a)) =
        2 * ∑ a : Vec m1, sgn (Q a) * walsh v a := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [h1, walsh_inner]
    congr 1; refine Finset.sum_congr rfl fun x _ => mul_comm _ _
  have h8S_eq : 8 * S = 8 * N ^ 2 + 8 * (2 * N - 8) * (wt Q : ℤ) + N ^ 2 * h0 + L0 + L1 := by
    have hL1_exp : L1 = (2 : ℤ) ^ m1 * (N ^ 2 - 16) + 8 * S - ∑ a : Vec m1, (B a) ^ 2 := by
      simp only [L1]
      have hterm : ∀ a : Vec m1,
          N ^ 2 - 16 + 8 * (sgn (Q a) * B a) - (sgn (Q a) * B a) ^ 2 =
          (N ^ 2 - 16) + 8 * (B a * sgn (Q a)) - (B a) ^ 2 := by
        intro a
        have hsq : (sgn (Q a) * B a) ^ 2 = (B a) ^ 2 := by
          rw [mul_pow, sgn_sq, one_mul]
        rw [hsq]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, card_vec, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_pow, Nat.cast_ofNat]
      rfl
    have h2m1 : 2 * (2 : ℤ) ^ m1 = N ^ 2 := by
      simp only [N, m1]
      rw [← pow_succ', ← pow_mul]
      congr 1; omega
    have hN4 : N ^ 4 = 2 * (2 : ℤ) ^ m1 * N ^ 2 := by nlinarith
    have h16m1 : 16 * (2 : ℤ) ^ m1 = 8 * N ^ 2 := by linarith
    linarith
  -- Step 5 (Section 3.2): Classify `Q` and eliminate all `r < n - 1` (using `dot-proof-notes`'s exact `(3/16) q^2` bound!)
  rcases quadratic_classify_odd (by omega : 2 ≤ n) Q hQ_quad hQ0 with
    ⟨r, hr_le, hQ_L1, hQ_wt_dich, hQ_split⟩
  have hS_ub : S ≤ (2 : ℤ) ^ (2 * n + r) := by
    rw [hS_dual]
    have hle : ∑ x : Vec m1, v x * W Q x ≤ ∑ x : Vec m1, |W Q x| := by
      refine Finset.sum_le_sum fun x _ => ?_
      rcases hv_vals x with h | h | h
      · rw [h]; linarith [neg_le_abs (W Q x)]
      · rw [h, zero_mul]; exact abs_nonneg _
      · rw [h, one_mul]; exact le_abs_self _
    have h2pow : 2 * (2 : ℤ) ^ (m1 + r) = (2 : ℤ) ^ (2 * n + r) := by
      rw [← pow_succ']; congr 1; omega
    linarith [hQ_L1]
  have hr_eq : r = n - 1 := by
    by_contra hr_ne
    have hr_lt : r ≤ n - 2 := by omega
    by_cases hr0 : r = 0
    · -- `r = 0`: `8 * S ≥ 9 * N^2 > 8 * N^2 = 8 * 2^{2n}`!
      subst hr0
      have hS0 : S ≤ N ^ 2 := by
        simpa [N, pow_mul, mul_comm 2 n] using hS_ub
      have hNpos : 0 < N ^ 2 := by positivity
      have hwt_nn : 0 ≤ (wt Q : ℤ) := Nat.cast_nonneg _
      nlinarith only [h8S_eq, hS0, hNpos, hN_ge16, hwt_nn, hh0_ge1, hL0_nonneg, hL1_nonneg]
    · -- `1 ≤ r ≤ n - 2`: first get exact rank-dependent bound `2 * wt Q ≥ 2^{2n-1} - 2^{2n-1-r}`!
      have hwt_lb : (2 : ℤ) ^ m1 - (2 : ℤ) ^ (m1 - r) ≤ 2 * (wt Q : ℤ) := by
        have hW0 := W_zero_eq Q
        rcases hQ_wt_dich with h0q | habsq
        · have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ (m1 - r) := by positivity
          linarith
        · have hle : W Q 0 ≤ (2 : ℤ) ^ (m1 - r) := by linarith [le_abs_self (W Q 0)]
          linarith
      by_cases hr1 : r = 1
      · -- `r = 1`: `2 * wt Q ≥ 2^{2n-2}`, so `8 * S > 8 * (2N - 8) * 2^{2n-3} = 2*N^3 - 8*N^2 > 16*N^2 = 8 * 2^{2n+1}`!
        subst hr1
        have h2m1 : 2 * (2 : ℤ) ^ m1 = N ^ 2 := by
          simp only [N, m1]; rw [← pow_succ', ← pow_mul]; congr 1; omega
        have h2m1_1 : 4 * (2 : ℤ) ^ (m1 - 1) = N ^ 2 := by
          simp only [N, m1]
          have h4 : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
          rw [h4, ← pow_add, ← pow_mul]; congr 1; omega
        have hwt1 : N ^ 2 ≤ 8 * (wt Q : ℤ) := by linarith
        have hSub1 : S ≤ 2 * N ^ 2 := by
          have : (2 : ℤ) ^ (2 * n + 1) = 2 * N ^ 2 := by
            simp only [N]; rw [pow_succ, ← pow_mul, mul_comm 2 n]; ring
          linarith
        have hNpos : 0 < N ^ 2 := by positivity
        nlinarith only [h8S_eq, hwt1, hSub1, hNpos, hN_ge16, hh0_ge1, hL0_nonneg, hL1_nonneg]
      · -- `2 ≤ r ≤ n - 2`: `dot-proof-notes`'s exact bound `16 * wt Q ≥ 3 * N^2`!
        have hr2 : 2 ≤ r := by omega
        have h2m1 : 2 * (2 : ℤ) ^ m1 = N ^ 2 := by
          simp only [N, m1]; rw [← pow_succ', ← pow_mul]; congr 1; omega
        have h2m1_r : 8 * (2 : ℤ) ^ (m1 - r) ≤ N ^ 2 := by
          have hpow : (2 : ℤ) ^ (m1 - r) ≤ (2 : ℤ) ^ (m1 - 2) :=
            pow_le_pow_right₀ (by decide) (by omega)
          have h8 : 8 * (2 : ℤ) ^ (m1 - 2) = N ^ 2 := by
            simp only [N, m1]
            have : (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
            rw [this, ← pow_add, ← pow_mul]; congr 1; omega
          linarith
        have hwt2 : 3 * N ^ 2 ≤ 16 * (wt Q : ℤ) := by linarith
        have hSub2 : 4 * S ≤ N ^ 3 := by
          have hpow : (2 : ℤ) ^ (2 * n + r) ≤ (2 : ℤ) ^ (2 * n + (n - 2)) :=
            pow_le_pow_right₀ (by decide) (by omega)
          have h4eq : 4 * (2 : ℤ) ^ (2 * n + (n - 2)) = N ^ 3 := by
            simp only [N]
            have : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
            rw [this, ← pow_add, ← pow_mul]; congr 1; omega
          linarith
        have hNpos : 0 < N ^ 2 := by positivity
        nlinarith only [h8S_eq, hwt2, hSub2, hNpos, hN_ge16, hh0_ge1, hL0_nonneg, hL1_nonneg]
  -- Step 6 (Section 3.3): Radical splitting `Q(e(a, j)) = p(a) + lam * j` (`r = n - 1`)!
  rcases hQ_split hr_eq with ⟨eQ, p, lam, hp0, hp_bent, hQp⟩
  let m := n - 1
  have hm_ge3 : 3 ≤ m := by omega
  have h2m_eq : 2 * m = 2 * (n - 1) := rfl
  let M : ℤ := (2 : ℤ) ^ m
  have hN_eq : N = 2 * M := by
    simp only [N, M, m]; rw [← pow_succ']; congr 1; omega
  have hM_ge8 : 8 ≤ M := by
    have : (2 : ℤ) ^ 3 ≤ (2 : ℤ) ^ m := pow_le_pow_right₀ (by decide) hm_ge3
    linarith
  -- Pull back `u, v` along the adjoint of `eQ` so that Walsh transforms match `eQ` directly!
  -- Specifically, define `eAdj : Vec m1 ≃ₗ (Vec (2*m) × ZMod 2)` such that
  -- `dotProduct (eQ (a, j)) x = dotProduct a (eAdj x).1 + j * (eAdj x).2`!
  let adjQ : Vec m1 →ₗ[ZMod 2] (Vec (2 * m) × ZMod 2) :=
    { toFun := fun x =>
        (fun i => dotProduct (eQ (Pi.single i 1, 0)) x,
         dotProduct (eQ (0, 1)) x)
      map_add' := fun x₁ x₂ => by ext i <;> simp [dotProduct_add]
      map_smul' := fun c x => by ext i <;> simp [dotProduct_smul] }
  have hadjQ_dot : ∀ (a : Vec (2 * m)) (j : ZMod 2) (x : Vec m1),
      dotProduct (eQ (a, j)) x = dotProduct a (adjQ x).1 + j * (adjQ x).2 := by
    intro a j x
    have hsplit : (a, j) = (a, 0) + (0, j) := by ext <;> simp
    have h1 : dotProduct (eQ (a, 0)) x = dotProduct a (adjQ x).1 := by
      have ha : (a, (0 : ZMod 2)) = ∑ i : Fin (2 * m), a i • (Pi.single i (1 : ZMod 2), (0 : ZMod 2)) := by
        ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [ha, map_sum, sum_dotProduct]
      simp_rw [map_smul, smul_dotProduct, smul_eq_mul]
      simp only [dotProduct, adjQ, LinearMap.coe_mk, AddHom.coe_mk]
    have h2 : dotProduct (eQ (0, j)) x = j * (adjQ x).2 := by
      have hj : ((0 : Vec (2 * m)), j) = j • ((0 : Vec (2 * m)), (1 : ZMod 2)) := by ext <;> simp
      rw [hj, map_smul, smul_dotProduct, smul_eq_mul]; rfl
    rw [hsplit, map_add, add_dotProduct, h1, h2]
  have hadjQ_bij : Function.Bijective adjQ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx
      ext i
      have hdot : dotProduct (Pi.single i 1) x = 0 := by
        rcases eQ.surjective (Pi.single i 1) with ⟨⟨a, j⟩, haj⟩
        rw [← haj, hadjQ_dot, hx]; simp
      simpa [single_dotProduct] using hdot
    · simp only [Fintype.card_prod, card_vec, ZMod.card]
      rw [← pow_succ]; congr 1; omega
  let eAdjQ : Vec m1 ≃ (Vec (2 * m) × ZMod 2) := Equiv.ofBijective adjQ hadjQ_bij
  -- Define `vL, vR, uL, uR : Vec (2*m) → ℤ` in `{-1, 0, 1}`!
  let vL : Vec (2 * m) → ℤ := fun y => v (eAdjQ.symm (y, lam))
  let vR : Vec (2 * m) → ℤ := fun y => v (eAdjQ.symm (y, lam + 1))
  let uL : Vec (2 * m) → ℤ := fun y => u (eAdjQ.symm (y, lam))
  let uR : Vec (2 * m) → ℤ := fun y => u (eAdjQ.symm (y, lam + 1))
  have hvL_vals : ∀ y, vL y = -1 ∨ vL y = 0 ∨ vL y = 1 := fun y => hv_vals _
  have hvR_vals : ∀ y, vR y = -1 ∨ vR y = 0 ∨ vR y = 1 := fun y => hv_vals _
  have huL_vals : ∀ y, uL y = -1 ∨ uL y = 0 ∨ uL y = 1 := fun y => hu_vals _
  have huR_vals : ∀ y, uR y = -1 ∨ uR y = 0 ∨ uR y = 1 := fun y => hu_vals _
  -- Dual bent function `ε : Vec (2*m) → ZMod 2` defined by `W p y = M * sgn (ε y)`!
  let ε : Vec (2 * m) → ZMod 2 := fun y => if W p y = M then 0 else 1
  have hWp_ε : ∀ y : Vec (2 * m), W p y = M * sgn (ε y) := by
    intro y
    have hb := hp_bent y
    have hMpos : 0 ≤ M := by linarith only [hM_ge8]
    rcases (abs_eq hMpos).mp hb with hpos | hneg
    · simp only [ε, if_pos hpos, sgn_zero, mul_one]; exact hpos
    · have hne : W p y ≠ M := by linarith only [hneg, hM_ge8]
      simp only [ε, if_neg hne, sgn_one, mul_neg, mul_one]; exact hneg
  have hε_bent : IsBent ε := by
    intro a
    have hWε : M * W ε a = M ^ 2 * sgn (p a) := by
      have h1 : M * W ε a = walsh (W p) a := by
        change M * walsh (fun y => sgn (ε y)) a = walsh (W p) a
        simp only [walsh, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hWp_ε y]; ring
      rw [h1]
      change walsh (walsh (fun x => sgn (p x))) a = M ^ 2 * sgn (p a)
      rw [walsh_walsh]
      simp only [M]; rw [← pow_mul, mul_comm m 2]
    have hWeq : W ε a = M * sgn (p a) := by
      nlinarith only [hWε, hM_ge8]
    rw [hWeq, abs_mul, abs_sgn, mul_one, abs_of_nonneg (by linarith only [hM_ge8])]
  -- Express `walsh v (eQ (a, j))` and `walsh u (eQ (a, j))` in terms of `vL, vR, uL, uR`:
  have hwalsh_v_split : ∀ (a : Vec (2 * m)) (j : ZMod 2),
      walsh v (eQ (a, j)) = sgn (j * lam) * (walsh vL a + sgn j * walsh vR a) := by
    intro a j
    simp only [walsh]
    rw [← Equiv.sum_comp eAdjQ.symm]
    simp only [Fintype.sum_prod_type]
    have hpair : ∀ y : Vec (2 * m),
        (∑ k : ZMod 2, v (eAdjQ.symm (y, k)) * sgn (dotProduct (eQ (a, j)) (eAdjQ.symm (y, k)))) =
        sgn (j * lam) * (vL y * sgn (dotProduct a y) + sgn j * (vR y * sgn (dotProduct a y))) := by
      intro y
      have hsumk : ∀ φ : ZMod 2 → ℤ, (∑ k : ZMod 2, φ k) = φ lam + φ (lam + 1) := fun φ => by
        rcases zmod2_cases lam with hlam | hlam
        · rw [hlam, sum_zmod2]; simp
        · rw [hlam, sum_zmod2, add_comm]; simp [show (1 : ZMod 2) + 1 = 0 by decide]
      rw [hsumk]
      have ha1 : adjQ (eAdjQ.symm (y, lam)) = (y, lam) := eAdjQ.apply_symm_apply (y, lam)
      have ha2 : adjQ (eAdjQ.symm (y, lam + 1)) = (y, lam + 1) := eAdjQ.apply_symm_apply (y, lam + 1)
      rw [hadjQ_dot, hadjQ_dot, ha1, ha2]
      simp only [vL, vR, mul_add, mul_one, sgn_add]
      ring
    simp_rw [hpair, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hwalsh_u_split : ∀ (a : Vec (2 * m)) (j : ZMod 2),
      walsh u (eQ (a, j)) = sgn (j * lam) * (walsh uL a + sgn j * walsh uR a) := by
    intro a j
    simp only [walsh]
    rw [← Equiv.sum_comp eAdjQ.symm]
    simp only [Fintype.sum_prod_type]
    have hpair : ∀ y : Vec (2 * m),
        (∑ k : ZMod 2, u (eAdjQ.symm (y, k)) * sgn (dotProduct (eQ (a, j)) (eAdjQ.symm (y, k)))) =
        sgn (j * lam) * (uL y * sgn (dotProduct a y) + sgn j * (uR y * sgn (dotProduct a y))) := by
      intro y
      have hsumk : ∀ φ : ZMod 2 → ℤ, (∑ k : ZMod 2, φ k) = φ lam + φ (lam + 1) := fun φ => by
        rcases zmod2_cases lam with hlam | hlam
        · rw [hlam, sum_zmod2]; simp
        · rw [hlam, sum_zmod2, add_comm]; simp [show (1 : ZMod 2) + 1 = 0 by decide]
      rw [hsumk]
      have ha1 : adjQ (eAdjQ.symm (y, lam)) = (y, lam) := eAdjQ.apply_symm_apply (y, lam)
      have ha2 : adjQ (eAdjQ.symm (y, lam + 1)) = (y, lam + 1) := eAdjQ.apply_symm_apply (y, lam + 1)
      rw [hadjQ_dot, hadjQ_dot, ha1, ha2]
      simp only [uL, uR, mul_add, mul_one, sgn_add]
      ring
    simp_rw [hpair, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Define `z`, `w`, `sR` (counts on `Vec (2*m)`):
  let z : ℤ := ((Finset.univ.filter (fun y : Vec (2 * m) => vL y = 0)).card : ℤ)
  let w : ℤ := ((Finset.univ.filter (fun y : Vec (2 * m) => vL y = -sgn (ε y))).card : ℤ)
  let sR : ℤ := ((Finset.univ.filter (fun y : Vec (2 * m) => vR y ≠ 0)).card : ℤ)
  have hz_nn : 0 ≤ z := Nat.cast_nonneg _
  have hw_nn : 0 ≤ w := Nat.cast_nonneg _
  have hsR_nn : 0 ≤ sR := Nat.cast_nonneg _
  -- Exact value of `∑ y, vL y * sgn (ε y) = M^2 - z - 2*w`!
  have hvL_inner : ∑ y : Vec (2 * m), vL y * sgn (ε y) = M ^ 2 - z - 2 * w := by
    have hterm : ∀ y : Vec (2 * m),
        vL y * sgn (ε y) =
          1 - (if vL y = 0 then (1 : ℤ) else 0) - 2 * (if vL y = -sgn (ε y) then (1 : ℤ) else 0) := by
      intro y
      rcases hvL_vals y with h | h | h <;> rcases zmod2_cases (ε y) with hε | hε <;> simp [h, hε, sgn]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_pow, Nat.cast_ofNat]
    have hM2 : (2 : ℤ) ^ (2 * m) = M ^ 2 := by simp only [M]; rw [← pow_mul, mul_comm]
    rw [hM2]
  -- Exact value of `S = 4 * M * (M^2 - z - 2*w)`!
  have hS_split : S = 4 * M * (M ^ 2 - z - 2 * w) := by
    simp only [S]
    rw [← Equiv.sum_comp eQ.toEquiv]
    simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type, B]
    have hterm : ∀ a : Vec (2 * m),
        (∑ j : ZMod 2, 2 * walsh v (eQ (a, j)) * sgn (Q (eQ (a, j)))) =
        4 * sgn (p a) * walsh vL a := by
      intro a
      rw [sum_zmod2, hQp, hQp, hwalsh_v_split, hwalsh_v_split]
      rcases zmod2_cases lam with hlam | hlam <;>
        simp [hlam, sgn_zero, sgn_one, sgn_add] <;> ring
    simp_rw [hterm]
    have hinner : ∑ a : Vec (2 * m), sgn (p a) * walsh vL a = M * (M ^ 2 - z - 2 * w) := by
      rw [walsh_inner]
      have h2 : ∑ y : Vec (2 * m), walsh (fun a => sgn (p a)) y * vL y =
          M * ∑ y : Vec (2 * m), vL y * sgn (ε y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        change W p y * vL y = M * (vL y * sgn (ε y))
        rw [hWp_ε y]; ring
      rw [h2, hvL_inner]
    have h4mul : ∑ a : Vec (2 * m), 4 * sgn (p a) * walsh vL a =
        4 * ∑ a : Vec (2 * m), sgn (p a) * walsh vL a := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [h4mul, hinner]; ring
  -- Express `wt Q = M^2 + σ * M` with `σ ∈ {-1, 0, 1}`!
  have hWQ0_split : W Q 0 = (if lam = 0 then 2 * W p 0 else 0) := by
    simp only [W, walsh, zero_dotProduct, sgn_zero, mul_one]
    rw [← Equiv.sum_comp eQ.toEquiv]
    simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
    have hterm : ∀ a : Vec (2 * m),
        (∑ j : ZMod 2, sgn (Q (eQ (a, j)))) =
        sgn (p a) * (1 + sgn lam) := by
      intro a
      rw [sum_zmod2, hQp, hQp, mul_zero, add_zero, mul_one, sgn_add]; ring
    simp_rw [hterm, ← Finset.sum_mul]
    rcases zmod2_cases lam with hlam | hlam
    · simp only [hlam, sgn_zero, ↓reduceIte]; ring
    · simp [hlam, sgn_one]
  let σ : ℤ := if lam = 0 then -sgn (ε 0) else 0
  have hσ_vals : σ = -1 ∨ σ = 0 ∨ σ = 1 := by
    simp only [σ]; split_ifs
    · rcases zmod2_cases (ε 0) with h | h <;> simp [h, sgn]
    · right; left; rfl
  have hwtQ_σ : (wt Q : ℤ) = M ^ 2 + σ * M := by
    have h0q := W_zero_eq Q
    rw [hWQ0_split, hWp_ε 0] at h0q
    have h2m1 : (2 : ℤ) ^ m1 = 2 * M ^ 2 := by
      simp only [M, m1, m]; rw [← pow_mul, ← pow_succ']; congr 1; omega
    simp only [σ]
    split_ifs at h0q ⊢ <;> nlinarith only [h0q, h2m1]
  -- Equation (4) in exact integer form:
  have hEq4 : 32 * M * (z + 2 * w) ≤ 32 * M ^ 2 * (1 - σ) + 64 * M * σ - (4 * M ^ 2 * h0 + L0) := by
    have h1 : 8 * S = 32 * M ^ 3 - 32 * M * (z + 2 * w) := by rw [hS_split]; ring
    have h2 : 8 * N ^ 2 + 8 * (2 * N - 8) * (wt Q : ℤ) + N ^ 2 * h0 + L0 + L1 =
        32 * M ^ 2 + 8 * (4 * M - 8) * (M ^ 2 + σ * M) + 4 * M ^ 2 * h0 + L0 + L1 := by
      rw [hN_eq, hwtQ_σ]; ring
    linarith
  -- Equation (5) in exact integer form: `8 * M^2 * sR = ...`!
  have hEq5 : 8 * M ^ 2 * sR =
      8 * M ^ 2 * (4 * M - 8 + 4 * σ + z) - 64 * M * σ + (4 * M ^ 2 * h0 + L0) := by
    -- Relate `|supp(u)| + |supp(vL)| + |supp(vR)| = 2 * M^2`:
    have hcard_u : ((Finset.univ.filter (fun x : Vec m1 => u x ≠ 0)).card : ℤ) =
        2 * M ^ 2 - ((M ^ 2 - z) + sR) := by
      have htot : ∑ x : Vec m1, ((u x) ^ 2 + (v x) ^ 2) = 2 * M ^ 2 := by
        simp_rw [huv_sq, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, mul_one,
          Nat.cast_pow, Nat.cast_ofNat]
        simp only [M, m1, m]; rw [← pow_mul, ← pow_succ']; congr 1; omega
      rw [Finset.sum_add_distrib, sum_sq_ternary u hu_vals] at htot
      have hv_split : ∑ x : Vec m1, (v x) ^ 2 = (M ^ 2 - z) + sR := by
        rw [← Equiv.sum_comp eAdjQ.symm, Fintype.sum_prod_type]
        have hpair : ∀ y : Vec (2 * m), (∑ k : ZMod 2, (v (eAdjQ.symm (y, k))) ^ 2) =
            (vL y) ^ 2 + (vR y) ^ 2 := fun y => by
          rcases zmod2_cases lam with hlam | hlam
          · rw [sum_zmod2]; simp [hlam, vL, vR]
          · rw [sum_zmod2, add_comm]; simp [hlam, vL, vR, show (1 : ZMod 2) + 1 = 0 by decide]
        simp_rw [hpair, Finset.sum_add_distrib, sum_sq_ternary vL hvL_vals, sum_sq_ternary vR hvR_vals]
        have hcomp : ((Finset.univ.filter (fun y : Vec (2 * m) => vL y ≠ 0)).card : ℤ) = M ^ 2 - z := by
          have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Vec (2 * m)))
            (fun y => vL y = 0) (fun _ => (1 : ℤ))
          simp only [Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, mul_one,
            Nat.cast_pow, Nat.cast_ofNat] at hsum
          have hM2 : (2 : ℤ) ^ (2 * m) = M ^ 2 := by simp only [M]; rw [← pow_mul, mul_comm]
          linarith only [hsum, hM2]
        rw [hcomp]
      linarith
    have h2m1 : (2 : ℤ) ^ m1 = 2 * M ^ 2 := by
      simp only [M, m1, m]; rw [← pow_mul, ← pow_succ']; congr 1; omega
    have hE0_comb : 8 * M ^ 2 * ((Finset.univ.filter (fun x : Vec m1 => u x ≠ 0)).card : ℤ) =
        8 * M ^ 4 - 4 * M ^ 2 * h0 - (32 * M - 64) * (M ^ 2 + σ * M) - L0 := by
      have h1 := hE0_parseval
      have h2 := hE0_eq
      rw [hN_eq] at h1
      rw [hN_eq, h2m1, hwtQ_σ] at h2
      linarith only [h1, h2]
    rw [hcard_u] at hE0_comb
    linarith
  -- Equation (6) in exact integer form: `M^2 * sR ≤ 4 * M^2 + (2 * M^2 + 4 * M) * (z + 2*w) - M^2 * z`!
  have hEq6 : M ^ 2 * sR ≤ 4 * M ^ 2 + (2 * M ^ 2 + 4 * M) * (z + 2 * w) - M ^ 2 * z := by
    have hsum_abs_le : ∀ a : Vec (2 * m), |walsh vL a| + |walsh vR a| ≤ M + 2 := by
      intro a
      have h0 := (hB_spec (eQ (a, 0))).1
      have h1 := (hB_spec (eQ (a, 1))).1
      simp only [B] at h0 h1
      rw [hwalsh_v_split, zero_mul, sgn_zero, one_mul, one_mul] at h0
      rw [hwalsh_v_split, one_mul, sgn_one] at h1
      rw [abs_mul, abs_mul, abs_sgn, one_mul] at h1
      rw [abs_mul] at h0
      have habs2 : |(2 : ℤ)| = 2 := by decide
      rw [habs2, hN_eq] at h0 h1
      have hle0 : |walsh vL a + walsh vR a| ≤ M + 2 := by linarith
      have hle1 : |walsh vL a - walsh vR a| ≤ M + 2 := by
        simpa [sub_eq_add_neg] using (by linarith : |walsh vL a + -1 * walsh vR a| ≤ M + 2)
      rw [abs_le] at hle0 hle1
      cases abs_cases (walsh vL a) <;> cases abs_cases (walsh vR a) <;> linarith
    have hpt : ∀ a : Vec (2 * m),
        (walsh vR a) ^ 2 ≤ (M + 2) ^ 2 - 2 * (M + 2) * |walsh vL a| + (walsh vL a) ^ 2 := by
      intro a
      have h1 := hsum_abs_le a
      have h2 : 0 ≤ M + 2 - |walsh vL a| := by linarith [abs_nonneg (walsh vR a)]
      have h3 : (walsh vR a) ^ 2 ≤ (M + 2 - |walsh vL a|) ^ 2 := by
        rw [← sq_abs (walsh vR a)]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      have h4 : (M + 2 - |walsh vL a|) ^ 2 = (M + 2) ^ 2 - 2 * (M + 2) * |walsh vL a| + (walsh vL a) ^ 2 := by
        rw [sub_sq, sq_abs]
      linarith
    have hsum_pt := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hpt a
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      card_vec, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_pow, Nat.cast_ofNat] at hsum_pt
    have hM2 : (2 : ℤ) ^ (2 * m) = M ^ 2 := by simp only [M]; rw [← pow_mul, mul_comm]
    rw [hM2] at hsum_pt
    have hPvR : ∑ a : Vec (2 * m), (walsh vR a) ^ 2 = M ^ 2 * sR := by
      rw [parseval, sum_sq_ternary vR hvR_vals, hM2]
    have hPvL : ∑ a : Vec (2 * m), (walsh vL a) ^ 2 = M ^ 2 * (M ^ 2 - z) := by
      rw [parseval, sum_sq_ternary vL hvL_vals, hM2]
      congr 1
      have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Vec (2 * m)))
        (fun y => vL y = 0) (fun _ => (1 : ℤ))
      simp only [Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat] at hsum
      linarith only [hsum, hM2]
    have hL1_vL : M * (M ^ 2 - z - 2 * w) ≤ ∑ a : Vec (2 * m), |walsh vL a| := by
      calc M * (M ^ 2 - z - 2 * w)
          = ∑ a : Vec (2 * m), sgn (p a) * walsh vL a := by
            rw [walsh_inner]
            have h2 : ∑ y : Vec (2 * m), walsh (fun a => sgn (p a)) y * vL y =
                M * ∑ y : Vec (2 * m), vL y * sgn (ε y) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              change W p y * vL y = M * (vL y * sgn (ε y))
              rw [hWp_ε y]; ring
            rw [h2, hvL_inner]
        _ ≤ ∑ a : Vec (2 * m), |walsh vL a| := by
            refine Finset.sum_le_sum fun a _ => ?_
            rcases zmod2_cases (p a) with hpa | hpa
            · simp [hpa, sgn_zero, le_abs_self]
            · simp [hpa, sgn_one, neg_le_abs]
    rw [hPvR, hPvL] at hsum_pt
    nlinarith only [hsum_pt, hL1_vL, hM_ge8]
  -- Eliminate `σ = 0` and `σ = 1`, and derive the exact Master Inequality (7) for `σ = -1`!
  -- Multiply `hEq6` by `8` and combine with `hEq5`:
  have hcomb :
      8 * M ^ 2 * (4 * M - 8 + 4 * σ + z) - 64 * M * σ + (4 * M ^ 2 * h0 + L0) ≤
      32 * M ^ 2 + (16 * M ^ 2 + 32 * M) * (z + 2 * w) - 8 * M ^ 2 * z := by
    linarith only [hEq5, hEq6]
  -- Multiply `hcomb` by `2` so `2 * (16*M^2 + 32*M) * (z + 2*w) = (M + 2) * (32 * M * (z + 2*w))`!
  have hElim :
      2 * (8 * M ^ 2 * (4 * M - 8 + 4 * σ + z) - 64 * M * σ + (4 * M ^ 2 * h0 + L0)) ≤
      2 * (32 * M ^ 2 - 8 * M ^ 2 * z) +
        (M + 2) * (32 * M ^ 2 * (1 - σ) + 64 * M * σ - (4 * M ^ 2 * h0 + L0)) := by
    have hmul2 : 2 * (8 * M ^ 2 * (4 * M - 8 + 4 * σ + z) - 64 * M * σ + (4 * M ^ 2 * h0 + L0)) ≤
        2 * (32 * M ^ 2 - 8 * M ^ 2 * z) + (M + 2) * (32 * M * (z + 2 * w)) := by
      have hlin : 2 * ((16 * M ^ 2 + 32 * M) * (z + 2 * w)) = (M + 2) * (32 * M * (z + 2 * w)) := by ring
      linarith only [hcomb, hlin]
    have hsub4 := mul_le_mul_of_nonneg_left hEq4 (by linarith only [hM_ge8] : 0 ≤ M + 2)
    linarith only [hmul2, hsub4]
  have hM2_pos : 0 < M ^ 2 := by positivity
  have hM3_ge : 8 * M ^ 2 ≤ M ^ 3 := by nlinarith only [hM_ge8, hM2_pos]
  have hM_term : 4 * M ^ 2 ≤ 4 * M ^ 2 * h0 + L0 := by nlinarith only [hM2_pos, hh0_ge1, hL0_nonneg]
  have hzm2_nn : 0 ≤ M ^ 2 * z := by nlinarith only [hM2_pos, hz_nn]
  have hσ_neg1 : σ = -1 := by
    have hmul_term : (M + 4) * (4 * M ^ 2) ≤ (M + 4) * (4 * M ^ 2 * h0 + L0) :=
      mul_le_mul_of_nonneg_left hM_term (by linarith only [hM_ge8])
    rcases hσ_vals with h | h | h
    · exact h
    · rw [h] at hElim
      have h12 : 12 * (4 * M ^ 2) ≤ (M + 4) * (4 * M ^ 2) := by nlinarith only [hM_ge8, hM2_pos]
      nlinarith only [hElim, hM3_ge, hzm2_nn, hmul_term, h12, hM2_pos]
    · rw [h] at hElim
      have h12 : 12 * (4 * M ^ 2) ≤ (M + 4) * (4 * M ^ 2) := by nlinarith only [hM_ge8, hM2_pos]
      have hM8 : 8 * M ≤ M ^ 2 := by nlinarith only [hM_ge8]
      nlinarith only [hElim, hM3_ge, hzm2_nn, hmul_term, h12, hM8, hM2_pos]
  -- Master Inequality (7) cleared of denominators (`32*M^2*z + (M+4)*(4*M^2*h0 + L0) ≤ 320*M^2 - 256*M`)!
  have hMaster7 :
      32 * M ^ 2 * z + (M + 4) * (4 * M ^ 2 * h0 + L0) ≤ 320 * M ^ 2 - 256 * M := by
    rw [hσ_neg1] at hElim
    linarith only [hElim]
  -- Step 7 (Section 3.4): Immediate contradiction for all `n ≥ 8` (`M ≥ 128`)!
  have hn_le7 : n ≤ 7 := by
    by_contra hgt
    have hM128 : 128 ≤ M := by
      have : (2 : ℤ) ^ 7 ≤ (2 : ℤ) ^ m := pow_le_pow_right₀ (by decide) (by omega)
      linarith
    have hmul132 : 132 * (4 * M ^ 2) ≤ (M + 4) * (4 * M ^ 2 * h0 + L0) := by
      calc 132 * (4 * M ^ 2) ≤ (M + 4) * (4 * M ^ 2) := by nlinarith only [hM128, hM2_pos]
        _ ≤ (M + 4) * (4 * M ^ 2 * h0 + L0) := mul_le_mul_of_nonneg_left hM_term (by linarith only [hM128])
    nlinarith only [hMaster7, hmul132, hzm2_nn, hM128, hM2_pos]
  -- For `n ∈ {4, 5, 6, 7}` (`M ∈ {8, 16, 32, 64}`) with `σ = -1`:
  -- First deduce `lam = 0` and `ε 0 = 0`, so `Q(eQ(a, j)) = p(a)` and `W p 0 = M`!
  have hlam0 : lam = 0 := by
    by_contra hne
    have : σ = 0 := by simp [σ, hne]
    linarith
  have hε0 : ε 0 = 0 := by
    have hσeq : σ = -sgn (ε 0) := by simp [σ, hlam0]
    rcases zmod2_cases (ε 0) with h | h
    · exact h
    · rw [h, sgn_one] at hσeq; linarith
  have hWp0 : W p 0 = M := by rw [hWp_ε 0, hε0, sgn_zero, mul_one]
  -- Show `4 ∣ walsh uL a` for all `a : Vec (2*m)`!
  have h4_uL : ∀ a : Vec (2 * m), (4 : ℤ) ∣ walsh uL a := by
    intro a
    have hA0 := (hA_spec (eQ (a, 0))).2
    have hA1 := (hA_spec (eQ (a, 1))).2
    rw [hQp, hlam0] at hA0 hA1
    simp only [zero_mul, add_zero] at hA0 hA1
    have hsum16 : (16 : ℤ) ∣ (A (eQ (a, 0)) + A (eQ (a, 1))) := by
      rcases hA0 with ⟨t0, ht0⟩
      rcases hA1 with ⟨t1, ht1⟩
      exact ⟨t0 + t1 + ((p a).val : ℤ), by linarith⟩
    have hsum_eq : A (eQ (a, 0)) + A (eQ (a, 1)) = 4 * walsh uL a := by
      simp only [A, hwalsh_u_split, hlam0, mul_zero, sgn_zero, sgn_one]; ring
    rw [hsum_eq] at hsum16
    rcases hsum16 with ⟨t, ht⟩
    exact ⟨t, by linarith⟩
  -- Note `z = #{y : uL y ≠ 0}` since `uL^2 + vL^2 = 1`!
  have hz_eq_uL : ((Finset.univ.filter (fun y : Vec (2 * m) => uL y ≠ 0)).card : ℤ) = z := by
    congr 1; congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, uL, vL]
    have hsq := huv_sq (eAdjQ.symm (y, lam))
    rcases hu_vals (eAdjQ.symm (y, lam)) with hu | hu | hu <;>
    rcases hv_vals (eAdjQ.symm (y, lam)) with hv | hv | hv <;>
    (rw [hu, hv] at hsq ⊢; simp; try omega)
  have hz_even_ne2 := four_dvd_walsh_ternary_card uL huL_vals h4_uL
  -- Deduce `z = 0`!
  have hz_zero : z = 0 := by
    -- Bound `z ≤ 7` (from `32*M^2*z + (M+4)*4*M^2 ≤ 320*M^2 - 256*M` and `(M-6)^2 + 28 > 0`)!
    have hz_le7 : z ≤ 7 := by
      have hquad : 0 < 4 * M * ((M - 6) ^ 2 + 28) := by positivity
      have hmul_term : (M + 4) * (4 * M ^ 2) ≤ (M + 4) * (4 * M ^ 2 * h0 + L0) :=
        mul_le_mul_of_nonneg_left hM_term (by linarith only [hM_ge8])
      have hlt8 : 32 * M ^ 2 * z < 256 * M ^ 2 := by
        nlinarith only [hMaster7, hmul_term, hquad]
      have hz8 : z < 8 := by nlinarith only [hlt8, hM2_pos]
      omega
    have hz_even : Even (Finset.univ.filter (fun y : Vec (2 * m) => uL y ≠ 0)).card := hz_even_ne2.1
    have hz_ne2 : (Finset.univ.filter (fun y : Vec (2 * m) => uL y ≠ 0)).card ≠ 2 := hz_even_ne2.2
    by_contra hz_ne0
    have hz_ge4 : 4 ≤ z := by
      rcases hz_even with ⟨k, hk⟩
      omega
    have hz_le6 : z ≤ 6 := by
      rcases hz_even with ⟨k, hk⟩
      omega
    -- If `n = 7` (`M = 64`), `hMaster7` gives `32*64^2*4 + 68*4*64^2 ≤ 320*64^2 - 256*64`, impossible!
    have hM_le32 : M ≤ 32 := by
      by_contra hgt
      have hM64 : 64 ≤ M := by
        have hm_ge6 : 6 ≤ m := by
          by_contra hlt
          have hle : (2 : ℤ) ^ m ≤ (2 : ℤ) ^ 5 := pow_le_pow_right₀ (by decide) (by omega)
          have hMle : M ≤ 32 := by simpa [M] using hle
          exact hgt hMle
        have hm6 : m = 6 := by omega
        simp [M, hm6]
      have hmul68 : 68 * (4 * M ^ 2) ≤ (M + 4) * (4 * M ^ 2 * h0 + L0) := by
        calc 68 * (4 * M ^ 2) ≤ (M + 4) * (4 * M ^ 2) := by nlinarith only [hM64, hM2_pos]
          _ ≤ (M + 4) * (4 * M ^ 2 * h0 + L0) := mul_le_mul_of_nonneg_left hM_term (by linarith only [hM64])
      have h32z : 128 * M ^ 2 ≤ 32 * M ^ 2 * z := by nlinarith only [hz_ge4, hM2_pos]
      nlinarith only [hMaster7, hmul68, h32z, hM64, hM2_pos]
    -- Now `M ∈ {8, 16, 32}` and `z ∈ {4, 6}`: prove Lemma 5 + uniform energy-loss contradiction!
    -- Identity: `2 * ∑_{p a = 0} (walsh uL a)^2 = M^2 * z + ∑ x, ∑ y, uL x * uL y * W p (x + y)`
    have hL5_id : 2 * ∑ a ∈ Finset.univ.filter (fun a : Vec (2 * m) => p a = 0), (walsh uL a) ^ 2 =
        M ^ 2 * z + ∑ x : Vec (2 * m), ∑ y : Vec (2 * m), uL x * uL y * W p (x + y) := by
      have h1 : 2 * ∑ a ∈ Finset.univ.filter (fun a : Vec (2 * m) => p a = 0), (walsh uL a) ^ 2 =
          ∑ a : Vec (2 * m), (1 + sgn (p a)) * (walsh uL a) ^ 2 := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Vec (2 * m) => p a = 0)]
        have hpos_part : ∑ a ∈ Finset.univ.filter (fun a : Vec (2 * m) => p a = 0),
            (1 + sgn (p a)) * (walsh uL a) ^ 2 =
            ∑ a ∈ Finset.univ.filter (fun a : Vec (2 * m) => p a = 0), 2 * (walsh uL a) ^ 2 :=
          Finset.sum_congr rfl fun a ha => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            rw [ha, sgn_zero]; ring
        have hzero_part : ∑ a ∈ Finset.univ.filter (fun a : Vec (2 * m) => ¬ p a = 0),
            (1 + sgn (p a)) * (walsh uL a) ^ 2 = 0 :=
          Finset.sum_eq_zero fun a ha => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            rcases zmod2_cases (p a) with h | h
            · exact absurd h ha
            · rw [h, sgn_one]; ring
        rw [hpos_part, hzero_part, add_zero]
      rw [h1]
      have hsplit : ∑ a : Vec (2 * m), (1 + sgn (p a)) * (walsh uL a) ^ 2 =
          (∑ a : Vec (2 * m), (walsh uL a) ^ 2) + ∑ a : Vec (2 * m), sgn (p a) * (walsh uL a) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hsplit]
      have hfirst : ∑ a : Vec (2 * m), (walsh uL a) ^ 2 = M ^ 2 * z := by
        rw [parseval, sum_sq_ternary uL huL_vals, hz_eq_uL]
        simp only [M]; rw [← pow_mul, mul_comm m 2]
      have hsecond : ∑ a : Vec (2 * m), sgn (p a) * (walsh uL a) ^ 2 =
          ∑ x : Vec (2 * m), ∑ y : Vec (2 * m), uL x * uL y * W p (x + y) := by
        have hexp : ∀ a : Vec (2 * m), sgn (p a) * (walsh uL a) ^ 2 =
            ∑ x : Vec (2 * m), ∑ y : Vec (2 * m),
              uL x * uL y * (sgn (p a) * sgn (dotProduct (x + y) a)) := by
          intro a
          simp only [sq, walsh, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [add_dotProduct, dotProduct_comm_vec x a, dotProduct_comm_vec y a, sgn_add]
          ring
        simp_rw [hexp]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.mul_sum]
        rfl
      rw [hfirst, hsecond]
    -- Lower bound `∑ x, ∑ y, uL x * uL y * W p (x + y) ≥ M * (2*z - z^2)`!
    have hL5_lb : M * (2 * z - z ^ 2) ≤
        ∑ x : Vec (2 * m), ∑ y : Vec (2 * m), uL x * uL y * W p (x + y) := by
      have hpt : ∀ x y : Vec (2 * m),
          (if x = y then M * (uL x) ^ 2 else -M * ((uL x) ^ 2 * (uL y) ^ 2)) ≤
            uL x * uL y * W p (x + y) := by
        intro x y
        by_cases hxy : x = y
        · subst hxy
          rw [if_pos rfl, vec_add_self, hWp0]; linarith [show uL x * uL x * M = M * (uL x) ^ 2 by ring]
        · rw [if_neg hxy]
          have hWbd := hp_bent (x + y)
          have hle : -M ≤ W p (x + y) ∧ W p (x + y) ≤ M := abs_le.mp (le_of_eq hWbd)
          rcases huL_vals x with hx | hx | hx <;> rcases huL_vals y with hy | hy | hy <;>
            simp [hx, hy] <;> linarith
      have hsum_le := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
        Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt x y
      have hlhs : (∑ x : Vec (2 * m), ∑ y : Vec (2 * m),
          if x = y then M * (uL x) ^ 2 else -M * ((uL x) ^ 2 * (uL y) ^ 2)) = M * (2 * z - z ^ 2) := by
        have hrew : ∀ x y : Vec (2 * m),
            (if x = y then M * (uL x) ^ 2 else -M * ((uL x) ^ 2 * (uL y) ^ 2)) =
            (if x = y then 2 * M * (uL x) ^ 2 else 0) - M * ((uL x) ^ 2 * (uL y) ^ 2) := by
          intro x y
          by_cases hxy : x = y
          · subst hxy
            rw [if_pos rfl, if_pos rfl]
            rcases huL_vals x with hx | hx | hx <;> simp [hx] <;> ring
          · rw [if_neg hxy, if_neg hxy, zero_sub]; ring
        simp_rw [hrew]
        simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          ← Finset.mul_sum, ← Finset.sum_mul, sum_sq_ternary uL huL_vals, hz_eq_uL]
        ring
      linarith
    -- Every nonzero `walsh uL a` has `|walsh uL a| = 4` (since `4 ∣ walsh uL a` and `|walsh uL a| ≤ z ≤ 6`)!
    let S4 := Finset.univ.filter (fun a : Vec (2 * m) => p a = 0 ∧ walsh uL a ≠ 0)
    have hS4_card : M ^ 2 * z + M * (2 * z - z ^ 2) ≤ 32 * (S4.card : ℤ) := by
      have hterm : ∀ a ∈ Finset.univ.filter (fun a : Vec (2 * m) => p a = 0),
          (walsh uL a) ^ 2 = if walsh uL a ≠ 0 then (16 : ℤ) else 0 := by
        intro a _
        by_cases h0a : walsh uL a = 0
        · simp [h0a]
        · rw [if_pos h0a]
          have hbd : |walsh uL a| ≤ z := by
            calc |walsh uL a| ≤ ∑ y : Vec (2 * m), |uL y * sgn (dotProduct a y)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ y : Vec (2 * m), (uL y) ^ 2 := by
                  refine Finset.sum_congr rfl fun y _ => ?_
                  rw [abs_mul, abs_sgn, mul_one]
                  rcases huL_vals y with h | h | h <;> simp [h]
              _ = z := by rw [sum_sq_ternary uL huL_vals, hz_eq_uL]
          rcases h4_uL a with ⟨k, hk⟩
          rw [hk] at h0a hbd ⊢
          have habs4 : |4 * k| = 4 * |k| := by rw [abs_mul]; norm_num
          rw [habs4] at hbd
          have hk_ne : k ≠ 0 := by omega
          have hk_ge1 : 1 ≤ |k| := by
            rcases lt_or_gt_of_ne hk_ne with h | h
            · rw [abs_of_neg h]; omega
            · rw [abs_of_pos h]; omega
          have hk1 : |k| = 1 := by omega
          have hsq : k ^ 2 = 1 := by rw [← sq_abs, hk1]; norm_num
          nlinarith only [hsq]
      have hsum16 : ∑ a ∈ Finset.univ.filter (fun a : Vec (2 * m) => p a = 0), (walsh uL a) ^ 2 =
          16 * (S4.card : ℤ) := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
        change (S4.card : ℤ) * 16 = 16 * (S4.card : ℤ)
        ring
      linarith only [hL5_id, hL5_lb, hsum16]
    -- Every `a ∈ S4` contributes at least `64 * M - 256` to `4 * M^2 * h0 + L0`!
    have hEnergy_S4 : (S4.card : ℤ) * (64 * M - 256) ≤ 4 * M ^ 2 * h0 + L0 := by
      -- First show `∑_{Q x = 0} (4*M^2 - (A x)^2) ≤ 4*M^2*h0 + L0`:
      have hQ0_le : ∑ x ∈ Finset.univ.filter (fun x : Vec m1 => Q x = 0), (4 * M ^ 2 - (A x) ^ 2) ≤
          4 * M ^ 2 * h0 + L0 := by
        have hN2 : N ^ 2 = 4 * M ^ 2 := by rw [hN_eq]; ring
        have hnonneg_Q1 : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x : Vec m1 => Q x = 1), ((N - 8) ^ 2 - (A x) ^ 2) :=
          Finset.sum_nonneg fun x hx => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            have h1 := hA_bd1 x hx; rw [← sq_abs (A x)]; nlinarith only [h1, hN_ge16, abs_nonneg (A x)]
        rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun x : Vec m1 => Q x = 0)) (fun x => A x = 0)]
        simp only [Finset.filter_filter]
        have hzero_le : ∑ x ∈ Finset.univ.filter (fun x : Vec m1 => Q x = 0 ∧ A x = 0),
            (4 * M ^ 2 - (A x) ^ 2) ≤ 4 * M ^ 2 * h0 := by
          have hcongr : ∑ x ∈ Finset.univ.filter (fun x : Vec m1 => Q x = 0 ∧ A x = 0),
              (4 * M ^ 2 - (A x) ^ 2) =
              ∑ _x ∈ Finset.univ.filter (fun x : Vec m1 => Q x = 0 ∧ A x = 0), 4 * M ^ 2 :=
            Finset.sum_congr rfl fun x hx => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; rw [hx.2]; ring
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          have hsub : Finset.univ.filter (fun x : Vec m1 => Q x = 0 ∧ A x = 0) ⊆
              Finset.univ.filter (fun x : Vec m1 => A x = 0) := fun x hx => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
          have hcle : ((Finset.univ.filter (fun x : Vec m1 => Q x = 0 ∧ A x = 0)).card : ℤ) ≤ h0 :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
          nlinarith only [hcle, hM_ge8]
        have hnz_eq : ∑ x ∈ Finset.univ.filter (fun x : Vec m1 => Q x = 0 ∧ A x ≠ 0),
            (4 * M ^ 2 - (A x) ^ 2) =
            ∑ x ∈ Finset.univ.filter (fun x : Vec m1 => Q x = 0 ∧ A x ≠ 0), (N ^ 2 - (A x) ^ 2) := by
          simp_rw [hN2]
        simp only [L0]; linarith
      -- Pull back `∑_{Q x = 0}` via `eQ` to `∑_{a : p a = 0} ∑_{j : ZMod 2}`:
      have hpull : ∑ a ∈ S4, ∑ j : ZMod 2, (4 * M ^ 2 - (A (eQ (a, j))) ^ 2) ≤
          ∑ x ∈ Finset.univ.filter (fun x : Vec m1 => Q x = 0), (4 * M ^ 2 - (A x) ^ 2) := by
        have hall_eq : ∑ x ∈ Finset.univ.filter (fun x : Vec m1 => Q x = 0), (4 * M ^ 2 - (A x) ^ 2) =
            ∑ a ∈ Finset.univ.filter (fun a : Vec (2 * m) => p a = 0),
              ∑ j : ZMod 2, (4 * M ^ 2 - (A (eQ (a, j))) ^ 2) := by
          have h1 : ∑ x ∈ Finset.univ.filter (fun x : Vec m1 => Q x = 0), (4 * M ^ 2 - (A x) ^ 2) =
              ∑ x : Vec m1, if Q x = 0 then 4 * M ^ 2 - (A x) ^ 2 else 0 := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          rw [h1, ← Equiv.sum_comp eQ.toEquiv, Fintype.sum_prod_type]
          simp only [LinearEquiv.coe_toEquiv, hQp, hlam0, zero_mul, add_zero]
          have h2 : ∀ a : Vec (2 * m),
              (∑ j : ZMod 2, if p a = 0 then 4 * M ^ 2 - (A (eQ (a, j))) ^ 2 else 0) =
              if p a = 0 then ∑ j : ZMod 2, (4 * M ^ 2 - (A (eQ (a, j))) ^ 2) else 0 := fun a => by
            split_ifs <;> simp
          simp_rw [h2, Finset.sum_ite, Finset.sum_const_zero, add_zero]
          rfl
        rw [hall_eq]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => by
          simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.1) ?_
        intro a ha _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        refine Finset.sum_nonneg fun j _ => ?_
        have hbd := hA_bd0 (eQ (a, j)) (by rw [hQp, hlam0]; simpa using ha)
        rw [hN_eq] at hbd; rw [← sq_abs (A (eQ (a, j)))]; nlinarith only [hbd, hM_ge8, abs_nonneg (A (eQ (a, j)))]
      -- Each `a ∈ S4` has `∑ j, (4*M^2 - (A (eQ (a, j)))^2) ≥ 64 * M - 256`!
      have hpair_lb : ∀ a ∈ S4, 64 * M - 256 ≤ ∑ j : ZMod 2, (4 * M ^ 2 - (A (eQ (a, j))) ^ 2) := by
        intro a ha
        simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have hq0 : Q (eQ (a, 0)) = 0 := by rw [hQp, hlam0]; simpa using ha.1
        have hq1 : Q (eQ (a, 1)) = 0 := by rw [hQp, hlam0]; simpa using ha.1
        have hbd0 := hA_bd0 (eQ (a, 0)) hq0
        have hbd1 := hA_bd0 (eQ (a, 1)) hq1
        rw [hN_eq] at hbd0 hbd1
        have hdvd0 : (16 : ℤ) ∣ A (eQ (a, 0)) := by
          have h := (hA_spec (eQ (a, 0))).2; rw [hq0] at h; simpa using h
        have hdvd1 : (16 : ℤ) ∣ A (eQ (a, 1)) := by
          have h := (hA_spec (eQ (a, 1))).2; rw [hq1] at h; simpa using h
        have hsumA : A (eQ (a, 0)) + A (eQ (a, 1)) = 4 * walsh uL a := by
          simp only [A, hwalsh_u_split, hlam0, mul_zero, sgn_zero, sgn_one]; ring
        have huLa_abs : |walsh uL a| = 4 := by
          have hbd : |walsh uL a| ≤ z := by
            calc |walsh uL a| ≤ ∑ y : Vec (2 * m), |uL y * sgn (dotProduct a y)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ y : Vec (2 * m), (uL y) ^ 2 := by
                  refine Finset.sum_congr rfl fun y _ => ?_
                  rw [abs_mul, abs_sgn, mul_one]
                  rcases huL_vals y with h | h | h <;> simp [h]
              _ = z := by rw [sum_sq_ternary uL huL_vals, hz_eq_uL]
          rcases h4_uL a with ⟨k, hk⟩
          have hne := ha.2
          rw [hk] at hne hbd ⊢
          have habs4 : |4 * k| = 4 * |k| := by rw [abs_mul]; norm_num
          rw [habs4] at hbd ⊢
          have hk_ne : k ≠ 0 := by omega
          have hk_ge1 : 1 ≤ |k| := by
            rcases lt_or_gt_of_ne hk_ne with h | h
            · rw [abs_of_neg h]; omega
            · rw [abs_of_pos h]; omega
          omega
        -- Cannot have both `|A (eQ (a, 0))| = 2*M` and `|A (eQ (a, 1))| = 2*M` since `|sum| = 16` and `4*M ≥ 32`!
        have hnot_both : |A (eQ (a, 0))| ≤ 2 * M - 16 ∨ |A (eQ (a, 1))| ≤ 2 * M - 16 := by
          rcases hdvd0 with ⟨k0, hk0⟩
          rcases hdvd1 with ⟨k1, hk1⟩
          have h8M : (8 : ℤ) ∣ M := by
            have : (2 : ℤ) ^ m = 8 * (2 : ℤ) ^ (m - 3) := by
              calc (2 : ℤ) ^ m = (2 : ℤ) ^ (3 + (m - 3)) := by rw [Nat.add_sub_of_le hm_ge3]
                _ = 8 * (2 : ℤ) ^ (m - 3) := by rw [pow_add]; norm_num
            exact ⟨(2 : ℤ) ^ (m - 3), this⟩
          rcases h8M with ⟨qM, hqM⟩
          rw [hk0, hqM] at hbd0
          rw [hk1, hqM] at hbd1
          rw [hk0, hk1] at hsumA
          rw [abs_le] at hbd0 hbd1
          have hsum_abs : |16 * k0 + 16 * k1| = 16 := by
            rw [hsumA, abs_mul, huLa_abs]; norm_num
          rw [hk0, hk1, hqM]
          have h1 : k0 + k1 = 1 ∨ k0 + k1 = -1 := by
            have : 16 * |k0 + k1| = 16 := by
              have hfac : 16 * k0 + 16 * k1 = 16 * (k0 + k1) := by ring
              rw [hfac, abs_mul, show |(16 : ℤ)| = 16 by decide] at hsum_abs
              exact hsum_abs
            have : |k0 + k1| = 1 := by omega
            rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp this with h | h <;> [left; right] <;> exact h
          by_cases h0lt : |k0| < qM
          · left; rw [abs_mul, show |(16 : ℤ)| = 16 by decide]; omega
          · right
            have h0le : |k0| ≤ qM := abs_le.mpr ⟨by omega, by omega⟩
            have h0eq_abs : |k0| = qM := by omega
            have h0eq : k0 = qM ∨ k0 = -qM := (abs_eq (by omega)).mp h0eq_abs
            rw [abs_mul, show |(16 : ℤ)| = 16 by decide]
            have h1le : |k1| ≤ qM - 1 := by
              rcases h0eq with rfl | rfl <;> rcases h1 with h1 | h1 <;>
                exact abs_le.mpr ⟨by omega, by omega⟩
            omega
        rw [sum_zmod2]
        have hnn0 : 0 ≤ 4 * M ^ 2 - (A (eQ (a, 0))) ^ 2 := by
          rw [← sq_abs (A (eQ (a, 0)))]; nlinarith only [hbd0, hM_ge8, abs_nonneg (A (eQ (a, 0)))]
        have hnn1 : 0 ≤ 4 * M ^ 2 - (A (eQ (a, 1))) ^ 2 := by
          rw [← sq_abs (A (eQ (a, 1)))]; nlinarith only [hbd1, hM_ge8, abs_nonneg (A (eQ (a, 1)))]
        rcases hnot_both with hlt0 | hlt1
        · have hloss : 64 * M - 256 ≤ 4 * M ^ 2 - (A (eQ (a, 0))) ^ 2 := by
            rw [← sq_abs (A (eQ (a, 0)))]; nlinarith only [hlt0, hM_ge8, abs_nonneg (A (eQ (a, 0)))]
          linarith
        · have hloss : 64 * M - 256 ≤ 4 * M ^ 2 - (A (eQ (a, 1))) ^ 2 := by
            rw [← sq_abs (A (eQ (a, 1)))]; nlinarith only [hlt1, hM_ge8, abs_nonneg (A (eQ (a, 1)))]
          linarith
      have hsum_S4 := Finset.sum_le_sum hpair_lb
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_S4
      linarith
    -- Check the exact contradiction in `hMaster7` for ALL `M ∈ {8, 16, 32}` and `z ∈ {4, 6}`!
    -- Since `32 * S4.card ≥ M^2 * z + M * (2*z - z^2)` and `4*M^2*h0 + L0 ≥ S4.card * (64*M - 256)`:
    -- Multiply `hMaster7` by `32` and substitute!
    have h32_bound : (M ^ 2 * z + M * (2 * z - z ^ 2)) * (64 * M - 256) ≤
        32 * (4 * M ^ 2 * h0 + L0) := by
      have hpos : 0 ≤ 64 * M - 256 := by linarith only [hM_ge8]
      have hmul := mul_le_mul_of_nonneg_right hS4_card hpos
      linarith only [hmul, hEnergy_S4]
    have hM_cases : M = 8 ∨ M = 16 ∨ M = 32 := by
      have hm_le5 : m ≤ 5 := by
        by_contra hgt
        have hge : (2 : ℤ) ^ 6 ≤ (2 : ℤ) ^ m := pow_le_pow_right₀ (by decide) (by omega)
        have hMge : 64 ≤ M := by simpa [M] using hge
        linarith only [hMge, hM_le32]
      have hm_cases : m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm_cases with h | h | h <;> simp [M, h]
    have hz_cases : z = 4 ∨ z = 6 := by
      rcases hz_even with ⟨k, hk⟩
      omega
    rcases hM_cases with hM | hM | hM <;> rcases hz_cases with hz | hz <;>
      (rw [hM, hz] at hMaster7 h32_bound; nlinarith only [hMaster7, h32_bound])
  -- Step 8: `z = 0` for `n ∈ {4, 5, 6, 7}`! Apply Corollary 1 (`forbidden_bent_window`) to `f₂` and `ε`!
  have hvL_nz : ∀ y : Vec (2 * m), vL y = -1 ∨ vL y = 1 := by
    intro y
    have hnot0 : vL y ≠ 0 := by
      intro h0y
      have hmem : y ∈ Finset.univ.filter (fun t : Vec (2 * m) => vL t = 0) := by simp [h0y]
      have hpos := Finset.card_pos.mpr ⟨y, hmem⟩
      dsimp only [z] at hz_zero
      omega
    rcases hvL_vals y with h | h | h
    · left; exact h
    · exact absurd h hnot0
    · right; exact h
  let f₂ : Vec (2 * m) → ZMod 2 := fun y => if vL y = 1 then 0 else 1
  have hvL_eq_sgn : ∀ y : Vec (2 * m), vL y = sgn (f₂ y) := by
    intro y
    rcases hvL_nz y with h | h <;> simp [f₂, h, sgn]
  have hWf₂_bd : ∀ a : Vec (2 * m), |W f₂ a| ≤ M + 2 := by
    intro a
    have hWeq : W f₂ a = walsh vL a := by
      simp only [W, walsh]; refine Finset.sum_congr rfl fun y _ => by rw [hvL_eq_sgn]
    rw [hWeq]
    have h0 := (hB_spec (eQ (a, 0))).1
    have h1 := (hB_spec (eQ (a, 1))).1
    simp only [B] at h0 h1
    rw [hwalsh_v_split, zero_mul, sgn_zero, one_mul, one_mul] at h0
    rw [hwalsh_v_split, hlam0, mul_zero, sgn_zero, one_mul, sgn_one] at h1
    rw [abs_mul, show |(2 : ℤ)| = 2 by decide, hN_eq] at h0 h1
    have hle0 : |walsh vL a + walsh vR a| ≤ M + 2 := by linarith only [h0]
    have hle1 : |walsh vL a - walsh vR a| ≤ M + 2 := by
      simpa [sub_eq_add_neg] using (by linarith only [h1] : |walsh vL a + -1 * walsh vR a| ≤ M + 2)
    rw [abs_le] at hle0 hle1 ⊢; constructor <;> linarith only [hle0, hle1]
  have hdist_eq_w : (distH ε f₂ : ℤ) = w := by
    simp only [distH, w]
    congr 1; congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_cases (ε y) with hε | hε <;> rcases hvL_nz y with hv | hv <;>
      simp [f₂, hε, hv, sgn]
  have hw_lo : 2 ≤ distH ε f₂ := by
    have hcomb_z0 : 8 * M ^ 2 * (4 * M - 12) + 64 * M + 4 * M ^ 2 ≤
        32 * M ^ 2 + (16 * M ^ 2 + 32 * M) * (2 * w) := by
      rw [hσ_neg1, hz_zero] at hEq5
      rw [hz_zero] at hEq6
      nlinarith only [hEq5, hEq6, hM_term, hM2_pos]
    have hw_ge2 : 2 ≤ w := by nlinarith only [hcomb_z0, hM3_ge, hM2_pos, hM_ge8]
    omega
  have hw_hi : distH ε f₂ ≤ 2 ^ m - 2 := by
    have h4_z0 : 64 * M * w ≤ 64 * M ^ 2 - 64 * M - 4 * M ^ 2 := by
      rw [hσ_neg1, hz_zero] at hEq4
      linarith only [hEq4, hM_term]
    have hw_lt : w < M - 1 := by nlinarith only [h4_z0, hM_ge8]
    have hw_le : w ≤ M - 2 := by omega
    have hpow_ge : 2 ≤ 2 ^ m := by
      have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm_ge3
      omega
    have hcast : (distH ε f₂ : ℤ) ≤ ((2 ^ m - 2 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hpow_ge]; simp [M] at hw_le ⊢; omega
    exact_mod_cast hcast
  exact forbidden_bent_window hm_ge3 hε_bent hw_lo hw_hi hWf₂_bd

/-- **Nonlinearity Form of Theorem 1**: For every `n ≥ 4` and every balanced Boolean function
    `f : Vec (2 * n) → ZMod 2` (i.e. `2 * wt f = 2 ^ (2 * n)`), there exists an affine function
    `x ↦ dotProduct ω x + c` at Hamming distance at most `2 ^ (2 * n - 1) - 2 ^ (n - 1) - 4`. -/
theorem balanced_affine_distance_bound {n : ℕ} (hn : 4 ≤ n)
    (f : Vec (2 * n) → ZMod 2) (hwt : 2 * wt f = 2 ^ (2 * n)) :
    ∃ (ω : Vec (2 * n)) (c : ZMod 2),
      distH f (fun x => dotProduct ω x + c) ≤ 2 ^ (2 * n - 1) - 2 ^ (n - 1) - 4 := by
  have hbal : IsBalanced f := by
    rw [IsBalanced, W_zero_eq]
    have hwtZ : (2 : ℤ) * (wt f : ℤ) = (2 : ℤ) ^ (2 * n) := by exact_mod_cast hwt
    linarith
  rcases balanced_nonlinearity_bound hn f hbal with ⟨ω, hω⟩
  let c : ZMod 2 := if 0 ≤ W f ω then 0 else 1
  refine ⟨ω, c, ?_⟩
  have hdist_eq : (2 : ℤ) * (distH f (fun x => dotProduct ω x + c) : ℤ) =
      (2 : ℤ) ^ (2 * n) - sgn c * W f ω := by
    have hsum : sgn c * W f ω =
        ∑ x : Vec (2 * n), (1 - 2 * (if f x ≠ dotProduct ω x + c then (1 : ℤ) else 0)) := by
      simp only [W, walsh, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases zmod2_cases (f x) with hf | hf <;>
      rcases zmod2_cases (dotProduct ω x) with hd | hd <;>
      rcases zmod2_cases c with hc | hc <;>
      rw [hf, hd, hc] <;> decide
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_pow, Nat.cast_ofNat] at hsum
    change sgn c * W f ω = (2 : ℤ) ^ (2 * n) - 2 * (distH f (fun x => dotProduct ω x + c) : ℤ) at hsum
    linarith
  have hcW : sgn c * W f ω = |W f ω| := by
    simp only [c]
    split_ifs with hge
    · rw [sgn_zero, one_mul, abs_of_nonneg hge]
    · push Not at hge
      rw [sgn_one, neg_one_mul, abs_of_neg hge]
  rw [hcW] at hdist_eq
  have h2_2n : (2 : ℕ) * 2 ^ (2 * n - 1) = 2 ^ (2 * n) := by
    rw [← pow_succ']; congr 1; omega
  have h2_n : (2 : ℕ) * 2 ^ (n - 1) = 2 ^ n := by
    rw [← pow_succ']; congr 1; omega
  have hsub_le : 2 ^ (n - 1) + 4 ≤ 2 ^ (2 * n - 1) := by
    have h1 : 2 ^ 3 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (n - 1 + 1) ≤ 2 ^ (2 * n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at h2; omega
  have hcast : (2 : ℤ) * (distH f (fun x => dotProduct ω x + c) : ℤ) ≤
      (2 : ℤ) * ((2 ^ (2 * n - 1) - 2 ^ (n - 1) - 4 : ℕ) : ℤ) := by
    have hZ2n : (2 : ℤ) ^ (2 * n) = 2 * ((2 ^ (2 * n - 1) : ℕ) : ℤ) := by exact_mod_cast h2_2n.symm
    have hZn : (2 : ℤ) ^ n = 2 * ((2 ^ (n - 1) : ℕ) : ℤ) := by exact_mod_cast h2_n.symm
    have hsub1 : 2 ^ (n - 1) ≤ 2 ^ (2 * n - 1) := by omega
    have hsub2 : 4 ≤ 2 ^ (2 * n - 1) - 2 ^ (n - 1) := by omega
    rw [Nat.cast_sub hsub2, Nat.cast_sub hsub1]
    push_cast at hZ2n hZn ⊢
    linarith
  exact_mod_cast (by linarith : (distH f (fun x => dotProduct ω x + c) : ℤ) ≤
    ((2 ^ (2 * n - 1) - 2 ^ (n - 1) - 4 : ℕ) : ℤ))

/-- Non-vacuity witness: for every `n ≥ 1`, there exists a balanced Boolean function on `Vec (2 * n)`. -/
theorem exists_balanced_even {n : ℕ} (hn : 1 ≤ n) :
    ∃ f : Vec (2 * n) → ZMod 2, 2 * wt f = 2 ^ (2 * n) := by
  let i₀ : Fin (2 * n) := ⟨0, by omega⟩
  refine ⟨fun x => x i₀, ?_⟩
  have hne : (Pi.single i₀ (1 : ZMod 2) : Vec (2 * n)) ≠ 0 := by
    intro h
    have h0 := congrFun h i₀
    simp at h0
  have hW0 : W (fun x : Vec (2 * n) => x i₀) 0 = 0 := by
    have h1 : W (fun x : Vec (2 * n) => x i₀) 0 =
        ∑ x : Vec (2 * n), sgn (dotProduct (Pi.single i₀ (1 : ZMod 2)) x) := by
      simp only [W, walsh, zero_dotProduct, sgn_zero, mul_one, single_dotProduct, one_mul]
    rw [h1, sum_sgn_dotProduct_right, if_neg hne]
  have hwt := W_zero_eq (fun x : Vec (2 * n) => x i₀)
  rw [hW0] at hwt
  exact_mod_cast (by linarith : (2 : ℤ) * (wt (fun x : Vec (2 * n) => x i₀) : ℤ) = (2 : ℤ) ^ (2 * n))

end HypercubeUncertainty2
