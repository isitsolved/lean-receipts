import E9Elimination.Walsh
import E9Elimination.Quadratic
import E9Elimination.Balanced2nMain
import NLB12Unrestricted.AxDivisibility
import NLB12Unrestricted.Mod32Shifted

/-!
# Formal 2-Adic Degree Stratification for Unrestricted Boolean Functions

Proves directly on completely unrestricted Boolean functions `f : Vec m → ZMod 2`:
1. `walsh_diff_sum_eq_annihilator` & `ax_dvd_walsh_diff_sum`: For any `t` vectors
   `u : Fin t → Vec m` (`t + 2 ≤ m`) and any `f` with `AlgDegLe d f` (`d < m - t`),
   `2 ^ (t + 2) ∣ ∑ c : Vec t, W f (ω₀ + ∑ i, c i • u i)`.
2. **`deg_le_sub2_caseB`**: For every `n ≥ 2` and balanced `f : Vec (2*n) → ZMod 2` with
   `AlgDegLe (2*n - 2) f`, `∀ ω, 8 ∣ W f ω` (Case B automatically!).
3. **`deg_le_sub3_Q_linear`**: For every `n ≥ 3` and balanced `f : Vec (2*n) → ZMod 2` with
   `AlgDegLe (2*n - 3) f`, `Q_B f` is linear (`∃ β, ∀ ω, Q_B f ω = dotProduct ω β`).
4. **`deg_le_sub4_R3_quadratic`**: For every `n ≥ 4` and balanced `f : Vec (2*n) → ZMod 2` with
   `AlgDegLe (2*n - 4) f`, `R3_B f` is globally quadratic on `Vec (2*n)` (`IsQuadratic (R3_B f)`),
   forcing `R3|_{Q=0}` and `R3|_{Q=1}` to differ by an affine function and hence share the
   exact same symplectic half-rank and Walsh L¹ norm!
5. **`deg_le_sub5_four_flat_mod64`**: For every `m ≥ 6` and `f : Vec m → ZMod 2` with
   `AlgDegLe (m - 5) f`, every 4th Walsh finite-difference sum is divisible by `64`.
-/

open Finset BigOperators
open E9Elimination NLB12Unrestricted

namespace NLB12Degree7

/-! ### Part 1: General `t`-Fold Walsh Finite-Difference Identity & Ax Divisibility -/

/-- Helper: product of `sgn (c i * a i)` summed over `c : Vec t` equals `2^t` if `a = 0`, else `0`. -/
private lemma sum_prod_sgn_vec {t : ℕ} (a : Vec t) :
    (∑ c : Vec t, sgn (dotProduct c a)) = if a = 0 then (2 : ℤ) ^ t else 0 := by
  have hcomm : (∑ c : Vec t, sgn (dotProduct c a)) = ∑ c : Vec t, sgn (dotProduct a c) :=
    Finset.sum_congr rfl fun c _ => by rw [dotProduct_comm]
  rw [hcomm]
  exact sum_sgn_dotProduct_right a

/-- Exact `t`-fold Walsh finite-difference identity (no linear independence required!):
    For any `ω₀ : Vec m` and `u : Fin t → Vec m`,
    `∑ c : Vec t, W f (ω₀ + ∑ i, c i • u i) = 2^t * ∑_{x : ∀ i, u i · x = 0} sgn (f x + ω₀ · x)`. -/
lemma walsh_diff_sum_eq_annihilator {m t : ℕ} (f : Vec m → ZMod 2)
    (ω₀ : Vec m) (u : Fin t → Vec m) :
    (∑ c : Vec t, W f (ω₀ + ∑ i : Fin t, c i • u i)) =
    (2 : ℤ) ^ t *
      ∑ x ∈ Finset.univ.filter (fun x : Vec m => ∀ i : Fin t, dotProduct (u i) x = 0),
        sgn (f x + dotProduct ω₀ x) := by
  simp only [W, walsh]
  rw [Finset.sum_comm]
  have hinner : ∀ x : Vec m,
      (∑ c : Vec t, sgn (f x) * sgn (dotProduct (ω₀ + ∑ i : Fin t, c i • u i) x)) =
      if (∀ i : Fin t, dotProduct (u i) x = 0) then
        (2 : ℤ) ^ t * sgn (f x + dotProduct ω₀ x)
      else 0 := by
    intro x
    let a : Vec t := fun i => dotProduct (u i) x
    have hrew : ∀ c : Vec t,
        sgn (f x) * sgn (dotProduct (ω₀ + ∑ i : Fin t, c i • u i) x) =
        sgn (f x + dotProduct ω₀ x) * sgn (dotProduct c a) := by
      intro c
      rw [add_dotProduct, sum_dotProduct, sgn_add, sgn_add]
      have hdot : (∑ i : Fin t, dotProduct (c i • u i) x) = dotProduct c a := by
        simp_rw [smul_dotProduct, smul_eq_mul]; rfl
      rw [hdot]; ring
    simp_rw [hrew, ← Finset.mul_sum, sum_prod_sgn_vec a]
    have hiff : (a = 0) ↔ (∀ i : Fin t, dotProduct (u i) x = 0) := by
      constructor
      · intro h i; exact congrFun h i
      · intro h; ext i; exact h i
    by_cases h : ∀ i : Fin t, dotProduct (u i) x = 0
    · rw [if_pos (hiff.mpr h), if_pos h]; ring
    · rw [if_neg (mt hiff.mp h), if_neg h, mul_zero]
  simp_rw [hinner, ← Finset.sum_filter, Finset.mul_sum]

/-- **Ax Divisibility of `t`-Fold Walsh Finite-Difference Sums**:
    For any `f : Vec m → ZMod 2` with `AlgDegLe d f`, `t + 2 ≤ m`, and `d < m - t`,
    `2 ^ (t + 2) ∣ ∑ c : Vec t, W f (ω₀ + ∑ i, c i • u i)` for all `ω₀, u`. -/
theorem ax_dvd_walsh_diff_sum {m t d : ℕ} (htm : t + 2 ≤ m) (hdm : d < m - t)
    (f : Vec m → ZMod 2) (hdeg : AlgDegLe d f)
    (ω₀ : Vec m) (u : Fin t → Vec m) :
    (2 : ℤ) ^ (t + 2) ∣ ∑ c : Vec t, W f (ω₀ + ∑ i : Fin t, c i • u i) := by
  classical
  rw [walsh_diff_sum_eq_annihilator]
  -- Define `evalU : Vec m →ₗ[ZMod 2] Vec t`, whose kernel is `{x | ∀ i, u i · x = 0}`.
  let evalU : Vec m →ₗ[ZMod 2] Vec t :=
    { toFun := fun x i => dotProduct (u i) x
      map_add' := fun x y => by ext i; simp [dotProduct_add]
      map_smul' := fun c x => by ext i; simp [dotProduct_smul] }
  let K : Submodule (ZMod 2) (Vec m) := LinearMap.ker evalU
  have hmemK : ∀ x : Vec m, x ∈ K ↔ ∀ i : Fin t, dotProduct (u i) x = 0 := by
    intro x
    rw [LinearMap.mem_ker]
    constructor
    · intro hx i; exact congrFun hx i
    · intro hx; ext i; exact hx i
  -- By rank-nullity, `k := finrank K ≥ m - t`.
  let k : ℕ := Module.finrank (ZMod 2) K
  have hk_ge : m - t ≤ k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evalU
    have hdom : Module.finrank (ZMod 2) (Vec m) = m := by simp [Vec]
    have hrng : Module.finrank (ZMod 2) (LinearMap.range evalU) ≤ t := by
      calc Module.finrank (ZMod 2) (LinearMap.range evalU)
          ≤ Module.finrank (ZMod 2) (Vec t) := Submodule.finrank_le _
        _ = t := by simp [Vec]
    rw [hdom] at hrn
    change m - t ≤ Module.finrank (ZMod 2) (LinearMap.ker evalU)
    omega
  -- Parametrize `K` by `Vec k` via `Module.finBasis`.
  let bK := Module.finBasis (ZMod 2) K
  let eK : Vec k ≃ₗ[ZMod 2] K := bK.equivFun.symm
  let ι : Vec k →ₗ[ZMod 2] Vec m := K.subtype.comp eK.toLinearMap
  have hι_inj : Function.Injective ι :=
    Subtype.val_injective.comp eK.injective
  -- Reindex the sum over `K` to `Vec k`!
  let g : Vec k → ZMod 2 := fun y => f (ι y) + dotProduct ω₀ (ι y)
  have hsum_eq :
      (∑ x ∈ Finset.univ.filter (fun x : Vec m => ∀ i : Fin t, dotProduct (u i) x = 0),
        sgn (f x + dotProduct ω₀ x)) = W g 0 := by
    have hW0 : W g 0 = ∑ y : Vec k, sgn (f (ι y) + dotProduct ω₀ (ι y)) := by
      simp [W, walsh, g, zero_dotProduct, sgn_zero]
    rw [hW0]
    refine Finset.sum_bij (fun x hx => eK.symm ⟨x, (hmemK x).mpr (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ hEq
      have h1 := eK.symm.injective hEq
      exact congrArg Subtype.val h1
    · intro y _
      refine ⟨ι y, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hmemK (ι y)).mp (eK y).2
      · simp [ι]
    · intro x hx
      have h1 : ι (eK.symm ⟨x, (hmemK x).mpr (Finset.mem_filter.mp hx).2⟩) = x := by
        simp [ι]
      rw [h1]
  rw [hsum_eq, W_zero_eq g]
  -- Show `AlgDegLe (max d 1) g` and apply `ax_pow_two_dvd_wt` with `r = 1`!
  have hdeg_g : AlgDegLe (max d 1) g := by
    have hfι : AlgDegLe (max d 1) (fun y => f (ι y)) :=
      algDegLe_mono (le_max_left d 1) (algDegLe_comp_linearMap hdeg ι)
    have hlin : AlgDegLe 1 (fun y : Vec k => dotProduct ω₀ (ι y)) := by
      have hfun : (fun y : Vec k => dotProduct ω₀ (ι y)) =
          (fun y => ∑ j : Fin k, (dotProduct ω₀ (ι (Pi.single j 1))) * y j) := by
        ext y
        have hy : y = ∑ j : Fin k, y j • Pi.single j (1 : ZMod 2) := by
          ext r; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hy, map_sum, dotProduct_sum]
        simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hfun]
      exact algDegLe_sum Finset.univ _ fun j _ => algDegLe_smul _ (algDegLe_coord le_rfl j)
    exact algDegLe_add hfι (algDegLe_mono (le_max_right d 1) hlin)
  have h2wt_nat : (2 : ℕ) ^ 1 ∣ wt g :=
    ax_pow_two_dvd_wt (le_max_right d 1) (by omega : 1 * max d 1 < k) g hdeg_g
  have h2wt : (2 : ℤ) ∣ (wt g : ℤ) := by
    rcases h2wt_nat with ⟨q, hq⟩
    exact ⟨q, by omega⟩
  have h4W : (4 : ℤ) ∣ ((2 : ℤ) ^ k - 2 * (wt g : ℤ)) := by
    have h4pow : (4 : ℤ) ∣ (2 : ℤ) ^ k := by
      have : (2 : ℤ) ^ k = 4 * (2 : ℤ) ^ (k - 2) := by
        calc (2 : ℤ) ^ k = (2 : ℤ) ^ (2 + (k - 2)) := by rw [Nat.add_sub_of_le (by omega)]
          _ = 4 * (2 : ℤ) ^ (k - 2) := by rw [pow_add]; norm_num
      exact ⟨(2 : ℤ) ^ (k - 2), this⟩
    rcases h2wt with ⟨q, hq⟩
    have h4wt : (4 : ℤ) ∣ 2 * (wt g : ℤ) := ⟨q, by linarith⟩
    exact dvd_sub h4pow h4wt
  rcases h4W with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hpow : (2 : ℤ) ^ (t + 2) = (2 : ℤ) ^ t * 4 := by rw [pow_add]; norm_num
  rw [hq, hpow]; ring

/-! ### Part 2: Exact 2-Adic Degree Stratification Theorems -/

/-- **Theorem 1a (`deg_le_sub2_caseB`)**:
    For every `n ≥ 2` and every unrestricted balanced `f : Vec (2*n) → ZMod 2` with
    `AlgDegLe (2*n - 2) f`, we have `8 ∣ W f ω` for ALL `ω` (Case B automatically!). -/
theorem deg_le_sub2_caseB {n : ℕ} (hn : 2 ≤ n) (f : Vec (2 * n) → ZMod 2)
    (hbal : IsBalanced f) (hdeg : AlgDegLe (2 * n - 2) f) :
    ∀ ω : Vec (2 * n), (8 : ℤ) ∣ W f ω := by
  intro ω
  have hd := ax_dvd_walsh_diff_sum (m := 2 * n) (t := 1) (d := 2 * n - 2)
    (by omega) (by omega) f hdeg 0 (fun _ => ω)
  have hsum : (∑ c : Vec 1, W f (0 + ∑ i : Fin 1, c i • ω)) = W f 0 + W f ω := by
    have hvec1 : (Finset.univ : Finset (Vec 1)) = {0, fun _ => 1} := by
      ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases zmod2_cases (c 0) with h0 | h1
      · left; ext i; rw [Fin.eq_zero i]; exact h0
      · right; ext i; rw [Fin.eq_zero i]; exact h1
    have hne : (0 : Vec 1) ≠ (fun _ => 1) := fun h => absurd (congrFun h 0) (by decide)
    rw [hvec1, Finset.sum_pair hne]
    simp
  rw [hsum, show W f 0 = 0 from hbal, zero_add] at hd
  simpa using hd

/-- Helper: expand `∑ c : Vec 2` as nested `∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2`. -/
private lemma sum_vec2 {α : Type*} [AddCommMonoid α] (F : Vec 2 → α) :
    (∑ c : Vec 2, F c) =
    F (fun _ => 0) + F (fun i => if i = 0 then 1 else 0) +
    F (fun i => if i = 1 then 1 else 0) + F (fun _ => 1) := by
  let e : (ZMod 2 × ZMod 2) ≃ Vec 2 :=
    { toFun := fun p i => if i = 0 then p.1 else p.2
      invFun := fun c => (c 0, c 1)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun c => by ext i; fin_cases i <;> simp }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [sum_zmod2]
  have h00 : e (0, 0) = fun _ => 0 := by ext i; fin_cases i <;> rfl
  have h10 : e (1, 0) = fun i => if i = 0 then 1 else 0 := by ext i; fin_cases i <;> rfl
  have h01 : e (0, 1) = fun i => if i = 1 then 1 else 0 := by ext i; fin_cases i <;> rfl
  have h11 : e (1, 1) = fun _ => 1 := by ext i; fin_cases i <;> rfl
  rw [h00, h01, h10, h11]
  abel

/-- **Theorem 1b (`deg_le_sub3_Q_linear`)**:
    For every `n ≥ 3` and every unrestricted balanced `f : Vec (2*n) → ZMod 2` with
    `AlgDegLe (2*n - 3) f`, `8 ∣ W f` everywhere AND `Q_B f` is linear:
    `∃ β : Vec (2*n), ∀ ω, Q_B f ω = dotProduct ω β`. -/
theorem deg_le_sub3_Q_linear {n : ℕ} (hn : 3 ≤ n) (f : Vec (2 * n) → ZMod 2)
    (hbal : IsBalanced f) (hdeg : AlgDegLe (2 * n - 3) f) :
    (∀ ω : Vec (2 * n), (8 : ℤ) ∣ W f ω) ∧
    ∃ β : Vec (2 * n), ∀ ω : Vec (2 * n), Q_B f ω = dotProduct ω β := by
  have h8 : ∀ ω : Vec (2 * n), (8 : ℤ) ∣ W f ω :=
    deg_le_sub2_caseB (by omega) f hbal (algDegLe_mono (by omega) hdeg)
  refine ⟨h8, ?_⟩
  have hdiff : ∀ a u₁ u₂ : Vec (2 * n),
      Q_B f a + Q_B f (a + u₁) + Q_B f (a + u₂) + Q_B f (a + u₁ + u₂) = 0 := by
    intro a u₁ u₂
    let u : Fin 2 → Vec (2 * n) := fun i => if i = 0 then u₁ else u₂
    have h16 := ax_dvd_walsh_diff_sum (m := 2 * n) (t := 2) (d := 2 * n - 3)
      (by omega) (by omega) f hdeg a u
    rw [sum_vec2] at h16
    have hs00 : a + ∑ i : Fin 2, (0 : ZMod 2) • u i = a := by simp
    have hs10 : a + ∑ i : Fin 2, (if i = 0 then (1 : ZMod 2) else 0) • u i = a + u₁ := by
      simp [Fin.sum_univ_two, u]
    have hs01 : a + ∑ i : Fin 2, (if i = 1 then (1 : ZMod 2) else 0) • u i = a + u₂ := by
      simp [Fin.sum_univ_two, u]
    have hs11 : a + ∑ i : Fin 2, (1 : ZMod 2) • u i = a + u₁ + u₂ := by
      simp [Fin.sum_univ_two, u, add_assoc]
    rw [hs00, hs10, hs01, hs11] at h16
    have hdiv8 : ∀ ω, 8 * (W f ω / 8) = W f ω := fun ω => Int.mul_ediv_cancel' (h8 ω)
    have h2 : (2 : ℤ) ∣ (W f a / 8 + W f (a + u₁) / 8 + W f (a + u₂) / 8 + W f (a + u₁ + u₂) / 8) := by
      rcases h16 with ⟨t, ht⟩
      norm_num at ht
      refine ⟨t, ?_⟩
      have h1 := hdiv8 a; have h2 := hdiv8 (a + u₁)
      have h3 := hdiv8 (a + u₂); have h4 := hdiv8 (a + u₁ + u₂)
      linarith
    simp only [Q_B, ← Int.cast_add]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h2
  rcases affine_of_second_diff_zero (Q_B f) hdiff with ⟨β, c, hQc⟩
  have hc0 : c = 0 := by
    have h0 := hQc 0
    simp only [Q_B, show W f 0 = 0 from hbal, zero_dotProduct, zero_add] at h0
    norm_num at h0
    exact h0.symm
  exact ⟨β, fun ω => by rw [hQc ω, hc0, add_zero]⟩

/-- Helper: expand `∑ c : Vec 3` as nested `∑ c₁, ∑ c₂, ∑ c₃` over `ZMod 2`. -/
private lemma sum_vec3 {α : Type*} [AddCommMonoid α] (F : Vec 3 → α) :
    (∑ c : Vec 3, F c) =
    ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
      F (fun i => if i = 0 then c₁ else if i = 1 then c₂ else c₃) := by
  let e : (ZMod 2 × ZMod 2 × ZMod 2) ≃ Vec 3 :=
    { toFun := fun p i => if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2
      invFun := fun c => (c 0, c 1, c 2)
      left_inv := fun ⟨a, b, c⟩ => by simp
      right_inv := fun c => by ext i; fin_cases i <;> simp }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl

/-- **Theorem 1c (`deg_le_sub4_R3_quadratic`)**:
    For every `n ≥ 4` and every unrestricted balanced `f : Vec (2*n) → ZMod 2` with
    `AlgDegLe (2*n - 4) f`:
    1. `∀ ω, 8 ∣ W f ω`,
    2. `∃ β, ∀ ω, Q_B f ω = dotProduct ω β`, and
    3. **`IsQuadratic (R3_B f)`** globally on `Vec (2*n)`! -/
theorem deg_le_sub4_R3_quadratic {n : ℕ} (hn : 4 ≤ n) (f : Vec (2 * n) → ZMod 2)
    (hbal : IsBalanced f) (hdeg : AlgDegLe (2 * n - 4) f) :
    (∀ ω : Vec (2 * n), (8 : ℤ) ∣ W f ω) ∧
    (∃ β : Vec (2 * n), ∀ ω : Vec (2 * n), Q_B f ω = dotProduct ω β) ∧
    IsQuadratic (R3_B f) := by
  rcases deg_le_sub3_Q_linear (by omega) f hbal (algDegLe_mono (by omega) hdeg) with ⟨h8, ⟨β, hQlin⟩⟩
  refine ⟨h8, ⟨β, hQlin⟩, ?_⟩
  intro a u₁ u₂ u₃
  let u : Fin 3 → Vec (2 * n) := fun i => if i = 0 then u₁ else if i = 1 then u₂ else u₃
  have h32 := ax_dvd_walsh_diff_sum (m := 2 * n) (t := 3) (d := 2 * n - 4)
    (by omega) (by omega) f hdeg a u
  rw [sum_vec3] at h32
  have hpt : ∀ c₁ c₂ c₃ : ZMod 2,
      a + ∑ i : Fin 3, (if i = 0 then c₁ else if i = 1 then c₂ else c₃) • u i =
      a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃ := by
    intro c₁ c₂ c₃
    simp only [Fin.sum_univ_three, u]
    simp [add_assoc]
  simp_rw [hpt] at h32
  -- Also `32 ∣ ∑_{c₁, c₂, c₃} 8 * (Q_B f (a + c₁•u₁ + c₂•u₂ + c₃•u₃)).val` via `four_dvd_sum_zmod2_val_cube`!
  have h32Q : (32 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
      8 * ((Q_B f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃)).val : ℤ) := by
    have h4 := four_dvd_sum_zmod2_val_cube (dotProduct a β) (dotProduct u₁ β)
      (dotProduct u₂ β) (dotProduct u₃ β)
    rcases h4 with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hrew : ∀ c₁ c₂ c₃ : ZMod 2,
        Q_B f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) =
        dotProduct a β + c₁ * dotProduct u₁ β + c₂ * dotProduct u₂ β + c₃ * dotProduct u₃ β := by
      intro c₁ c₂ c₃
      rw [hQlin, add_dotProduct, add_dotProduct, add_dotProduct,
        smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp_rw [hrew, ← Finset.mul_sum]
    linarith
  have h32sub : (32 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
      (W f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
        8 * ((Q_B f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃)).val : ℤ)) := by
    simp_rw [Finset.sum_sub_distrib]
    exact dvd_sub h32 h32Q
  -- Relate `W f ω - 8 * (Q_B f ω).val = 16 * ((W f ω / 8 - (Q_B f ω).val) / 2)`!
  have h16eq : ∀ ω : Vec (2 * n),
      16 * ((W f ω / 8 - ((Q_B f ω).val : ℤ)) / 2) =
      W f ω - 8 * ((Q_B f ω).val : ℤ) := by
    intro ω
    have hdiv8 := Int.mul_ediv_cancel' (h8 ω)
    have h2 : (2 : ℤ) ∣ (W f ω / 8 - ((Q_B f ω).val : ℤ)) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      push_cast
      have hval : ((Q_B f ω).val : ZMod 2) = Q_B f ω := by
        rcases zmod2_cases (Q_B f ω) with h | h <;> rw [h] <;> decide
      rw [hval]; change Q_B f ω - Q_B f ω = 0; rw [sub_self]
    have hdiv2 := Int.mul_ediv_cancel' h2
    linarith
  have h2dvd : (2 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
      ((W f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) / 8 -
        ((Q_B f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃)).val : ℤ)) / 2) := by
    rcases h32sub with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hmul : 16 * ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
        ((W f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) / 8 -
          ((Q_B f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃)).val : ℤ)) / 2) =
        ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
          (W f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
            8 * ((Q_B f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃)).val : ℤ)) := by
      simp_rw [Finset.mul_sum, h16eq]
    linarith
  simp only [R3_B, ← Int.cast_sum]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact_mod_cast h2dvd

/-- **Rank-Matching Corollary**: If `R : Vec (2*n) → ZMod 2` is globally quadratic and
    `e_lin : (Vec (2*n - 1) × ZMod 2) ≃ₗ Vec (2*n)`, then `q₀(a) = R(e_lin(a, 0))` and
    `q₁(a) = R(e_lin(a, 1))` are BOTH quadratic and differ by an affine function `a ↦ α·a + c`,
    hence have the **exact same Walsh L¹ norm**! -/
lemma global_quadratic_slice_affine_diff {m : ℕ} {R : Vec (m + 1) → ZMod 2}
    (hR : IsQuadratic R) (e : (Vec m × ZMod 2) ≃ₗ[ZMod 2] Vec (m + 1)) :
    IsQuadratic (fun a => R (e (a, 0))) ∧
    IsQuadratic (fun a => R (e (a, 1))) ∧
    (∃ (α : Vec m) (c : ZMod 2), ∀ a : Vec m,
      R (e (a, 1)) = R (e (a, 0)) + dotProduct a α + c) ∧
    (∑ y : Vec m, |W (fun a => R (e (a, 1))) y|) =
      (∑ y : Vec m, |W (fun a => R (e (a, 0))) y|) := by
  let q₀ : Vec m → ZMod 2 := fun a => R (e (a, 0))
  let q₁ : Vec m → ZMod 2 := fun a => R (e (a, 1))
  have hq₀ : IsQuadratic q₀ :=
    isQuadratic_comp_linearMap hR (e.toLinearMap.comp (LinearMap.inl (ZMod 2) (Vec m) (ZMod 2)))
  have hq₁ : IsQuadratic q₁ := by
    intro a u₁ u₂ u₃
    have h3 := hR (e (a, 1)) (e (u₁, 0)) (e (u₂, 0)) (e (u₃, 0))
    convert h3 using 2 with c₁
    congr 1; ext c₂
    congr 1; ext c₃
    simp only [q₁, ← map_smul, ← map_add, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  have hd_diff : ∀ a u₁ u₂ : Vec m,
      (q₀ a + q₁ a) + (q₀ (a + u₁) + q₁ (a + u₁)) +
      (q₀ (a + u₂) + q₁ (a + u₂)) + (q₀ (a + u₁ + u₂) + q₁ (a + u₁ + u₂)) = 0 := by
    intro a u₁ u₂
    have h3 := hR (e (a, 0)) (e (u₁, 0)) (e (u₂, 0)) (e (0, 1))
    simp_rw [sum_zmod2, zero_smul, one_smul, add_zero, ← map_add] at h3
    simp only [Prod.mk_add_mk, add_zero, zero_add] at h3
    simp only [q₀, q₁]
    linear_combination h3
  rcases affine_of_second_diff_zero (fun a => q₀ a + q₁ a) hd_diff with ⟨α, c, hαc⟩
  have hrel : ∀ a : Vec m, q₁ a = q₀ a + dotProduct a α + c := by
    intro a
    have h := hαc a
    calc q₁ a = q₀ a + (q₀ a + q₁ a) := by rw [← add_assoc, zmod2_add_self, zero_add]
      _ = q₀ a + (dotProduct a α + c) := by rw [h]
      _ = q₀ a + dotProduct a α + c := by ring
  have hL1 : (∑ y : Vec m, |W q₁ y|) = ∑ y : Vec m, |W q₀ y| := by
    have hW1 : ∀ y : Vec m, |W q₁ y| = |W q₀ (y + α)| := by
      intro y
      have hfn : q₁ = fun a => (q₀ a + dotProduct a α) + c := funext hrel
      have h1 : W q₁ y = sgn c * W q₀ (y + α) := by
        simp only [W, walsh, hfn]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sgn_add, sgn_add, add_dotProduct, dotProduct_comm a α, sgn_add]
        ring
      rw [h1, abs_mul, abs_sgn, one_mul]
    simp_rw [hW1]
    exact Equiv.sum_comp (Equiv.addRight α) (fun z => |W q₀ z|)
  exact ⟨hq₀, hq₁, ⟨α, c, hrel⟩, hL1⟩

/-- Helper: expand `∑ c : Vec 4` as nested 4-fold sum over `ZMod 2`. -/
private lemma sum_vec4 {α : Type*} [AddCommMonoid α] (F : Vec 4 → α) :
    (∑ c : Vec 4, F c) =
    ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2, ∑ c₄ : ZMod 2,
      F (fun i => if i = 0 then c₁ else if i = 1 then c₂ else if i = 2 then c₃ else c₄) := by
  let e : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) ≃ Vec 4 :=
    { toFun := fun p i =>
        if i = 0 then p.1 else if i = 1 then p.2.1 else if i = 2 then p.2.2.1 else p.2.2.2
      invFun := fun c => (c 0, c 1, c 2, c 3)
      left_inv := fun ⟨a, b, c, d⟩ => by simp
      right_inv := fun c => by ext i; fin_cases i <;> simp }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl

/-- **4-Flat Mod-64 Divisibility for `AlgDegLe (m - 5) f` (`m ≥ 6`)**:
    For every `f : Vec m → ZMod 2` with `AlgDegLe (m - 5) f` and all `a, u₁, u₂, u₃, u₄`,
    `64 ∣ ∑_{c₁,c₂,c₃,c₄} W f (a + c₁•u₁ + c₂•u₂ + c₃•u₃ + c₄•u₄)`. -/
theorem deg_le_sub5_four_flat_mod64 {m : ℕ} (hm : 6 ≤ m) (f : Vec m → ZMod 2)
    (hdeg : AlgDegLe (m - 5) f) (a u₁ u₂ u₃ u₄ : Vec m) :
    (64 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2, ∑ c₄ : ZMod 2,
      W f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃ + c₄ • u₄) := by
  let u : Fin 4 → Vec m := fun i =>
    if i = 0 then u₁ else if i = 1 then u₂ else if i = 2 then u₃ else u₄
  have h64 := ax_dvd_walsh_diff_sum (m := m) (t := 4) (d := m - 5)
    (by omega) (by omega) f hdeg a u
  rw [sum_vec4] at h64
  have hpt : ∀ c₁ c₂ c₃ c₄ : ZMod 2,
      a + ∑ i : Fin 4,
        (if i = 0 then c₁ else if i = 1 then c₂ else if i = 2 then c₃ else c₄) • u i =
      a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃ + c₄ • u₄ := by
    intro c₁ c₂ c₃ c₄
    simp only [Fin.sum_univ_four, u]
    simp [add_assoc]
  simp_rw [hpt] at h64
  simpa using h64

end NLB12Degree7
