import Localisation_II_Wave_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Scatter.Line

variable {W : ℤ → ℝ} {K : ℝ}

/-! The uncut Hamiltonian on the integer lattice and the two coordinate restrictions. -/

abbrev States := lp (fun _ : ℤ => ℂ) 2

def ket (j : ℤ) : States := lp.single 2 j (1:ℂ)

theorem ket_inner (j : ℤ) (z : States) : ⟪ket j,z⟫_ℂ = z j := by
  rw [ket, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]

theorem ket_apply (j k : ℤ) : ket j k = if k = j then 1 else 0 := by
  by_cases h : k = j
  · subst k; exact (lp.single_apply_self ..).trans (ite_eq_left rfl).symm
  · exact (lp.single_apply_ne (E := fun _ : ℤ => ℂ) 2 j (1:ℂ) h).trans (ite_eq_right h).symm

def pull {ι : Type} {u : ι → ℤ} (hu : Function.Injective u) :
    States →L[ℂ] lp (fun _ : ι => ℂ) 2 :=
  LinearMap.mkContinuous
    ({ toFun := fun z => ⟨fun j => z (u j), memℓp_gen ((lp.memℓp z).summable
        (by norm_num) |>.comp_injective hu)⟩
       map_add' := by intro x y; apply lp.ext; rfl
       map_smul' := by intro c x; apply lp.ext; rfl } :
       States →ₗ[ℂ] lp (fun _ : ι => ℂ) 2)
    1 (by
      intro z
      rw [one_mul]
      apply lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _)
      intro S
      have ht := lp.sum_rpow_le_norm_rpow (by norm_num) z (S.image u)
      rw [Finset.sum_image hu.injOn] at ht
      exact ht)

def right : States →L[ℂ] Lattice.Space :=
  pull (u := Int.ofNat) (by intro i j he; exact Int.ofNat_inj.mp he)

def left : States →L[ℂ] Lattice.Space :=
  pull (u := Int.negSucc) (by intro i j he; omega)

theorem right_at (z : States) (j : ℕ) : right z j = z j := rfl
theorem left_at (z : States) (j : ℕ) : left z j = z (-(j:ℤ)-1) := by
  change z (Int.negSucc j) = _
  congr 1
  omega

theorem split_sum {F : Type*} [NormedAddCommGroup F] {f : ℤ → F}
    (hp : Summable (fun j : ℕ => f j)) (hm : Summable (fun j : ℕ => f (Int.negSucc j))) :
    ∑' j : ℤ, f j = (∑' j : ℕ, f j) + ∑' j : ℕ, f (Int.negSucc j) := by
  rw [← Equiv.intEquivNatSumNat.symm.tsum_eq f]
  exact Summable.tsum_sum hp hm

theorem split_inner (z w : States) :
    ⟪z,w⟫_ℂ = ⟪right z,right w⟫_ℂ + ⟪left z,left w⟫_ℂ := by
  simp only [lp.inner_eq_tsum]
  exact split_sum (lp.summable_inner (𝕜 := ℂ) (right z) (right w))
    (lp.summable_inner (𝕜 := ℂ) (left z) (left w))

def shift : States →L[ℂ] States :=
  pull (u := fun j : ℤ => j+1) (by intro i j he; exact add_right_cancel he)

theorem shift_at (z : States) (j : ℤ) : shift z j = z (j+1) := rfl

theorem shift_ket (j : ℤ) : shift (ket j) = ket (j-1) := by
  apply lp.ext
  funext k
  rw [shift_at,ket_apply,ket_apply]
  simp only [eq_sub_iff_add_eq]

theorem adj_shift_at (z : States) (j : ℤ) : star shift z j = z (j-1) := by
  rw [← ket_inner, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    shift_ket, ket_inner]

private theorem weighted_mem {K : ℝ} {w : ℤ → ℝ}
    (hw : ∀ j, |w j| ≤ K) {u : ℤ → ℤ} (hu : Function.Injective u) (z : States) :
    Memℓp (fun j => (w j : ℂ)*z (u j)) 2 := by
  have ht := (lp.memℓp z).summable (by norm_num)
  apply memℓp_gen
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at ht ⊢
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _
    ((ht.comp_injective hu).mul_left (K^2))
  intro j
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw j) 2) (sq_nonneg _)

def weighted {K : ℝ} {w : ℤ → ℝ} (hw : ∀ j, |w j| ≤ K)
    {u : ℤ → ℤ} (hu : Function.Injective u) : States →L[ℂ] States :=
  LinearMap.mkContinuous
    ({ toFun := fun z => ⟨fun j => (w j : ℂ)*z (u j), weighted_mem hw hu z⟩
       map_add' := by
         intro a b
         apply lp.ext
         funext j
         exact mul_add _ (a (u j)) (b (u j))
       map_smul' := by
         intro c a
         apply lp.ext
         funext j
         exact mul_left_comm (w j : ℂ) c (a (u j)) } : States →ₗ[ℂ] States)
    K (by
      intro z
      have hK := (abs_nonneg _).trans (hw 0)
      apply lp.norm_le_of_forall_sum_le (by norm_num) (mul_nonneg hK (norm_nonneg _))
      intro S
      change (∑ j ∈ S, ‖(w j : ℂ) * z (u j)‖ ^ (2 : ℝ≥0∞).toReal) ≤ _
      have ht := lp.sum_rpow_le_norm_rpow (by norm_num) z (S.image u)
      rw [Finset.sum_image hu.injOn] at ht
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow, norm_mul,
        Complex.norm_real, Real.norm_eq_abs] at ht ⊢
      apply le_trans _ (mul_le_mul_of_nonneg_left ht (sq_nonneg K))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw j) 2) (sq_nonneg _))

def diagonal (hw : ∀ j, |W j| ≤ K) := weighted hw Function.injective_id

theorem diag_self (hw : ∀ j, |W j| ≤ K) : IsSelfAdjoint (diagonal hw) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  change inner ℂ ((W j : ℂ) * x j) (y j) = inner ℂ (x j) ((W j : ℂ) * y j)
  rw [RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring


def H (hw : ∀ j, |W j| ≤ K) : States →L[ℂ] States :=
  shift + star shift + diagonal hw

theorem self (hw : ∀ j, |W j| ≤ K) : IsSelfAdjoint (H hw) :=
  (show IsSelfAdjoint (shift + star shift) by
    rw [IsSelfAdjoint, star_add, star_star, add_comm]).add (diag_self hw)

theorem action (hw : ∀ j, |W j| ≤ K) (z : States) (j : ℤ) :
    H hw z j = z (j-1) + z (j+1) + (W j : ℂ)*z j := by
  change shift z j + star shift z j + (W j : ℂ)*z j = _
  rw [shift_at, adj_shift_at, add_comm (z (j+1))]

theorem plusBound (hw : ∀ j, |W j| ≤ K) : ∀ j : ℕ, |W j| ≤ K := fun j => hw j

theorem minusBound (hw : ∀ j, |W j| ≤ K) : ∀ j : ℕ, |W (-(j:ℤ)-1)| ≤ K :=
  fun j => hw (-(j:ℤ)-1)

theorem edge_right (hw : ∀ j, |W j| ≤ K) (z : States) :
    right (H hw z) = Lattice.operator (plusBound hw) (right z) +
      ⟪ket (-1),z⟫_ℂ • Lattice.site 0 := by
  apply lp.ext
  funext j
  change right (H hw z) j = Lattice.operator (plusBound hw) (right z) j +
    ⟪ket (-1),z⟫_ℂ * Lattice.site 0 j
  rw [right_at, action, ket_inner, Lattice.site_val]
  cases j with
  | zero =>
    rw [Lattice.Check.at_zero, right_at, right_at]
    simp
    abel
  | succ j =>
    rw [Lattice.Check.at_succ]
    simp only [right_at, Nat.cast_succ,
      Nat.succ_ne_zero, ite_false, mul_zero, add_zero, add_sub_cancel_right,
      show (j:ℤ)+1+1 = (j:ℤ)+2 by omega]
    abel

theorem edge_left (hw : ∀ j, |W j| ≤ K) (z : States) :
    left (H hw z) = Lattice.operator (minusBound hw) (left z) +
      ⟪ket 0,z⟫_ℂ • Lattice.site 0 := by
  apply lp.ext
  funext j
  change left (H hw z) j = Lattice.operator (minusBound hw) (left z) j +
    ⟪ket 0,z⟫_ℂ * Lattice.site 0 j
  rw [left_at, action, ket_inner, Lattice.site_val]
  cases j with
  | zero =>
    rw [Lattice.Check.at_zero, left_at, left_at]
    norm_num
    abel
  | succ j =>
    rw [Lattice.Check.at_succ]
    simp only [left_at, Nat.cast_succ,
      Nat.succ_ne_zero, ite_false, mul_zero, add_zero,
      show -((j:ℤ)+1)-1-1 = -((j:ℤ)+1+1)-1 by omega,
      show -((j:ℤ)+1)-1+1 = -(j:ℤ)-1 by omega]
    abel

end LocalisationII.Scatter.Line
