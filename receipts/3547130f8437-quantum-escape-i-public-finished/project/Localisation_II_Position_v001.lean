import Localisation_II_Whole_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Scatter.Line

variable {W : ℤ → ℝ} {K : ℝ}

/-! Clipped distance from the origin. Its commutator bound is independent of
the clipping level and of the bounded diagonal potential. -/

def clip (r : ℝ) (j : ℤ) : ℝ := min |(j:ℝ)| r

theorem clip_mem {r : ℝ} (hr : 0 ≤ r) (j : ℤ) : |clip r j| ≤ r := by
  rw [clip,abs_of_nonneg (le_min (abs_nonneg _) hr)]
  exact min_le_right _ _

theorem clip_step (r : ℝ) (j k : ℤ) (h : |(j:ℝ)-k| ≤ 1) :
    |clip r j - clip r k| ≤ 1 := by
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  exact max_le ((abs_abs_sub_abs_le_abs_sub _ _).trans h) (by simp)

def X {r : ℝ} (hr : 0 ≤ r) : States →L[ℂ] States := diagonal (clip_mem hr)

theorem X_at {r : ℝ} (hr : 0 ≤ r) (z : States) (j : ℤ) :
    X hr z j = (clip r j:ℂ) * z j := rfl

theorem weighted_bound {w : ℤ → ℝ} (hw : ∀ j, |w j| ≤ 1)
    {u : ℤ → ℤ} (hu : Function.Injective u) (z : States) :
    ‖weighted hw hu z‖ ≤ ‖z‖ := by
  apply lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _)
  intro S
  have ht := lp.sum_rpow_le_norm_rpow (by norm_num) z (S.image u)
  rw [Finset.sum_image hu.injOn] at ht
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at ht ⊢
  apply le_trans _ ht
  apply Finset.sum_le_sum
  intro j _
  change ‖(w j:ℂ)*z (u j)‖^2 ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hw j)) 2

theorem comm_bound (hw : ∀ j, |W j| ≤ K) {r : ℝ} (hr : 0 ≤ r) (z : States) :
    ‖H hw (X hr z) - X hr (H hw z)‖ ≤ 2*‖z‖ := by
  let p := fun j : ℤ => j+1
  let m := fun j : ℤ => j-1
  have ip : Function.Injective p := fun _ _ he => add_right_cancel he
  have im : Function.Injective m := fun _ _ he => sub_left_inj.mp he
  have hp : ∀ j, |clip r (p j) - clip r j| ≤ 1 := fun j => clip_step _ _ _ (by
    simp [p])
  have hm : ∀ j, |clip r (m j) - clip r j| ≤ 1 := fun j => clip_step _ _ _ (by
    simp only [m, Int.cast_sub, Int.cast_one, sub_right_comm (j:ℝ) 1 (j:ℝ)]
    norm_num)
  have eq : H hw (X hr z) - X hr (H hw z) = weighted hm im z + weighted hp ip z := by
    apply lp.ext
    funext j
    change H hw (X hr z) j - X hr (H hw z) j =
      (↑(clip r (j-1) - clip r j) : ℂ) * z (j-1) +
      (↑(clip r (j+1) - clip r j) : ℂ) * z (j+1)
    rw [action,X_at,X_at,X_at,X_at,action]
    push_cast
    ring
  rw [eq,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (weighted_bound hm im z) (weighted_bound hp ip z))

theorem clip_motion (hw : ∀ j, |W j| ≤ K) {r : ℝ} (hr : 0 ≤ r) (z : States) (t : ℝ) :
    ‖X hr (U (H hw) t z)‖ ≤ ‖X hr z‖ + 2 * ‖z‖ * |t| := by
  let A := H hw
  let f := waveMap A A (X hr) z
  let d := fun s => U A (-s) (Complex.I • (A (X hr (U A s z)) - X hr (A (U A s z))))
  have hd (s : ℝ) : HasDerivAt f (d s) s := by
    have h1 : HasDerivAt (fun x => X hr (U A x z)) (X hr ((-Complex.I) • A (U A s z))) s :=
      ((X hr).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (U_vec A z s)
    have h2 := apply_deriv (U_back A s) h1
    change HasDerivAt f (U A (-s) (Complex.I • A (X hr (U A s z))) +
      U A (-s) (X hr ((-Complex.I) • A (U A s z)))) s at h2
    rw [← map_add, map_smul (X hr), neg_smul, ← sub_eq_add_neg, ← smul_sub] at h2
    exact h2
  have bd (s : ℝ) : ‖d s‖ ≤ 2 * ‖z‖ := by
    unfold d A
    rw [U_norm (self hw), norm_smul, Complex.norm_I, one_mul]
    exact (comm_bound hw hr _).trans_eq (by rw [U_norm (self hw)])
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := d) (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => bd s)
    (mem_univ 0) (mem_univ t)
  rw [sub_zero, Real.norm_eq_abs] at h
  have hh := (norm_le_norm_sub_add (f t) (f 0)).trans (add_le_add h le_rfl)
  simpa only [f,waveMap,A,neg_zero,U_zero,U_norm (self hw),add_comm] using hh

end LocalisationII.Scatter.Line
