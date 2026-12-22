/- The positive-hopping sign convention for the Anderson Hamiltonian.
   The comparison operator follows Xu's convention. -/
module
public import OAI.MathematicalPhysics.Anderson.Certificates
@[expose] public section
noncomputable section
open MeasureTheory OAI.Anderson
open scoped ENNReal lp
set_option autoImplicit false
namespace IV.Paper
variable {d : ℕ}

/-- Positive hopping along both unit directions, with the same diagonal potential. -/
def plusH (l : ℝ) (ω : Configuration d) : StateSpace d →L[ℂ] StateSpace d :=
  (∑ j : Fin d, (shift (basisVector j) + shift (-basisVector j))) +
    (l : ℂ) • potentialOperator ω

theorem plusH_apply (l : ℝ) (ω : Configuration d) (f : StateSpace d) (x : Site d) :
    plusH l ω f x =
      (∑ j : Fin d, (f (x + basisVector j) + f (x - basisVector j))) +
        (l * potential ω x : ℂ) * f x := by
  simp only [plusH, add_apply, sum_apply,
    smul_apply, shift_apply, potentialOperator_apply,
    smul_eq_mul, sub_eq_add_neg, mul_assoc]

def parity (x : Site d) : ℂ := (-1 : ℂ) ^ (∑ j, x j)

@[simp] theorem phase_norm (x : Site d) : ‖parity x‖ = 1 := by
  simp [parity, norm_zpow]

theorem step (x : Site d) (i : Fin d) : parity (x + basisVector i) = -parity x := by
  have h : (∑ j, basisVector i j) = 1 := by
    simp [basisVector, Pi.single_apply]
  simp only [parity, Pi.add_apply, Finset.sum_add_distrib, h, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  simp

theorem back (x : Site d) (i : Fin d) : parity (x - basisVector i) = -parity x := by
  simpa using (congrArg Neg.neg (step (x - basisVector i) i)).symm

def parityLinear (d : ℕ) : StateSpace d →ₗ[ℂ] StateSpace d where
  toFun f := ⟨fun x => parity x * f x, f.memℓp.mono' (fun x => by simp)⟩
  map_add' f g := by ext x; exact mul_add _ _ _
  map_smul' z f := by
    ext x
    change parity x * (z * f x) = z * (parity x * f x)
    ring

def gauge (d : ℕ) : StateSpace d →L[ℂ] StateSpace d :=
  (parityLinear d).mkContinuous 1 (fun f => by
    rw [one_mul]
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro x
    change ‖parity x * f x‖ ≤ ‖f x‖
    simp)

theorem gauge_apply (f : StateSpace d) (x : Site d) :
    gauge d f x = parity x * f x := rfl

theorem gauge_zero (d : ℕ) : gauge d (lp.single 2 0 (1 : ℂ)) = lp.single 2 0 1 := by
  ext x
  rw [gauge_apply]
  by_cases h : x = 0
  · subst x; simp [parity]
  · simp [lp.single_apply, h]

theorem change_sign (l : ℝ) (ω : Configuration d) :
    SemiconjBy (gauge d) (hamiltonian l ω) (plusH l ω) := by
  change gauge d * hamiltonian l ω = plusH l ω * gauge d
  ext f x
  change gauge d (hamiltonian l ω f) x = plusH l ω (gauge d f) x
  simp only [gauge_apply, hamiltonian_apply, plusH_apply, step, back]
  rw [mul_add, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · ring

/-- Site amplitudes in the positive-hopping convention. -/
def wave (l t : ℝ) (ω : Configuration d) : StateSpace d :=
  NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • plusH l ω) (lp.single 2 0 (1 : ℂ))

theorem wave_eq (l t : ℝ) (ω : Configuration d) :
    wave l t ω = gauge d
      (NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • hamiltonian l ω)
        (lp.single 2 0 (1 : ℂ))) := by
  let +nondep : NormedAlgebra ℚ (StateSpace d →L[ℂ] StateSpace d) :=
    .restrictScalars ℚ ℂ _
  have h := ((change_sign l ω).smul_right (((-t : ℝ) : ℂ) * Complex.I)).exp_right
  have eq := congrArg (fun T : StateSpace d →L[ℂ] StateSpace d =>
    T (lp.single 2 0 (1 : ℂ))) h.eq
  change gauge d (NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • hamiltonian l ω)
    (lp.single 2 0 (1 : ℂ))) =
    NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • plusH l ω)
      (gauge d (lp.single 2 0 (1 : ℂ))) at eq
  rw [gauge_zero] at eq
  exact eq.symm

/-- No disorder average, smallness assumption or time cutoff enters this identity. -/
theorem same_site_mass (l t : ℝ) (ω : Configuration d) (x : Site d) :
    ‖wave l t ω x‖^2 =
    ‖NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • hamiltonian l ω)
      (lp.single 2 0 (1 : ℂ)) x‖^2 := by
  rw [wave_eq, gauge_apply, norm_mul, phase_norm, one_mul]

#print axioms same_site_mass
end IV.Paper
