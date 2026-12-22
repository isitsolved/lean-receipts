import Localisation_II_Upper_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Scatter.Line



/-! A control for the uncut free Hamiltonian. Odd differences about each
lattice site see a half-line operator. Use closedness to recover all states. -/
namespace Free
open _root_.LocalisationII.Lattice (Space site site_val site_inner)

theorem zeroBound : ∀ j : ℤ, |(fun _ : ℤ => (0:ℝ)) j| ≤ 0 := fun _ => abs_zero.le

def oddPart (k : ℤ) : States →L[ℂ] Space :=
  pull (u := fun n : ℕ => k + n + 1) (by intro a b h; dsimp only at h; omega) -
  pull (u := fun n : ℕ => k - n - 1) (by intro a b h; dsimp only at h; omega)

theorem odd_apply (k : ℤ) (z : States) (n : ℕ) :
    oddPart k z n = z (k + n + 1) - z (k - n - 1) := rfl

theorem odd_action (k : ℤ) (z : States) :
    oddPart k (H zeroBound z) = Lattice.operator Lattice.Free.bounded (oddPart k z) +
      ⟪(0:States),z⟫_ℂ • (0:Space) := by
  rw [smul_zero,add_zero]
  apply lp.ext
  funext j
  rw [odd_apply,action,action]
  cases j with
  | zero =>
    rw [Lattice.Check.at_zero,odd_apply,odd_apply]
    simp [Lattice.Free.V]
    abel
  | succ j =>
    rw [Lattice.Check.at_succ,odd_apply,odd_apply,odd_apply]
    simp only [Lattice.Free.V, Complex.ofReal_zero, zero_mul, add_zero,
      show k + (↑(j+1 : ℕ):ℤ) + 1 - 1 = k + j + 1 by omega,
      show k + (↑(j+1 : ℕ):ℤ) + 1 + 1 = k + (↑(j+2 : ℕ):ℤ) + 1 by omega,
      show k - (↑(j+1 : ℕ):ℤ) - 1 - 1 = k - (↑(j+2 : ℕ):ℤ) - 1 by omega,
      show k - (↑(j+1 : ℕ):ℤ) - 1 + 1 = k - j - 1 by omega]
    abel

theorem odd_flow (k : ℤ) (z : States) (t : ℝ) :
    oddPart k (U (H zeroBound) t z) =
    U (Lattice.operator Lattice.Free.bounded) t (oddPart k z) := by
  have hd (s : ℝ) : HasDerivAt (waveMap (H zeroBound) (Lattice.operator Lattice.Free.bounded)
      (oddPart k) z) 0 s := by
    simpa only [edge,map_zero,smul_zero] using wave_deriv (odd_action k) z s
  have he := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) t 0
  simp only [waveMap, neg_zero,U_zero] at he
  rw [← he, ← U_add, add_neg_cancel, U_zero]

def dipole (k : ℤ) := ket (k+1) - ket (k-1)
theorem dipole_inner (k : ℤ) (z : States) :
    ⟪dipole k,z⟫_ℂ = ⟪site 0,oddPart k z⟫_ℂ := by
  rw [dipole, inner_sub_left,ket_inner,ket_inner,site_inner,odd_apply]
  simp

theorem odd_dipole (k : ℤ) :
    oddPart k (dipole k) = site 0 + site 0 := by
  apply lp.ext
  funext n
  rw [odd_apply]
  change (ket (k+1) _ - ket (k-1) _) - (ket (k+1) _ - ket (k-1) _) = site 0 n + site 0 n
  simp only [ket_apply,site_val]
  split_ifs <;> first | omega | ring



theorem dipole_measure (k : ℤ) :
    endpointMeasure (self zeroBound) (dipole k) =
      Lattice.stateMeasure Lattice.Free.bounded (site 0) +
      Lattice.stateMeasure Lattice.Free.bounded (site 0) := by
  apply Measure.ext_of_charFun
  funext t
  have hi (μ : Measure ℝ) [IsFiniteMeasure μ] :
      Integrable (fun x : ℝ => Complex.exp ((t:ℂ)*x*Complex.I)) μ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop : Continuous
      (fun x : ℝ => Complex.exp ((t:ℂ)*x*Complex.I))).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [characteristic (self zeroBound), charFun_apply_real, integral_add_measure (hi _) (hi _),
    ← charFun_apply_real, Lattice.stateMeasure, characteristic, dipole_inner,
    odd_flow, odd_dipole, map_add, inner_add_right]

theorem free_projection (z : States) : proj (self zeroBound) z = z := by
  let y := z - proj (self zeroBound) z
  have hp (k : ℤ) : y (k+1) = y (k-1) := by
    have hm : dipole k ∈ AC (self zeroBound) := by
      rw [mem_AC,dipole_measure]
      exact (Lattice.Free.free_ac _).add_left (Lattice.Free.free_ac _)
    have h : ⟪y,dipole k⟫_ℂ = 0 := Submodule.starProjection_inner_eq_zero z _ hm
    have ho : ⟪dipole k,y⟫_ℂ = 0 := by rw [← inner_conj_symm,h,map_zero]
    rw [dipole,inner_sub_left,ket_inner,ket_inner,sub_eq_zero] at ho
    exact ho
  symm
  apply sub_eq_zero.mp
  apply lp.ext
  funext k
  let u := fun n : ℕ => k + 2*(n:ℤ)
  have hu : Function.Injective u := by intro a b h; dsimp only [u] at h; omega
  have he (n : ℕ) : y (u n) = y k := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [show u (n+1) = u n + 1 + 1 by unfold u; omega, hp, show u n + 1 - 1 = u n by omega, ih]
  have hs := ((sq_sum y).comp_injective hu).tendsto_atTop_zero
  simp only [Function.comp_def, he] at hs
  have hz : ‖y k‖^2 = 0 := tendsto_nhds_unique tendsto_const_nhds hs
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

theorem free_ac (z : States) : endpointMeasure (self zeroBound) z ≪ volume :=
  free_projection z ▸ proj_ac (self zeroBound) z



theorem origin_norm : ‖ket 0‖ = 1 := by simp [ket]

theorem origin_moment : secondMoment (ket 0) = 0 := by
  unfold secondMoment
  apply tsum_eq_zero_iff.mpr
  intro j
  by_cases hj : j = 0 <;> simp [ket_apply,hj]

end Free

end LocalisationII.Scatter.Line
