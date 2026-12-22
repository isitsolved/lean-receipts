import Localisation_II_LocalAC_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {f u v : ℝ → ℂ} {R : ℝ} {a b : ℂ}

theorem LocAC.cont (h : LocAC u) : ContinuousOn u (Ici 0) := by
  apply continuousOn_of_locally_continuousOn
  intro x hx
  have hx' : 0 ≤ x := hx
  have hr : 0 ≤ x+1 := by linarith
  have hg := (h _ hr).continuousOn
  rw [uIcc_of_le hr] at hg
  exact ⟨Iio (x+1),isOpen_Iio,lt_add_one x,hg.mono fun _ hh => ⟨hh.1,le_of_lt hh.2⟩⟩

theorem LocAC.square (h : LocAC u) (hr : 0 ≤ R) :
    AbsolutelyContinuousOnInterval (fun x => ‖u x‖^2) 0 R := by
  have hl : LipschitzWith 1 (fun z : ℂ => ‖z‖) := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [Real.norm_eq_abs,NNReal.coe_one,one_mul,dist_eq_norm] using abs_norm_sub_norm_le x y
  have hn := hl.comp_absolutelyContinuousOnInterval (h _ hr)
  exact (hn.mul hn).congr fun x _ => (sq _).symm

theorem energy_mem (hu : LocAC u) (hf : MemLp f 2 dx) (s K : ℝ)
    (hb : ∀ r : ℝ, 0 ≤ r → s * (‖u r‖^2 - ‖u 0‖^2) ≤ K)
    (hd : ∀ᵐ x ∂dx, ‖u x‖^2 ≤ ‖f x‖^2 + s * deriv (fun t => ‖u t‖^2) x) :
    MemLp u 2 dx := by
  rw [memLp_two_iff_integrable_sq_norm (hu.cont.aestronglyMeasurable measurableSet_Ici)]
  apply (integrableOn_Ici_iff_integrableOn_Ioi (f := fun x => ‖u x‖^2) (μ := volume) (b := 0)).mpr
  have hi (n : ℕ) : IntervalIntegrable (fun x => ‖u x‖^2) volume 0 (n:ℝ) :=
    ((hu.square (Nat.cast_nonneg n)).continuousOn).intervalIntegrable
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded ((∫ x, ‖f x‖^2 ∂dx)+K)
    0 (fun n => (hi n).1) tendsto_natCast_atTop_atTop
  filter_upwards with n
  have h0 := Nat.cast_nonneg (α := ℝ) n
  have h1 := hu.square h0
  have h2 := square_int hf
  have h3 : IntervalIntegrable (fun x => ‖f x‖^2) volume 0 (n:ℝ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h0).mpr (h2.mono_measure (local_le _))
  simp only [Real.norm_eq_abs,abs_pow,abs_norm]
  refine (intervalIntegral.integral_mono_ae_restrict h0 (hi n)
    (h3.add (h1.intervalIntegrable_deriv.const_mul s)) (ae_mono (local_le _) hd)).trans ?_
  rw [intervalIntegral.integral_add h3 (h1.intervalIntegrable_deriv.const_mul s),
    intervalIntegral.integral_const_mul,h1.integral_deriv_eq_sub,intervalIntegral.integral_of_le h0,
    ← integral_Icc_eq_integral_Ioc]
  exact add_le_add (integral_mono_measure (local_le _) (Eventually.of_forall fun _ => sq_nonneg _) h2)
    (hb _ h0)

theorem ode_diff (x : ℝ) (h : HasDerivAt u a x) :
    deriv (fun t => ‖u t‖^2) x = 2 * ⟪u x,a⟫_ℝ := h.norm_sq.deriv

theorem forward_mem (hf : MemLp f 2 dx) (hu : LocAC u)
    (hd : ∀ᵐ x ∂dx, HasDerivAt u (f x - u x) x) : MemLp u 2 dx := by
  apply energy_mem hu hf (-1) (‖u 0‖^2) (fun r _ => by nlinarith [sq_nonneg ‖u r‖])
  filter_upwards [hd] with x hx
  rw [ode_diff x hx,inner_sub_right,real_inner_self_eq_norm_sq]
  nlinarith [real_inner_le_norm (u x) (f x),sq_nonneg (‖u x‖-‖f x‖)]

theorem backward_mem (hf : MemLp f 2 dx) (hu : LocAC u) (K : ℝ)
    (hb : ∀ r : ℝ, 0 ≤ r → ‖u r‖ ≤ K)
    (hd : ∀ᵐ x ∂dx, HasDerivAt u (u x - f x) x) : MemLp u 2 dx := by
  apply energy_mem hu hf 1 (K^2)
  · intro r hr
    rw [one_mul]
    exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ (norm_nonneg _) (hb r hr) 2)
  filter_upwards [hd] with x hx
  rw [ode_diff x hx,inner_sub_right,real_inner_self_eq_norm_sq]
  nlinarith [real_inner_le_norm (u x) (f x),sq_nonneg (‖u x‖-‖f x‖)]

end LocalisationII.Separation
