import Localisation_II_StrongLimit_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {M c d : ℝ} {R S : H →L[ℂ] H}
variable {B : ℕ → H →L[ℂ] H} {V : ℝ → H →L[ℂ] H}
open Scatter

theorem exp_comm (h : Commute R S) (t : ℝ) (x : H) :
    R (U S t x) = U S t (R x) := by
  rw [U_eq]
  exact congrArg (fun T : H →L[ℂ] H => T x)
    (h.smul_right (-Complex.I * (t:ℂ))).exp_right.eq

theorem cross_diff (h : Commute R S) (t : ℝ) (x : H) :
    HasDerivAt (fun s => U R (-s) (U S s x))
      (U R (-t) (Complex.I • U S t (R x - S x))) t := by
  have hd := apply_deriv (U_back R t) (U_vec S x t)
  change HasDerivAt _ (U R (-t) (Complex.I • R (U S t x)) +
    U R (-t) (-Complex.I • S (U S t x))) _ at hd
  rw [← map_add,exp_comm h,exp_comm (Commute.refl S),neg_smul,← sub_eq_add_neg,
    ← smul_sub,← map_sub] at hd
  exact hd

theorem cross_bound (hr : IsSelfAdjoint R) (hs : IsSelfAdjoint S) (h : Commute R S)
    (t : ℝ) (x : H) :
    dist (U R t x) (U S t x) ≤ dist (R x) (S x) * |t| := by
  have hh := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (cross_diff h s x).hasDerivWithinAt)
    (C := ‖R x - S x‖) (fun s _ => by
      rw [U_norm hr,norm_smul,Complex.norm_I,one_mul,U_norm hs])
    (mem_univ 0) (mem_univ t)
  rw [neg_zero,U_zero,U_zero,sub_zero,Real.norm_eq_abs] at hh
  rw [dist_comm,dist_eq_norm,dist_eq_norm,← U_norm hr (-t),map_sub,← U_add,neg_add_cancel,U_zero]
  exact hh

theorem exp_dist (h : IsSelfAdjoint S) (t : ℝ) (x y : H) :
    dist (U S t x) (U S t y) = dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub,U_norm h]

theorem orbit_limit (ha : IsSelfAdjoint A)
    (hb : ∀ n, IsSelfAdjoint (B n)) (hc : ∀ m n, Commute (B m) (B n))
    (hl : ∀ u : A.domain, Tendsto (fun n => B n u) atTop (𝓝 (A u)))
    (t : ℝ) (x : H) : ∃ y : H, Tendsto (fun n => U (B n) t x) atTop (𝓝 y) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨y,hy,hxy⟩ := ha.dense_domain.exists_dist_lt x (show 0 < ε/3 by positivity)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hl ⟨y,hy⟩).cauchySeq (ε/3/(|t|+1)) (by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  have h0 := (lt_div_iff₀ (by positivity : 0 < |t|+1)).mp (hN m hm n hn)
  have h1 : dist (B m y) (B n y) * (|t|+1) < ε/3 := h0
  apply (dist_triangle4 _ (U (B m) t y) (U (B n) t y) _).trans_lt
  rw [exp_dist (hb m),exp_dist (hb n),dist_comm y]
  linarith [cross_bound (hb m) (hb n) (hc m n) t y,dist_nonneg (x := B m y) (y := B n y)]

end LocalisationII.Separation
