import Localisation_II_GroupExists_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {M c d : ℝ} {R S : H →L[ℂ] H}
variable {B : ℕ → H →L[ℂ] H} {V : ℝ → H →L[ℂ] H}
open Scatter

theorem group_unique {T : ℝ → H →L[ℂ] H} (ha : IsSelfAdjoint A)
    (hv : Dynamics V) (gv : Generates A V) (ht : Dynamics T) (gt : Generates A T) :
    V = T := by
  have he (u : A.domain) (s : ℝ) : V s u = T s u := by
    let g := fun t => ⟪V t u,T t u⟫_ℂ
    have hd (t : ℝ) : HasDerivAt g 0 t := by
      obtain ⟨⟨v,hv1,hv2⟩,h1⟩ := flow_graph ha hv gv u t
      obtain ⟨⟨w,hw1,hw2⟩,h2⟩ := flow_graph ha ht gt u t
      have hh := symmetric ha v w
      rw [hv1,hv2,hw1,hw2] at hh
      have h := h1.inner ℂ h2
      rw [inner_smul_left,inner_smul_right,map_neg,Complex.conj_I,neg_neg,hh,
        neg_mul,neg_add_cancel] at h
      exact h
    have hg := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv) s 0
    unfold g at hg
    rw [hv.start,ht.start] at hg
    have hx := sq_diff (V s u) (T s u)
    rw [hg,real_sq,group_norm hv,group_norm ht] at hx
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖V s u - T s u‖ = 0))
  funext t
  ext x
  have hclosed := isClosed_eq (V t).continuous (T t).continuous
  exact (closure_minimal (s := (A.domain : Set H))
    (fun x hx => he ⟨x,hx⟩ t) hclosed) (ha.dense_domain x)

theorem unique_group (ha : IsSelfAdjoint A) (hM : 0 ≤ M) (hf : FloorBound A M) :
    ∃! V : ℝ → H →L[ℂ] H, Dynamics V ∧ Generates A V := by
  obtain ⟨V,hv,gv⟩ := group_exists ha hM hf
  exact ⟨V,⟨hv,gv⟩,fun _ h => group_unique ha h.1 h.2 hv gv⟩

end LocalisationII.Separation
