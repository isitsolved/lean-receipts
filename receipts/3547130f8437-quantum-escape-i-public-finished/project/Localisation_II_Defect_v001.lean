import Localisation_II_Resolvent_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {W : ℝ → ℝ} {M : ℝ} {B : Space →ₗ.[ℂ] Space}
  {s : ℂ} {S : Space →L[ℂ] Space}

/-! A single boundary value controls the response of every inhomogeneous
solution to imposing the Dirichlet condition. -/

def Side (W : ℝ → ℝ) (B : Space →ₗ.[ℂ] Space) : Prop :=
  ∀ u : B.domain, DirichletGraph W u (B u)

theorem defect_pair (hW : Potential W M) (hb : IsSelfAdjoint B)
    (hi : InverseAt B s S) (u : B.domain) {d : ℂ}
    (hu : Profile W u (B u) 0 d) {z y : Space} {a b : ℂ} (hz : Profile W z y a b) :
    ⟪shift B (conj s) u, z - S (y + s • z)⟫_ℂ = a * conj d := by
  obtain ⟨v,hv,he⟩ := hi.1 (y + s • z)
  have h := green hW hz hu
  rw [map_zero,mul_zero,sub_zero] at h
  rw [shift_eq,inner_sub_right,inner_add_left,inner_add_left,inner_smul_left,inner_smul_left,
    starRingEnd_self_apply,← hv,symmetric hb u v,he,← hv,inner_sub_right,inner_add_right,
    inner_smul_right,inner_smul_right]
  linear_combination h

theorem boundary_response (hW : Potential W M) (hb : IsSelfAdjoint B)
    (hB : Side W B) (hi : InverseAt B s S)
    (ho : Function.Surjective (shift B (conj s))) :
    ∃ b : Space, ∀ z y a d, Profile W z y a d → z - S (y + s • z) = a • b := by
  have formula (x : Space) : ∃ l : ℂ, ∀ z y a d, Profile W z y a d →
      ⟪x, z - S (y + s • z)⟫_ℂ = a*l := by
    obtain ⟨u,rfl⟩ := ho x
    obtain ⟨d,hd⟩ := dir_profile (hB u)
    exact ⟨conj d,fun _ _ _ _ h => defect_pair hW hb hi u hd h⟩
  by_cases h : ∃ z y a d, Profile W z y a d ∧ a ≠ 0
  · obtain ⟨z,y,a,d,hz,ha⟩ := h
    refine ⟨a⁻¹ • (z - S (y + s • z)),?_⟩
    intro w q c e hw
    apply ext_inner_left ℂ
    intro x
    obtain ⟨l,hl⟩ := formula x
    rw [hl _ _ _ _ hw,inner_smul_right,inner_smul_right,hl _ _ _ _ hz,
      inv_mul_cancel_left₀ ha]
  · refine ⟨0,?_⟩
    intro z y a d hz
    have h0 : a = 0 := Classical.byContradiction fun hn => h ⟨z,y,a,d,hz,hn⟩
    apply ext_inner_left ℂ
    intro x
    obtain ⟨l,hl⟩ := formula x
    rw [hl _ _ _ _ hz,h0,zero_mul,zero_smul,inner_zero_right]

end LocalisationII.Separation
