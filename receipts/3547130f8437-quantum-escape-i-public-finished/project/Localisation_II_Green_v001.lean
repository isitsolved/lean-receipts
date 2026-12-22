import Localisation_II_Boundary_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {W : ℝ → ℝ} {M : ℝ} {z w y q : Space} {a b c d : ℂ}

/-! Green's identity on the physical half-line. The first trace value
is allowed to be nonzero, the second input has Dirichlet value zero. -/

def Profile (W : ℝ → ℝ) (z y : Space) (a b : ℂ) : Prop :=
  ∃ u v : ℝ → ℂ, u =ᵐ[dx] z ∧ u 0 = a ∧ v 0 = b ∧ MemLp v 2 dx ∧
    (∀ R : ℝ, 0 ≤ R → AbsolutelyContinuousOnInterval u 0 R) ∧
    (∀ R : ℝ, 0 ≤ R → AbsolutelyContinuousOnInterval v 0 R) ∧
    (∀ᵐ x ∂dx, HasDerivAt u (v x) x) ∧
    (∀ᵐ x ∂dx, HasDerivAt v ((W x:ℂ)*u x - y x) x)

theorem dir_profile (h : DirichletGraph W z y) : ∃ b, Profile W z y 0 b := by
  obtain ⟨u,v,hz,h0,hs⟩ := h
  exact ⟨v 0,u,v,hz,h0,rfl,hs⟩

theorem as_inner {f g : ℝ → ℂ} (hf : f =ᵐ[dx] z) (hg : g =ᵐ[dx] w) :
    (∫ x, f x * conj (g x) ∂dx) = ⟪w,z⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hg] with x h1 h2
  rw [RCLike.inner_apply,h1,h2]

theorem pot_symm (hW : Potential W M) (z w : Space) :
    ⟪w,potential hW z⟫_ℂ = ⟪potential hW w,z⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [potential_ae hW z,potential_ae hW w] with x h1 h2
  rw [RCLike.inner_apply,RCLike.inner_apply,h1,h2,map_mul,Complex.conj_ofReal]
  ring

theorem profile_curv (hW : Potential W M) {u : ℝ → ℂ} (hu : u =ᵐ[dx] z) (y : Space) :
    (fun x => (W x:ℂ)*u x - y x) =ᵐ[dx] (potential hW z - y : Space) := by
  filter_upwards [hu,potential_ae hW z,Lp.coeFn_sub (potential hW z) y] with x h1 h2 h3
  rw [h3,Pi.sub_apply,h2,h1]

theorem green (hW : Potential W M) (hz : Profile W z y a b) (hw : Profile W w q c d) :
    ⟪q,z⟫_ℂ - ⟪w,y⟫_ℂ = a * conj d - b * conj c := by
  obtain ⟨u,v,hz',ha,hb,hv,hu',hv',hd,he⟩ := hz
  obtain ⟨f,g,hw',hc,hd',hg,hf',hg',hh,hi⟩ := hw
  have hz2 := profile_curv hW hz' y
  have hw2 := profile_curv hW hw' q
  have h1 := by_parts hv ((Lp.memLp w).ae_eq hw'.symm)
    ((Lp.memLp _).ae_eq hz2.symm) hg hv' hf' he hh
  have h2 := by_parts ((Lp.memLp z).ae_eq hz'.symm) hg hv
    ((Lp.memLp _).ae_eq hw2.symm) hu' hg' hd hi
  rw [as_inner hz2 hw',inner_sub_right,hb,hc] at h1
  rw [as_inner hz' hw2,inner_sub_left,ha,hd',← pot_symm hW] at h2
  linear_combination h1 - h2

end LocalisationII.Separation
