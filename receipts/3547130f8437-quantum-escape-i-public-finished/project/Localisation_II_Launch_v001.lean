import Localisation_II_Corrector_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

open Scatter
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {L : ℝ}
variable {W : ℝ → ℝ} {M : ℝ} {B : Space →ₗ.[ℂ] Space} {V : ℝ → Space →L[ℂ] Space}
  {l : Filter ℝ}

theorem channel_band (hW : Potential W M) (hb : IsSelfAdjoint B) (hB : Side W B)
    (hv : Dynamics V) (hg : Generates B V)
    (hi : ∀ᵐ E ∂μ, |E| ≤ L) (hac : μ ≪ volume)
    (J : Lp ℂ 2 μ →L[ℂ] Space) (h : ∀ f, ∃ a b, Profile W (J f) (J (energy hi f)) a b)
    (hl : l = atTop ∨ l = atBot) :
    ∃ v : Space, (∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν ≪ volume ∧ Law V v ν) ∧
      Tendsto (fun t => dist (J (char μ t)) (V t v)) l (𝓝 0) := by
  obtain ⟨F,u,a,b,hF,hd⟩ := correct hW hb hB hg h
  obtain ⟨v,hv',ht⟩ := transfer_ac (energy_self hi) hv hd (energy_ac hi hac) hl (char μ 0)
  simp_rw [← rotate_eq hi,rotate_char,add_zero] at ht
  have hle : l ≤ cocompact ℝ := by
    rw [cocompact_eq_atBot_atTop]
    rcases hl with rfl | rfl
    · exact le_sup_right
    · exact le_sup_left
  have he := ((weak_char hac u).mono_left hle).mul_const ‖b‖
  rw [zero_mul] at he
  have hi' := he.add ht
  rw [zero_add] at hi'
  refine ⟨v,hv',tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi'
    (fun t => dist_nonneg) (fun t => ?_)⟩
  apply (dist_triangle _ (F (char μ t)) _).trans
  rw [dist_comm (J _),dist_eq_norm,hF,norm_smul]

theorem approx_limit [l.NeBot] {p : ℝ → Space} (h : ∀ ε : ℝ, 0 < ε →
    ∃ q : ℝ → Space, (∃ v, Tendsto q l (𝓝 v)) ∧ ∀ t, dist (p t) (q t) < ε) :
    ∃ v, Tendsto p l (𝓝 v) := by
  apply CompleteSpace.complete
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε he
  obtain ⟨q,⟨v,hv⟩,hq⟩ := h (ε/4) (by positivity)
  let S := {t | dist (q t) v < ε/4}
  have hs : S ∈ l := Metric.tendsto_nhds.mp hv _ (by positivity : 0 < ε/4)
  refine ⟨p '' S,image_mem_map hs,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  change dist (q x) v < ε/4 at hx
  change dist (q y) v < ε/4 at hy
  linarith [dist_triangle_right (p x) (p y) v,dist_triangle (p x) (q x) v,
    dist_triangle (p y) (q y) v,hq x,hq y]

end LocalisationII.Separation
