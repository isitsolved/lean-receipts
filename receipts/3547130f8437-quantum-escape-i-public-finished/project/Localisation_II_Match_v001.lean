import Localisation_II_ComparisonLimit_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

open Scatter
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {A : H →L[ℂ] H} {V : ℝ → G →L[ℂ] G} {J : H →L[ℂ] G} {z a : H} {b : G} {C : ℝ}

/-! Transfer the scalar law across a possibly nonisometric intertwiner.
The square root of the positive compression commutes with the source flow. -/

open scoped ComplexOrder

omit [CompleteSpace G] in
theorem comm_root (P : H →L[ℂ] H) (hp : 0 ≤ P) :
    ∃ Q : H →L[ℂ] H, IsSelfAdjoint Q ∧ (∀ x, Q (Q x) = P x) ∧
      ∀ L, Commute P L → Commute Q L := by
  refine ⟨CFC.sqrt P, IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P),?_,?_⟩
  · intro x
    change (CFC.sqrt P * CFC.sqrt P) x = _
    rw [CFC.sqrt_mul_sqrt_self P hp]
  · intro L h
    rw [CFC.sqrt_eq_real_sqrt P hp]
    exact h.cfcₙ_real Real.sqrt

theorem transferred_law (ha : IsSelfAdjoint A) (hv : Dynamics V)
    (hJ : ∀ t x, J (U A t x) = V t (J x)) (z : H) :
    ∃ y, Law V (J z) (endpointMeasure ha y) := by
  let P := (ContinuousLinearMap.adjoint J).comp J
  have hp : 0 ≤ P :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_adjoint_comp_self J)
  have he (x y : H) : ⟪P x,y⟫_ℂ = ⟪J x,J y⟫_ℂ := ContinuousLinearMap.adjoint_inner_left J y (J x)
  have hc (t) : Commute P (U A t) := by
    change P * U A t = U A t * P
    ext x : 1
    apply ext_inner_right ℂ
    intro y
    change ⟪P (U A t x),y⟫_ℂ = ⟪U A t (P x),y⟫_ℂ
    rw [U_move ha,he,he,hJ,hJ,← hv.isom (-t) (V t (J x)),← hv.add,neg_add_cancel,hv.start]
  obtain ⟨Q,hq,hh,hcomm⟩ := comm_root P hp
  refine ⟨Q z,?_⟩
  intro t
  have ht : Commute Q (U A t) := hcomm _ (hc t)
  have hx : Q (U A t z) = U A t (Q z) := congrArg (fun L : H →L[ℂ] H => L z) ht.eq
  rw [← corr ha (Q z) t,← hJ t z,← he z,← hh z,self_symm hq,hx]

theorem transfer_ac (ha : IsSelfAdjoint A) (hv : Dynamics V)
    (hj : Defect A V J a b) (hz : ∀ x, endpointMeasure ha x ≪ volume)
    {l : Filter ℝ} (hl : l = atTop ∨ l = atBot) (z : H) :
    ∃ v : G, (∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ ≪ volume ∧ Law V v μ) ∧
      Tendsto (fun t => dist (J (U A t z)) (V t v)) l (𝓝 0) := by
  obtain ⟨L,hL,he⟩ := regular_map ha hv hj hz hl
  obtain ⟨y,hy⟩ := transferred_law ha hv he z
  exact ⟨L z,⟨_,inferInstance,hz y,hy⟩,(path_iff hv).mp (hL z)⟩

end LocalisationII.Separation
