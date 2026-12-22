import Localisation_II_RangeGraph_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable [CompleteSpace H] {S : H → H → Prop} {P : H →L[ℂ] H}

theorem realize (h : Solvable S P) :
    ∃ A : H →ₗ.[ℂ] H, IsSelfAdjoint A ∧ ExactGraph S A := by
  obtain ⟨G,hi,hs,hg⟩ := range_solution h
  let E := LinearEquiv.ofInjective G hi
  let A : H →ₗ.[ℂ] H := ⟨G.range,E.symm.toLinearMap - G.range.subtype +
    P.toLinearMap.comp G.range.subtype⟩
  have ha (x : G.range) : A x = E.symm x - (x:H) + P x := rfl
  have he (u : A.domain) : S u (A u) := by
    have HH := hg (E.symm u)
    rw [show G (E.symm u) = (u : H) from LinearEquiv.ofInjective_symm_apply G u] at HH
    exact HH
  have hd : Dense (A.domain : Set H) := dense_solution G hi hs
  have hmain {x y : H} (ht : ∀ u : A.domain, ⟪y,(u:H)⟫_ℂ = ⟪x,A u⟫_ℂ) :
      ∃ v : A.domain, (v:H) = x ∧ A v = y := by
    have hr : G (y + x - P x) = x := by
      apply ext_inner_right ℂ
      intro z
      have hz := ht (E z)
      rw [ha,E.symm_apply_apply] at hz
      change ⟪y,G z⟫_ℂ = ⟪x,z - G z + P (G z)⟫_ℂ at hz
      rw [inner_add_right,inner_sub_right] at hz
      rw [hs,inner_sub_left,inner_add_left,h.pot]
      linear_combination hz
    refine ⟨E (y+x-P x),hr,?_⟩
    rw [ha,E.symm_apply_apply]
    change y + x - P x - G (y + x - P x) + P (G (y + x - P x)) = y
    rw [hr]
    abel
  refine ⟨A,LinearPMap.isSelfAdjoint_def.mpr ?_,?_⟩
  · have hh : A.IsFormalAdjoint A := fun x y => h.symm (he x) (he y)
    have hl := LinearPMap.IsFormalAdjoint.le_adjoint hd hh
    suffices A†.domain ≤ A.domain from
      (LinearPMap.eq_of_le_of_domain_eq hl (le_antisymm hl.1 this)).symm
    intro x hx
    obtain ⟨v,hv,_⟩ := hmain (LinearPMap.adjoint_isFormalAdjoint hd ⟨x,hx⟩)
    exact (show (v:H) = x from hv) ▸ v.property
  intro x y
  exact ⟨fun hxy => hmain fun u => h.symm hxy (he u),by rintro ⟨u,rfl,rfl⟩; exact he u⟩

end LocalisationII.Separation
