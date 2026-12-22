import Localisation_II_UpperCheck_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def ExactGraph (S : H → H → Prop) (A : H →ₗ.[ℂ] H) : Prop :=
  ∀ x y, S x y ↔ ∃ u : A.domain, (u:H) = x ∧ A u = y

/-- The differential relation has a unique zero fibre, the Green symmetry
and a solution of the shifted equation after the bounded term is removed. -/
structure Solvable (S : H → H → Prop) (P : H →L[ℂ] H) : Prop where
  zero : ∀ y, S 0 y → y = 0
  symm : ∀ {x y z w}, S x y → S z w → ⟪y,z⟫_ℂ = ⟪x,w⟫_ℂ
  pot : ∀ x y, ⟪P x,y⟫_ℂ = ⟪x,P y⟫_ℂ
  onto : ∀ f, ∃ u, S u (f - u + P u)

variable {S : H → H → Prop} {P : H →L[ℂ] H}

theorem range_solution (h : Solvable S P) :
    ∃ G : H →ₗ[ℂ] H, Function.Injective G ∧
      (∀ x y, ⟪G x,y⟫_ℂ = ⟪x,G y⟫_ℂ) ∧ ∀ f, S (G f) (f - G f + P (G f)) := by
  choose g hg using h.onto
  have hs (x y) : ⟪g x,y⟫_ℂ = ⟪x,g y⟫_ℂ := by
    have ht := h.symm (hg x) (hg y)
    rw [inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,h.pot] at ht
    linear_combination -ht
  let G : H →ₗ[ℂ] H :=
    { toFun := g
      map_add' := fun x y => ext_inner_right ℂ fun z => by
        rw [hs,inner_add_left,inner_add_left,hs,hs]
      map_smul' := fun c x => ext_inner_right ℂ fun z => by
        rw [hs,inner_smul_left,inner_smul_left,hs,RingHom.id_apply] }
  refine ⟨G,?_,hs,hg⟩
  apply (injective_iff_map_eq_zero G).mpr
  intro x hx
  have hh : S (G x) (x - G x + P (G x)) := hg x
  rw [hx,map_zero,sub_zero,add_zero] at hh
  exact h.zero x hh

theorem dense_solution [CompleteSpace H] (G : H →ₗ[ℂ] H) (hi : Function.Injective G)
    (hs : ∀ x y, ⟪G x,y⟫_ℂ = ⟪x,G y⟫_ℂ) :
    Dense (G.range : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  apply hi
  rw [map_zero]
  apply ext_inner_right ℂ
  intro y
  rw [hs,inner_zero_left]
  exact (Submodule.mem_orthogonal' _ _).mp hx _ (LinearMap.mem_range_self G y)

end LocalisationII.Separation
