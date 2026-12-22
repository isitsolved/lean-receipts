import Localisation_II_FlowUniqueness_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {W : ℝ → ℝ} {M : ℝ} {z : Line} {U : ℝ → Line →L[ℂ] Line}

def Physical (W : ℝ → ℝ) (U : ℝ → Line →L[ℂ] Line) : Prop :=
  ∃ A : Line →ₗ.[ℂ] Line, IsSelfAdjoint A ∧ ExactGraph (Matched W) A ∧ Dynamics U ∧ Generates A U

theorem physical_exists (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) :
    ∃! U, Physical W U := by
  obtain ⟨A,ha,hA⟩ := line_operator hm hw
  obtain ⟨V,hv,gv⟩ := group_exists ha ((abs_nonneg _).trans (hw 0))
    (coupled_lower hm hw hA.action_on)
  refine ⟨V,⟨A,ha,hA,hv,gv⟩,?_⟩
  rintro T ⟨D,_,hD,ht,gt⟩
  rw [hD.unique hA] at gt
  exact group_unique ha ht gt hv gv

def evolution (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) := (physical_exists hm hw).exists.choose

theorem evolution_spec (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) :
    Physical W (evolution hm hw) := (physical_exists hm hw).exists.choose_spec

theorem independent_bound (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) {N : ℝ} (hn : ∀ x, |W x| ≤ N) :
    evolution hm hw = evolution hm hn :=
  (physical_exists hm hw).unique (evolution_spec hm hw) (evolution_spec hm hn)

theorem dynamics_inputs (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) :
    ∃ (A : Line →ₗ.[ℂ] Line) (B C : Space →ₗ.[ℂ] Space)
      (V T : ℝ → Space →L[ℂ] Space),
      IsSelfAdjoint A ∧ Realization W A ∧ IsSelfAdjoint B ∧ Side W B ∧
      IsSelfAdjoint C ∧ Side (fun x => W (-x)) C ∧ Dynamics (evolution hm hw) ∧
      Generates A (evolution hm hw) ∧ Dynamics V ∧ Generates B V ∧ Dynamics T ∧ Generates C T := by
  obtain ⟨A,ha,hA,hu,gu⟩ := evolution_spec hm hw
  obtain ⟨hr,hl⟩ := potentials hm hw
  obtain ⟨B,hb,hB⟩ := half_operator hr
  obtain ⟨C,hc,hC⟩ := half_operator hl
  have hM := (abs_nonneg _).trans (hw 0)
  obtain ⟨V,hv,gv⟩ := group_exists hb hM (side_lower hr hB.action_on)
  obtain ⟨T,ht,gt⟩ := group_exists hc hM (side_lower hl hC.action_on)
  exact ⟨A,B,C,V,T,ha,hA.action_on,hb,hB.action_on,hc,hC.action_on,hu,gu,hv,gv,ht,gt⟩

end LocalisationII.Separation
