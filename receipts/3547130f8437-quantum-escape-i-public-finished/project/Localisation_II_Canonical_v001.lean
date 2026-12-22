import Localisation_II_Domains_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {W : ℝ → ℝ} {M : ℝ} {z y : Space} {a b : ℂ}

/-- Matching requires only a single common value. Its two outward slopes
are then opposite, without a second equation to solve. -/
theorem matched_onto (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) (f : Line) :
    ∃ x, Matched W x (f - x + wholePot hm hw x) := by
  let r := traceInput (pos f)
  let l := traceInput (neg f)
  let a := (r+l)/2
  obtain ⟨x,hx⟩ := shift_profile (potentials hm hw).1 (pos f) a
  obtain ⟨y,hy⟩ := shift_profile (potentials hm hw).2 (neg f) a
  have hh : l - a = -(r - a) := by unfold a; ring
  refine ⟨joinSides x y,a,r-a,?_,?_⟩
  · rw [map_add,map_sub,wholePot,spliced_pos,join_pos]
    exact hx
  · rw [map_add,map_sub,wholePot,spliced_neg,join_neg,← hh]
    exact hy

theorem line_operator (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) :
    ∃ A : Line →ₗ.[ℂ] Line, IsSelfAdjoint A ∧ ExactGraph (Matched W) A :=
  realize (P := wholePot hm hw)
    ⟨fun _ => matched_zero,matched_symm hm hw,whole_symm hm hw,matched_onto hm hw⟩

theorem ExactGraph.action_on {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : H → H → Prop} {A : H →ₗ.[ℂ] H} (h : ExactGraph S A) (u : A.domain) : S u (A u) :=
  (h _ _).mpr ⟨u,rfl,rfl⟩

theorem ExactGraph.unique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : H → H → Prop} {A B : H →ₗ.[ℂ] H} (h : ExactGraph S A) (k : ExactGraph S B) :
    A = B := by
  suffices hl : ∀ {C D : H →ₗ.[ℂ] H}, ExactGraph S C → ExactGraph S D → C ≤ D from
    le_antisymm (hl h k) (hl k h)
  intro C D hc hd
  have he (x : C.domain) := (hd _ _).mp (hc.action_on x)
  constructor
  · intro x hx
    obtain ⟨u,hu,_⟩ := he ⟨x,hx⟩
    exact (show (u:H) = x from hu) ▸ u.property
  intro x y hxy
  obtain ⟨u,hu,he'⟩ := he x
  rw [← he',show u = y from Subtype.ext (hu.trans hxy)]

end LocalisationII.Separation
