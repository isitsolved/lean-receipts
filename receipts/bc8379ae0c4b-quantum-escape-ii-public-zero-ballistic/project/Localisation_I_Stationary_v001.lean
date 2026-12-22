module
public import Localisation_I_Ensemble_v001
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

open ProbabilityTheory
variable {d : ℕ} (μ : Ensemble d)

/-- Keep every other site and replace this one with a fixed placeholder. -/
def eraseSite (i : Lattice d) (ω : Config d) := Function.update ω i 0

def localRandom : Prop := ∀ i : Lattice d, ∀ᵐ x ∂μ.P.map (eraseSite i),
    ∀ a, condDistrib (fun ω => ω i) (eraseSite i) μ.P x ≠ Measure.dirac a

theorem same_hopping {c : ℝ} (hc : c ≠ 0) (nd : localRandom μ) :
    Partners μ.P (Perturbs (fun ω => dom (potential c ω)) (ham (hopping d) c) site) := by
  intro i good hg
  let rebuild := fun z : Config d × ℝ => Function.update z.1 i z.2
  have mr : Measurable rebuild := measurable_update'
  have mx : Measurable (eraseSite i) :=
    measurable_update'.comp (measurable_id.prodMk (measurable_const (a := (0:ℝ))))
  have back : ∀ ω, rebuild (eraseSite i ω,ω i) = ω := by
    intro ω; simp [rebuild,eraseSite,Function.update_idem]
  have he := refreshConditional mx (Y := fun ω => ω i) (by fun_prop) mr back (nd i) hg
  filter_upwards [he] with ω hw
  obtain ⟨a,ha,g⟩ := hw
  refine ⟨rebuild (eraseSite i ω,a),g,changeHam _ hc _ _ _ ?_⟩
  refine ⟨by simpa [rebuild,eraseSite] using ha,?_⟩
  intro k hk; simp [rebuild,eraseSite,Function.update_of_ne hk]

/-- Stationary diagonal disorder on the infinite scalar lattice with deterministic
nearest-neighbour hopping. No independence, density or moment hypothesis. -/
theorem stationaryI (c : ℝ) (nd : localRandom μ) (hc : c ≠ 0) :
    (∀ j : Fin d, (ensModelAction μ c j).Q = 0) ∧
    (∀ᵐ ω ∂μ.P, (∀ j : Fin d,
      Strong (andersonAvg c j ω) 0 ∧ ZeroTransport (coordinate j) (andersonFlow c ω)) ∧
      Radial coordinate (andersonFlow c ω)) ∧
    ∀ x ∈ dom (radius (@coordinate d)),
      Tendsto (fun t => (∫ ω, m2 coordinate (andersonFlow c ω) x t ∂μ.P) / t^2)
        both (𝓝 0) := by
  choose W h using fun j : Fin d => ensProjection_field μ c j
  let trace := fun j => ensRealise μ c j (W j) (h j).1 (h j).2
  have iv := ae_all_iff.mpr fun j => (trace j).invariant (X := coordinate j) (B := 2)
    (Eventually.of_forall fun ω =>
      ⟨andersonPosition c j ω,andersonGroup c ω,andersonBound c j ω⟩)
  have out : Conclusion μ.P coordinate (andersonFlow c) (andersonAvg c) (fun j => (W j).val) := by
    apply conditionalOfTrace (B := fun _ => 2+2) (same_hopping μ hc nd)
      (evolution_meas (hopReal d) c) (fun j => (trace j).columns)
    filter_upwards [iv] with ω hw
    refine ⟨domDense _,andersonSolves c ω,?_,fun j => ⟨andersonPosition c j ω,hw j⟩⟩
    intro x hx y hy
    rw [ham,ham,inner_add_left,inner_add_right,hopSymm,diagSymm _ x hx y hy]
  exact ⟨fun j => (trace j).projection 0 (out.1.mono fun _ hh => (hh.1 j).1),
    out.1.mono fun ω hh => ⟨fun j => (hh.1 j).2,hh.2⟩,out.2⟩

#print axioms same_hopping
#print axioms stationaryI
end Ballistic
