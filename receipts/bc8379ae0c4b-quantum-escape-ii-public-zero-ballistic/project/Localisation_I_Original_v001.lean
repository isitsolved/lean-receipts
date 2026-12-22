module
public import Localisation_I_RandomSite_v001
@[expose] public section
noncomputable section
namespace Ballistic.Cell
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

variable {d : Spec}

/-- Original configuration, with no random choice of orbital in the physical law. -/
def U (ω : Base d) := flow 1 (ω,0)
def J (j : Fin d.dim) (ω : Base d) := currentOp j (ω,0)
def meanJ (j : Fin d.dim) (ω : Base d) := avg 1 j (ω,0)

theorem J_matrix (j : Fin d.dim) (ω : Base d) (i k : Index d) :
    J j ω (site k) i =
      Complex.I * ((pos j k : ℂ) - (pos j i : ℂ)) * matrix ω.2 i k := by
  have e : matrix ω.2 i k = ∑ a ∈ d.steps, matrix ω.2 i (i+a) * site k (i+a) :=
    band_sum ω.2 (site k) i
  simp only [J,currentOp,read_zero,FunLike.coe_sum,Finset.sum_apply,FunLike.coe_smul,
    Pi.smul_apply,smul_eq_mul,piece_at]
  rw [e,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  by_cases he : i+a = k
  · subst k; rw [pos_add,Complex.ofReal_add,add_sub_cancel_left]
  · simp [site,lp.single_apply_ne _ _ _ he]

theorem J_mean (j : Fin d.dim) (ω : Base d) (t : ℝ) (x : Vec d) :
    meanJ j ω t x = t⁻¹ • ∫ s in (0:ℝ)..t, (U ω).U (-s) (J j ω ((U ω).U s x)) := rfl

theorem domain_eq (ω : Base d) : domainAt ω = dom ω.1 := by
  simp [domainAt,show potential 1 ω.1 = ω.1 by funext i; simp [potential]]

theorem model_solution (ω : Base d) : Solves (U ω) (dom ω.1)
    (fun x => ω.2.L x + diag ω.1 x) := by
  have s := solves 1 (ω,0)
  rw [read_zero,show potential 1 ω.1 = ω.1 by funext i; simp [potential]] at s
  unfold ham at s
  simpa only [U,show potential 1 ω.1 = ω.1 by funext i; simp [potential]] using s

theorem H_matrix (ω : Base d) (i k : Index d) :
    (ω.2.L (site k) + diag ω.1 (site k)) i =
      if i = k then (ω.1 i : ℂ) else matrix ω.2 i k := by
  rw [FunLike.coe_add,Pi.add_apply,diag_apply (siteDom _ _)]
  split
  · next h => subst k; rw [ω.2.zero]; simp [site]
  · next h => simp [site,lp.single_apply_ne _ _ _ h,matrix]

theorem unique_dynamics (ω : Base d) (F : Flow (Vec d) K)
    (sol : Solves F (dom ω.1) (fun x => ω.2.L x + diag ω.1 x)) :
    ∀ t x, F.U t x = (U ω).U t x := by
  have h : Cross F (U ω) 0 0 :=
    rankOne (domDense _) sol (model_solution ω) (by
      intro x hx y hy
      rw [inner_add_left,inner_add_right,ω.2.real.sym,diagSymm _ x hx y hy])
      (fun _ _ => by simp)
  exact fun t x => h.silent x (Or.inl fun _ => inner_zero_left _) t

theorem position (j : Fin d.dim) (ω : Base d) :
    PositionIdentity (pos j) (U ω) (meanJ j ω) := motion 1 j (ω,0)

theorem original (μ : Law d) (nd : siteRandom μ.P) :
    (∀ j : Fin d.dim, (ensModelAction (liftLaw μ) 1 j).Q = 0) ∧
    (∀ᵐ ω ∂μ.P, (∀ j : Fin d.dim,
      Strong (meanJ j ω) 0 ∧ ZeroTransport (pos j) (U ω)) ∧ Radial pos (U ω)) ∧
    ∀ x ∈ dom (radius (@pos d)),
      Tendsto (fun t => (∫ ω, m2 pos (U ω) x t ∂μ.P) / t^2) both (𝓝 0) := by
  have h := lifted μ nd
  have ae := (all_orbitals μ _).mp h.2 0
  refine ⟨h.1,ae,fun x hx => meanM2 (A := meanJ) (B := speed) ?_ ?_ hx⟩
  · intro t y i
    exact (meas_at ((regularU d 1 t).meas y) i).comp
      (measurable_id.prodMk (measurable_const (a := (0 : Orb d))))
  · exact ae.mono fun ω hw => ⟨hw.2,fun j => position j ω,fun j => avgBound 1 j (ω,0)⟩

#print axioms J_matrix
#print axioms model_solution
#print axioms original
end Ballistic.Cell
