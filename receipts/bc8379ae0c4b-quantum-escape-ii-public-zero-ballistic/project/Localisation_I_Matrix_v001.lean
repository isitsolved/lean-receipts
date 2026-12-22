module
public import Localisation_I_Binary_v001
public import Mathlib.Algebra.Group.Fin.Basic
/-! Coordinates are cells and orbital labels. A finite set of allowed relative
displacements includes arbitrary intra-cell and inter-cell transitions. -/
@[expose] public section
noncomputable section
namespace Ballistic.Cell
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

structure Spec where
  dim : ℕ
  extra : ℕ
  steps : Finset (Ballistic.Lattice dim × Fin (extra+1))
  cap : ℝ

abbrev Orb (d : Spec) := Fin (d.extra+1)
abbrev Index (d : Spec) := Ballistic.Lattice d.dim × Orb d
abbrev Vec (d : Spec) := Space (Index d)
variable {d : Spec}

def pos (j : Fin d.dim) (i : Index d) : ℝ := i.1 j
theorem pos_add (j : Fin d.dim) (i k : Index d) : pos j (i+k) = pos j i + pos j k := by
  simp [pos]

def tr (a : Index d) := shift (Equiv.addRight a)
theorem tr_at (a : Index d) (x : Vec d) (i : Index d) : tr a x i = x (i+a) := rfl
theorem tr_norm (a : Index d) (x : Vec d) : ‖tr a x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),show ⟪tr a x,tr a x⟫ = ⟪x,x⟫ from
    permuteIP _ x x,← norm_eq_sqrt_re_inner]
theorem tr_site (a i : Index d) : tr a (site (i+a)) = site i := by
  apply lp.ext; funext k
  rw [tr_at]
  by_cases h : k = i
  · subst k; simp [site]
  · simp [site,lp.single_apply_ne _ _ _ h,lp.single_apply_ne _ _ _ (show k+a ≠ i+a from
      fun e => h (add_right_cancel e))]
theorem tr_zero (x : Vec d) : tr 0 x = x := by apply lp.ext; funext; simp [tr_at]
theorem tr_add (b a : Index d) (x : Vec d) : tr b (tr a x) = tr (b+a) x := by
  apply lp.ext; funext; simp [tr_at,add_assoc]
theorem tr_inv (a : Index d) (x : Vec d) : tr (-a) (tr a x) = x := by
  rw [tr_add,neg_add_cancel,tr_zero]
theorem tr_adj (a : Index d) (x y : Vec d) : ⟪tr a x,y⟫ = ⟪x,tr (-a) y⟫ := by
  have h : ⟪tr a x,tr a (tr (-a) y)⟫ = ⟪x,tr (-a) y⟫ := permuteIP _ _ _
  rwa [tr_add,add_neg_cancel,tr_zero] at h

structure Hop (d : Spec) where
  L : Op (Index d)
  real : RealHop L
  bound : ‖L‖ ≤ |d.cap|
  zero : ∀ i, L (site i) i = 0
  band : ∀ i k, k-i ∉ d.steps → L (site k) i = 0

def matrix (A : Hop d) (i k : Index d) := A.L (site k) i
instance hopSigma (d : Spec) : MeasurableSpace (Hop d) := MeasurableSpace.comap matrix inferInstance
theorem matrix_meas (d : Spec) : Measurable (@matrix d) := Measurable.of_comap_le le_rfl

def translate (a : Index d) (A : Hop d) : Hop d where
  L := (tr a).comp (A.L.comp (tr (-a)))
  real := by
    constructor
    · intro x y
      simp only [ContinuousLinearMap.comp_apply]
      rw [tr_adj,A.real.sym,tr_adj,neg_neg]
    · intro x
      have e (b : Index d) (u : Vec d) : K (tr b u) = tr b (K u) := rfl
      simp only [ContinuousLinearMap.comp_apply,e,A.real.real]
  bound := by
    apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
    intro x
    simp only [ContinuousLinearMap.comp_apply,tr_norm]
    exact (A.L.le_of_opNorm_le A.bound _).trans_eq (by rw [tr_norm])
  zero := by
    intro i
    have e : tr (-a) (site i) = site (i+a) := by simpa using tr_site (-a) (i+a)
    simp only [ContinuousLinearMap.comp_apply,e,tr_at,A.zero]
  band := by
    intro i k hk
    have e : tr (-a) (site k) = site (k+a) := by simpa using tr_site (-a) (k+a)
    simp only [ContinuousLinearMap.comp_apply,e,tr_at]
    exact A.band _ _ (by simpa using hk)

theorem translated (a : Index d) (A : Hop d) (x : Vec d) :
    (translate a A).L (tr a x) = tr a (A.L x) := by
  simp only [translate,ContinuousLinearMap.comp_apply,tr_inv]

theorem matrix_shift (a : Index d) (A : Hop d) (i k : Index d) :
    matrix (translate a A) i k = matrix A (i+a) (k+a) := by
  unfold matrix
  conv_lhs => rw [← tr_site a k,translated,tr_at]

theorem translate_meas (a : Index d) : Measurable (translate a) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap _ (MeasurableSpace.comap matrix _) ≤ _
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  apply Measurable.of_eval; intro i
  apply Measurable.of_eval; intro k
  simp only [Function.comp_def,matrix_shift]
  exact (measurable_pi_apply (k+a)).comp ((measurable_pi_apply (i+a)).comp (matrix_meas d))

theorem Hop.extL {A B : Hop d} (h : A.L = B.L) : A = B := by
  cases A; cases B; congr

theorem translate_add (a b : Index d) (A : Hop d) :
    translate b (translate a A) = translate (b+a) A := by
  apply Hop.extL; ext x : 1
  simp only [translate,ContinuousLinearMap.comp_apply,tr_add,neg_add,add_comm (-a) (-b)]

theorem translate_zero (A : Hop d) : translate 0 A = A := by
  apply Hop.extL; ext x : 1; simp [translate,tr_zero]

#print axioms translate_meas
end Ballistic.Cell
