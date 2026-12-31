import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

section
/-! # The finite-degree core shared by scalar fields and Weyl spinors
Finite dimensionality comes from polynomial degree. Density comes once,
from Stone−Weierstrass followed by the continuous map into L². -/

open scoped BigOperators
open Set MeasureTheory
namespace FieldTheory.Vacuum.PolynomialDensity
noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜]
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
variable [MeasurableSpace K] [BorelSpace K]
variable {d : ℕ}

/-- Evaluate a polynomial with finite-dimensional real-coordinate inputs. -/
def eval (coordinates : Fin d → C(K, 𝕜)) :
    MvPolynomial (Fin d) 𝕜 →ₐ[𝕜] C(K, 𝕜) := MvPolynomial.aeval coordinates

omit [MeasurableSpace K] [BorelSpace K] in
theorem eval_dense (coordinates : Fin d → C(K, 𝕜))
    (real : ∀ j, star (coordinates j) = coordinates j)
    (separates : ∀ x y : K, x ≠ y → ∃ j, coordinates j x ≠ coordinates j y) :
    DenseRange (eval coordinates) := by
  let S := Set.range coordinates
  let A := StarAlgebra.adjoin 𝕜 S
  have star_le : star S ⊆ S := by
    intro z hz
    obtain ⟨j, hj⟩ := Set.mem_star.mp hz
    exact ⟨j, by rw [← star_star z, ← hj, real]⟩
  have alg : A.toSubalgebra = (eval coordinates).range := by
    rw [StarAlgebra.adjoin_toSubalgebra, union_eq_left.mpr star_le,
      Algebra.adjoin_range_eq_range_aeval]
    rfl
  have sep : A.SeparatesPoints := by
    intro x y h
    obtain ⟨j,hj⟩ := separates x y h
    exact ⟨_, ⟨coordinates j, StarAlgebra.subset_adjoin 𝕜 S ⟨j,rfl⟩, rfl⟩, hj⟩
  have top := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A sep
  rw [DenseRange, dense_iff_closure_eq]
  change closure (↑(eval coordinates).range : Set C(K, 𝕜)) = _
  rw [← alg]
  exact congrArg (fun s : StarSubalgebra 𝕜 C(K, 𝕜) => (s : Set C(K, 𝕜))) top

variable (μ : Measure K) [IsFiniteMeasure μ]

/-- The actual L² image, not a formal label on a spectral index. -/
def evalL2 (coordinates : Fin d → C(K, 𝕜)) :
    MvPolynomial (Fin d) 𝕜 →ₗ[𝕜] Lp 𝕜 2 μ :=
  (ContinuousMap.toLp 2 μ 𝕜).toLinearMap.comp (eval coordinates).toLinearMap

def degreePiece (coordinates : Fin d → C(K, 𝕜)) (N : ℕ) :
    Submodule 𝕜 (Lp 𝕜 2 μ) :=
  (MvPolynomial.restrictTotalDegree (Fin d) 𝕜 N).map (evalL2 μ coordinates)

instance degreePiece_finite (coordinates : Fin d → C(K, 𝕜)) (N : ℕ) :
    FiniteDimensional 𝕜 (degreePiece μ coordinates N) := by
  unfold degreePiece
  infer_instance

theorem degreePiece_mono (coordinates : Fin d → C(K, 𝕜)) :
    Monotone (degreePiece μ coordinates) := by
  intro N M hn
  apply Submodule.map_mono
  intro p hp
  exact (MvPolynomial.mem_restrictTotalDegree (Fin d) _ p).mpr
    (((MvPolynomial.mem_restrictTotalDegree (Fin d) _ p).mp hp).trans hn)

theorem degreePiece_exhaust (coordinates : Fin d → C(K, 𝕜)) :
    (⨆ N, degreePiece μ coordinates N) = LinearMap.range (evalL2 μ coordinates) := by
  apply le_antisymm
  · exact iSup_le fun N f ⟨p,_,he⟩ => ⟨p,he⟩
  · rintro f ⟨p,rfl⟩
    apply (le_iSup (degreePiece μ coordinates) p.totalDegree)
    exact ⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin d) _ p).mpr le_rfl, rfl⟩

/-- A single approximation argument yields an increasing, finite-dimensional,
dense polynomial filtration in L². -/
theorem degreePiece_dense [T2Space K] [SecondCountableTopology K] [μ.WeaklyRegular]
    (coordinates : Fin d → C(K, 𝕜))
    (real : ∀ j, star (coordinates j) = coordinates j)
    (separates : ∀ x y : K, x ≠ y → ∃ j, coordinates j x ≠ coordinates j y) :
    Dense (↑(⨆ N, degreePiece μ coordinates N) : Set (Lp 𝕜 2 μ)) := by
  rw [degreePiece_exhaust]
  exact (ContinuousMap.toLp_denseRange (E := 𝕜) (𝕜 := 𝕜) (p := 2) μ (by norm_num)).comp
    (eval_dense coordinates real separates) (ContinuousMap.toLp 2 μ 𝕜).continuous

/-- Radius and ambient dimension are both variable: the same space covers
the scalar Sᴰ and the Weyl S³ slice without duplicating approximation. -/
abbrev Round (d : ℕ) (r : ℝ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r

def roundCoord (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (r : ℝ) (j : Fin d) :
    C(Round d r, 𝕜) :=
  ⟨fun x => ((EuclideanSpace.equiv (Fin d) ℝ x.val j : ℝ) : 𝕜),
    RCLike.continuous_ofReal.comp
      ((continuous_apply j).comp
        ((EuclideanSpace.equiv (Fin d) ℝ).continuous.comp continuous_subtype_val))⟩

theorem roundCoord_star (r : ℝ) (j : Fin d) :
    star (roundCoord 𝕜 d r j) = roundCoord 𝕜 d r j := by
  ext x
  exact RCLike.conj_ofReal _

theorem roundCoord_separates (r : ℝ) {x y : Round d r} (h : x ≠ y) :
    ∃ j, roundCoord 𝕜 d r j x ≠ roundCoord 𝕜 d r j y := by
  by_contra! same
  apply h
  apply Subtype.ext
  apply (EuclideanSpace.equiv (Fin d) ℝ).injective
  funext j
  exact RCLike.ofReal_injective (same j)

theorem spherical_degreePieces_dense (r : ℝ) (ν : Measure (Round d r))
    [IsFiniteMeasure ν] [ν.WeaklyRegular] :
    Dense (↑(⨆ N, degreePiece ν (roundCoord 𝕜 d r) N) : Set (Lp 𝕜 2 ν)) :=
  degreePiece_dense ν (roundCoord 𝕜 d r) (roundCoord_star r) fun _ _ => roundCoord_separates r

-- The two components of a Weyl spinor may share the same degree bound.
local notation "H(" ν ")" => Lp ℂ 2 ν

section PolynomialOperators
open MvPolynomial

abbrev Pol (𝕜 : Type*) [CommSemiring 𝕜] (d : ℕ) := MvPolynomial (Fin d) 𝕜

/-- A coordinate times a partial derivative, the atoms of both rotation
generators and tangent quaternion frame derivatives. -/
def coordDeriv (i j : Fin d) : Pol 𝕜 d →ₗ[𝕜] Pol 𝕜 d where
  toFun p := X j * pderiv i p
  map_add' p q := by rw [map_add, mul_add]
  map_smul' c p := by rw [(pderiv i).map_smul, mul_smul_comm]; rfl

theorem coordDeriv_homogeneous (i j : Fin d) {p : Pol 𝕜 d} {N : ℕ}
    (hp : p.IsHomogeneous N) : (coordDeriv i j p).IsHomogeneous N := by
  change (X j * pderiv i p).IsHomogeneous N
  cases N with
  | zero =>
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
    rw [hp, pderiv_C, mul_zero]
    exact isHomogeneous_zero (Fin d) 𝕜 0
  | succ n =>
    have h := (isHomogeneous_X (R := 𝕜) j).mul (hp.pderiv (i := i))
    simpa [Nat.add_comm] using h

theorem degree_preservation_of_homogeneous (D : Pol 𝕜 d →ₗ[𝕜] Pol 𝕜 d)
    (hom : ∀ n p, p.IsHomogeneous n → (D p).IsHomogeneous n)
    {N : ℕ} (p : Pol 𝕜 d) (hp : p ∈ restrictTotalDegree _ _ N) :
    D p ∈ restrictTotalDegree _ _ N := by
  have degree := (mem_restrictTotalDegree (Fin d) N p).mp hp
  rw [← sum_homogeneousComponent p]
  rw [map_sum]
  refine Submodule.sum_mem _ fun n hn => (mem_restrictTotalDegree (Fin d) N _).mpr ?_
  have hp' := (hom n _ (homogeneousComponent_isHomogeneous n p)).totalDegree_le
  exact hp'.trans ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)).trans degree)

/-- A linear-coefficient field preserves the common finite filtration.
Choosing a skew coefficient matrix includes both scalar rotations and
the three right-quaternion matrices. -/
def linearField (A : Fin d → Fin d → 𝕜) : Pol 𝕜 d →ₗ[𝕜] Pol 𝕜 d :=
  ∑ i, ∑ j, A i j • coordDeriv i j

theorem linearField_preserves_degree (A : Fin d → Fin d → 𝕜)
    {N : ℕ} (p : Pol 𝕜 d) (hp : p ∈ restrictTotalDegree _ _ N) :
    linearField A p ∈ restrictTotalDegree _ _ N := by
  apply degree_preservation_of_homogeneous _ ?_ p hp
  intro n q hq
  change linearField A q ∈ homogeneousSubmodule (Fin d) 𝕜 n
  simp only [linearField, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact (homogeneousSubmodule (Fin d) 𝕜 n).smul_mem _ (coordDeriv_homogeneous i j hq)

section Curves
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]

/-- Chain rule for the evaluation of an ambient multivariate polynomial
along a differentiable curve, proved on the polynomial's generators. -/
theorem hasDerivAt_eval_curve (p : Pol A d) {c : ℝ → Fin d → A}
    {t : ℝ} {v : Fin d → A} (hc : ∀ i, HasDerivAt (fun a => c a i) (v i) t) :
    HasDerivAt (fun a => MvPolynomial.eval (c a) p)
      (∑ i, v i * MvPolynomial.eval (c t) (pderiv i p)) t := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [pderiv_C, map_zero, mul_zero, Finset.sum_const_zero, eval_C]
    exact hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact HasDerivAt.add hp hq
  | mul_X p j hp =>
    have key :
        (∑ i, v i * MvPolynomial.eval (c t) (pderiv i (p * X j))) =
        (∑ i, v i * MvPolynomial.eval (c t) (pderiv i p)) * c t j +
          MvPolynomial.eval (c t) p * v j := by
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, eval_X, mul_add,
        Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      · simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      · calc
          _ = ∑ i, if i = j then v i * MvPolynomial.eval (c t) p else 0 := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases hj : i = j
            · subst i
              simp [pderiv_X]
            · simp [pderiv_X, hj, Ne.symm hj]
          _ = _ := by simp [mul_comm]
    rw [key]
    simp only [map_mul, eval_X]
    change HasDerivAt ((fun a => MvPolynomial.eval (c a) p) * fun a => c a j) _ t
    exact HasDerivAt.mul hp (hc j)

/-- Tangential descent: if the two polynomial representatives agree along
a curve, they give the same directional derivative there. This is the
step that prevents a hidden dependence on an off-sphere extension. -/
theorem directional_derivative_congr (p q : Pol A d) {c : ℝ → Fin d → A}
    {t : ℝ} {v : Fin d → A} (hc : ∀ i, HasDerivAt (fun a => c a i) (v i) t)
    (same : ∀ a, MvPolynomial.eval (c a) p = MvPolynomial.eval (c a) q) :
    (∑ i, v i * MvPolynomial.eval (c t) (pderiv i p)) =
      (∑ i, v i * MvPolynomial.eval (c t) (pderiv i q)) := by
  have h := hasDerivAt_eval_curve p hc
  have h' := hasDerivAt_eval_curve q hc
  rw [funext same] at h
  exact h.unique h'

end Curves

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem eval_apply (coordinates : Fin d → C(K, 𝕜)) (p : Pol 𝕜 d) (x : K) :
    eval coordinates p x = MvPolynomial.eval (fun j => coordinates j x) p := by
  change (ContinuousMap.evalAlgHom 𝕜 𝕜 x) (MvPolynomial.aeval coordinates p) = _
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  rfl

/-- An orthonormal pair in the ambient space traces a circle on the unit sphere. -/
def roundCurve (x v : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1) (hv : ‖v‖ = 1)
    (orth : inner ℝ x v = 0) (t : ℝ) : Round d 1 :=
  ⟨Real.cos t • x + Real.sin t • v, by
    apply (mem_sphere_zero_iff_norm).mpr
    have horth : inner ℝ (Real.cos t • x) (Real.sin t • v) = 0 := by
      simp [real_inner_smul_left, real_inner_smul_right, orth]
    have hn : ‖Real.cos t • x + Real.sin t • v‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, horth]
      simp [norm_smul, hx, hv, add_comm]
    have hprod : (‖Real.cos t • x + Real.sin t • v‖ - 1) *
        (‖Real.cos t • x + Real.sin t • v‖ + 1) = 0 := by nlinarith [hn]
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · linarith [norm_nonneg (Real.cos t • x + Real.sin t • v)]⟩

/-- On a full-support finite measure, equality of polynomial L² classes
implies equality of their directional derivatives in every unit tangent.
The tangent derivative is therefore intrinsic, not an off-sphere choice. -/
theorem round_derivative_descends (ν : Measure (Round d 1)) [IsFiniteMeasure ν]
    [ν.IsOpenPosMeasure] (p q : Pol ℂ d)
    (same : evalL2 ν (roundCoord ℂ d 1) p = evalL2 ν (roundCoord ℂ d 1) q)
    (x v : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1) (hv : ‖v‖ = 1)
    (orth : inner ℝ x v = 0) :
    let x' := fun j => (EuclideanSpace.equiv (Fin d) ℝ x j : ℂ)
    let v' := fun j => (EuclideanSpace.equiv (Fin d) ℝ v j : ℂ)
    (∑ j, v' j * MvPolynomial.eval x' (pderiv j p)) =
      (∑ j, v' j * MvPolynomial.eval x' (pderiv j q)) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let c := fun t j => ((Real.cos t * e x j + Real.sin t * e v j : ℝ) : ℂ)
  have sameC : eval (roundCoord ℂ d 1) p = eval (roundCoord ℂ d 1) q :=
    (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) ν) same
  have hc (i : Fin d) : HasDerivAt (fun a => c a i) (e v i : ℂ) 0 := by
    have h := ((Real.hasDerivAt_cos 0).mul_const (e x i)).add
      ((Real.hasDerivAt_sin 0).mul_const (e v i))
    have h' : HasDerivAt ((fun a => Real.cos a * e x i) + fun a => Real.sin a * e v i)
        (e v i) 0 := by
      convert h using 1
      simp
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h')
  have hc_same (t : ℝ) : MvPolynomial.eval (c t) p = MvPolynomial.eval (c t) q := by
    have h := congrArg (fun f : C(Round d 1, ℂ) => f (roundCurve x v hx hv orth t)) sameC
    rw [eval_apply,eval_apply] at h
    simpa [roundCoord,roundCurve,c,e] using h
  have h := directional_derivative_congr p q hc hc_same
  simpa [c,e] using h

/-- Tangential descent for any tangent, including a vanishing rotation field. -/
theorem round_derivative_descends_any (ν : Measure (Round d 1)) [IsFiniteMeasure ν]
    [ν.IsOpenPosMeasure] (p q : Pol ℂ d)
    (same : evalL2 ν (roundCoord ℂ d 1) p = evalL2 ν (roundCoord ℂ d 1) q)
    (x v : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1) (orth : inner ℝ x v = 0) :
    let x' := fun j => (EuclideanSpace.equiv (Fin d) ℝ x j : ℂ)
    let v' := fun j => (EuclideanSpace.equiv (Fin d) ℝ v j : ℂ)
    (∑ j, v' j * MvPolynomial.eval x' (pderiv j p)) =
      (∑ j, v' j * MvPolynomial.eval x' (pderiv j q)) := by
  by_cases hv : v = 0
  · simp [hv]
  · let w := ‖v‖⁻¹ • v
    have wunit : ‖w‖ = 1 := by
      simp [w, norm_smul, hv]
    have wperp : inner ℝ x w = 0 := by simp [w, real_inner_smul_right,orth]
    have vw : v = ‖v‖ • w := by simp [w, smul_smul, hv]
    have hd := round_derivative_descends ν p q same x w hx wunit wperp
    rw [vw]
    dsimp only at hd ⊢
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc,
      ← Finset.mul_sum]
    exact congrArg ((‖v‖ : ℂ) * ·) hd

/-- Coordinate representation of a linear real ambient field. -/
def ambientCoeffs (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (i j : Fin d) : ℂ :=
  let e := EuclideanSpace.equiv (Fin d) ℝ
  (e (T (e.symm (Pi.single j 1))) i : ℂ)

theorem ambientCoeffs_apply
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    let e := EuclideanSpace.equiv (Fin d) ℝ
    (∑ j, ambientCoeffs T i j * (e x j : ℂ)) = (e (T x) i : ℂ) := by
  classical
  let e := EuclideanSpace.equiv (Fin d) ℝ
  change (∑ j, (e (T (e.symm (Pi.single j 1))) i : ℂ) * (e x j : ℂ)) = _
  have ex : ∑ j, e x j • (Pi.single j (1:ℝ)) = e x := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  have h := congrArg (fun w => e (T (e.symm w)) i) ex
  exact_mod_cast (by
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      e.symm_apply_apply] at h
    simpa only [mul_comm] using h)

theorem linearField_eval (A : Fin d → Fin d → ℂ) (p : Pol ℂ d) (x : Fin d → ℂ) :
    MvPolynomial.eval x (linearField A p) =
      ∑ i, (∑ j, A i j * x j) * MvPolynomial.eval x (pderiv i p) := by
  simp only [linearField, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    MvPolynomial.smul_eq_C_mul, map_mul, eval_C, coordDeriv, LinearMap.coe_mk,
    AddHom.coe_mk, eval_X, Finset.sum_mul, mul_assoc]

/-- A tangent linear field maps L²-equivalent polynomial representatives to
L²-equivalent representatives. Its invariance is now a statement about
restrictions to the sphere, not merely ambient polynomials. -/
theorem round_linearField_well_defined (ν : Measure (Round d 1))
    [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (tangent : ∀ x, ‖x‖ = 1 → inner ℝ x (T x) = 0) (p q : Pol ℂ d)
    (same : evalL2 ν (roundCoord ℂ d 1) p = evalL2 ν (roundCoord ℂ d 1) q) :
    evalL2 ν (roundCoord ℂ d 1) (linearField (ambientCoeffs T) p) =
    evalL2 ν (roundCoord ℂ d 1) (linearField (ambientCoeffs T) q) := by
  apply congrArg (ContinuousMap.toLp 2 ν ℂ)
  ext x
  have hx := mem_sphere_zero_iff_norm.mp x.property
  have h := round_derivative_descends_any ν p q same x.val (T x.val) hx (tangent _ hx)
  change eval (roundCoord ℂ d 1) (linearField (ambientCoeffs T) p) x =
    eval (roundCoord ℂ d 1) (linearField (ambientCoeffs T) q) x
  simp only [eval_apply, linearField_eval]
  change (∑ i, (∑ j, ambientCoeffs T i j * (EuclideanSpace.equiv (Fin d) ℝ x.val j : ℂ)) *
    MvPolynomial.eval _ (pderiv i p)) =
    (∑ i, (∑ j, ambientCoeffs T i j * (EuclideanSpace.equiv (Fin d) ℝ x.val j : ℂ)) *
    MvPolynomial.eval _ (pderiv i q))
  simp only [ambientCoeffs_apply]
  exact h

/-- The dense operator core, written as a subtype of the actual L² space. -/
abbrev roundCore (ν : Measure (Round d 1)) [IsFiniteMeasure ν] :
    Submodule ℂ (Lp ℂ 2 ν) :=
  (evalL2 ν (roundCoord ℂ d 1)).range

/-- Descend a tangent linear field to a genuine linear endomorphism of the
polynomial L² core. The quotient kernel is protected by the great-circle proof. -/
def roundGenerator (ν : Measure (Round d 1)) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (tangent : ∀ x, ‖x‖ = 1 → inner ℝ x (T x) = 0) :
    roundCore ν →ₗ[ℂ] roundCore ν :=
  let f := evalL2 ν (roundCoord ℂ d 1)
  let g := f.rangeRestrict.comp (linearField (ambientCoeffs T))
  (f.ker.liftQ g (by
    intro p hp
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change f (linearField (ambientCoeffs T) p) = 0
    have h := round_linearField_well_defined ν T tangent p 0 (by simpa using hp)
    simpa [f] using h)).comp f.quotKerEquivRange.symm.toLinearMap

theorem roundGenerator_eval (ν : Measure (Round d 1)) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (tangent : ∀ x, ‖x‖ = 1 → inner ℝ x (T x) = 0) (p : Pol ℂ d) :
    roundGenerator ν T tangent ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict p) =
      (evalL2 ν (roundCoord ℂ d 1)).rangeRestrict (linearField (ambientCoeffs T) p) := by
  unfold roundGenerator
  dsimp only
  let f := evalL2 ν (roundCoord ℂ d 1)
  have h : f.quotKerEquivRange.symm (f.rangeRestrict p) = f.ker.mkQ p :=
    f.quotKerEquivRange_symm_apply_image p ⟨p,rfl⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h, Submodule.mkQ_apply,
    Submodule.liftQ_apply]
  rfl

theorem roundGenerator_invariant (ν : Measure (Round d 1))
    [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (tangent : ∀ x, ‖x‖ = 1 → inner ℝ x (T x) = 0) (N : ℕ)
    (f : roundCore ν) (hf : f.val ∈ degreePiece ν (roundCoord ℂ d 1) N) :
    (roundGenerator ν T tangent f).val ∈ degreePiece ν (roundCoord ℂ d 1) N := by
  obtain ⟨p, hp, he⟩ := hf
  have h : f = (evalL2 ν (roundCoord ℂ d 1)).rangeRestrict p := Subtype.ext he.symm
  rw [h, roundGenerator_eval]
  exact ⟨linearField (ambientCoeffs T) p, linearField_preserves_degree _ p hp, rfl⟩

/-- Degree pieces as subspaces of the operator domain, so finite-dimensional
diagonalization can be applied there rather than to an unbounded map on L². -/
def roundCorePiece (ν : Measure (Round d 1)) [IsFiniteMeasure ν] (N : ℕ) :
    Submodule ℂ (roundCore ν) :=
  (degreePiece ν (roundCoord ℂ d 1) N).comap (roundCore ν).subtype

instance roundCorePiece_finite (ν : Measure (Round d 1)) [IsFiniteMeasure ν] (N : ℕ) :
    FiniteDimensional ℂ (roundCorePiece ν N) := by
  let g : roundCorePiece ν N →ₗ[ℂ] degreePiece ν (roundCoord ℂ d 1) N :=
    ((roundCore ν).subtype.comp (roundCorePiece ν N).subtype).codRestrict _
      (fun x => x.property)
  apply Module.Finite.of_injective g
  intro x y h
  have h' := congrArg (fun z : degreePiece ν (roundCoord ℂ d 1) N => z.val) h
  apply Subtype.ext
  apply Subtype.ext
  exact h'

theorem roundCorePiece_exhaust (ν : Measure (Round d 1)) [IsFiniteMeasure ν] :
    (⨆ N, roundCorePiece ν N) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨p,h⟩ := x.property
  apply le_iSup (roundCorePiece ν) p.totalDegree
  exact ⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin d) _ p).mpr le_rfl, h⟩

theorem roundGenerator_preserves_corePiece (ν : Measure (Round d 1))
    [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (tangent : ∀ x, ‖x‖ = 1 → inner ℝ x (T x) = 0) (N : ℕ)
    (f : roundCore ν) (hf : f ∈ roundCorePiece ν N) :
    roundGenerator ν T tangent f ∈ roundCorePiece ν N :=
  roundGenerator_invariant ν T tangent N f hf

end PolynomialOperators

end
end FieldTheory.Vacuum.PolynomialDensity
end
