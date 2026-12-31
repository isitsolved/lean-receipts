import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Physics.Analysis.Symmetry

section
/-! Assemble the spatial Weyl operator on the actual S³ polynomial core.
Both differentiation and integration use the same right-quaternion frame. -/
namespace FieldTheory.Vacuum.ConcreteWeyl
open PolynomialDensity PolynomialSymmetry Geometry MeasureTheory
open scoped ComplexConjugate

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 4)
def μ : Measure (Round 4 1) := roundMeasure (E := E)
instance : IsFiniteMeasure μ := roundMeasure_finite
instance : μ.IsOpenPosMeasure := roundMeasure_fullSupport

abbrev Scalar := roundCore μ
abbrev Spinor := WithLp 2 (Scalar × Scalar)

def unpack : Spinor ≃L[ℂ] Scalar × Scalar :=
  WithLp.prodContinuousLinearEquiv 2 ℂ Scalar Scalar

def fromPair (p : Scalar × Scalar →ₗ[ℂ] Scalar × Scalar) : Spinor →ₗ[ℂ] Spinor :=
  unpack.symm.toLinearEquiv.toLinearMap.comp (p.comp unpack.toLinearEquiv.toLinearMap)

def axisD (k : Fin 3) : Scalar →ₗ[ℂ] Scalar :=
  roundGenerator μ (axis k) fun x _ => axis_orth k x

def deriv (k : Fin 3) : Spinor →ₗ[ℂ] Spinor := fromPair ((axisD k).prodMap (axisD k))

def pauli (M : Matrix (Fin 2) (Fin 2) ℂ) : Spinor →ₗ[ℂ] Spinor :=
  let p : Scalar × Scalar →ₗ[ℂ] Scalar := LinearMap.fst ℂ Scalar Scalar
  let q : Scalar × Scalar →ₗ[ℂ] Scalar := LinearMap.snd ℂ Scalar Scalar
  fromPair ((M 0 0 • p + M 0 1 • q).prod (M 1 0 • p + M 1 1 • q))

@[simp]
theorem unpack_deriv (k : Fin 3) (x : Spinor) :
    unpack (deriv k x) = (axisD k (unpack x).1, axisD k (unpack x).2) := by
  simp [deriv,fromPair]

@[simp]
theorem unpack_pauli (M : Matrix (Fin 2) (Fin 2) ℂ) (x : Spinor) :
    unpack (pauli M x) =
      (M 0 0 • (unpack x).1 + M 0 1 • (unpack x).2,
       M 1 0 • (unpack x).1 + M 1 1 • (unpack x).2) := by
  simp [pauli,fromPair]

theorem spinor_inner (x y : Spinor) :
    inner ℂ x y = inner ℂ (unpack x).1 (unpack y).1 +
      inner ℂ (unpack x).2 (unpack y).2 := rfl

set_option maxHeartbeats 1200000 in
theorem deriv_skew (k : Fin 3) (x y : Spinor) :
    inner ℂ (deriv k x) y = -inner ℂ x (deriv k y) := by
  simp only [spinor_inner,unpack_deriv]
  have h₁ := concrete_round_axis_skew k (unpack x).1 (unpack y).1
  have h₂ := concrete_round_axis_skew k (unpack x).2 (unpack y).2
  change inner ℂ (axisD k _) _ = -inner ℂ _ (axisD k _) at h₁ h₂
  rw [h₁,h₂]
  ring

theorem scalar_smul_left (x y : Scalar) (c : ℂ) :
    inner ℂ (c • x) y = conj c * inner ℂ x y := inner_smul_left (𝕜 := ℂ) (E := Scalar) x y c

theorem scalar_smul_right (x y : Scalar) (c : ℂ) :
    inner ℂ x (c • y) = c * inner ℂ x y := inner_smul_right (𝕜 := ℂ) (E := Scalar) x y c

set_option maxHeartbeats 1200000 in
theorem pauli_skew (M : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ i j, conj (M i j) = -M j i) (x y : Spinor) :
    inner ℂ (pauli M x) y = -inner ℂ x (pauli M y) := by
  rw [spinor_inner,spinor_inner,unpack_pauli,unpack_pauli]
  simp only [inner_add_left, inner_add_right, scalar_smul_left, scalar_smul_right, h]
  ring

theorem pauli_commutes_deriv (M : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 3) (x : Spinor) :
    pauli M (deriv k x) = deriv k (pauli M x) := by
  apply unpack.injective
  simp [map_add,map_smul]

def clifford (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![spinA,spinB,spinC] k

theorem clifford_skew (k : Fin 3) (i j : Fin 2) :
    conj (clifford k i j) = -clifford k j i := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [clifford,spinA,spinB,spinC]

def principal (k : Fin 3) : Spinor →ₗ[ℂ] Spinor :=
  (pauli (clifford k)).comp (deriv k)

/-- The unit-round Weyl operator in the quaternion frame; the −3/2
connection term is scalar and this sign agrees with the doubled spin square. -/
def dirac : Spinor →ₗ[ℂ] Spinor :=
  principal 0 + principal 1 + principal 2 - ((3/2 : ℂ) • LinearMap.id)

theorem principal_symmetric (k : Fin 3) : LinearMap.IsSymmetric (𝕜 := ℂ) (E := Spinor) (principal k) := by
  intro x y
  change inner ℂ (pauli (clifford k) (deriv k x)) y =
    inner ℂ x (pauli (clifford k) (deriv k y))
  rw [pauli_skew _ (clifford_skew k), deriv_skew, neg_neg, ← pauli_commutes_deriv]

theorem dirac_symmetric : LinearMap.IsSymmetric (𝕜 := ℂ) (E := Spinor) dirac := by
  unfold dirac
  apply ((principal_symmetric 0).add (principal_symmetric 1)).add (principal_symmetric 2) |>.sub
  exact (LinearMap.IsSymmetric.id (𝕜 := ℂ) (E := Spinor)).smul (by
    convert Complex.conj_ofReal (3/2 : ℝ) using 1 <;> norm_num)

/-- Both components use the same finite degree cutoff. -/
def piece (N : ℕ) : Submodule ℂ Spinor :=
  ((roundCorePiece μ N).prod (roundCorePiece μ N)).comap unpack.toLinearEquiv.toLinearMap

@[simp]
theorem mem_piece (N : ℕ) (f : Spinor) :
    f ∈ piece N ↔ (unpack f).1 ∈ roundCorePiece μ N ∧ (unpack f).2 ∈ roundCorePiece μ N := Iff.rfl

instance piece_finite (N : ℕ) : FiniteDimensional ℂ (piece N) := by
  let P := roundCorePiece μ N
  have : FiniteDimensional ℂ P := roundCorePiece_finite μ N
  let f := unpack.symm.toLinearEquiv.toLinearMap.comp (P.subtype.prodMap P.subtype)
  let g : P × P →ₗ[ℂ] piece N := f.codRestrict _ (fun x => by
    apply (mem_piece N _).2
    change (unpack (unpack.symm (x.1.val,x.2.val))).1 ∈ P ∧
      (unpack (unpack.symm (x.1.val,x.2.val))).2 ∈ P
    rw [unpack.apply_symm_apply]
    exact ⟨x.1.property,x.2.property⟩)
  apply Module.Finite.of_surjective g
  intro x
  obtain ⟨h₁,h₂⟩ := (mem_piece N x.val).1 x.property
  refine ⟨(⟨(unpack x).1,h₁⟩,⟨(unpack x).2,h₂⟩), ?_⟩
  apply Subtype.ext
  change unpack.symm ((unpack x).1,(unpack x).2) = x.val
  rw [Prod.eta,unpack.symm_apply_apply]

theorem corePiece_mono : Monotone (roundCorePiece μ) := by
  intro m n h
  exact Submodule.comap_mono (degreePiece_mono μ (roundCoord ℂ 4 1) h)

theorem piece_exhaust : (⨆ n, piece n) = ⊤ := by
  apply top_unique
  intro f _
  have both (x : Scalar) : ∃ N, x ∈ roundCorePiece μ N := by
    apply (Submodule.mem_iSup_of_directed _ corePiece_mono.directed_le).mp
    rw [roundCorePiece_exhaust]
    trivial
  obtain ⟨M, hm⟩ := both (unpack f).1
  obtain ⟨N, hn⟩ := both (unpack f).2
  apply le_iSup piece (max M N)
  exact (mem_piece _ _).2 ⟨corePiece_mono (le_max_left ..) hm,
    corePiece_mono (le_max_right ..) hn⟩

theorem deriv_preserves (k : Fin 3) (n : ℕ) {f : Spinor} (hf : f ∈ piece n) :
    deriv k f ∈ piece n := by
  rw [mem_piece, unpack_deriv]
  exact ⟨roundGenerator_preserves_corePiece μ _ _ n _ ((mem_piece n f).1 hf).1,
    roundGenerator_preserves_corePiece μ _ _ n _ ((mem_piece n f).1 hf).2⟩

theorem pauli_preserves (M : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) {f : Spinor} (hf : f ∈ piece n) :
    pauli M f ∈ piece n := by
  rw [mem_piece, unpack_pauli]
  obtain ⟨h₁,h₂⟩ := (mem_piece n f).1 hf
  let W := roundCorePiece μ n
  exact ⟨W.add_mem (W.smul_mem _ h₁) (W.smul_mem _ h₂),
    W.add_mem (W.smul_mem _ h₁) (W.smul_mem _ h₂)⟩

theorem dirac_preserves (n : ℕ) {f : Spinor} (hf : f ∈ piece n) : dirac f ∈ piece n := by
  have h (k : Fin 3) : principal k f ∈ piece n :=
    pauli_preserves (clifford k) n (deriv_preserves k n hf)
  change principal 0 f + principal 1 f + principal 2 f - (3/2 : ℂ) • f ∈ piece n
  exact (piece n).sub_mem
    ((piece n).add_mem ((piece n).add_mem (h 0) (h 1)) (h 2))
    ((piece n).smul_mem _ hf)

section Bracket
open MvPolynomial
abbrev P := Pol ℂ 4

private def polynomialAxis (k : Fin 3) : Derivation ℂ P P :=
  ∑ i : Fin 4, ∑ j : Fin 4, (ambientCoeffs (axis k) i j • X j : P) • pderiv i

private theorem polynomialAxis_apply (k : Fin 3) (p : P) :
    polynomialAxis k p = linearField (ambientCoeffs (axis k)) p := by
  change ((polynomialAxis k : P →ₗ[ℂ] P) p) = _
  simp only [polynomialAxis, Derivation.coe_sum_linearMap, LinearMap.sum_apply,
    Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, linearField,
    LinearMap.smul_apply, coordDeriv, LinearMap.coe_mk, AddHom.coe_mk, smul_mul_assoc]

private theorem polynomialAxis_X (k : Fin 3) (i : Fin 4) :
    polynomialAxis k (X i) = ∑ j, ambientCoeffs (axis k) i j • X j := by
  classical
  rw [polynomialAxis_apply]
  simp only [linearField, LinearMap.sum_apply, LinearMap.smul_apply, coordDeriv,
    LinearMap.coe_mk, AddHom.coe_mk]
  calc
    _ = ∑ a : Fin 4, if a = i then (∑ b : Fin 4, ambientCoeffs (axis k) a b • X b) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a = i
      · simp [ha,pderiv_X]
      · simp [ha,Ne.symm ha,pderiv_X]
    _ = _ := by simp

private theorem axis_coeff (k : Fin 3) (i j : Fin 4) :
    ambientCoeffs (axis k) i j = (axisTable k (Pi.single j 1) i : ℂ) := rfl

private theorem poly_brackets :
    ⁅polynomialAxis 0,polynomialAxis 1⁆ = (2:ℂ) • polynomialAxis 2 ∧
    ⁅polynomialAxis 1,polynomialAxis 2⁆ = (2:ℂ) • polynomialAxis 0 ∧
    ⁅polynomialAxis 2,polynomialAxis 0⁆ = (2:ℂ) • polynomialAxis 1 := by
  refine ⟨?_,?_,?_⟩
  all_goals
    apply MvPolynomial.derivation_ext
    intro i
    simp only [Derivation.commutator_apply, Derivation.smul_apply, polynomialAxis_X,
      map_sum, Derivation.map_smul]
    simp only [axis_coeff, Fin.sum_univ_succ]
    fin_cases i <;>
      simp [axisTable,roundX,roundY,roundZ,Pi.single_apply, sub_eq_add_neg] <;> module

private theorem axisD_polynomial (k : Fin 3) (p : P) :
    axisD k ((evalL2 μ (roundCoord ℂ 4 1)).rangeRestrict p) =
      (evalL2 μ (roundCoord ℂ 4 1)).rangeRestrict (polynomialAxis k p) := by
  unfold axisD
  rw [roundGenerator_eval, polynomialAxis_apply]

private theorem bracket_descends (i j k : Fin 3)
    (h : ⁅polynomialAxis i,polynomialAxis j⁆ = (2:ℂ) • polynomialAxis k)
    (x : Scalar) :
    axisD i (axisD j x) - axisD j (axisD i x) = (2:ℂ) • axisD k x := by
  let F := (evalL2 μ (roundCoord ℂ 4 1)).rangeRestrict
  obtain ⟨p,hp⟩ := x.property
  have hx : x = F p := Subtype.ext hp.symm
  rw [hx]
  simp only [F, axisD_polynomial, ← map_sub, ← map_smul]
  apply congrArg ((evalL2 μ (roundCoord ℂ 4 1)).rangeRestrict)
  exact congrArg (fun D : Derivation ℂ P P => D p) h

private theorem spin_bracket_descends (i j k : Fin 3)
    (h : ⁅polynomialAxis i,polynomialAxis j⁆ = (2:ℂ) • polynomialAxis k) :
    deriv i * deriv j - deriv j * deriv i = 2 * deriv k := by
  ext x
  apply unpack.injective
  simp only [two_mul, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply,
    unpack_deriv, map_sub, map_add]
  apply Prod.ext
  · exact (bracket_descends i j k h _).trans (two_smul _ _)
  · exact (bracket_descends i j k h _).trans (two_smul _ _)

/-- Frame brackets as operator equalities on the actual two-component core. -/
theorem deriv_brackets :
    deriv 0 * deriv 1 - deriv 1 * deriv 0 = 2 * deriv 2 ∧
    deriv 1 * deriv 2 - deriv 2 * deriv 1 = 2 * deriv 0 ∧
    deriv 2 * deriv 0 - deriv 0 * deriv 2 = 2 * deriv 1 :=
  ⟨spin_bracket_descends 0 1 2 poly_brackets.1,
    spin_bracket_descends 1 2 0 poly_brackets.2.1,
    spin_bracket_descends 2 0 1 poly_brackets.2.2⟩

end Bracket

set_option maxHeartbeats 1000000 in
theorem pauli_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    pauli (M*N) = pauli M * pauli N := by
  ext x
  apply unpack.injective
  simp only [Module.End.mul_apply, unpack_pauli, Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [show (0 : Fin 1).succ = (1 : Fin 2) from rfl]
  apply Prod.ext <;> module

theorem pauli_neg (M : Matrix (Fin 2) (Fin 2) ℂ) : pauli (-M) = -pauli M := by
  ext x
  apply unpack.injective
  simp only [LinearMap.neg_apply, map_neg, unpack_pauli, Matrix.neg_apply]
  apply Prod.ext
  · change (-M 0 0) • (unpack x).1 + (-M 0 1) • (unpack x).2 =
      -(M 0 0 • (unpack x).1 + M 0 1 • (unpack x).2)
    module
  · change (-M 1 0) • (unpack x).1 + (-M 1 1) • (unpack x).2 =
      -(M 1 0 • (unpack x).1 + M 1 1 • (unpack x).2)
    module

theorem pauli_one : pauli (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext x
  apply unpack.injective
  simp [unpack_pauli]

theorem deriv_commute_pauli (k : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (deriv k) (pauli M) := by
  ext x
  exact (pauli_commutes_deriv M k x).symm

abbrev Dbl := 2 * (principal 0 + principal 1 + principal 2) - (3 : Module.End ℂ Spinor)

set_option maxHeartbeats 1500000 in
/-- The square before the spin-connection shift is the scalar Casimir
plus twice the unshifted Weyl operator. -/
theorem concrete_principal_square :
    (principal 0 + principal 1 + principal 2)^2 =
      -(deriv 0 * deriv 0 + deriv 1 * deriv 1 + deriv 2 * deriv 2) +
        2 * (principal 0 + principal 1 + principal 2) := by
  obtain ⟨aa,bb,cc,ab,bc,ca,ba,cb,ac⟩ := spin_clifford_table
  obtain ⟨xy,yz,zx⟩ := deriv_brackets
  have pb {M N K : Matrix (Fin 2) (Fin 2) ℂ} (h : M*N = K) :
      pauli M * pauli N = pauli K := by rw [← pauli_mul,h]
  have comm (k : Fin 3) :
      ∀ u ∈ [pauli spinA,pauli spinB,pauli spinC], Commute (deriv k) u := by
    intro u h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> exact deriv_commute_pauli _ _
  have h := round_frame_principal_square (deriv 0) (deriv 1) (deriv 2)
    (pauli spinA) (pauli spinB) (pauli spinC)
    (by simpa only [pauli_neg,pauli_one] using pb aa)
    (by simpa only [pauli_neg,pauli_one] using pb bb)
    (by simpa only [pauli_neg,pauli_one] using pb cc)
    (pb ab) (pb bc) (pb ca)
    (by simpa only [pauli_neg] using pb ba)
    (by simpa only [pauli_neg] using pb cb)
    (by simpa only [pauli_neg] using pb ac) xy yz zx (comm 0) (comm 1) (comm 2)
  exact h

set_option maxHeartbeats 1500000 in
theorem shifted_casimir :
    Dbl^2 + 2 * Dbl =
      4 * (-(deriv 0 * deriv 0 + deriv 1 * deriv 1 + deriv 2 * deriv 2)) + 3 := by
  let P := principal 0 + principal 1 + principal 2
  change (2 * P - 3)^2 + 2 * (2 * P - 3) = _
  calc
    _ = 4 * (P^2 - 2 * P) + 3 := by noncomm_ring; norm_num [nsmul_eq_mul]
    _ = _ := by
      change 4 * ((principal 0 + principal 1 + principal 2)^2 - 2 * P) + 3 = _
      rw [concrete_principal_square]
      change 4 * (-(deriv 0 * deriv 0 + deriv 1 * deriv 1 + deriv 2 * deriv 2) + 2 * P - 2 * P) + 3 = _
      rw [add_sub_cancel_right]

private theorem numEnd_apply (n : ℕ) (f : Spinor) : (n : Module.End ℂ Spinor) f = (n:ℂ) • f := by
  rw [Module.End.natCast_apply]
  exact (Nat.cast_smul_eq_nsmul ℂ n f).symm

private theorem twoEnd_apply (f : Spinor) : (2 : Module.End ℂ Spinor) f = (2:ℂ) • f :=
  numEnd_apply 2 f
private theorem threeEnd_apply (f : Spinor) : (3 : Module.End ℂ Spinor) f = (3:ℂ) • f :=
  numEnd_apply 3 f

theorem doubled_eq (f : Spinor) : Dbl f = (2:ℂ) • dirac f := by
  simp only [Dbl, dirac, LinearMap.sub_apply, Module.End.mul_apply, twoEnd_apply,
    threeEnd_apply, LinearMap.smul_apply, LinearMap.id_apply]
  module

private theorem spin_smul_right (x y : Spinor) (c : ℂ) :
    inner ℂ x (c • y) = c * inner ℂ x y := inner_smul_right (𝕜 := ℂ) (E := Spinor) x y c
private theorem spin_self (x : Spinor) : (inner ℂ x x).re = ‖x‖^2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) (E := Spinor) x

/-- The shifted Weyl square and nonnegativity of the componentwise scalar
Casimir exclude zero. No computation of the frequencies is needed. -/
theorem dirac_no_zero (f : Spinor) (hz : dirac f = 0) : f = 0 := by
  have hD : Dbl f = 0 := by
    rw [doubled_eq, hz]
    exact smul_zero (A := Spinor) (2 : ℂ)
  have hh := congrArg (fun op : Module.End ℂ Spinor => op f) shifted_casimir
  have fourEnd (g : Spinor) : (4 : Module.End ℂ Spinor) g = (4:ℂ) • g :=
    numEnd_apply 4 g
  simp only [pow_two, Module.End.mul_apply, LinearMap.add_apply, LinearMap.neg_apply,
    fourEnd, threeEnd_apply, hD, map_zero, add_zero] at hh
  have h := congrArg (fun x : Spinor => inner ℂ f x) hh
  have s (k : Fin 3) : inner ℂ f (deriv k (deriv k f)) =
      -inner ℂ (deriv k f) (deriv k f) := by
    have h := deriv_skew k f (deriv k f)
    linear_combination h
  simp only [inner_zero_right, inner_add_right, inner_neg_right, spin_smul_right, s] at h
  have hr := congrArg Complex.re h
  simp only [Complex.zero_re, Complex.add_re, Complex.neg_re, Complex.mul_re, spin_self] at hr
  norm_num at hr
  have hf : ‖f‖ = 0 := by
    nlinarith [norm_nonneg f, sq_nonneg ‖deriv 0 f‖, sq_nonneg ‖deriv 1 f‖,
      sq_nonneg ‖deriv 2 f‖]
  exact norm_eq_zero.mp hf

abbrev FullSpinor := WithLp 2 (Lp ℂ 2 μ × Lp ℂ 2 μ)

def embed : Spinor →L[ℂ] FullSpinor :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ (Lp ℂ 2 μ) (Lp ℂ 2 μ)
  let P := (roundCore μ).subtypeL
  e.symm.toContinuousLinearMap.comp ((P.prodMap P).comp unpack.toContinuousLinearMap)

theorem embed_inner (f g : Spinor) : inner ℂ (embed f) (embed g) = inner ℂ f g := rfl

def embedIsometry : Spinor →ₗᵢ[ℂ] FullSpinor where
  toLinearMap := embed.toLinearMap
  norm_map' f := by
    change ‖embed f‖ = ‖f‖
    have h : ‖embed f‖^2 = ‖f‖^2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (E := FullSpinor),
        ← inner_self_eq_norm_sq (𝕜 := ℂ) (E := Spinor),embed_inner]
    simpa using (sq_eq_sq_iff_abs_eq_abs _ _).mp h

theorem embed_dense : DenseRange embed := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ (Lp ℂ 2 μ) (Lp ℂ 2 μ)
  have hd : DenseRange ((↑) : Scalar → Lp ℂ 2 μ) := by
    apply denseRange_subtype_val.mpr
    change Dense (↑(LinearMap.range (evalL2 μ (roundCoord ℂ 4 1))) : Set (Lp ℂ 2 μ))
    rw [← degreePiece_exhaust]
    exact spherical_degreePieces_dense 1 μ
  change DenseRange (e.symm ∘ (Prod.map (Subtype.val : Scalar → Lp ℂ 2 μ)
    (Subtype.val : Scalar → Lp ℂ 2 μ)) ∘ unpack)
  apply e.symm.surjective.denseRange.comp _ e.symm.continuous
  exact (hd.prodMap hd).comp unpack.surjective.denseRange
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))

end
end FieldTheory.Vacuum.ConcreteWeyl
end

section
/-! Phase evolution on the completed Hilbert sum of signed frequencies.
The geometric spectral identification is not assumed by this definition. -/

namespace FieldTheory.Vacuum.Evolution

open scoped lp

noncomputable section

def phase (ω t : ℝ) : ℂ := Complex.exp ((↑(-(t * ω)) : ℂ) * Complex.I)

theorem norm_phase (ω t : ℝ) : ‖phase ω t‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

theorem phase_zero (ω : ℝ) : phase ω 0 = 1 := by simp [phase]

theorem phase_add (ω t s : ℝ) : phase ω (t + s) = phase ω t * phase ω s := by
  simp [phase, add_mul, Complex.ofReal_add, Complex.exp_add]
  exact mul_comm _ _

theorem mode_derivative (ω t : ℝ) (v : ℂ) :
    HasDerivAt (fun s => phase ω s * v)
      ((-(ω : ℂ) * Complex.I) * (phase ω t * v)) t := by
  let k : ℂ := -(ω : ℂ) * Complex.I
  have h := (((hasDerivAt_id' t).smul_const k).cexp).mul_const v
  have eq (s : ℝ) : s • k = ((↑(-(s * ω)) : ℂ) * Complex.I) := by
    simp [k, Complex.real_smul]
    ring
  have he (s : ℝ) : phase ω s = Complex.exp (s • k) :=
    congrArg Complex.exp (eq s).symm
  simp only [he]
  convert h using 1
  rw [one_smul]
  change k * (Complex.exp (t • k) * v) = Complex.exp (t • k) * k * v
  ring

theorem mode_equation (ω t : ℝ) (v : ℂ) :
    Complex.I * deriv (fun s => phase ω s * v) t =
      (ω : ℂ) * (phase ω t * v) := by
  rw [(mode_derivative ω t v).deriv]
  calc
    _ = -(ω : ℂ) * (Complex.I * Complex.I) * (phase ω t * v) := by ring
    _ = _ := by rw [Complex.I_mul_I, mul_neg_one, neg_neg]

variable {ι : Type*}

def act (ω : ι → ℝ) (t : ℝ) (f : ℓ²(ι, ℂ)) : ℓ²(ι, ℂ) :=
  ⟨fun i => phase (ω i) t * f i, (lp.memℓp f).mono' (by
    intro i
    rw [norm_mul, norm_phase, one_mul])⟩

theorem act_apply (ω : ι → ℝ) (t : ℝ) (f : ℓ²(ι, ℂ)) (i : ι) :
    act ω t f i = phase (ω i) t * f i := rfl

theorem act_zero (ω : ι → ℝ) (f : ℓ²(ι, ℂ)) : act ω 0 f = f := by
  apply lp.ext
  funext i
  rw [act_apply, phase_zero, one_mul]

theorem act_add (ω : ι → ℝ) (t s : ℝ) (f : ℓ²(ι, ℂ)) :
    act ω (t+s) f = act ω t (act ω s f) := by
  apply lp.ext
  funext i
  simp [act_apply, phase_add, mul_assoc]

theorem act_norm (ω : ι → ℝ) (t : ℝ) (f : ℓ²(ι, ℂ)) :
    ‖act ω t f‖ = ‖f‖ := by
  have h (i : ι) : ‖act ω t f i‖ = ‖f i‖ := by
    rw [act_apply, norm_mul, norm_phase, one_mul]
  exact le_antisymm
    (lp.norm_mono (by norm_num) (fun i => (h i).le))
    (lp.norm_mono (by norm_num) (fun i => (h i).ge))

def unitary (ω : ι → ℝ) (t : ℝ) : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(ι, ℂ) where
  toFun := act ω t
  invFun := act ω (-t)
  left_inv f := by rw [← act_add, neg_add_cancel, act_zero]
  right_inv f := by rw [← act_add, add_neg_cancel, act_zero]
  map_add' f g := lp.ext (funext fun i => mul_add _ _ _)
  map_smul' z f := lp.ext (funext fun i => mul_left_comm _ _ _)
  norm_map' := act_norm ω t

end
end FieldTheory.Vacuum.Evolution
end

section
/-! Constant structure coefficients in the round quaternion frame fix the
Levi--Civita and spin connection terms without an elliptic theorem. -/
namespace FieldTheory.Vacuum.KoszulFrame

open Geometry

def eps (i j k : Fin 3) : ℤ :=
  if (i,j,k) = (0,1,2) ∨ (i,j,k) = (1,2,0) ∨ (i,j,k) = (2,0,1) then 1
  else if (i,j,k) = (0,2,1) ∨ (i,j,k) = (1,0,2) ∨ (i,j,k) = (2,1,0) then -1
  else 0

/-- Twice the connection coefficients from the constant-metric Koszul formula. -/
def twiceKoszul (i j k : Fin 3) : ℤ := 2 * (eps i j k - eps j k i + eps k i j)

theorem koszul (i j k : Fin 3) : twiceKoszul i j k = 2 * eps i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

noncomputable def gamma (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![spinA, spinB, spinC] i

/-- Multiply the spin-lift coefficient by eight before summing so the
only denominator is accounted for once. -/
noncomputable def eightLift (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ j, ∑ k, (twiceKoszul i j k : ℂ) • (gamma j * gamma k)

theorem lift_half_clifford (i : Fin 3) : eightLift i = (4 : ℂ) • gamma i := by
  obtain ⟨aa,bb,cc,ab,bc,ca,ba,cb,ac⟩ := spin_clifford_table
  fin_cases i <;> simp [eightLift, koszul, eps, gamma, Fin.sum_univ_succ,
    ab, bc, ca, ba, cb, ac] <;> module

theorem dirac_shift : (∑ i, gamma i * eightLift i) =
    (-12 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨aa,bb,cc,_,_,_,_,_,_⟩ := spin_clifford_table
  simp [lift_half_clifford, gamma, Fin.sum_univ_succ, aa, bb, cc]
  module

end FieldTheory.Vacuum.KoszulFrame
end

section
/-! ## The round spin frame in conformal de Sitter time
The geometric terms are computed in the orthonormal tetrad
`e₀ = Ω⁻¹ ∂η`, `eᵢ = Ω⁻¹ Eᵢ`; no eigenmode or elliptic theorem is used. -/

namespace FieldTheory.Vacuum.WeylBridge
open Geometry ConcreteWeyl
open scoped BigOperators

noncomputable section
abbrev W := Matrix (Fin 2) (Fin 2) ℂ
abbrev C := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ

/-- Upper-index Clifford matrices, in the left/right Weyl splitting.
The time matrix has square −1, the spatial matrices have square +1. -/
def timeGamma : C := Matrix.fromBlocks 0 (-1) 1 0
def spaceGamma (i : Fin 3) : C :=
  let s := Complex.I • clifford i
  Matrix.fromBlocks 0 s s 0

def spatialBlock (i : Fin 3) : W := Complex.I • clifford i

theorem spatialBlock_sq (i : Fin 3) : spatialBlock i * spatialBlock i = 1 := by
  obtain ⟨aa,bb,cc,_,_,_,_,_,_⟩ := spin_clifford_table
  fin_cases i <;> simp [spatialBlock,clifford,
    smul_smul, Complex.I_mul_I, aa,bb,cc]

/-- Tetrad labels, time and three spatial axes. -/
abbrev Tetrad := Unit ⊕ Fin 3
def t₀ : Tetrad := Sum.inl ()
def s (i : Fin 3) : Tetrad := Sum.inr i

def gUp : Tetrad → C := Sum.elim (fun _ => timeGamma) spaceGamma

/-- Lowered structure coefficients. Here `ρ=Ω⁻¹` and
`v=Ω'/Ω²`. The mixed term follows from differentiating eᵢ;
the spatial term is the already checked quaternion bracket. -/
def loweredBracket (ρ v : ℂ) : Tetrad → Tetrad → Tetrad → ℂ
  | .inl _, .inr i, .inr j => if i=j then -v else 0
  | .inr i, .inl _, .inr j => if i=j then v else 0
  | .inr i, .inr j, .inr k => 2*ρ*(KoszulFrame.eps i j k : ℂ)
  | _, _, _ => 0

/-- Twice the Levi–Civita coefficients: the metric in this frame is constant. -/
def twiceConn (ρ v : ℂ) (a b c : Tetrad) : ℂ :=
  loweredBracket ρ v a b c - loweredBracket ρ v b c a + loweredBracket ρ v c a b

theorem twiceConn_mixed (ρ v : ℂ) (i j : Fin 3) :
    twiceConn ρ v (s i) t₀ (s j) = (if i=j then 2*v else 0) ∧
    twiceConn ρ v (s i) (s j) t₀ = (if i=j then -2*v else 0) := by
  by_cases h : i=j
  · subst j
    constructor <;> simp [twiceConn,t₀,s,loweredBracket] <;> ring
  · simp [twiceConn,t₀,s,loweredBracket,h,Ne.symm h]

theorem twiceConn_space (ρ v : ℂ) (i j k : Fin 3) :
    twiceConn ρ v (s i) (s j) (s k) = ρ * (KoszulFrame.twiceKoszul i j k : ℂ) := by
  simp [twiceConn,s,loweredBracket,KoszulFrame.twiceKoszul]
  ring

/-- The left Weyl block of the spin lift in the Lorentz convention. The
minus sign is the covector convention for upper Clifford slots. -/
def leftLift (ρ v : ℂ) (a : Tetrad) : W :=
  (-1/8 : ℂ) • ∑ b, ∑ c, twiceConn ρ v a b c • (gUp b * gUp c).toBlocks₁₁

private theorem gamma_eq (i : Fin 3) : KoszulFrame.gamma i = clifford i := rfl

private theorem spatialLL (i j : Fin 3) :
    (gUp (s i)*gUp (s j)).toBlocks₁₁ = -(clifford i * clifford j) := by
  change (Matrix.fromBlocks 0 (spatialBlock i) (spatialBlock i) 0 *
    Matrix.fromBlocks 0 (spatialBlock j) (spatialBlock j) 0).toBlocks₁₁ = _
  simp [Matrix.fromBlocks_multiply,spatialBlock,smul_smul,Complex.I_mul_I]

private theorem timeSpaceLL (i : Fin 3) :
    (gUp t₀ * gUp (s i)).toBlocks₁₁ = -spatialBlock i := by
  change (Matrix.fromBlocks 0 (-1) 1 0 * Matrix.fromBlocks 0 (spatialBlock i)
    (spatialBlock i) 0).toBlocks₁₁ = _
  simp [Matrix.fromBlocks_multiply]

private theorem spaceTimeLL (i : Fin 3) :
    (gUp (s i) * gUp t₀).toBlocks₁₁ = spatialBlock i := by
  change (Matrix.fromBlocks 0 (spatialBlock i)
    (spatialBlock i) 0 * Matrix.fromBlocks 0 (-1) 1 0).toBlocks₁₁ = _
  simp [Matrix.fromBlocks_multiply]

theorem leftLift_space (ρ v : ℂ) (i : Fin 3) :
    leftLift ρ v (s i) = (ρ / 8) • KoszulFrame.eightLift i + (v/2) • spatialBlock i := by
  unfold leftLift
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  change (-1/8 : ℂ) • (
    (twiceConn ρ v (s i) t₀ t₀ • (gUp t₀*gUp t₀).toBlocks₁₁ +
     ∑ j, twiceConn ρ v (s i) t₀ (s j) • (gUp t₀*gUp (s j)).toBlocks₁₁) +
      ∑ j, (twiceConn ρ v (s i) (s j) t₀ • (gUp (s j)*gUp t₀).toBlocks₁₁ +
        ∑ k, twiceConn ρ v (s i) (s j) (s k) • (gUp (s j)*gUp (s k)).toBlocks₁₁)) = _
  have h00 : twiceConn ρ v (s i) t₀ t₀ = 0 := by simp [twiceConn,t₀,s,loweredBracket]
  rw [h00,zero_smul,zero_add]
  simp only [twiceConn_mixed, twiceConn_space,timeSpaceLL,spaceTimeLL,spatialLL,
    Finset.sum_add_distrib, ite_smul,zero_smul,Finset.sum_ite_eq, Finset.mem_univ,ite_true]
  have spatial :
      (∑ j, ∑ k, (ρ * (KoszulFrame.twiceKoszul i j k : ℂ)) • -(clifford j * clifford k)) =
        (-ρ) • KoszulFrame.eightLift i := by
    unfold KoszulFrame.eightLift
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [gamma_eq,gamma_eq]
    module
  rw [spatial]
  module

/-- Contract the spatial covariant derivatives with the raised space
Clifford blocks. This is where the `3/2` conformal term is forced. -/
theorem leftLift_contracted (ρ v : ℂ) :
    (∑ i, spatialBlock i * leftLift ρ v (s i)) =
      (-(3/2 : ℂ)*ρ*Complex.I + 3/2*v) • (1 : W) := by
  simp only [leftLift_space, mul_add, Finset.sum_add_distrib]
  have hsp :
      (∑ i, spatialBlock i * ((ρ/8) • KoszulFrame.eightLift i)) =
        (Complex.I * (ρ/8)) • ∑ i, KoszulFrame.gamma i * KoszulFrame.eightLift i := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [spatialBlock,gamma_eq,smul_smul,mul_comm (ρ/8) Complex.I]
  have hmix :
      (∑ i, spatialBlock i * ((v/2) • spatialBlock i)) = (3*(v/2)) • (1 : W) := by
    simp [spatialBlock_sq, Finset.sum_const, nsmul_eq_mul]
    have h3 : (3:W) = (3:ℂ) • (1:W) := by
      have hh := Algebra.algebraMap_eq_smul_one (R := ℂ) (A := W) ((3:ℕ):ℂ)
      rw [map_natCast] at hh
      exact hh
    rw [h3]
    module
  rw [hsp,hmix,KoszulFrame.dirac_shift]
  module

set_option maxHeartbeats 1000000 in
private theorem pauli_scalar (a : ℂ) (x : Spinor) : pauli (a • (1:W)) x = a • x := by
  apply unpack.injective
  simp [unpack_pauli,Matrix.smul_apply]
  rfl

/-- Left-chiral Weyl equation written before factoring out the conformal
weight. The last term is literally the contracted spin lift, not an
independent connection coefficient. -/
def geometricCauchy (ρ v : ℂ) (ψ Ψ : Spinor) : Spinor :=
  ρ • (Ψ + Complex.I • (principal 0 ψ + principal 1 ψ + principal 2 ψ)) +
    pauli (∑ i, spatialBlock i * leftLift ρ v (s i)) ψ

theorem geometricCauchy_normal (ρ v : ℂ) (ψ Ψ : Spinor) :
    geometricCauchy ρ v ψ Ψ =
      ρ • (Ψ + Complex.I • dirac ψ) + ((3/2 : ℂ)*v) • ψ := by
  rw [geometricCauchy,leftLift_contracted,pauli_scalar]
  simp only [dirac, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply]
  module

/-- On the marked de Sitter cylinder, the checked geometric equation is
equivalent to the actual polynomial-core Cauchy equation, with the correct
real conformal weight and the same checked Dirac generator. -/
theorem deSitter_cauchy_equivalence {H η : ℝ} (Hpos : 0 < H) (cosPos : 0 < Real.cos η)
    {u : ℝ → Spinor} {u' : Spinor} (du : HasDerivAt u u' η) :
    let Ω := fun t => 1 / (H*Real.cos t)
    let w := fun t => Ω t ^ (-3/2 : ℝ)
    ∃ v : Spinor, HasDerivAt (fun t => w t • u t) v η ∧
      (geometricCauchy (H*Real.cos η : ℝ) (H*Real.sin η : ℝ) (w η • u η) v = 0 ↔
        u' + Complex.I • dirac (u η) = 0) := by
  dsimp only
  let Ω := fun t => 1 / (H*Real.cos t)
  let w := fun t => Ω t ^ (-3/2 : ℝ)
  let k := 3/2 * (Real.sin η / Real.cos η)
  have hpos : 0 < w η := Real.rpow_pos_of_pos (by dsimp [Ω]; positivity) _
  have dw : HasDerivAt w (-k*w η) η := deSitter_weight_derivative Hpos.ne' cosPos Hpos
  let D : Spinor →ₗ[ℝ] Spinor := (Complex.I • dirac).restrictScalars ℝ
  obtain ⟨v,hv,transport⟩ := conformal_equation_transport D rfl dw du
  refine ⟨v,hv,?_⟩
  have hc : (H * Real.cos η) * k = 3/2 * (H * Real.sin η) := by
    dsimp [k]
    field_simp
  have contracted :
      geometricCauchy (H*Real.cos η : ℝ) (H*Real.sin η : ℝ) (w η • u η) v =
        (H*Real.cos η) • (v + k • (w η • u η) + D (w η • u η)) := by
    rw [geometricCauchy_normal]
    change ((H*Real.cos η : ℝ):ℂ) • (v + D (w η • u η)) +
      ((3/2:ℂ) * (H*Real.sin η : ℝ)) • (w η • u η) = _
    have hk : (((3/2 : ℂ) * (H*Real.sin η : ℝ)) : ℂ) =
         ((3/2 * (H*Real.sin η) : ℝ):ℂ) := by push_cast; rfl
    have hs (a : ℝ) (f : Spinor) : (a:ℂ) • f = a • f :=
      algebraMap_smul ℂ a f
    rw [hk, hs, hs, ← hc]
    module
  rw [contracted,transport]
  change (H*Real.cos η) • w η • (u' + Complex.I • dirac (u η)) = 0 ↔ _
  rw [smul_smul]
  constructor
  · intro hz
    exact (smul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (mul_ne_zero Hpos.ne' cosPos.ne') hpos.ne')
  · intro hz
    rw [hz]
    exact smul_zero (A := Spinor) (H * Real.cos η * w η)

end
end FieldTheory.Vacuum.WeylBridge
end

section
/-! The completed Weyl Cauchy space has a concrete countable orthonormal
basis of smooth eigenmodes. The construction diagonalizes orthogonal
differences of consecutive polynomial spaces, not an unproved elliptic
operator or an independently supplied mode basis. -/

namespace FieldTheory.Vacuum.WeylBasis

open Module
open scoped lp

noncomputable section

section Layers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (W : ℕ → Submodule ℂ E)

def layer : ℕ → Submodule ℂ E
  | 0 => W 0
  | n+1 => W (n+1) ⊓ (W n)ᗮ

theorem layer_le (n : ℕ) : layer W n ≤ W n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact inf_le_left

instance layer_finite [∀ n, FiniteDimensional ℂ (W n)] (n : ℕ) :
    FiniteDimensional ℂ (layer W n) :=
  Module.Finite.of_injective (Submodule.inclusion (layer_le W n))
    (fun _ _ h => Subtype.ext (congrArg (fun z : W n => (z : E)) h))

theorem layer_orthogonal (mono : Monotone W) {m n : ℕ} (hmn : m < n)
    (x : layer W m) (y : layer W n) : inner ℂ (x : E) (y : E) = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    have hy : (y : E) ∈ (W n)ᗮ := y.property.2
    exact (W n).mem_orthogonal (y : E) |>.mp hy _ (mono (by omega) (layer_le W m x.property))

theorem layer_preserves (D : E →ₗ[ℂ] E) (symm : D.IsSymmetric)
    (inv : ∀ n x, x ∈ W n → D x ∈ W n) (n : ℕ) (x : E) (hx : x ∈ layer W n) :
    D x ∈ layer W n := by
  cases n with
  | zero => exact inv 0 x hx
  | succ n =>
    refine ⟨inv (n+1) x hx.1, ((W n).mem_orthogonal _).mpr ?_⟩
    intro y hy
    rw [← symm]
    exact ((W n).mem_orthogonal x).mp hx.2 _ (inv n y hy)

theorem piece_le_layer_sup [∀ n, FiniteDimensional ℂ (W n)]
    (mono : Monotone W) (n : ℕ) : W n ≤ ⨆ m, layer W m := by
  induction n with
  | zero => exact le_iSup (layer W) 0
  | succ n ih =>
    rw [← Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (mono (Nat.le_succ n))]
    exact sup_le ih (inf_comm (W n)ᗮ (W (n+1)) ▸ le_iSup (layer W) (n+1))

abbrev Labels [∀ n, FiniteDimensional ℂ (W n)] :=
  Σ n : ℕ, Fin (Module.finrank ℂ (layer W n))

variable [∀ n, FiniteDimensional ℂ (W n)]
variable (D : E →ₗ[ℂ] E) (symm : D.IsSymmetric)
variable (inv : ∀ n x, x ∈ W n → D x ∈ W n)

def restricted (n : ℕ) : layer W n →ₗ[ℂ] layer W n :=
  D.restrict (layer_preserves W D symm inv n)

omit [∀ n, FiniteDimensional ℂ (W n)] in
theorem restricted_symmetric (n : ℕ) : (restricted W D symm inv n).IsSymmetric :=
  fun x y => symm x y

def layerBasis (n : ℕ) :
    OrthonormalBasis (Fin (Module.finrank ℂ (layer W n))) ℂ (layer W n) :=
  (restricted_symmetric W D symm inv n).eigenvectorBasis rfl

def basisVector (k : Labels W) : E := (layerBasis W D symm inv k.1 k.2 : E)

def frequency (k : Labels W) : ℝ :=
  (restricted_symmetric W D symm inv k.1).eigenvalues rfl k.2

theorem basisVector_eq (k : Labels W) :
    D (basisVector W D symm inv k) =
      (frequency W D symm inv k : ℂ) • basisVector W D symm inv k := by
  exact congrArg Subtype.val
    ((restricted_symmetric W D symm inv k.1).apply_eigenvectorBasis rfl k.2)

theorem basisVector_orthonormal (mono : Monotone W) :
    Orthonormal ℂ (basisVector W D symm inv) := by
  classical
  rw [orthonormal_iff_ite]
  intro ⟨m,i⟩ ⟨n,j⟩
  rcases lt_trichotomy m n with h | h | h
  · have hne : (⟨m,i⟩ : Labels W) ≠ ⟨n,j⟩ := fun eq => h.ne (congrArg Sigma.fst eq)
    rw [ite_eq_right hne]
    exact layer_orthogonal W mono h (layerBasis W D symm inv m i) (layerBasis W D symm inv n j)
  · subst n
    simpa [basisVector] using
      (orthonormal_iff_ite.mp (layerBasis W D symm inv m).orthonormal) i j
  · have hne : (⟨m,i⟩ : Labels W) ≠ ⟨n,j⟩ := fun eq => h.ne' (congrArg Sigma.fst eq)
    rw [ite_eq_right hne, ← inner_conj_symm]
    have hzero : inner ℂ (basisVector W D symm inv ⟨n,j⟩)
        (basisVector W D symm inv ⟨m,i⟩) = 0 :=
      layer_orthogonal W mono h (layerBasis W D symm inv n j) (layerBasis W D symm inv m i)
    rw [hzero, map_zero]

theorem layer_le_span (n : ℕ) :
    layer W n ≤ Submodule.span ℂ (Set.range (basisVector W D symm inv)) := by
  intro x hx
  let b := (layerBasis W D symm inv n).toBasis
  let V := Submodule.span ℂ (Set.range (basisVector W D symm inv))
  have hb (i) : b i ∈ V.comap (layer W n).subtype :=
    Submodule.subset_span ⟨⟨n,i⟩,rfl⟩
  have htop : ⊤ ≤ V.comap (layer W n).subtype := by
    rw [← b.span_eq]
    exact Submodule.span_le.mpr fun _ ⟨i,hi⟩ => hi ▸ hb i
  exact htop (show (⟨x,hx⟩ : layer W n) ∈ ⊤ from trivial)

end Layers

open ConcreteWeyl

theorem piece_mono : Monotone piece := by
  intro m n h x hx
  obtain ⟨h₁,h₂⟩ := (mem_piece m x).1 hx
  exact (mem_piece n x).2 ⟨corePiece_mono h h₁,corePiece_mono h h₂⟩

abbrev Mode := Labels piece

def coreMode : Mode → Spinor :=
  basisVector piece dirac dirac_symmetric (fun n _ h => dirac_preserves n h)

def omega : Mode → ℝ :=
  frequency piece dirac dirac_symmetric (fun n _ h => dirac_preserves n h)

def fullMode (k : Mode) : FullSpinor := embedIsometry (coreMode k)

theorem coreMode_frequency (k : Mode) : dirac (coreMode k) = (omega k : ℂ) • coreMode k :=
  basisVector_eq piece dirac dirac_symmetric (fun n _ h => dirac_preserves n h) k

theorem orthonormal_coreMode : Orthonormal ℂ coreMode :=
  basisVector_orthonormal piece dirac dirac_symmetric (fun n _ h => dirac_preserves n h) piece_mono

theorem frequency_nonzero (k : Mode) : omega k ≠ 0 := by
  intro hz
  have hk := coreMode_frequency k
  simp only [hz, Complex.ofReal_zero] at hk
  have hzero : (0 : ℂ) • coreMode k = 0 := zero_smul ℂ (coreMode k)
  exact orthonormal_coreMode.ne_zero k (dirac_no_zero _ (hk.trans hzero))

theorem orthonormal_fullMode : Orthonormal ℂ fullMode := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  unfold fullMode
  exact (embedIsometry.inner_map_map (coreMode i) (coreMode j)).trans
    (orthonormal_iff_ite.mp orthonormal_coreMode i j)

theorem coreMode_span : Submodule.span ℂ (Set.range coreMode) = ⊤ := by
  apply top_unique
  rw [← piece_exhaust]
  apply iSup_le
  intro n
  refine (piece_le_layer_sup piece piece_mono n).trans (iSup_le fun j => ?_)
  exact layer_le_span piece dirac dirac_symmetric (fun k _ h => dirac_preserves k h) j

theorem fullMode_dense : Dense (↑(Submodule.span ℂ (Set.range fullMode)) : Set FullSpinor) := by
  apply embed_dense.mono
  rintro _ ⟨x,rfl⟩
  have hx : x ∈ Submodule.span ℂ (Set.range coreMode) := by rw [coreMode_span]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact Submodule.subset_span ⟨i,rfl⟩
  | zero =>
    change embed 0 ∈ Submodule.span ℂ (Set.range fullMode)
    rw [map_zero]
    exact (Submodule.span ℂ (Set.range fullMode)).zero_mem
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

/-- The actual completed Cauchy space, in its orthonormal frequency
coordinates. -/
def completedBasis : HilbertBasis Mode ℂ FullSpinor :=
  HilbertBasis.mk orthonormal_fullMode (by rw [Submodule.dense_iff_topologicalClosure_eq_top.mp fullMode_dense])

theorem completedBasis_apply (k : Mode) : completedBasis k = fullMode k :=
  congrFun (HilbertBasis.coe_mk _ _) k

end
end FieldTheory.Vacuum.WeylBasis
end
