import Physics.Dimension.Uniqueness
import Physics.Inference.Context
import Physics.Thermal.Equilibrium
import Physics.Thermal.Statistics

namespace Physics.PlaneRead
noncomputable section
open FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.ConcreteWeyl
open FieldTheory.Vacuum.PolynomialSymmetry FieldTheory.Vacuum.PolynomialDensity
open Dynamics.SolutionLaw
open scoped Matrix

private abbrev V := Fin 4 → ℝ
private abbrev M := Matrix (Fin 4) (Fin 4) ℝ

/-- Use only the skew spatial blocks of slots (0,1), (0,2), (0,3). -/
private def trim (P : Single.Planes) (a : Fin 3) : M := fun i j =>
  (P 0 a.succ i.succ j.succ - P 0 a.succ j.succ i.succ) / 2

private def nxt (a : Fin 3) : Fin 3 := ![1,2,0] a

/-- Cyclic commutator of the other two ordered planes. -/
private def B (P : Single.Planes) (a : Fin 3) : M :=
  trim P (nxt a) * trim P (nxt (nxt a)) - trim P (nxt (nxt a)) * trim P (nxt a)

/-- The left block determines both the moving frame and the Clifford action. -/
private def H (P : Single.Planes) (a : Fin 3) : M := trim P a + B P a

private theorem trim_skew (P : Single.Planes) (a : Fin 3) :
    (trim P a)ᵀ = -(trim P a) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, trim]
  ring

private theorem H_skew (P : Single.Planes) (a : Fin 3) :
    (H P a)ᵀ = -(H P a) := by
  simp only [H, B, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_mul, trim_skew, neg_mul_neg]
  abel

private theorem entry (a : Fin 3) (x : V) (i : Fin 4) :
    (trim Single.standard a *ᵥ x) i =
      (if i = 0 then x a.succ else 0) - (if i = a.succ then x 0 else 0) := by
  have t (j : Fin 4) : trim Single.standard a i j =
      (if i = 0 ∧ j = a.succ then (1 : ℝ) else 0) -
      (if i = a.succ ∧ j = 0 then (1 : ℝ) else 0) := by
    simp only [trim, Single.standardEntry, and_comm]
    ring
  simp only [Matrix.mulVec, dotProduct, t]
  by_cases hi : i = 0 <;> by_cases hj : i = a.succ <;>
    simp [hi, hj, Ne.symm (Fin.succ_ne_zero a), ite_mul, Finset.sum_ite_eq']

private theorem axes (a : Fin 3) (x : V) :
    H Single.standard a *ᵥ x = -axisTable a x := by
  simp only [H, B, Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, entry]
  fin_cases a <;> fin_cases i <;>
    norm_num [nxt, axisTable, roundX, roundY, roundZ]

/-- Complex columns of the left chart, read on the real representatives of the two complex basis vectors. -/
private def columns (T : M) : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
  let x := T *ᵥ (if j = 0 then ![1,0,0,0] else ![0,0,1,0])
  ![(⟨x 0,-x 1⟩ : ℂ),(⟨x 2,-x 3⟩ : ℂ)] i

private def symbol (P : Single.Planes) (a : Fin 3) := columns (H P a)
private def phaseRead (P : Single.Planes) : ℂ := columns (trim P 0 - B P 0) 0 0

private theorem symbol_eq (a : Fin 3) : symbol Single.standard a = clifford a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [symbol, columns, axes, axisTable, roundX, roundY, roundZ, clifford, spinA, spinB, spinC]

private theorem phaseRead_eq : phaseRead Single.standard = Complex.I := by
  apply Complex.ext <;>
    simp [phaseRead, columns, B, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, entry, nxt]

/-- The opposite sign is used on the coordinate vector field. -/
private def frame (P : Single.Planes) (a : Fin 3) : E →ₗ[ℝ] E :=
  let e := EuclideanSpace.equiv (Fin 4) ℝ
  e.symm.toLinearEquiv.toLinearMap.comp
    ((Matrix.toLin' (-H P a)).comp e.toLinearEquiv.toLinearMap)

private theorem frame_eq (a : Fin 3) : frame Single.standard a = axis a := by
  apply LinearMap.ext
  intro x
  ext i
  change ((-H Single.standard a) *ᵥ (fun k => x k)) i = axis a x i
  rw [Matrix.neg_mulVec, axes, neg_neg, axis_apply]

/-- Tangency holds for every input table, before comparison with the
three standard rotations. -/
private theorem tangent (P : Single.Planes) (a : Fin 3) (x : E) :
    inner ℝ x (frame P a x) = 0 := by
  let N := -H P a
  let v : V := fun i => x i
  have sk : Nᵀ = -N := by simp only [N, Matrix.transpose_neg, H_skew]
  have h := Matrix.dotProduct_transpose_mulVec N v v
  rw [sk, Matrix.neg_mulVec, dotProduct_neg] at h
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  change (N *ᵥ v) ⬝ᵥ v = 0
  rw [dotProduct_comm]
  linarith

private def scalarDerivative (P : Single.Planes) (a : Fin 3) : Scalar →ₗ[ℂ] Scalar :=
  roundGenerator μ (frame P a) fun x _ => tangent P a x

private def differential (P : Single.Planes) (a : Fin 3) : Spinor →ₗ[ℂ] Spinor :=
  fromPair ((scalarDerivative P a).prodMap (scalarDerivative P a))

private theorem scalar_eq (a : Fin 3) : scalarDerivative Single.standard a = axisD a := by
  unfold scalarDerivative axisD
  congr 1
  exact frame_eq a

private abbrev Fibre := Matrix (Fin 2) (Fin 2) ℂ
private def fb (X Y : Fibre) : Fibre := X * Y - Y * X

/-- The ratio of traces gives the spin connection coefficient. -/
private def rate (P : Single.Planes) (i : Fin 3) : ℂ :=
  let j := nxt i
  let Z := symbol P (nxt j)
  Matrix.trace (Z * Z) / Matrix.trace (fb (symbol P i) (symbol P j) * Z)

private theorem rate_half (i : Fin 3) : rate Single.standard i = 1 / 2 := by
  have q (X Y Z : Fibre) (a : X * Y = Z) (b : Y * X = -Z) (c : Z * Z = -1) :
      Matrix.trace (Z * Z) / Matrix.trace (fb X Y * Z) = 1 / 2 := by
    rw [fb, a, b, sub_mul, neg_mul, c]
    simp only [Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_one]
    norm_num
  obtain ⟨aa,bb,cc,ab,bc,ca,ba,cb,ac⟩ := spin_clifford_table
  simp only [rate, symbol_eq]
  fin_cases i
  · exact q _ _ _ ab ba cc
  · exact q _ _ _ bc cb aa
  · exact q _ _ _ ca ac bb

private def piece (P : Single.Planes) (a : Fin 3) (x : Spinor) : Spinor :=
  pauli (symbol P a) (differential P a x + rate P a • pauli (symbol P a) x)

def generator (P : Single.Planes) (x : Spinor) : Spinor := ∑ a, piece P a x

/-- Conformal evolution, with phase supplied by the complementary block. -/
def read (P : Single.Planes) : Velocity := fun _ x => (-phaseRead P) • generator P x

private theorem piece_eq (a : Fin 3) (x : Spinor) :
    piece Single.standard a x = principal a x - (1/2 : ℂ) • x := by
  have sq : clifford a * clifford a = -1 := by
    obtain ⟨aa,bb,cc,_⟩ := spin_clifford_table
    fin_cases a <;> simp [clifford, aa, bb, cc]
  have g : pauli (clifford a) (pauli (clifford a) x) = -x := by
    change (pauli (clifford a) * pauli (clifford a)) x = -x
    rw [← pauli_mul, sq, pauli_neg, pauli_one, LinearMap.neg_apply, Module.End.one_apply]
  simp only [piece, symbol_eq, rate_half, differential, scalar_eq, map_add, map_smul, g, smul_neg,
    sub_eq_add_neg, principal, FieldTheory.Vacuum.ConcreteWeyl.deriv, LinearMap.comp_apply]

private theorem direct : generator Single.standard = dirac := by
  funext x
  simp only [generator, Fin.sum_univ_three, piece_eq, dirac, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
  module

private theorem read_standard : read Single.standard = weyl := by
  unfold read
  rw [phaseRead_eq, direct]
  rfl

end
end Physics.PlaneRead

/-! ## The six determining equations -/

namespace Physics
noncomputable section
open Single hiding Report
open Dynamics.OneStructure Dynamics.SolutionLaw Equilibrium.Heat
open FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.ModeReadings

abbrev Words := ∀ n : ℕ, Finset (Fin n → Bool)
abbrev Source := ∀ n : ℕ, (Fin n → Bool) → Prop
abbrev Pairs := ∀ d : ℕ, M d × M d
abbrev Chosen := ℕ × (Mat × Mat)

inductive Node where
  | words | scores | index | fields | operators | planes
  deriving DecidableEq

def Value : Node → Type
  | .words => Words
  | .scores => Pairs
  | .index => Chosen
  | .fields => Set Patch
  | .operators => Set Cov
  | .planes => ℝ × Planes

abbrev Trial := (i : Node) → Value i

/-- Immediate dependencies of each equation, in the order used below. -/
def prev (j : Node) : Node → Prop
  | .words => False
  | .scores => j = .words
  | .index => j = .scores
  | .fields | .operators => j = .index
  | .planes => j = .fields ∨ j = .operators

def number : Node → ℕ
  | .words => 1
  | .scores => 2
  | .index => 3
  | .fields => 4
  | .operators => 5
  | .planes => 6

private theorem ordered ⦃j i : Node⦄ (e : prev j i) : number j < number i := by
  cases i <;> simp only [prev] at e <;> first
    | contradiction
    | subst j; decide
    | rcases e with rfl | rfl <;> decide

def allWords : Source := fun _ _ => True

def support (s : Source) (A : Words) : Prop :=
  ∀ n f, f ∈ A n ↔ s n f

def scoring (A : Words) (P : Pairs) : Prop :=
  ∀ d, InferenceOpening.matchesScores (A (d + 3)) (P d)

open Single.Dimension (Comparison)

/-- Count complete vacuum sets. Equal sets count once, including the empty
set when some admissible response produces it. -/
def realized (C : Comparison) (V : Set C.Field) : Prop :=
  ∃ r, C.admissible r ∧ V = {f | C.vacuum r f}

end

/-! ## Unique continuation in the native dimension -/
namespace RealContinuation
noncomputable section
open Single Single.Dimension Physics FieldTheory.Cartan
open FieldTheory.Cartan.HigherTorsionDetection FieldTheory.Cartan.HigherDimensionWitness FieldTheory.Cartan.HigherDeSitter
open FieldTheory.Cartan.RawRestrictions FieldTheory.Cartan.FourDimensions FieldTheory.Cartan.Contractions

private theorem higherZero (m : ℕ) (b : Bool) (c : ℝ) : higherVacuum m 0 b c := by
  refine ⟨rescaled_torsion_free 0 c, ?_⟩
  intro p probe axes
  let X := testRows 0 c p probe axes
  have eq : (fun i j => curvatureEval 0 p (axes i) (axes j)) = coframeWedge X X := by
    funext i j
    ext a d
    change curvatureEval 0 p (axes i) (axes j) a d =
      wedge (coframeEval 0 c p (axes i)) (coframeEval 0 c p (axes j)) a d
    simp [curvatureEval,raised_curvature,wedge,coframeEval,solder]
  rw [eq]
  exact ((candidates_in_class m b).calibration X 0).2

private theorem noneHigher (m : ℕ) (b : Bool) : ¬higherAdmissible m 0 b := by
  rintro ⟨_,c,_,hne⟩
  exact hne (higherZero m b c).2

def higherDimensional (m : ℕ) (H : ℝ) : Comparison where
  Response := Bool
  Field := ℝ
  admissible := higherAdmissible m H
  vacuum := higherVacuum m H
  curved := fun _ => True

def fourDimensional (H : ℝ) : Comparison where
  Response := RawBiv × RawVec
  Field := {v : Patch // regular v}
  admissible := fun r => Admissible H r.1 r.2
  vacuum := fun r v => ∀ x ∈ v.val.U, originalVolumes r.1 r.2
    (FieldVacuum.torsion v.val.E v.val.Γ x) (FieldVacuum.curvature v.val.E v.val.Γ x) = 0
  curved := fun v => ∃ x ∈ v.val.U, FieldVacuum.curvature v.val.E
    (FieldVacuum.levi v.val.E) x ≠ constantCurvature (H ^ 2)

def formulation (H : ℝ) : ℕ → Comparison
  | 0 => atTwo
  | 1 => atThree
  | 2 => fourDimensional H
  | m+3 => higherDimensional m H

private theorem fourEquation (H : ℝ) (r : (fourDimensional H).Response) (hr : (fourDimensional H).admissible r)
    (v : (fourDimensional H).Field) :
    (fourDimensional H).vacuum r v ↔ einstein ground (-(H ^ 2)) v.val := by
  obtain ⟨ho,_,hl,hf,hd⟩ := v.property
  change Admissible H r.1 r.2 at hr
  change _ ↔ regular v.val ∧ _
  simp only [tangent_metric, neg_mul_neg]
  exact (common_einstein H r.1 r.2 hr v.val.E v.val.Γ ho hl hf hd).trans
    ⟨fun hv => ⟨v.property, hv⟩, And.right⟩

private theorem onlyFour (H : ℝ) (d : ℕ) :
    (∃! V, realized (formulation H d) V) → d = 2 := by
  match d with
  | 0 =>
    rintro ⟨_,⟨r,⟨cal,x,alt,nz⟩,_⟩,_⟩
    exact (nz (DimensionBridge.dim2_calibration_kills_response cal x alt)).elim
  | 1 =>
    intro one
    let o : WeylThree :=
      ⟨fun _ _ _ _ => 0, by intros; simp, by intros; simp, by intros; rfl, by intros; simp⟩
    have eq : (Set.univ : Set (formulation H 1).Field) = ∅ :=
      one.unique ⟨fun _ => True,trivial,rfl⟩ ⟨fun _ => False,trivial,rfl⟩
    exact False.elim (Set.notMem_empty o (eq ▸ Set.mem_univ o))
  | 2 => exact fun _ => rfl
  | m+3 =>
    intro one
    by_cases h : H = 0
    · subst H
      obtain ⟨_,⟨b,hb,_⟩,_⟩ := one
      exact False.elim (noneHigher m b hb)
    let c : ℝ := (Real.sqrt 2)⁻¹
    obtain ⟨r0,r1,⟨tc,v1,v0⟩,nonzero1⟩ :=
      higher_dimension_vacuum_disagreement m H h
    have z0 : ¬ higherVectorZero m H false c := fun zero =>
      v0 0 (zero 0 (timeProbe H c) coordinateAxes)
    have z1 : ¬ higherVectorZero m H true (1/2) := fun zero =>
      (nonzero1 0).2 (zero 0 (timeProbe H (1/2)) coordinateAxes)
    have eq : {x | higherVacuum m H true x} = {x | higherVacuum m H false x} :=
      one.unique ⟨true,⟨r1,1/2,fun p => (nonzero1 p).1,z1⟩,rfl⟩ ⟨false,⟨r0,c,tc,z0⟩,rfl⟩
    exact (z0 ((Set.ext_iff.mp eq c).mp ⟨tc,v1⟩).2).elim

private theorem uniqueVacuum (H : ℝ) (d : ℕ) :
    (∃! V, realized (formulation H d) V) ↔ d = 2 := by
  refine ⟨onlyFour H d, ?_⟩
  rintro rfl
  change ∃! V, realized (fourDimensional H) V
  refine ⟨{v | einstein ground (-(H ^ 2)) v.val},
    ⟨(CanonicalResponse.bivector,CanonicalVector.vector H),canonical H,?_⟩,?_⟩
  · exact (Set.ext (fourEquation H (CanonicalResponse.bivector,CanonicalVector.vector H) (canonical H))).symm
  · rintro V ⟨r,hr,e⟩
    exact e.trans (Set.ext (fourEquation H r hr))

end
end RealContinuation

namespace RealContinuation
noncomputable section
open Single FieldTheory.Cartan FieldTheory.Cartan.FieldVacuum
def minkowski : Patch := ⟨fun _ => ContinuousLinearEquiv.refl ℝ Point,0,Set.univ⟩

private theorem flat : einstein ground 0 minkowski := by
  have z : levi minkowski.E = 0 := by
    funext p i j k
    have ax (i : Contractions.Idx) : FieldVacuum.axis minkowski.E i = fun _ => Pi.single i 1 := rfl
    simp [levi,FieldTheory.Projections.contorsion,bracket,ax]
  have l := levi_lorentz minkowski.E minkowski.U
  rw [z] at l
  refine ⟨⟨isOpen_univ,Set.univ_nonempty,l,?_,?_⟩,?_,?_⟩
  · intro x _ i
    exact contDiffAt_const
  · intro x _
    exact differentiableAt_const (ContinuousLinearEquiv.refl ℝ Point).symm.toContinuousLinearMap
  · rw [z]
    exact fun _ _ => rfl
  · intro x _ i j
    rw [z]
    simp [curvatureRicci,curvature,along]

private theorem patchesExist (H : ℝ) : ∃ v, einstein ground (-(H^2)) v := by
  by_cases z : H = 0
  · exact ⟨minkowski,by simpa [z] using flat⟩
  · obtain ⟨v,hv,_⟩ := Single.curved ⟨|H|,abs_pos.mpr z⟩
    exact ⟨v,by simpa [sq_abs] using hv⟩

private theorem samePatch (H K : ℝ) :
    (∃ v, einstein ground (-(H^2)) v ∧ einstein ground (-(K^2)) v) ↔ H = K ∨ H = -K := by
  constructor
  · rintro ⟨v,hv,kv⟩
    obtain ⟨x,hx⟩ := hv.1.2.1
    have eq := (hv.2.2 x hx 0 0).symm.trans (kv.2.2 x hx 0 0)
    rw [tangent_metric] at eq
    change -3 * -(H^2) * (-1) = -3 * -(K^2) * (-1) at eq
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
  · intro h
    obtain ⟨v,hv⟩ := patchesExist H
    exact ⟨v,hv,by rwa [← sq_eq_sq_iff_eq_or_eq_neg.mpr h]⟩
end
end RealContinuation

/-! ## A curved Ricci-flat patch
For x = p 1 and y = p 2 the frame is
  E₀ = ∂₀ + 2x ∂₂,     E₁ = ∂₁ + y (∂₀ − ∂₃),
  E₂ = ∂₂ − x (∂₀ − ∂₃), E₃ = ∂₃ + 2x ∂₂.
The Ricci tensor vanishes everywhere and the curvature tensor is everywhere nonzero.
This supplies the curved witness for the original dimension criterion.
-/
namespace RealContinuation.Wave
noncomputable section
open Single FieldTheory.Cartan FieldTheory.Cartan.FieldVacuum FieldTheory.Cartan.Contractions FieldTheory.Projections
set_option maxHeartbeats 3800000
set_option maxRecDepth 4000

def c (i : Idx) : Point →L[ℝ] ℝ := ContinuousLinearMap.proj i
def N : Point := ![1,0,0,-1]
def Z : Point := ![0,0,1,0]

def J (p : Point) : Point →L[ℝ] Point :=
  p 2 • (c 1).smulRight N - p 1 • (c 2).smulRight N +
    (2 * p 1) • (c 0 + c 3).smulRight Z

private theorem jv (p v : Point) : J p v = ![p 2 * v 1 - p 1 * v 2,0,
    2 * p 1 * (v 0 + v 3), -(p 2 * v 1 - p 1 * v 2)] := by
  funext i
  fin_cases i <;> simp [J,c,N,Z]; ring

def A (p : Point) := ContinuousLinearMap.id ℝ Point + J p
def B (p : Point) := ContinuousLinearMap.id ℝ Point - J p + (J p).comp (J p)
private theorem ab (p v : Point) : A p (B p v) = v ∧ B p (A p v) = v := by
  constructor <;> funext i <;> fin_cases i <;> simp [A,B,jv,Matrix.vecHead,Matrix.vecTail] <;> ring

def E : Frame := fun p =>
  { toFun := A p
    invFun := B p
    left_inv := fun v => (ab p v).2
    right_inv := fun v => (ab p v).1
    map_add' := (A p).map_add
    map_smul' := (A p).map_smul
    continuous_toFun := (A p).continuous
    continuous_invFun := (B p).continuous }

def W (v : Point) : Point →L[ℝ] Point :=
  (v 1 • c 2 - v 2 • c 1).smulRight N +
  ((2 * (v 0 + v 3)) • c 1).smulRight Z

private theorem wv (p v : Point) : W v p = J p v := by
  funext i
  fin_cases i <;> simp [W,c,N,Z,jv] <;> ring

private theorem axis_eq (i : Idx) : FieldVacuum.axis E i =
    fun p => Pi.single i 1 + W (Pi.single i 1) p := by
  funext p
  rw [wv]
  rfl

private theorem axis_deriv (p v : Point) (i : Idx) :
    fderiv ℝ (FieldVacuum.axis E i) p v = J v (Pi.single i 1) := by
  rw [axis_eq, ← wv]
  exact DFunLike.congr_fun ((((W (Pi.single i 1)).hasFDerivAt (x := p)).const_add
    (Pi.single i 1)).fderiv) v

private theorem regularE : regular ⟨E,levi E,Set.univ⟩ := by
  refine ⟨isOpen_univ,Set.univ_nonempty,levi_lorentz E _,?_,?_⟩
  · intro p _ i
    rw [axis_eq]
    exact contDiffAt_const.add (W (Pi.single i 1)).contDiff.contDiffAt
  · intro p _
    change DifferentiableAt ℝ B p
    unfold B J
    fun_prop

def frameCommutator (u v : Point) : Point :=
  ![2 * (u 2 * v 1 - u 1 * v 2),0,2 * (u 1 * (v 0 + v 3) - v 1 * (u 0 + u 3)),
    -(2 * (u 2 * v 1 - u 1 * v 2))]
private theorem lie (p u v : Point) : B p (J (A p u) v - J (A p v) u) = frameCommutator u v := by
  funext i
  fin_cases i <;> simp [A,B,jv,frameCommutator,Matrix.vecHead,Matrix.vecTail] <;> ring

def coefficients (i j a : Idx) := sign a * frameCommutator (Pi.single i 1) (Pi.single j 1) a
private theorem frame_bracket (p : Point) : bracket E p = coefficients := by
  funext i j a
  unfold bracket
  rw [axis_deriv,axis_deriv]
  change sign a * B p (J (A p (Pi.single i 1)) (Pi.single j 1) -
    J (A p (Pi.single j 1)) (Pi.single i 1)) a = _
  rw [lie]
  rfl

private theorem connection : levi E = fun _ => contorsion coefficients := by
  funext p
  rw [levi,frame_bracket]

set_option maxHeartbeats 6500000
set_option maxRecDepth 6000

def wave : Patch := ⟨E,levi E,Set.univ⟩

def bracketTable (i j k : Idx) : ℝ :=
  if (i = 0 ∨ i = 3) ∧ j = 1 ∧ k = 2 then -2
  else if i = 1 ∧ (j = 0 ∨ j = 3) ∧ k = 2 then 2
  else if i = 1 ∧ j = 2 ∧ (k = 0 ∨ k = 3) then 2
  else if i = 2 ∧ j = 1 ∧ (k = 0 ∨ k = 3) then -2
  else 0

def connectionTable (i j k : Idx) : ℝ :=
  if (i = 0 ∨ i = 3) ∧ j = 1 ∧ k = 2 then -2
  else if (i = 0 ∨ i = 3) ∧ j = 2 ∧ k = 1 then 2
  else if i = 2 ∧ (j = 0 ∨ j = 3) ∧ k = 1 then 2
  else if i = 2 ∧ j = 1 ∧ (k = 0 ∨ k = 3) then -2
  else 0

private theorem bracket_entries : coefficients = bracketTable := by
  funext i j a
  fin_cases i <;> fin_cases j <;> fin_cases a <;> norm_num [bracketTable,coefficients,frameCommutator,sign,Pi.single_apply]

private theorem connection_entries : contorsion coefficients = connectionTable := by
  funext i j a
  rw [bracket_entries]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> norm_num [connectionTable,bracketTable,contorsion]

private theorem ric (p : Point) (a b : Idx) :
    curvatureRicci (curvature E (levi E) p) a b = 0 := by
  change ∑ i : Idx, sign i * curvature E (levi E) p i a i b = 0
  rw [connection,connection_entries]
  fin_cases a <;> fin_cases b <;>
    norm_num [curvature,along,frame_bracket,bracket_entries,Fin.sum_univ_four,sign,bracketTable,connectionTable]

private theorem nonzero (p : Point) : curvature E (levi E) p ≠ constantCurvature 0 := by
  intro h
  have e := congrFun (congrFun (congrFun (congrFun h 1) 0) 1) 0
  rw [connection,connection_entries] at e
  norm_num [curvature,along,frame_bracket,bracket_entries,Fin.sum_univ_four,sign,bracketTable,connectionTable,
    constantCurvature] at e

private theorem witness : einstein ground 0 wave ∧
    ∀ x ∈ wave.U, curvature wave.E (levi wave.E) x ≠ constantCurvature 0 := by
  refine ⟨⟨regularE,fun _ _ => rfl,?_⟩,fun x _ => nonzero x⟩
  intro x _ a b
  simpa [wave] using ric x a b
end
end RealContinuation.Wave

namespace RealContinuation
noncomputable section
open Single Single.Dimension Physics FieldTheory.Cartan FieldTheory.Cartan.FieldVacuum FieldTheory.Cartan.Contractions
private theorem curvedWitness (H : ℝ) : ∃ v, einstein ground (-(H^2)) v ∧
    ∀ x ∈ v.U, curvature v.E (levi v.E) x ≠ constantCurvature (H^2) := by
  by_cases z : H = 0
  · exact ⟨Wave.wave,by simpa [z] using Wave.witness⟩
  · simpa [sq_abs] using Single.curved ⟨|H|,abs_pos.mpr z⟩

private theorem dimensionCriterion (H : ℝ) (d : ℕ) : Pass (formulation H d) ↔ d + 2 = 4 := by
  constructor
  · intro ok
    obtain ⟨r,hr⟩ := ok.1
    have u : ∃! V, realized (formulation H d) V := by
      refine ⟨_,⟨r,hr,rfl⟩,?_⟩
      rintro V ⟨s,hs,e⟩
      exact e.trans (Set.ext (ok.2.1 s r hs hr))
    rw [(uniqueVacuum H d).mp u]
  · intro eq
    obtain rfl : d = 2 := by omega
    change Pass (fourDimensional H)
    refine ⟨⟨(CanonicalResponse.bivector, CanonicalVector.vector H),
      FourDimensions.canonical H⟩,?_,?_⟩
    · intro r s hr hs v
      exact (fourEquation H r hr v).trans (fourEquation H s hs v).symm
    · obtain ⟨v,hv,hc⟩ := curvedWitness H
      obtain ⟨x,hx⟩ := hv.1.2.1
      exact ⟨⟨v,hv.1⟩,⟨x,hx,hc x hx⟩,fun r hr => (fourEquation H r hr ⟨v,hv.1⟩).mpr hv⟩
end
end RealContinuation

/-! ## The common factor in the Cauchy equation -/
namespace SignedSpin
noncomputable section
open Dynamics.SolutionLaw Single
open FrameBoost FrameBoost.Transport
open FieldTheory.Vacuum.WeylBridge FieldTheory.Vacuum.ConcreteWeyl
open FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum
open Filter Topology

def normal (H : ℝ) (u : Curve) : Prop :=
  let w := fun t => (1 / (1 * Real.cos t)) ^ (-3/2 : ℝ)
  ∀ t : strip, ∃ du dv : Spinor,
    HasDerivAt u du t.val ∧ HasDerivAt (fun s => w s • u s) dv t.val ∧
    geometricCauchy (H * Real.cos t.val : ℝ) (H * Real.sin t.val : ℝ)
      (w t.val • u t.val) dv = 0

private theorem factor (H η : ℝ) (ψ Ψ : Spinor) :
    geometricCauchy (H * Real.cos η : ℝ) (H * Real.sin η : ℝ) ψ Ψ =
    (H:ℂ) • geometricCauchy (1 * Real.cos η : ℝ) (1 * Real.sin η : ℝ) ψ Ψ := by
  rw [geometricCauchy_normal, geometricCauchy_normal]
  push_cast
  module

private theorem normal_iff {H : ℝ} (h : H ≠ 0) (a : Cal) : normal H = solution a := by
  have un : normal H = solution ⟨1, one_pos⟩ := by
    funext u
    change normal H u = normal 1 u
    have e (t : ℝ) (ψ Ψ : Spinor) :
        geometricCauchy (H * Real.cos t : ℝ) (H * Real.sin t : ℝ) ψ Ψ = 0 ↔
        geometricCauchy (1 * Real.cos t : ℝ) (1 * Real.sin t : ℝ) ψ Ψ = 0 := by
      rw [factor]
      exact smul_eq_zero_iff_right (m := geometricCauchy (1 * Real.cos t : ℝ) (1 * Real.sin t : ℝ) ψ Ψ) (show (H:ℂ) ≠ 0 by exact_mod_cast h)
    simp only [normal, e]
  rw [un]
  funext u
  exact propext ((Dynamics.SolutionLaw.transport _ u).trans (Dynamics.SolutionLaw.transport _ u).symm)

private theorem normal_zero (F : Velocity) : ¬ fits (normal 0) F := by
  intro ok
  let t : strip := ⟨0, ⟨neg_lt_zero.mpr (by positivity),by positivity⟩⟩
  have slopes (a : Spinor) : F t 0 = a := by
    have d (s : ℝ) : HasDerivAt (fun r : ℝ => r • a) a s := by
      simpa using (hasDerivAt_id' s).smul_const a
    have sol : normal 0 (fun r => r • a) := by
      intro s
      obtain ⟨z,dz,_⟩ := deSitter_cauchy_equivalence one_pos
        (Real.cos_pos_of_mem_Ioo s.property) (d s.val)
      refine ⟨a,z,d s.val,dz,?_⟩
      rw [factor]
      rw [Complex.ofReal_zero]
      exact zero_smul ℂ (show Spinor from _)
    have same := (ok _ sol t).unique (d t.val)
    change F t ((0:ℝ) • a) = a at same
    rwa [show (0:ℝ) • a = 0 from zero_smul ℝ a] at same
  obtain ⟨k⟩ := Rival.has_mode
  exact orthonormal_coreMode.ne_zero k ((slopes _).symm.trans (slopes 0))

end
end SignedSpin

noncomputable section
open Single hiding Report
open Dynamics.OneStructure Dynamics.SolutionLaw Equilibrium.Heat
open FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.ModeReadings
open RealContinuation SignedSpin

abbrev AllScales := (ℝ → Equilibrium.Law) × (ℝ → Profile)

def atScale (H : ℝ) : Equilibrium.Law :=
  ⟨5, ground, Observables.massiveCovariances 5, -(H^2), standard,
    {v | einstein ground (-(H^2)) v}, Equilibrium.answer⟩

def determinedLaw : AllScales := (atScale, fun _ => resolved)

/-- The curve stays fixed while the scale varies. -/
def nearby (H : ℝ) (u : Curve) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, K ≠ H ∧ |K-H| < ε ∧ normal K u

private theorem nearby_solution (H : ℝ) (cal : Cal) : nearby H = solution cal := by
  funext u
  apply propext
  constructor
  · intro cont
    obtain ⟨K,hK,_,ok⟩ := cont 1 one_pos
    by_cases hn : K = 0
    · subst K
      have pos := abs_pos.mpr (Ne.symm hK)
      obtain ⟨J,_,bound,ok'⟩ := cont _ pos
      have j : J ≠ 0 := by
        intro e
        rw [e,zero_sub,abs_neg] at bound
        exact (lt_irrefl _ bound)
      rwa [normal_iff j cal] at ok'
    rwa [normal_iff hn cal] at ok
  · intro ok ε e
    rcases le_total 0 H with h|h
    · have n : 0 < H + ε/2 := by linarith
      exact ⟨H+ε/2,by linarith,by rw [abs_lt]; constructor <;> linarith,
        by rwa [normal_iff n.ne' cal]⟩
    · have n : H - ε/2 < 0 := by linarith
      exact ⟨H-ε/2,by linarith,by rw [abs_lt]; constructor <;> linarith,
        by rwa [normal_iff n.ne cal]⟩

section
open FieldTheory.Scalar.ReflectedLieAction FieldTheory.Scalar.RoundClosed FieldTheory.RealForm
attribute [local instance] LieRing.ofAssociativeRing

def measuredBracket (H : ℝ) (C : Cov) (a : ℝ) : Prop :=
  ∀ (b t : ℝ) (_ : 0 < b) (ht : 0 < t),
    (∀ f, C f = ((b⁻¹ : ℝ) : ℂ) • massiveResolvent t ht f) →
    let ρ := representation (0 : Ix) t ht
    ⁅ρ (Z H (axis 1) (axis 4)), ρ (Z H (axis 2) (axis 4))⁆ =
      ρ (Z a (axis 1) (axis 2))

private theorem bracket_iff (H : ℝ) (C : Cov) (hc : C ∈ Observables.massiveCovariances 5) (a : ℝ) :
    measuredBracket H C a ↔ a = -(H^2) := by
  obtain ⟨b,t,hb,ht,law⟩ := hc
  exact ⟨fun k => (coefficient_iff t ht H a).mp (k b t hb ht law),
    fun eq _ s _ hs _ => (coefficient_iff s hs H a).mpr eq⟩

end

/-- Scoring has supplied P at every width. Continue exactly where the
complete vacuum set is unique, retaining the pair at that same width. -/
def choose (h : ℝ) (P : Pairs) (z : Chosen) : Prop :=
  (∃! V, realized (formulation h z.1) V) ∧ HEq z.2 (P z.1)

def accepted (h : ℝ) (d : ℕ) (v : Patch) : Prop :=
  ∃ (e : ∃! V, realized (formulation h d) V) (f : (formulation h d).Field),
    (Equiv.cast (congrArg (fun k => (formulation h k).Field) (onlyFour h d e)) f).val = v ∧
    ∃ b : (formulation h d).Response, (formulation h d).admissible b ∧ (formulation h d).vacuum b f

def patches (h : ℝ) (d : ℕ) (E : Set Patch) : Prop :=
  ∀ v, v ∈ E ↔ accepted h d v

def operators (p : Mat × Mat) (A : Set Cov) : Prop :=
  ∀ C, C ∈ A ↔ ScalarTest p C

/-- Check the same coefficient and planes on every retained covariance. -/
def brackets (h : ℝ) (p : Mat × Mat) (A : Set Cov) (q : ℝ × Planes) : Prop :=
  ∀ C ∈ A, measuredBracket h C q.1 ∧ readPlanes p C q.2

namespace Meeting
open FieldTheory.Cartan FieldTheory.RealForm FieldTheory.Scalar.ReflectedLieAction FieldTheory.Scalar.ReflectedAdjoint
attribute [local instance] LieRing.ofAssociativeRing

def lift (C : Cov) (i : J) (X : Alg 5) : Prop :=
  ((∀ k, X.val k 0 = wickEntry (mark k) (mark 0) (-space i k)) ∧
    ∀ k l, k ≠ 0 → l ≠ 0 → X.val k l = 0) ∧
  ∀ f g : NorthTest, measured C (action X.val f) g = -measured C f (action X.val g)

private theorem lift_iff (C : Cov) (i : J) (X : Alg 5) :
    lift C i X ↔ realizes C (boostMatrix ground i) X := by
  rw [lift, realizes, boostMatrix, from_ground]
  apply and_congr_left
  intro _
  let Y := Z 1 (space i) (axis 0)
  have col (k : Ix) : Y.val k 0 = wickEntry (mark k) (mark 0) (-space i k) := by
    change wickEntry (mark k) (mark 0) (L 1 (space i) (axis 0) k 0) = _
    simp [L, space, axis, sg, mark, FieldTheory.RealForm.sign, Ne.symm (Fin.succ_ne_zero i)]
    split <;> simp
  have odd (k l : Ix) (hk : k ≠ 0) (hl : l ≠ 0) : Y.val k l = 0 := by
    change wickEntry (mark k) (mark l) (L 1 (space i) (axis 0) k l) = _
    simp [L, axis, hk, hl, wickEntry, mark]
  change _ ↔ X.val = Y.val
  constructor
  · rintro ⟨c,o⟩
    have skew (W : Alg 5) (k l : Ix) : W.val k l = -W.val l k :=
      congrFun (congrFun ((LieAlgebra.Orthogonal.mem_so Ix ℂ _).mp W.property) l) k
    ext k l
    by_cases hl : l = 0
    · subst l; rw [c, col]
    by_cases hk : k = 0
    · subst k; rw [skew X, skew Y, c, col]
    rw [o k l hk hl, odd k l hk hl]
  · intro e
    rw [e]
    exact ⟨col,odd⟩

def sample (v : Patch) (x : FieldVacuum.Point) (C : Cov) (k : ℝ) (q : ℝ × Planes) : Prop :=
  curvatureRicci (FieldVacuum.curvature v.E v.Γ x) 0 0 = -3*k^2 ∧
  measuredBracket k C q.1 ∧
  ∀ i j, ∃ X Y : Alg 5, lift C i X ∧ lift C j Y ∧ realizes C (q.2 i j) ⁅X,Y⁆

/-- A single coefficient and plane table must work at every sample.
The real parameter is an unknown local to the sample. -/
def samples (E : Set Patch) (A : Set Cov) (q : ℝ × Planes) : Prop :=
  (∃ v ∈ E, v.U.Nonempty) ∧ A.Nonempty ∧
  ∀ v ∈ E, ∀ x ∈ v.U, ∀ C ∈ A, ∃ k : ℝ, sample v x C k q

end Meeting

def test (s : Source) (h : ℝ) : Node → Trial → Prop
  | .words, x => support s (x .words)
  | .scores, x => scoring (x .words) (x .scores)
  | .index, x => choose h (x .scores) (x .index)
  | .fields, x => patches h (x .index).1 (x .fields)
  | .operators, x => operators (x .index).2 (x .operators)
  | .planes, x => Meeting.samples (x .fields) (x .operators) (x .planes)

def solved (s : Source) (x : ℝ → Trial) : Prop :=
  ∀ h i, test s h i (x h)

/- Simultaneous solution of the six equations. -/
open FieldTheory.Foundation (thetaMatrix)

def cube : Words := fun _ => Finset.univ
def pair : Pairs := fun d => (1, thetaMatrix (m := d))

def values (h : ℝ) : Trial
  | .words => cube
  | .scores => pair
  | .index => (2, ground)
  | .fields => {v | einstein ground (-(h ^ 2)) v}
  | .operators => Observables.massiveCovariances 5
  | .planes => (-(h ^ 2), standard)

private theorem support_iff (A : Words) : support allWords A ↔ A = cube := by
  constructor
  · intro q
    funext n
    exact Finset.eq_univ_of_forall fun f => (q n f).mpr trivial
  · rintro rfl n f
    exact ⟨fun _ => trivial, fun _ => Finset.mem_univ _⟩

private theorem each_pair (d : ℕ) (p : M d × M d) :
    InferenceOpening.matchesScores (cube (d + 3)) p ↔ p = pair d :=
  ((BinaryComparison.determination (d := d)).2.2.2 p).trans
    ((Compatibility.same_start ⟨1,one_pos⟩ p).trans (readings_iff ⟨1,one_pos⟩ d p))

private theorem scoring_iff (P : Pairs) : scoring cube P ↔ P = pair :=
  ⟨fun q => funext fun d => (each_pair d _).mp (q d),
   fun q d => (each_pair d _).mpr (congrFun q d)⟩

/-- The arithmetic label count, the dimension and the transported pair
are determined in the full type of the original family. -/
private theorem index_iff (h : ℝ) (P : Pairs) (z : Chosen) :
    choose h P z ↔ z = (2, P 2) := by
  obtain ⟨d, p⟩ := z
  constructor
  · rintro ⟨hd, hp⟩
    have eq := (uniqueVacuum h d).mp hd
    subst d
    exact Prod.ext rfl (eq_of_heq hp)
  · rintro e
    cases e
    exact ⟨(uniqueVacuum h 2).mpr rfl, HEq.rfl⟩

private theorem accepted_iff (h : ℝ) (v : Patch) :
    accepted h 2 v ↔ einstein ground (-(h ^ 2)) v := by
  constructor
  · rintro ⟨_, f, rfl, b, hb, hv⟩
    exact (fourEquation h b hb f).mp hv
  intro hv
  obtain ⟨b, hb⟩ := ((dimensionCriterion h 2).mpr rfl).1
  let f : (fourDimensional h).Field := ⟨v, hv.1⟩
  exact ⟨(uniqueVacuum h 2).mpr rfl, f, rfl, b, hb, (fourEquation h b hb f).mpr hv⟩

private theorem patches_iff (h : ℝ) (E : Set Patch) :
    patches h 2 E ↔ E = {v | einstein ground (-(h ^ 2)) v} := by
  rw [Set.ext_iff]
  exact forall_congr' fun v => iff_congr Iff.rfl (accepted_iff h v)

private theorem scalar_eq (C : Cov) : ScalarTest ground C ↔ C ∈ Observables.massiveCovariances 5 :=
  (scalar_iff ⟨1,one_pos⟩ C).trans (family_iff ⟨1,one_pos⟩ C)

private theorem operators_iff (A : Set Cov) :
    operators ground A ↔ A = Observables.massiveCovariances 5 := by
  rw [Set.ext_iff]
  exact forall_congr' fun C =>
    iff_congr Iff.rfl (scalar_eq C)

private theorem scalar_live : (Observables.massiveCovariances 5).Nonempty := by
  let C : Cov := FieldTheory.Scalar.RoundClosed.massiveResolvent 1 one_pos
  exact ⟨C, 1, 1, one_pos, one_pos, fun f => by simp [C]⟩

private theorem brackets_iff (h : ℝ) (q : ℝ × Planes) :
    brackets h ground (Observables.massiveCovariances 5) q ↔ q = (-(h ^ 2), standard) := by
  constructor
  · intro e
    obtain ⟨C, hC⟩ := scalar_live
    obtain ⟨a, b⟩ := e C hC
    exact Prod.ext ((bracket_iff h C hC _).mp a) ((readPlanes_iff C hC _).mp b)
  rintro rfl C hC
  exact ⟨(bracket_iff h C hC _).mpr rfl, (readPlanes_iff C hC _).mpr rfl⟩

namespace Meeting
open FieldTheory.Cartan

/-- One sample recovers the squared scale and is equivalent to the
original bracket comparison on the whole scalar family. -/
def Exact (z : AllScales) : Prop :=
  ∀ h, ∀ v ∈ (z.1 h).patches, ∀ x ∈ v.U, ∀ C ∈ (z.1 h).scalars, ∀ k q,
    sample v x C k q ↔ k^2 = h^2 ∧ brackets h (z.1 h).pair (z.1 h).scalars q

private theorem exact_reading : Exact determinedLaw := by
  intro h v hv x hx C hC k q
  have scale : curvatureRicci (FieldVacuum.curvature v.E v.Γ x) 0 0 = -3*k^2 ↔ k^2 = h^2 := by
    rw [FieldVacuum.curvature_congr v.E hv.1.1 hv.2.1 hx, hv.2.2 x hx, tangent_metric,
      show lorentzMetric 0 0 = -1 from rfl]
    constructor <;> intro e <;> linarith
  change _ ↔ k^2 = h^2 ∧ brackets h ground (Observables.massiveCovariances 5) q
  simp only [sample, scale, lift_iff, brackets_iff]
  apply and_congr_right
  intro kh
  change measuredBracket k C q.1 ∧ readPlanes ground C q.2 ↔ _
  rw [bracket_iff k C hC, readPlanes_iff C hC, kh, Prod.ext_iff]

private theorem all_iff (h : ℝ) (q : ℝ × Planes) :
    samples ((values h) .fields) ((values h) .operators) q ↔
      brackets h ground (Observables.massiveCovariances 5) q := by
  constructor
  · intro ok
    obtain ⟨⟨v,hv,x,hx⟩,⟨C,hC⟩,read⟩ := ok
    obtain ⟨k,e⟩ := read v hv x hx C hC
    exact ((exact_reading h v hv x hx C hC k q).mp e).2
  · intro b
    obtain ⟨v,hv,_⟩ := curvedWitness h
    refine ⟨⟨v,hv,hv.1.2.1⟩,scalar_live,?_⟩
    intro w hw x hx C hC
    exact ⟨h,(exact_reading h w hw x hx C hC h q).mpr ⟨rfl,b⟩⟩

end Meeting

def Local (s : Source) (h : ℝ) : Prop :=
  ∀ i x, (∀ j, prev j i → x j = values h j) → (test s h i x ↔ x i = values h i)

private theorem local_iff (h : ℝ) : Local allWords h := by
  intro i x pred
  cases i with
  | words => exact support_iff _
  | scores =>
    rw [test, pred .words rfl]
    exact scoring_iff _
  | index =>
    rw [test, pred .scores rfl]
    exact index_iff h _ _
  | fields =>
    rw [test, pred .index rfl]
    exact patches_iff h _
  | operators =>
    rw [test, pred .index rfl]
    exact operators_iff _
  | planes =>
    rw [test, pred .fields (Or.inl rfl), pred .operators (Or.inr rfl)]
    exact (Meeting.all_iff h _).trans (brackets_iff h _)

def Prefix (J : Set Node) : Prop :=
  ∀ ⦃i j⦄, i ∈ J → prev j i → j ∈ J

def Passes (s : Source) (h : ℝ) (J : Set Node) (x : Trial) : Prop :=
  ∀ i ∈ J, test s h i x

private theorem prefix_iff (h : ℝ) {J : Set Node} (cl : Prefix J) (x : Trial) :
    Passes allWords h J x ↔ ∀ i ∈ J, x i = values h i := by
  constructor
  · intro ok i
    induction i using (measure number).wf.induction with
    | h i ih =>
      intro hi
      exact (local_iff h i x fun j e => ih j (ordered e) (cl hi e)).mp (ok i hi)
  · exact fun ok i hi => (local_iff h i x fun j e => ok j (cl hi e)).mpr (ok i hi)

/-- A new value is forced before imposing any later equations. -/
private theorem next_value (h : ℝ) {J : Set Node} (cl : Prefix J) {x : Trial}
    (ok : Passes allWords h J x) {i : Node} (ready : ∀ j, prev j i → j ∈ J) (v : Value i) :
    test allWords h i (Function.update x i v) ↔ v = values h i := by
  have pred (j : Node) (e : prev j i) : Function.update x i v j = values h j := by
    have ne : j ≠ i := fun eq => (ordered e).ne (congrArg number eq)
    exact (Function.update_of_ne ne _ _).trans ((prefix_iff h cl x).mp ok j (ready j e))
  rw [local_iff h i _ pred, Function.update_self]

private theorem full_iff (h : ℝ) (x : Trial) :
    (∀ i, test allWords h i x) ↔ x = values h := by
  have cl : Prefix Set.univ := fun {_ _} _ _ => Set.mem_univ _
  exact ⟨fun q => funext fun i => (prefix_iff h cl x).mp (fun j _ => q j) i (Set.mem_univ _),
    fun eq i => (prefix_iff h cl x).mpr (fun j _ => congrFun eq j) i (Set.mem_univ _)⟩

private theorem sequence_iff (x : ℝ → Trial) : solved allWords x ↔ x = values :=
  ⟨fun q => funext fun h => (full_iff h _).mp (q h),
   by rintro rfl h; exact (full_iff h _).mpr rfl⟩

private theorem obstruction (h : ℝ) (x : Trial) (ne : x ≠ values h) :
    ∃ i, x i ≠ values h i ∧ ¬test allWords h i x ∧
      ∀ j, number j < number i → x j = values h j ∧ test allWords h j x := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  induction i using (measure number).wf.induction with
  | h i ih =>
    by_cases m : ∃ j, number j < number i ∧ x j ≠ values h j
    · obtain ⟨j, d, e⟩ := m
      exact ih j d e
    have lt (j : Node) (hj : number j < number i) : x j = values h j :=
      Classical.byContradiction fun e => m ⟨j, hj, e⟩
    refine ⟨i, hi, fun e => hi ((local_iff h i x fun j p => lt j (ordered p)).mp e), ?_⟩
    intro j hj
    exact ⟨lt j hj, (local_iff h j x fun a p => lt a (Nat.lt_trans (ordered p) hj)).mpr (lt j hj)⟩

/-! ## Exact coverage of configurations -/

open Single.Dimension

abbrev Rows := ℝ → ℕ → Mat × Mat → Cov → Geometry → Report → Profile → Prop

def starts (A : Words) (h : ℝ) (n : ℕ) (p : Mat × Mat) (v : Patch) : Prop :=
  ∃ d, n = d + 3 ∧ accepted h d v ∧ ∃ q : M d × M d,
    InferenceOpening.matchesScores (A (d + 3)) q ∧ HEq q p

def comparison (A : Words) : Rows := fun h n p C g r a =>
  (starts A h n p g.patch ∧ ScalarTest p C ∧ measuredBracket h C g.coefficient ∧
    readPlanes p C g.planes) ∧
  fits (nearby h) r.1 ∧ Extends r.1 r.2.1 a ∧
    ∀ u, r.2.2 u = r.2.1 (field u * star (field u))

def raw := comparison cube

def models (T : Rows) : Set AllScales :=
  {z | (∀ h, ∃ n p C g r a, T h n p C g r a) ∧
    (∀ h n p C g r a, T h n p C g r a ↔ (z.1 h).covers n p C g r ∧ a = z.2 h)}

private theorem start_iff (h n p v) :
    starts cube h n p v ↔ n = 5 ∧ p = ground ∧ einstein ground (-(h^2)) v := by
  constructor
  · rintro ⟨d,hn,hv,q,hq,hp⟩
    have eq : d = 2 := (uniqueVacuum h d).mp hv.choose
    subst d
    exact ⟨hn,(eq_of_heq hp).symm.trans ((each_pair 2 q).mp hq),(accepted_iff h v).mp hv⟩
  · rintro ⟨rfl,rfl,hv⟩
    exact ⟨2,rfl,(accepted_iff h v).mpr hv,ground,(each_pair 2 _).mpr rfl,HEq.rfl⟩

private theorem projected (H n p C g r a) :
    raw H n p C g r a ↔ (atScale H).covers n p C g r ∧ a = resolved := by
  let h : Cal := ⟨1,one_pos⟩
  rw [raw,comparison,start_iff,nearby_solution H h]
  constructor
  · rintro ⟨⟨⟨hn,hp,hv⟩,hc,bc,planes⟩,fit,ext,obs⟩
    subst p
    have cm := (scalar_eq C).mp hc
    obtain ⟨vac,prof⟩ := (extends_iff fit _ _).mp ext
    exact ⟨⟨hn,rfl,cm,(bracket_iff H C cm _).mp bc,(readPlanes_iff C cm _).mp planes,
      hv,(Equilibrium.complete h r).mp ⟨fit,vac,obs⟩⟩,prof⟩
  · rintro ⟨⟨hn,hp,hc,bc,planes,hv,hr⟩,rfl⟩
    change p = ground at hp
    subst p
    have t := (Equilibrium.complete h r).mpr hr
    exact ⟨⟨⟨hn,rfl,hv⟩,(scalar_eq C).mpr hc,(bracket_iff H C hc _).mpr bc,
      (readPlanes_iff C hc _).mpr planes⟩,
      t.1,(extends_iff t.1 _ _).mpr ⟨t.2.1,rfl⟩,t.2.2⟩

private theorem has_row (H : ℝ) : ∃ n p C g r a, raw H n p C g r a := by
  obtain ⟨v,hv⟩ := patchesExist H
  obtain ⟨C,hc⟩ := scalar_live
  exact ⟨5,ground,C,⟨-(H^2),standard,v⟩,Equilibrium.answer,resolved,
    (projected ..).mpr ⟨⟨rfl,rfl,hc,rfl,rfl,hv,rfl⟩,rfl⟩⟩

/-- An attained row fixes all singleton entries. Varying one coordinate
at a time recovers both complete solution families. -/
private theorem raw_answer (z : AllScales) : z ∈ models raw ↔ z = determinedLaw := by
  constructor
  · rintro ⟨live, precise⟩
    have eq (H : ℝ) : (z.1 H,z.2 H) = (atScale H,resolved) := by
      obtain ⟨n,p,C,⟨a,R,v⟩,r,t,ok⟩ := live H
      obtain ⟨⟨hn,hp,hc,ha,hR,hv,hr⟩,ht⟩ := (projected H ..).mp ok
      obtain ⟨⟨hn',hp',hc',ha',hR',hv',hr'⟩,ht'⟩ := (precise H ..).mp ok
      refine Prod.ext (Equilibrium.Law.ext (hn'.symm.trans hn) (hp'.symm.trans hp) ?_
        (ha'.symm.trans ha) (hR'.symm.trans hR) ?_ (hr'.symm.trans hr)) (ht'.symm.trans ht)
      · ext D
        have e := (precise H n p D ⟨a,R,v⟩ r t).symm.trans (projected H ..)
        exact ⟨fun d => (e.mp ⟨⟨hn',hp',d,ha',hR',hv',hr'⟩,ht'⟩).1.2.2.1,
          fun d => (e.mpr ⟨⟨hn,hp,d,ha,hR,hv,hr⟩,ht⟩).1.2.2.1⟩
      · ext w
        have e := (precise H n p C ⟨a,R,w⟩ r t).symm.trans (projected H ..)
        exact ⟨fun z => (e.mp ⟨⟨hn',hp',hc',ha',hR',z,hr'⟩,ht'⟩).1.2.2.2.2.2.1,
          fun z => (e.mpr ⟨⟨hn,hp,hc,ha,hR,z,hr⟩,ht⟩).1.2.2.2.2.2.1⟩
    exact Prod.ext (funext fun h => congrArg Prod.fst (eq h))
      (funext fun h => congrArg Prod.snd (eq h))
  rintro rfl
  exact ⟨has_row, projected⟩

/-! ## Recovering the field theory from the planes -/

/-- Compare a proposed law at one scale with the six entries. The generator
is read from the signed planes, and the state is the cold limit of the
equilibrium family for that motion. -/
def builds (x : Trial) (y : Equilibrium.Law × Profile) : Prop :=
  let r := y.1.report
  y.1 = ⟨(x .index).1 + 3, (x .index).2, x .operators, (x .planes).1,
    (x .planes).2, x .fields, r⟩ ∧
  r.1 = PlaneRead.read (x .planes).2 ∧ Extends r.1 r.2.1 y.2 ∧
  ∀ u, r.2.2 u = r.2.1 (field u * star (field u))

def Assembles (x : ℝ → Trial) (z : AllScales) : Prop :=
  ∀ h, builds (x h) (z.1 h, z.2 h)

def presents (x : Trial) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry)
    (r : Report) (a : Profile) : Prop :=
  ∃ y, builds x y ∧ y.1.covers n p C g r ∧ a = y.2

private theorem builds_iff (h : ℝ) (y : Equilibrium.Law × Profile) :
    builds (values h) y ↔ y = (atScale h, resolved) := by
  have read : PlaneRead.read ((values h) .planes).2 = weyl := PlaneRead.read_standard
  constructor
  · rintro ⟨shape, vel, ext, obs⟩
    have fit := (determined ⟨1,one_pos⟩ _).mpr (vel.trans read)
    obtain ⟨vac, prof⟩ := (extends_iff fit _ _).mp ext
    have eq := (Equilibrium.complete ⟨1,one_pos⟩ _).mp ⟨fit, vac, obs⟩
    rw [eq] at shape
    exact Prod.ext shape prof
  · rintro rfl
    obtain ⟨fit, state, obs⟩ := (Equilibrium.complete ⟨1,one_pos⟩ Equilibrium.answer).mpr rfl
    exact ⟨rfl, ((determined ⟨1,one_pos⟩ _).mp fit).trans read.symm,
      (extends_iff fit _ _).mpr ⟨state, rfl⟩, obs⟩

private theorem projects_iff (h n p C g r a) :
    raw h n p C g r a ↔
      ∃! x, (∀ i, test allWords h i x) ∧ presents x n p C g r a := by
  rw [projected]
  constructor
  · intro q
    exact ⟨values h, ⟨(full_iff h _).mpr rfl, _, (builds_iff h _).mpr rfl, q⟩,
      fun x w => (full_iff h x).mp w.1⟩
  rintro ⟨x, ⟨v, y, b, q⟩, _⟩
  rw [(full_iff h x).mp v] at b
  rwa [(builds_iff h y).mp b] at q

private theorem lifts (z : AllScales) :
    z ∈ models raw ↔ ∃! x, solved allWords x ∧ Assembles x z := by
  rw [raw_answer]
  constructor
  · rintro rfl
    exact ⟨values, ⟨(sequence_iff _).mpr rfl, fun h => (builds_iff h _).mpr rfl⟩,
      fun x h => (sequence_iff x).mp h.1⟩
  rintro ⟨x, ⟨q, b⟩, _⟩
  rw [(sequence_iff x).mp q] at b
  have e (h : ℝ) := (builds_iff h _).mp (b h)
  exact Prod.ext (funext fun h => congrArg Prod.fst (e h))
    (funext fun h => congrArg Prod.snd (e h))

end
end Physics

namespace Physics
noncomputable section
open Single Equilibrium.Heat FieldTheory.Cartan FieldTheory.Cartan.Contractions
open FieldTheory.Cartan.FieldVacuum (curvature levi Point)

/-- Scalar curvature of the actual connection, traced in its Lorentz frame. -/
def scalarCurvature (v : Patch) (x : Point) : ℝ :=
  ∑ i, mixedRicci (curvature v.E v.Γ x) i i

/-- Every admissible four-dimensional response vanishes on this patch. -/
def vacuumAt (H : ℝ) (v : Patch) : Prop :=
  ∃ hv : regular v, ∀ r : (RealContinuation.fourDimensional H).Response,
    (RealContinuation.fourDimensional H).admissible r → (RealContinuation.fourDimensional H).vacuum r ⟨v,hv⟩

structure GeometryFacts (z : AllScales) : Prop where
  metric : ∀ h i j, tangentMetric (z.1 h).pair i j = lorentzMetric i j
  fields : ∀ h v, v ∈ (z.1 h).patches ↔ vacuumAt h v
  connection : ∀ h, ∀ v ∈ (z.1 h).patches, Set.EqOn v.Γ (levi v.E) v.U
  ricci : ∀ h, ∀ v ∈ (z.1 h).patches, ∀ x ∈ v.U, ∀ i j,
    curvatureRicci (curvature v.E v.Γ x) i j = 3 * h^2 * lorentzMetric i j
  scalar : ∀ h, ∀ v ∈ (z.1 h).patches, ∀ x ∈ v.U, scalarCurvature v x = 12 * h^2
  scale : ∀ h, ∀ v ∈ (z.1 h).patches, ∀ x ∈ v.U,
    Real.sqrt (scalarCurvature v x / 12) = |h| ∧
    -(scalarCurvature v x / 12) = (z.1 h).coefficient
  bracket : ∀ h, Real.sqrt (-(z.1 h).coefficient) = |h|
  shared : ∀ h k, ((z.1 h).patches ∩ (z.1 k).patches).Nonempty ↔ h = k ∨ h = -k
  curved : ∀ h, ∃ v ∈ (z.1 h).patches, ∀ x ∈ v.U,
    curvature v.E v.Γ x ≠ constantCurvature (h^2)

private theorem geometryFacts : GeometryFacts determinedLaw := by
  have ric (h : ℝ) (v : Patch) (p : v ∈ (atScale h).patches)
      (x : Point) (q : x ∈ v.U) (i j : Idx) :
      curvatureRicci (curvature v.E v.Γ x) i j = 3 * h^2 * lorentzMetric i j := by
    rw [FieldVacuum.curvature_congr v.E p.1.1 p.2.1 q, p.2.2 x q, tangent_metric, neg_mul_neg]
  have scalar (h : ℝ) (v : Patch) (p : v ∈ (atScale h).patches)
      (x : Point) (q : x ∈ v.U) : scalarCurvature v x = 12 * h^2 := by
    have e (i : Idx) : mixedRicci (curvature v.E v.Γ x) i i = 3 * h^2 := by
      have m : lorentzMetric i i = sign i := by rw [lorentzMetric, ite_eq_left rfl]; rfl
      rw [mixedRicci, ric h v p x q, m]
      unfold sign
      split <;> ring
    simp only [scalarCurvature, e, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num [Idx]
    ring
  have scale (h : ℝ) (v : Patch) (p : v ∈ (atScale h).patches)
      (x : Point) (q : x ∈ v.U) : Real.sqrt (scalarCurvature v x / 12) = |h| ∧
      -(scalarCurvature v x / 12) = (atScale h).coefficient := by
    rw [scalar h v p x q, show 12 * h^2 / 12 = h^2 by ring, Real.sqrt_sq_eq_abs _]
    exact ⟨rfl, rfl⟩
  refine ⟨fun _ => tangent_metric, ?_, fun _ _ p => p.2.1, ric, scalar, scale, ?_,
    RealContinuation.samePatch, ?_⟩
  · intro h v
    constructor
    · intro p
      exact ⟨p.1, fun r hr => (RealContinuation.fourEquation h r hr ⟨v,p.1⟩).mpr p⟩
    · rintro ⟨hv,ok⟩
      let r := (CanonicalResponse.bivector,CanonicalVector.vector h)
      exact (RealContinuation.fourEquation h r (FourDimensions.canonical h) ⟨v,hv⟩).mp
        (ok r (FourDimensions.canonical h))
  · intro h
    exact (congrArg Real.sqrt (neg_neg (h^2))).trans (Real.sqrt_sq_eq_abs h)
  · intro h
    obtain ⟨v, p, k⟩ := RealContinuation.curvedWitness h
    refine ⟨v, p, fun x q => ?_⟩
    rw [FieldVacuum.curvature_congr v.E p.1.1 p.2.1 q]
    exact k x q

namespace Scale
open Single (Patch einstein ground)
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum FieldTheory.Projections
open scoped ContDiff
variable (r : ℝˣ)

def dilate : Point ≃L[ℝ] Point := (LinearEquiv.smulOfUnit r).toContinuousLinearEquiv
def frame (E : Frame) : Frame := fun x => (dilate r).trans (E x)
def conn (Γ : Connection) : Connection := (r:ℝ) • Γ
def move (v : Patch) : Patch := ⟨frame r v.E, conn r v.Γ, v.U⟩

private theorem axes (E : Frame) (i : Idx) : axis (frame r E) i = (r:ℝ) • axis E i :=
  funext fun x => map_smul (E x) (r:ℝ) _

private theorem structure_eq (E : Frame) (x : Point) (i j k : Idx) :
    bracket (frame r E) x i j k = (r:ℝ) * bracket E x i j k := by
  have dual (y : Point) : (frame r E x).symm y = (r:ℝ)⁻¹ • (E x).symm y := by
    rw [← Units.val_inv_eq_inv_val]
    rfl
  simp only [bracket, dual, axes, fderiv_const_smul_field, Pi.smul_apply,
    smul_apply, map_smul, map_sub, Pi.sub_apply, smul_eq_mul]
  field_simp [r.ne_zero]

private theorem curvature_eq (E : Frame) (Γ : Connection) (x : Point) (a b i j : Idx) :
    curvature (frame r E) (conn r Γ) x a b i j = (r:ℝ)^2 * curvature E Γ x a b i j := by
  have along_eq (s t : Idx) : along (frame r E) s (fun y => conn r Γ y t b a) x =
      (r:ℝ)^2 * along E s (fun y => Γ y t b a) x := by
    have e : (fun y => conn r Γ y t b a) = (r:ℝ) • (fun y => Γ y t b a) := rfl
    simp only [e, along, axes, fderiv_const_smul_field, Pi.smul_apply, smul_apply, map_smul, smul_eq_mul]
    ring
  unfold curvature
  rw [along_eq, along_eq, mul_add, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [structure_eq, conn, Pi.smul_apply, smul_eq_mul]
  ring

private theorem carry {v : Patch} {a : ℝ} (e : einstein ground a v) :
    einstein ground ((r:ℝ)^2*a) (move r v) := by
  have p := e.1
  have lc : levi (frame r v.E) = conn r (levi v.E) := by
    funext x i j k
    change contorsion (bracket (frame r v.E) x) i j k = (r:ℝ) * contorsion (bracket v.E x) i j k
    simp only [contorsion, structure_eq]
    ring
  refine ⟨⟨p.1,p.2.1,?_,?_,?_⟩,?_,?_⟩
  · intro x hx i j k
    change (r:ℝ) * v.Γ x i j k = -((r:ℝ) * v.Γ x i k j)
    rw [p.2.2.1 x hx i j k,mul_neg]
  · intro x hx i
    change ContDiffAt ℝ 2 (axis (frame r v.E) i) x
    rw [axes]
    exact (p.2.2.2.1 x hx i).const_smul (r:ℝ)
  · exact fun x hx => (differentiableAt_const (𝕜 := ℝ) (c := (dilate r).symm.toContinuousLinearMap)).clm_comp
      (p.2.2.2.2 x hx)
  · intro x hx
    change conn r v.Γ x = levi (frame r v.E) x
    rw [lc]
    exact congrArg ((r:ℝ) • ·) (e.2.1 hx)
  intro x hx i j
  change curvatureRicci (curvature (frame r v.E) (levi (frame r v.E)) x) i j = _
  rw [lc, show -3 * ((r:ℝ)^2*a) * _ = (r:ℝ)^2 * (-3*a * Single.tangentMetric ground i j) by ring,
    ← e.2.2 x hx i j]
  change (∑ k, sign k * curvature (frame r v.E) (conn r (levi v.E)) x k i k j) =
    (r:ℝ)^2 * (∑ k, sign k * curvature v.E (levi v.E) x k i k j)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [curvature_eq, mul_left_comm]

private theorem undo (v : Patch) : move r⁻¹ (move r v) = v := by
  have eq : frame r⁻¹ (frame r v.E) = v.E := by
    funext x
    apply ContinuousLinearEquiv.ext
    funext y
    change v.E x ((r:ℝ) • ((↑r⁻¹:ℝ) • y)) = v.E x y
    rw [Units.val_inv_eq_inv_val, smul_inv_smul₀ r.ne_zero]
  simp [move, eq, conn, Units.val_inv_eq_inv_val, inv_smul_smul₀ r.ne_zero]

/-- The full multiplier action. At zero every unit fixes the patch family. -/
structure Transport (z : AllScales) : Prop where
  curvature : ∀ r E Γ x a b i j, FieldVacuum.curvature (frame r E) (conn r Γ) x a b i j =
    (r:ℝ)^2 * FieldVacuum.curvature E Γ x a b i j
  carries : ∀ h (r : ℝˣ), move r '' (z.1 h).patches = (z.1 ((r:ℝ)*h)).patches
  unique : ∀ h k, ∀ v ∈ (z.1 h).patches, ∀ r : ℝˣ,
    move r v ∈ (z.1 k).patches ↔ (r:ℝ)*h = k ∨ (r:ℝ)*h = -k
  coefficient : ∀ h (r : ℝˣ), (r:ℝ)^2 * (z.1 h).coefficient = (z.1 ((r:ℝ)*h)).coefficient

private theorem transport : Transport determinedLaw := by
  have coeff (h : ℝ) (s : ℝˣ) : (s:ℝ)^2 * -(h^2) = -(((s:ℝ)*h)^2) := by
    rw [mul_pow, mul_neg]
  refine ⟨curvature_eq, ?_, ?_, coeff⟩
  · intro h s
    ext v
    change _ ↔ einstein ground (-(((s:ℝ)*h)^2)) v
    rw [← coeff]
    constructor
    · rintro ⟨w,e,rfl⟩
      exact carry _ e
    · intro p
      have q := carry s⁻¹ p
      rw [Units.val_inv_eq_inv_val, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 s.ne_zero)] at q
      exact ⟨_, q, by simpa only [inv_inv] using undo s⁻¹ v⟩
  · intro h k v e s
    have w : einstein ground (-(((s:ℝ)*h)^2)) (move s v) := by
      rw [← coeff]
      exact carry s e
    refine ⟨fun q => (geometryFacts.shared _ _).mp ⟨_, w, q⟩, fun q => ?_⟩
    change einstein ground (-(k^2)) _
    rwa [← sq_eq_sq_iff_eq_or_eq_neg.mpr q]

end Scale
end
end Physics

namespace Physics.Kinetic
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.Geometry
open FrameBoost
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 210000

def spread : Op :=
  (principal 0 - principal 1)^2 + (principal 1 - principal 2)^2 + (principal 2 - principal 0)^2

def K : Op := (1/2:ℂ) • spread

private theorem axis_square (i : F3) : principal i ^ 2 = -(deriv i * deriv i) := by
  have h : clifford i * clifford i = -1 := by
    obtain ⟨a,b,c,_⟩ := spin_clifford_table
    fin_cases i
    · exact a
    · exact b
    exact c
  change (pauli (clifford i) * deriv i)^2 = _
  rw [(deriv_commute_pauli i (clifford i)).symm.mul_pow,sq (pauli _),← pauli_mul,h,
    pauli_neg,pauli_one,neg_one_mul,sq]

private theorem sum_squares :
    principal 0 ^ 2 + principal 1 ^ 2 + principal 2 ^ 2 =
      (principal 0 + principal 1 + principal 2)^2 - 2*(principal 0 + principal 1 + principal 2) := by
  rw [axis_square,axis_square,axis_square,concrete_principal_square]
  abel

private theorem unscaled : 2*spread + 9 = Dbl^2 := by
  have e : spread = 3 * (principal 0 ^ 2 + principal 1 ^ 2 + principal 2 ^ 2) -
      (principal 0 + principal 1 + principal 2)^2 := by
    unfold spread
    noncomm_ring
  rw [e,sum_squares]
  unfold Dbl
  noncomm_ring
  norm_num [zsmul_eq_mul,nsmul_eq_mul]

private theorem gap : K + (9/4:ℂ) • (1:Op) = dirac ^ 2 := by
  have nine : (9:Op) = (9:ℂ) • (1:Op) := by
    have e := Nat.cast_smul_eq_nsmul ℂ 9 (1:Op)
    rw [nsmul_eq_mul,mul_one] at e
    norm_num at e
    exact e.symm
  calc
    _ = (1/4:ℂ) • (2*spread + 9) := by
      rw [K,two_mul,nine]
      module
    _ = _ := by
      rw [unscaled,doubled,sq,add_mul,mul_add,sq]
      module

private theorem square_pos (x : Spinor) (i j : F3) :
    0 ≤ (inner ℂ x (((principal i - principal j)^2) x)).re := by
  let A := principal i - principal j
  have hs : LinearMap.IsSymmetric (𝕜 := ℂ) (E := Spinor) A := (principal_symmetric i).sub (principal_symmetric j)
  change 0 ≤ (inner ℂ x (A (A x))).re
  have e (y : Spinor) : (inner ℂ y y).re = ‖y‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) (E:=Spinor) y
  rw [← hs x (A x), e]
  exact sq_nonneg _

private theorem lower (k : Mode) : 3/2 ≤ |omega k| := by
  have eq : K (coreMode k) + (9/4:ℂ) • coreMode k = dirac (dirac (coreMode k)) :=
    LinearMap.congr_fun gap _
  rw [coreMode_frequency,map_smul,coreMode_frequency,smul_smul] at eq
  have pos (x : Spinor) : 0 ≤ (inner ℂ x (K x)).re := by
    rw [K, LinearMap.smul_apply, inner_smul_right (𝕜:=ℂ) (E:=Spinor), spread, LinearMap.add_apply,
      LinearMap.add_apply, inner_add_right (𝕜:=ℂ) (E:=Spinor), inner_add_right (𝕜:=ℂ) (E:=Spinor)]
    rw [Complex.mul_re, Complex.add_re, Complex.add_re]
    rw [show (1/2:ℂ).re = 1/2 by norm_num, show (1/2:ℂ).im = 0 by norm_num, zero_mul, sub_zero]
    exact mul_nonneg (by norm_num) (add_nonneg
      (add_nonneg (square_pos x 0 1) (square_pos x 1 2)) (square_pos x 2 0))
  have q := congrArg (inner ℂ (coreMode k)) eq
  have unit : inner ℂ (coreMode k) (coreMode k) = 1 :=
    (orthonormal_iff_ite.mp orthonormal_coreMode k k).trans (ite_eq_left rfl)
  rw [inner_add_right (𝕜:=ℂ) (E:=Spinor), inner_smul_right (𝕜:=ℂ) (E:=Spinor), inner_smul_right (𝕜:=ℂ) (E:=Spinor), unit, mul_one, mul_one] at q
  have r := congrArg Complex.re q
  rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at r
  rw [show (9/4:ℂ).re = 9/4 by norm_num] at r
  have bound (a w : ℝ) (p : 0 ≤ a) (e : a + 9/4 = w*w - 0*0) : 3/2 ≤ |w| := by
    nlinarith [sq_abs w, abs_nonneg w]
  exact bound _ _ (pos (coreMode k)) r

end
end Physics.Kinetic

namespace Physics.Frequency
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.PolynomialDensity FieldTheory.Vacuum.PolynomialSymmetry
open FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylBasis FieldTheory.Scalar.PolynomialSpectrum
open FieldTheory.Scalar.RoundEigenvalues FieldTheory.Scalar.RotationEnergy FieldTheory.Scalar.RotationCore
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
open MvPolynomial
local notation "R" => Pol ℂ 4

private def op (k : Fin 3) := linearField (ambientCoeffs (axis k))

private theorem axes (p : R) :
    op 0 p = rotation 0 1 p - rotation 2 3 p ∧
    op 1 p = rotation 0 2 p + rotation 1 3 p ∧
    op 2 p = rotation 0 3 p - rotation 1 2 p := by
  have coeff (k : Fin 3) (i j : Fin 4) :
    ambientCoeffs (axis k) i j = (axisTable k (Pi.single j 1) i : ℂ) := rfl
  simp only [op,linearField,coordDeriv,rotation_apply,coeff,Fin.sum_univ_succ]
  simp [axisTable,roundX,roundY,roundZ,Pi.single_apply]
  exact ⟨by ring,by ring,by ring⟩

private theorem mixed (i j : Fin 4) (p : R) : pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  have q : ⁅(pderiv i : Derivation ℂ R R),(pderiv j : Derivation ℂ R R)⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro k
    rw [Derivation.commutator_apply,pderiv_X,pderiv_X]
    simp only [Pi.single_apply]
    split_ifs <;> simp
  have h := DFunLike.congr_fun q p
  rw [Derivation.commutator_apply] at h
  exact sub_eq_zero.mp h

private theorem cross (p : R) :
    rotation 0 1 (rotation 2 3 p) + rotation 2 3 (rotation 0 1 p) -
    (rotation 0 2 (rotation 1 3 p) + rotation 1 3 (rotation 0 2 p)) +
    (rotation 0 3 (rotation 1 2 p) + rotation 1 2 (rotation 0 3 p)) = 0 := by
  simp only [rotation_apply,map_sub,Derivation.leibniz,pderiv_X,Pi.single_apply,smul_eq_mul]
  norm_num
  simp only [mixed 3 2 p,mixed 3 1 p,mixed 3 0 p,mixed 2 1 p,mixed 2 0 p,mixed 1 0 p]
  ring

private theorem twice (p : R) :
    ∑ i : Fin 4, ∑ j : Fin 4, rotation i j (rotation i j p) =
      2 • (op 0 (op 0 p) + op 1 (op 1 p) + op 2 (op 2 p)) := by
  have anti (i j : Fin 4) (q : R) : rotation i j q = -rotation j i q := by
    rw [rotation_apply,rotation_apply,neg_sub]
  have z (i : Fin 4) : rotation i i p = 0 := by rw [rotation_apply,sub_self]
  rw [(axes _).1,(axes _).2.1,(axes _).2.2,(axes p).1,(axes p).2.1,(axes p).2.2]
  have four (f : Fin 4 → R) : ∑ i, f i = f 0 + (f 1 + (f 2 + f 3)) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  simp only [four,z,map_zero,map_sub,map_add,two_smul]
  have c := cross p
  simp only [anti 3 0,anti 3 1,anti 3 2,anti 2 0,anti 2 1,anti 1 0,map_neg,neg_neg]
  linear_combination (2 : R) * c

private theorem scalar (x : Scalar) :
    -(axisD 0 (axisD 0 x) + axisD 1 (axisD 1 x) + axisD 2 (axisD 2 x)) = roundL x := by
  let F := (evalL2 μ (roundCoord ℂ 4 1)).rangeRestrict
  obtain ⟨p,hp⟩ := x.property
  have hx : x = F p := Subtype.ext hp.symm
  have ax (k : Fin 3) (q : Pol ℂ 4) : axisD k (F q) = F (op k q) := by
    unfold axisD F
    rw [roundGenerator_eval]
    rfl
  have e := orderedCasimir_on_polynomial μ p
  change orderedCasimir μ (F p) = F _ at e
  rw [hx]
  change _ = (-1/2 : ℂ) • orderedCasimir μ (F p)
  rw [e,twice,two_smul]
  simp only [ax,map_add]
  module

private theorem components {n : ℕ} {x : Spinor} (hx : x ∈ layer piece n) :
    (unpack x).1 ∈ layer (roundCorePiece μ) n ∧
    (unpack x).2 ∈ layer (roundCorePiece μ) n := by
  cases n with
  | zero => exact hx
  | succ n =>
    have h := (mem_piece _ _).mp hx.1
    have orth := (piece n).mem_orthogonal _ |>.mp hx.2
    constructor
    · refine ⟨h.1,((roundCorePiece μ n).mem_orthogonal _).mpr ?_⟩
      intro z hz
      have a : unpack.symm (z,0) ∈ piece n := by
        rw [mem_piece,ContinuousLinearEquiv.apply_symm_apply]
        exact ⟨hz,Submodule.zero_mem _⟩
      simpa only [spinor_inner,ContinuousLinearEquiv.apply_symm_apply,
        inner_zero_left (𝕜:=ℂ) (E:=Scalar),add_zero] using orth _ a
    · refine ⟨h.2,((roundCorePiece μ n).mem_orthogonal _).mpr ?_⟩
      intro z hz
      have a : unpack.symm (0,z) ∈ piece n := by
        rw [mem_piece,ContinuousLinearEquiv.apply_symm_apply]
        exact ⟨Submodule.zero_mem _,hz⟩
      simpa only [spinor_inner,ContinuousLinearEquiv.apply_symm_apply,
        inner_zero_left (𝕜:=ℂ) (E:=Scalar),zero_add] using orth _ a

private def cas : Module.End ℂ Spinor :=
  -(deriv 0 * deriv 0 + deriv 1 * deriv 1 + deriv 2 * deriv 2)

private theorem casimir {n : ℕ} {x : Spinor} (hx : x ∈ layer piece n) :
    cas x = (lambda 4 n : ℂ) • x := by
  obtain ⟨hu,hv⟩ := components hx
  apply unpack.injective
  simp only [cas,LinearMap.neg_apply,LinearMap.add_apply,Module.End.mul_apply,
    map_neg,map_add,unpack_deriv,map_smul]
  apply Prod.ext
  · exact (scalar _).trans (layer_eigen n _ hu)
  · exact (scalar _).trans (layer_eigen n _ hv)

private theorem inLayer (k : Mode) : coreMode k ∈ layer piece k.1 :=
  (layerBasis piece dirac dirac_symmetric (fun n _ h => dirac_preserves n h) k.1 k.2).property

private theorem nat_apply (m : ℕ) (x : Spinor) : (m : Module.End ℂ Spinor) x = (m:ℂ) • x := by
  rw [Module.End.natCast_apply]
  exact (Nat.cast_smul_eq_nsmul ℂ m x).symm

private theorem quadratic {n : ℕ} {x : Spinor} {w : ℝ} (ne : x ≠ 0)
    (hx : x ∈ layer piece n) (he : dirac x = (w:ℂ) • x) :
    (w-((n:ℝ)+1/2)) * (w+((n:ℝ)+3/2)) = 0 := by
  have q := DFunLike.congr_fun shifted_casimir x
  change (Dbl^2 + 2 * Dbl : Module.End ℂ Spinor) x = (4 * cas + 3 : Module.End ℂ Spinor) x at q
  have two (u : Spinor) : (2 : Module.End ℂ Spinor) u = (2:ℂ) • u := nat_apply 2 _
  have three (u : Spinor) : (3 : Module.End ℂ Spinor) u = (3:ℂ) • u := nat_apply 3 _
  have four (u : Spinor) : (4 : Module.End ℂ Spinor) u = (4:ℂ) • u := nat_apply 4 _
  simp only [pow_two,LinearMap.add_apply,Module.End.mul_apply,two,three,four,
    doubled_eq,casimir hx,map_smul,he,smul_smul] at q
  have sm (a b : ℂ) : a • x + b • x = (a+b) • x := (add_smul a b x).symm
  rw [sm,sm] at q
  have e := smul_left_injective ℂ ne q
  change (2 : ℂ) * w * (2 * w) + 2 * (2 * w) = 4 * lambda 4 n + 3 at e
  have r : (2:ℝ) * w * (2 * w) + 2 * (2 * w) = 4 * lambda 4 n + 3 := by
    exact_mod_cast e
  unfold lambda at r
  push_cast at r
  linarith

private theorem roots (k : Mode) :
    omega k = -((k.1:ℝ)+3/2) ∨ omega k = (k.1:ℝ)+1/2 := by
  rcases mul_eq_zero.mp (quadratic (orthonormal_coreMode.ne_zero k)
    (inLayer k) (coreMode_frequency k)) with a | a
  · exact Or.inr (sub_eq_zero.mp a)
  · exact Or.inl (eq_neg_of_add_eq_zero_left a)

open FieldTheory.Vacuum.Evolution FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.FieldEvolution
open Single

private theorem half (k : Mode) : ∃ m : ℤ, -omega k = (m:ℝ) + 1/2 := by
  rcases roots k with e | e
  · refine ⟨(k.1:ℤ)+1,?_⟩
    rw [e]
    push_cast
    ring
  refine ⟨-(k.1:ℤ)-1,?_⟩
  rw [e]
  push_cast
  ring

private theorem sign (k : Mode) : phase (omega k) (2*Real.pi) = -1 := by
  obtain ⟨m,h⟩ := half k
  have u : Complex.exp ((m:ℂ) * (2*Real.pi*Complex.I)) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨m,rfl⟩
  have h' : -(omega k:ℂ) = (m:ℂ)+1/2 := by
    have c := congrArg Complex.ofReal h
    push_cast at c
    exact c
  rw [phase,show (↑(-(2*Real.pi*omega k)) : ℂ) * Complex.I =
    (m:ℂ) * (2*Real.pi*Complex.I) + Real.pi*Complex.I by
      push_cast
      linear_combination (2 * (Real.pi:ℂ) * Complex.I)*h',
    Complex.exp_add,u,one_mul,Complex.exp_pi_mul_I]

private theorem parity (k : Mode) : fieldEvolution (2*Real.pi) (algebraMode k) = -algebraMode k := by
  rw [fieldEvolution_mode,sign,neg_one_smul ℂ]

private theorem full (t : ℝ) : fieldEvolution (t+4*Real.pi) = fieldEvolution t := by
  refine congrFun (flow_unique (fun _ => fieldEvolution (t+4*Real.pi)) (fun _ => fieldEvolution t)
    (fun _ k => ?_)) 0
  change fieldEvolution (t+4*Real.pi) (algebraMode k) = fieldEvolution t (algebraMode k)
  rw [show (4:ℝ)*Real.pi = 2*Real.pi+2*Real.pi by ring,fieldEvolution_add,
    fieldEvolution_add,parity,map_neg,parity,neg_neg]

private theorem levels (k : Mode) :
    ∃ n : ℕ, |omega k| = (n:ℝ)+3/2 ∧
      Kinetic.K (coreMode k) = (lambda 5 n:ℂ) • coreMode k ∧
      ∃ i : FieldTheory.Scalar.RoundBasis.Mode 5, FieldTheory.Scalar.RoundBasis.eigenvalue i = lambda 5 n := by
  have a : ∃ n : ℕ, |omega k| = (n:ℝ)+3/2 := by
    rcases roots k with h | h
    · exact ⟨k.1,by rw [h,abs_neg,abs_of_nonneg (by positivity)]⟩
    have pos : 1 ≤ k.1 := by
      have u := Kinetic.lower k
      rw [h,abs_of_nonneg (by positivity)] at u
      exact_mod_cast (show (1:ℝ) ≤ (k.1:ℝ) by linarith)
    refine ⟨k.1-1,?_⟩
    rw [h,abs_of_nonneg (by positivity), Nat.cast_sub pos,Nat.cast_one]
    ring
  obtain ⟨n,h⟩ := a
  refine ⟨n,h,?_,FieldTheory.Scalar.RoundSpectrum.realized (by decide) n⟩
  have t : omega k ^ 2 - 9/4 = lambda 5 n := by
    rw [← sq_abs,h,lambda]
    push_cast
    ring
  have eq : Kinetic.K (coreMode k) + (9/4:ℂ) • coreMode k = dirac (dirac (coreMode k)) :=
    LinearMap.congr_fun Kinetic.gap _
  rw [coreMode_frequency,map_smul, coreMode_frequency,smul_smul] at eq
  rw [← t]
  push_cast
  apply add_right_cancel (b:=(9/4:ℂ) • coreMode k)
  rw [eq, ← add_smul ((omega k:ℂ)^2 - 9/4) (9/4:ℂ) (coreMode k), sub_add_cancel, sq]

/-- The polynomial spinors give witnesses at every absolute level. -/
private theorem negative_branch (n : ℕ) :
    ∃ x : Spinor, x ≠ 0 ∧ dirac x = ((-((n:ℝ)+3/2):ℝ):ℂ) • x := by
  let F := (evalL2 μ (roundCoord ℂ 4 1)).rangeRestrict
  let z : R := linear (complexDirection (0:Fin 4) 1)
  let p := z^n
  let u := F p
  have ax (k : Fin 3) : axisD k u = F (op k p) := by
    unfold axisD u F
    rw [roundGenerator_eval]
    rfl
  have equations : op 0 p = (Complex.I*(n:ℂ)) • p ∧ op 2 p = (-Complex.I) • op 1 p := by
    rw [(axes p).1,(axes p).2.1,(axes p).2.2]
    have power (i j : Fin 4) : rotation i j p = (n:R) * z^(n-1) * rotation i j z := by
      simp only [p, rotation_apply, Derivation.leibniz_pow, smul_eq_mul,nsmul_eq_mul]
      ring
    simp only [power, ← mul_sub, ← mul_add]
    have base : rotation 0 1 z - rotation 2 3 z = C Complex.I * z ∧
        rotation 0 3 z - rotation 1 2 z = -C Complex.I * (rotation 0 2 z + rotation 1 3 z) := by
      have ii : (C Complex.I : R)^2 = -1 := by rw [←map_pow,Complex.I_sq,map_neg,map_one]
      simp only [z,rotation_linear]
      simp [linear,complexDirection,Fin.sum_univ_succ]
      constructor
      · linear_combination - X 1 * ii
      linear_combination - X 3 * ii
    rw [base.1, base.2, smul_eq_C_mul,smul_eq_C_mul,map_mul,map_natCast,map_neg]
    cases n <;> simp [p,pow_succ]
    constructor <;> ring
  have e0 : axisD 0 u = (Complex.I*(n:ℂ)) • u := by rw [ax,equations.1,map_smul]
  have e2 : axisD 2 u = (-Complex.I) • axisD 1 u := by rw [ax,ax,equations.2,map_smul]
  refine ⟨unpack.symm (u,0), fun q => roundMode_ne_zero μ 0 1 n
    (congrArg Prod.fst ((unpack.apply_symm_apply (u,0)).symm.trans
      ((congrArg unpack q).trans (map_zero _)))),?_⟩
  apply unpack.injective
  simp only [dirac,principal,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    LinearMap.smul_apply,LinearMap.id_apply,map_add,map_sub,map_smul,
    unpack_pauli,unpack_deriv,ContinuousLinearEquiv.apply_symm_apply, map_zero]
  apply Prod.ext <;>
    simp [clifford,spinA,spinB,spinC,e0,e2,smul_smul,Complex.I_mul_I,←mul_assoc] <;> module

private theorem attained (n : ℕ) : ∃ k, omega k = -((n:ℝ)+3/2) := by
  obtain ⟨x,ne,hx⟩ := negative_branch n
  obtain ⟨k,hk⟩ : ∃ k, inner ℂ (coreMode k) x ≠ 0 := by
    by_contra! z
    apply ne
    apply embedIsometry.injective
    apply completedBasis.repr.injective
    apply lp.ext
    funext i
    rw [map_zero, map_zero, HilbertBasis.repr_apply_apply, completedBasis_apply]
    exact (embed_inner (coreMode i) x).trans (z i)
  have eq := dirac_symmetric (coreMode k) x
  rw [coreMode_frequency, hx, inner_smul_left (𝕜 := ℂ) (E := Spinor),
    inner_smul_right (𝕜 := ℂ) (E := Spinor), Complex.conj_ofReal] at eq
  exact ⟨k,Complex.ofReal_injective (mul_right_cancel₀ hk eq)⟩

private theorem low_return (s : ℝ) (e : fieldEvolution s = fieldEvolution 0) (n : ℕ) :
    ∃ m : ℤ, s*((n:ℝ)+3/2) = (m:ℝ)*(2*Real.pi) := by
  obtain ⟨k,freq⟩ := attained n
  have hn : algebraMode k ≠ 0 := by
    intro hz
    have he := algebraMode_exchange (false,k) (true,k)
    simp [letter,hz] at he
    have h1 : completedWeylState 1 = 1 := GlobalOccupation.vacuumState_one
    rw [← he, map_zero] at h1
    exact zero_ne_one h1
  have back := fieldEvolution_mode s k
  rw [e,fieldEvolution_mode,phase_zero,freq] at back
  obtain ⟨m,w⟩ := Complex.exp_eq_one_iff.mp (smul_left_injective ℂ hn back.symm)
  refine ⟨m, Complex.ofReal_injective ?_⟩
  apply mul_right_cancel₀ Complex.I_ne_zero
  push_cast at w ⊢
  linear_combination w

private theorem least (s : ℝ) (hs : 0 < s) (e : fieldEvolution s = fieldEvolution 0) :
    4 * Real.pi ≤ s := by
  obtain ⟨m,u⟩ := low_return s e 0
  obtain ⟨n,v⟩ := low_return s e 1
  rw [Nat.cast_zero] at u
  rw [Nat.cast_one] at v
  have eq : s = ((2*m-n:ℤ):ℝ) * (4*Real.pi) := by push_cast; linear_combination 4*u - 2*v
  rw [eq] at hs ⊢
  have hp : 0 < ((2*m-n:ℤ):ℝ) := pos_of_mul_pos_left hs (by positivity)
  apply le_mul_of_one_le_left (by positivity)
  exact_mod_cast Int.add_one_le_of_lt (show 0 < 2*m-n by exact_mod_cast hp)

end
end Physics.Frequency

namespace Physics.Tree
open FieldTheory.Foundation BinaryComparison

noncomputable def reading (a : ℝ) := InferenceOpening.profile (d:=0) (cube 3) ![a, 1-a, 0] 0

structure Facts (H a : ℝ) : Prop where
  value : reading a = 2*(1+H^2)^2 + 1/3
  recover : Real.sqrt ((9*reading a-3)/2) - 3 = 3*H^2
  zero : reading a = 7/3 ↔ H = 0

private theorem facts (H a : ℝ) (e : a = -(H^2)) : Facts H a := by
  have fit : Fits (d:=0) (fun x => euclidean x x) :=
    (Set.singleton_subset_iff.mp (BinaryComparison.determination (d:=0)).1.symm.subset).1
  have q : reading a = 2*(1+H^2)^2 + 1/3 := by
    change BinaryComparison.profile (d:=0) ![a, 1-a, 0] 0 = _
    rw [BinaryComparison.profile, ← fit]
    simp [euclidean, label, Fin.sum_univ_three, e]
    ring
  refine ⟨q, ?_, ?_⟩
  · rw [q, show (9*(2*(1+H^2)^2+1/3)-3)/2 = (3*H^2+3)^2 by ring, Real.sqrt_sq (by positivity)]
    ring
  · rw [q]
    constructor
    · intro r
      nlinarith [sq_nonneg (H^2)]
    · rintro rfl
      norm_num
end Physics.Tree

/-! ## Time displacement on the ten generator labels -/
namespace Physics.Adjoint
noncomputable section
open Single
set_option maxHeartbeats 1800000

/-- Time and the three spatial rotations, then three boosts and three spatial displacements. -/
abbrev Slot := Fin 4 ⊕ Fin 3 ⊕ Fin 3

def axes : Slot → Ix × Ix
  | .inl i => ![(0,4),(1,2),(1,3),(2,3)] i
  | .inr (.inl i) => (0,i.succ.castSucc)
  | .inr (.inr i) => (i.succ.castSucc,4)

def weight (H : ℝ) : Slot → ℝ
  | .inl i => if i = 0 then H else 1
  | .inr (.inl _) => 1
  | .inr (.inr _) => H

def gen (H : ℝ) (i : Slot) := L (weight H i) (axis (axes i).1) (axis (axes i).2)

/-- Column action of time displacement in the abstract ten-dimensional presentation.
At zero the displacement matrices in the five-label representation vanish. -/
def ad (a : ℝ) : Matrix Slot Slot ℝ
  | .inr (.inl i), .inr (.inr j) => if i = j then a else 0
  | .inr (.inr i), .inr (.inl j) => if i = j then -1 else 0
  | _, _ => 0

def level (a : ℝ) : Slot → ℝ
  | .inl _ => 0
  | .inr _ => -a

def represents (H a : ℝ) : Prop :=
  ∀ j, gen H (.inl 0) * gen H j - gen H j * gen H (.inl 0) =
    ∑ i : Slot, ad a i j • gen H i

private theorem action (H : ℝ) : represents H (-(H^2)) := by
  rintro (i|i|i) <;> simp [Fintype.sum_sum_type, ad, ite_smul] <;>
    fin_cases i <;> ext x y <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, gen, axes, weight, L, sg, mark, FieldTheory.RealForm.sign, axis] <;>
    fin_cases y <;> norm_num <;> split_ifs <;> ring

private theorem square (a : ℝ) : ad a ^ 2 = Matrix.diagonal (level a) := by
  ext (i|i|i) (j|j|j) <;>
    simp [sq, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_apply, ad, level, ite_mul]
  split <;> simp_all

private theorem trace (a : ℝ) : (ad a ^ 2).trace = -6*a := by
  rw [square, Matrix.trace_diagonal]
  simp [Fintype.sum_sum_type, level]

private theorem independent (H : ℝ) : LinearIndependent ℝ (gen H) ↔ H ≠ 0 := by
  constructor
  · rintro h rfl
    apply h.ne_zero (.inl 0)
    ext x y
    simp [gen,weight,L]
  intro h
  have pairs : ∀ i j : Slot,
      ((axes i).1 = (axes j).1 ∧ (axes i).2 = (axes j).2 ↔ i = j) ∧
      ¬((axes i).1 = (axes j).2 ∧ (axes i).2 = (axes j).1) := by decide
  have pivot (i j : Slot) :
      gen H j (axes i).1 (axes i).2 = if j = i then weight H i else 0 := by
    have ok : ∀ i : Slot, (axes i).2 ≠ 0 := by decide
    obtain ⟨p,q⟩ := pairs i j
    simp [gen, L, sg, mark, FieldTheory.RealForm.sign, axis, ok]
    split_ifs <;> grind
  rw [Fintype.linearIndependent_iff]
  intro f zero i
  have c := congrArg (fun z : Mat => z (axes i).1 (axes i).2) zero
  simp [Matrix.sum_apply, pivot, mul_ite] at c
  have w : weight H i ≠ 0 := by
    rcases i with (i|i|i) <;> simp [weight,h]
    split <;> simp [h]
  exact c.resolve_right w

private theorem detected (H a : ℝ) : represents H a ↔ a = -(H^2) := by
  have read (b : ℝ) (hb : represents H b) :
      (gen H (.inl 0) * gen H (.inr (.inr 0)) -
        gen H (.inr (.inr 0)) * gen H (.inl 0)) 0 1 = b := by
    rw [hb]
    norm_num [Fintype.sum_sum_type, Fin.sum_univ_three, ad, ite_smul, Matrix.sum_apply, gen, axes, weight,
      L, sg, mark, FieldTheory.RealForm.sign, axis]
  exact ⟨fun h => (read a h).symm.trans (read _ (action H)), fun e => e.symm ▸ action H⟩

private theorem five_trace (H : ℝ) : (gen H (.inl 0) ^ 2).trace = 2 * H^2 := by
  norm_num [Matrix.trace, Matrix.diag, sq, Matrix.mul_apply, Fin.sum_univ_succ, gen,
    axes, weight, L, sg, mark, FieldTheory.RealForm.sign, axis]
  ring

/-- The time commutator determines a. The trace of its square is the time
entry of the Killing form in this ten-generator presentation. -/
structure Facts (H a : ℝ) : Prop where
  unique : ∀ b, represents H b ↔ b = a
  faithful : LinearIndependent ℝ (gen H) ↔ H ≠ 0
  diagonal : ad a ^ 2 = Matrix.diagonal (level a)
  killing : (ad a ^ 2).trace = -6*a ∧ (ad a ^ 2).trace = 6*H^2
  defining : (ad a ^ 2).trace = 3 * (gen H (.inl 0) ^ 2).trace
  positive : 0 < (ad a ^ 2).trace ↔ H ≠ 0
  zero : (ad a ^ 2).trace = 0 ↔ H = 0
  contracted : H = 0 → ad a ≠ 0 ∧ ad a ^ 2 = 0
  scaling : ∀ r : ℝ, represents (r*H) a ↔ H = 0 ∨ r^2 = 1

private theorem facts (H a : ℝ) (e : a = -(H^2)) : Facts H a := by
  have t : (ad a ^ 2).trace = 6*H^2 := by rw [trace,e]; ring
  refine ⟨fun b => (detected H b).trans (by rw [e]),independent H,square a,
    ⟨trace a,t⟩,?_,?_,?_,?_,?_⟩
  · rw [t, five_trace]; ring
  · rw [t,mul_pos_iff_of_pos_left (by norm_num),sq_pos_iff]
  · simp [t]
  · intro z
    constructor
    · intro q
      have v := congrArg (fun M : Matrix Slot Slot ℝ => M (.inr (.inr 0)) (.inr (.inl 0))) q
      simp [ad] at v
    · rw [square,e,z]
      ext (i|i) j <;> simp [Matrix.diagonal_apply,level]
  · intro r
    rw [detected,e,mul_pow,neg_inj,← sub_eq_zero,
      show H^2 - r^2 * H^2 = H^2 * (1-r^2) by ring]
    rw [mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), sub_eq_zero, eq_comm (a := (1:ℝ))]

end
end Physics.Adjoint

/-! The finite time action off zero has exactly one continuous Einstein reading. -/
namespace Physics
open Filter Topology FieldTheory.Projections

def Continues (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∀ H : ℝ, H ≠ 0 → ∀ a, Adjoint.represents H a → f H = -3*a

private theorem continues_iff (f : ℝ → ℝ) : Continues f ↔ f = vacuumLambda := by
  have c : Continuous vacuumLambda := by unfold vacuumLambda; fun_prop
  have read (H : ℝ) := (Adjoint.facts H _ rfl).unique
  constructor
  · rintro ⟨cf, e⟩
    have eq (H : ℝ) (h : H ≠ 0) : f H = vacuumLambda H :=
      (e H h _ ((read H _).mpr rfl)).trans (lambda_from_displacement H).symm
    funext H
    by_cases h : H = 0
    · subst H
      have near : f =ᶠ[𝓝[≠] (0:ℝ)] vacuumLambda := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact eq x hx
      exact tendsto_nhds_unique ((cf.continuousWithinAt).congr' near) c.continuousWithinAt
    exact eq H h
  · rintro rfl
    exact ⟨c,fun H _ a ha => by rw [(read H a).mp ha]; exact lambda_from_displacement H⟩

end Physics

/-! ## The form on occupation words and the bracket it determines -/
namespace Physics.Closure
noncomputable section
open FieldTheory.Vacuum.Finite Matrix
set_option maxHeartbeats 1400000

/-- Complement the word. Signs alternate from the last slot. -/
def form : (n : ℕ) → Mat n
  | 0 => 1
  | n+1 => fromBlocks 0 (form n) (((-1:ℂ)^n) • form n) 0

private theorem dual (n : ℕ) (i : Fin n) (b : Bool) :
    (mode n i b)ᵀ * form n = -((-1:ℂ)^n) • (form n * mode n i b) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have e : (-1:ℂ)^n * (-1:ℂ)^n = 1 := by rw [← mul_pow]; simp
    refine Fin.cases ?_ (fun i => ?_) i
    · cases b <;> simp [head,form,fromBlocks_transpose,fromBlocks_multiply,
        pow_succ,fromBlocks_smul,smul_smul,e]
    · simp [tail,form,fromBlocks_transpose,fromBlocks_multiply,pow_succ,
        fromBlocks_smul,ih]

private theorem metric (n : ℕ) : (form n)ᵀ * form n = 1 ∧
    (form n)ᵀ = (-1:ℂ)^(n*(n-1)/2) • form n ∧
    grading n * form n = (-1:ℂ)^n • (form n * grading n) := by
  induction n with
  | zero => simp [form]
  | succ n ih =>
    have e : (-1:ℂ)^n * (-1:ℂ)^n = 1 := by rw [← mul_pow]; simp
    have d : (n+1)*(n+1-1)/2 = n + n*(n-1)/2 := by
      cases n with
      | zero => rfl
      | succ n =>
        rw [Nat.add_sub_cancel,Nat.add_sub_cancel,
          show (n+1+1)*(n+1) = 2*(n+1)+(n+1)*n by ring]
        omega
    refine ⟨?_,?_,?_⟩
    · simp [form,fromBlocks_transpose,fromBlocks_multiply,
         smul_smul,e,ih.1,fromBlocks_one]
    · rw [form,fromBlocks_transpose,d,pow_add]
      simp [ih.2.1,fromBlocks_smul,smul_smul,mul_assoc]
      rw [mul_left_comm,e,mul_one]
    · rw [grading_succ,form]
      simp [tail,fromBlocks_multiply,
        fromBlocks_smul,fromBlocks_neg,ih.2.2,pow_succ,smul_smul,e]

abbrev Slot (n : ℕ) := Fin n × Bool
variable {n : ℕ}
def rev (a : Slot n) : Slot n := (a.1,!a.2)
def c (a : Slot n) := mode n a.1 a.2
def D (a b : Slot n) := (1/2:ℂ) • (c a * c b - c b * c a)

private theorem toggle (i : Fin n) :
    (c (i,true) + c (i,false)) * (c (i,true) + c (i,false)) = 1 := by
    have z (b : Bool) : mode n i b * mode n i b = 0 := by
      have q := exchange n i i b b
      simp only [bne_self_eq_false,Bool.false_and,Bool.false_eq_true,ite_false,← two_smul ℂ] at q
      exact (smul_eq_zero.mp q).resolve_left two_ne_zero
    unfold c
    rw [add_mul,mul_add,mul_add,z,z,zero_add,add_zero,exchange]
    simp

/-- Commuting with all quadratic products leaves one scalar on each parity. -/
private theorem even (i : Fin n) (A : Mat n)
    (h : ∀ a b : Slot n, Commute A (c a * c b)) :
    ∃ r s : ℂ, A = r • (1 : Mat n) + s • grading n := by
  have scalar (J : Mat n) (t : ∀ a : Slot n, J * c a = c a * J) :
      ∃ z : ℂ, J = z • (1 : Mat n) := by
    have comm (X : Mat n) : J * X = X * J := by
      have m := gen_full n (Subalgebra.centralizer ℂ {J}) (fun j b =>
        (Subalgebra.mem_centralizer_iff ℂ).mpr (by simpa [c] using t (j,b))) X
      exact (Subalgebra.mem_centralizer_iff ℂ).mp m J rfl
    obtain ⟨z,hz⟩ := mem_range_scalar_of_commute_single (M := J)
      (fun _ _ _ => (comm _).symm)
    rw [scalar_apply,← smul_one_eq_diagonal] at hz
    exact ⟨z,hz.symm⟩
  let T := c (i,true) + c (i,false)
  have unit : T * T = 1 := toggle i
  let B := T * A * T
  have left (a : Slot n) : A * c a = c a * B := by
    have t : Commute A (c a * T) := by
      rw [show c a * T = c a * c (i,true) + c a * c (i,false) from mul_add _ _ _]
      exact (h _ _).add_right (h _ _)
    unfold B
    rw [← mul_assoc,← mul_assoc,← t.eq,mul_assoc,mul_assoc,unit,mul_one]
  have right (a : Slot n) : B * c a = c a * A := by
    have t : Commute A (T * c a) := by
      rw [show T * c a = c (i,true) * c a + c (i,false) * c a from add_mul _ _ _]
      exact (h _ _).add_right (h _ _)
    unfold B
    rw [mul_assoc,mul_assoc,t.eq,← mul_assoc,← mul_assoc,unit,one_mul]
  obtain ⟨x,hx⟩ := scalar (A + B) (fun a => by rw [add_mul,left,right,add_comm,mul_add])
  obtain ⟨y,hy⟩ := scalar ((A - B) * grading n) (fun a => by
    have t : grading n * c a = -(c a * grading n) :=
      eq_neg_of_add_eq_zero_left (grading_anticomm _ _ _)
    rw [mul_assoc,t,mul_neg,← mul_assoc,sub_mul,left,right,← neg_mul,
      neg_sub,← mul_sub,mul_assoc])
  have v := congrArg (· * grading n) hy
  simp only [mul_assoc,grading_sq,mul_one,Matrix.smul_mul,one_mul] at v
  exact ⟨x/2,y/2,by linear_combination (norm := module) (1/2:ℂ) • hx + (1/2:ℂ) • v⟩

/-- The quadratic metric pairs a slot with its opposite. The minus sign
comes from reversing the two slots in the trace pairing. -/
def invariant (B : Slot n → Slot n → Mat n) : Prop :=
  ∀ a b, -(B (rev a) (rev b)) = (D a b)ᵀ * form n

def bracket (a b : Slot n) := form n * D (rev a) (rev b)

private theorem skew (anti : ∀ a : Slot n, (c a)ᵀ * form n = -(form n * c a))
    (a b : Slot n) : (D a b)ᵀ * form n = -(form n * D a b) := by
  have t (x y : Slot n) : (c x * c y)ᵀ * form n = form n * (c y * c x) := by
    rw [transpose_mul,mul_assoc,anti,mul_neg,← mul_assoc,anti,neg_mul,neg_neg,mul_assoc]
  rw [D,transpose_smul,transpose_sub,Matrix.smul_mul,sub_mul,t,t,Matrix.mul_smul,
    mul_sub,← smul_neg,neg_sub]

def δ (a b : Slot n) : ℂ := if (a.2 != b.2) && decide (a.1 = b.1) then 1 else 0

private theorem linear (a b d : Slot n) :
    D a b * c d - c d * D a b = δ b d • c a - δ a d • c b := by
  have t (x : Slot n) : c x * c d + c d * c x = δ x d • (1 : Mat n) := by
    unfold c δ
    rw [exchange]
    split <;> simp
  have z (x y : Slot n) :
      (c x * c y) * c d - c d * (c x * c y) = δ y d • c x - δ x d • c y := by
    rw [show δ y d • c x = c x * (δ y d • (1 : Mat n)) by rw [Matrix.mul_smul,mul_one],
      show δ x d • c y = (δ x d • (1 : Mat n)) * c y by rw [Matrix.smul_mul,one_mul],
      ← t,← t,mul_add,add_mul,mul_assoc,mul_assoc,mul_assoc]
    abel
  rw [D,Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub]
  linear_combination (norm := module) (1/2:ℂ) • z a b - (1/2:ℂ) • z b a

private theorem quadratic (a b d e : Slot n) :
    D a b * D d e - D d e * D a b =
      δ b d • D a e - δ a d • D b e + (δ b e • D d a - δ a e • D d b) := by
  have p (x y : Slot n) : D a b * (c x * c y) - c x * c y * D a b =
      (δ b x • c a - δ a x • c b) * c y + c x * (δ b y • c a - δ a y • c b) := by
    rw [← linear,← linear,sub_mul,mul_sub,mul_assoc,mul_assoc,mul_assoc]
    abel
  have q := p d e
  have r := p e d
  generalize D a b = X at q r ⊢
  simp only [D,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul] at q r ⊢
  linear_combination (norm := module) (1/2:ℂ) • q - (1/2:ℂ) • r

private theorem fixed (i : Fin n) (u : form n * form n = 1)
    (sk : ∀ a b : Slot n, (D a b)ᵀ * form n = -(form n * D a b))
    (B : Mat n) (h : ∀ a b, (D a b)ᵀ * B = -(B * D a b)) :
    ∃ r s : ℂ, B = r • form n + s • (form n * grading n) := by
  have t (a b : Slot n) : Commute (form n * B) (D a b) := by
    have k := congrArg (fun M => form n * M * form n) (sk a b)
    have e : form n * (D a b)ᵀ = -(D a b * form n) := by
      simpa only [mul_neg,neg_mul,← mul_assoc,u,one_mul,
        show ∀ X : Mat n, X * form n * form n = X from fun X => by rw [mul_assoc,u,mul_one]] using k
    rw [Commute,SemiconjBy,mul_assoc,← neg_neg (B * D a b),← h,mul_neg,
      ← mul_assoc,e,neg_mul,neg_neg,mul_assoc]
  obtain ⟨r,s,v⟩ := even i (form n * B) (fun a b => by
    have e : c a * c b = D a b + (1/2:ℂ) • (c a * c b + c b * c a) := by
      unfold D
      module
    rw [e]
    apply (t a b).add_right
    unfold c
    rw [exchange]
    split <;> simp [Commute,SemiconjBy])
  refine ⟨r,s,?_⟩
  simpa only [← mul_assoc,u,one_mul,mul_add,Matrix.mul_smul,mul_one] using
    congrArg (fun X => form n * X) v

structure Facts (n : ℕ) : Prop where
  symmetric : (form n)ᵀ = form n
  perfect : form n * form n = 1
  parity : Commute (grading n) (form n)
  signed : ∀ a : Slot n, (c a)ᵀ * form n = -(form n * c a)
  unique : ∀ B : Mat n, (∀ a b, (D a b)ᵀ * B = -(B * D a b)) →
    ∃ r s : ℂ, B = r • form n + s • (form n * grading n)
  quadratics : ∀ a b d e : Slot n, D a b * D d e - D d e * D a b =
    δ b d • D a e - δ a d • D b e + (δ b e • D d a - δ a e • D d b)
  extension : ∀ B : Slot n → Slot n → Mat n, invariant B ↔ B = bracket
  alternating : ∀ a b : Slot n, (bracket a b)ᵀ = -(bracket a b) ∧ bracket b a = -(bracket a b)

private theorem facts (hn : n = 8) : Facts n := by
  obtain ⟨u,t,g⟩ := metric n
  have e : (-1:ℂ)^n = 1 := by rw [hn]; norm_num
  have f : (-1:ℂ)^(n*(n-1)/2) = 1 := by rw [hn]; norm_num
  rw [f,one_smul] at t
  rw [t] at u
  rw [e,one_smul] at g
  have anti (a : Slot n) : (c a)ᵀ * form n = -(form n * c a) := by
    simpa only [c,e,neg_one_smul] using dual n a.1 a.2
  have r (a : Slot n) : rev (rev a) = a := by simp [rev]
  refine ⟨t,u,g,anti,fixed ⟨0,by omega⟩ u (skew anti),quadratic,?_,?_⟩
  · intro B
    constructor
    · intro h
      funext a b
      simpa only [r,skew anti,neg_inj,bracket] using h (rev a) (rev b)
    · rintro rfl a b
      rw [bracket,r,r,skew anti]
  · intro a b
    constructor
    · rw [bracket,transpose_mul,t,skew anti]
    · rw [bracket,bracket,D,D,← mul_neg,← smul_neg,neg_sub]
end
end Physics.Closure

/-! ## Signed normals on the five-mode occupation cube -/
namespace Physics.Word
noncomputable section
open FieldTheory.Vacuum.Finite Matrix
open scoped MatrixOrder ComplexOrder
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

def R (i : Fin 5) := mode 5 i true + mode 5 i false
/-- Apply the CAR toggle, then the negative of output parity. -/
def M (i : Fin 5) := -grading 5 * R i

structure Facts : Prop where
  split : ∀ s : ℂ, s^2 = 1 → Fintype.card {w : Bits 5 // parity 5 w = s} = 16
  parityFlip : ∀ i, M i * grading 5 = -(grading 5 * M i)
  square : ∀ i, M i ^ 2 = -1
  anticomm : ∀ i j, i ≠ j → M i * M j + M j * M i = 0
  ordinary : ∀ i, Commute (Complex.I • (1 : Mat 5)) (M i)
  graded : ∀ i, M i * (Complex.I • grading 5) = -((Complex.I • grading 5) * M i)
  state : ∀ p : Fin 5 → Bool, ∃! φ : Mat 5 →ₚ[ℂ] ℂ, φ 1 = 1 ∧ ∀ i,
    φ (mode 5 i false * (mode 5 i false)ᴴ) = if p i then 1 else 0

private theorem facts : Facts := by
  have a (i : Fin 5) : R i * grading 5 = -(grading 5 * R i) := by
    unfold R
    rw [add_mul,mul_add,neg_add]
    exact congrArg₂ (· + ·) (eq_neg_of_add_eq_zero_right (grading_anticomm 5 i true))
      (eq_neg_of_add_eq_zero_right (grading_anticomm 5 i false))
  have f (i : Fin 5) : M i * grading 5 = -(grading 5 * M i) := by
    rw [M,mul_assoc,a,neg_mul_neg,neg_mul,mul_neg,neg_neg]
  have d (i j : Fin 5) : M i * M j = -(R i * R j) := by
    change M i * (-grading 5 * R j) = _
    rw [← mul_assoc,mul_neg,f,neg_neg,M,neg_mul,mul_neg,← mul_assoc,
      grading_sq,one_mul,neg_mul]
  refine ⟨?_,f,?_,?_,?_,?_,finite_determination 5⟩
  · intro s hs
    rw [Fintype.card_subtype]
    refine Eq.trans (Finset.sum_boole (R := ℕ)
      (fun w : Bits 5 => parity 5 w = s) Finset.univ).symm ?_
    rw [Fintype.sum_sum_type,← Finset.sum_add_distrib]
    have c : ∑ _ : Bits 4, (1 : ℕ) = 16 := by
      simp [show Fintype.card (Bits 4) = 16 by decide +kernel]
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) c
    have h := sq_eq_one_iff.mp (show parity 4 w ^ 2 = 1 by rw [sq,parity_squared])
    rcases sq_eq_one_iff.mp hs with rfl|rfl <;> rcases h with h|h <;> norm_num [parity,h]
  · intro i
    rw [sq,d]
    exact congrArg Neg.neg (Closure.toggle i)
  · intro i j h
    rw [d,d,← neg_add]
    have u (b c) := eq_neg_of_add_eq_zero_left
      (show mode 5 i b * mode 5 j c + mode 5 j c * mode 5 i b = 0 by
        simpa [h] using exchange 5 i j b c)
    simp only [R,add_mul,mul_add,u]
    abel
  · intro i
    simp [Commute,SemiconjBy]
  · intro i
    rw [mul_smul_comm,smul_mul_assoc,f,smul_neg]

set_option maxHeartbeats 1600000 in
/-- One signed normal and even CAR products fix the complex structure up to sign. -/
private theorem twist (J : Mat 5) (h : J^2 = -1)
    (ev : ∀ i j b c, Commute J (mode 5 i b * mode 5 j c))
    (ha : J * M 4 = -(M 4 * J)) :
    J = Complex.I • grading 5 ∨ J = -(Complex.I • grading 5) := by
  obtain ⟨a,r,p⟩ := Closure.even 0 J (fun i j => ev i.1 j.1 i.2 j.2)
  let G := grading 5
  have g : G * G = 1 := grading_sq 5
  have z : a = 0 := by
    have m : M 4 ≠ 0 := by
      intro v
      have t := facts.square 4
      rw [v,zero_pow (by decide)] at t
      exact neg_ne_zero.mpr one_ne_zero t.symm
    have q : a • M 4 = 0 := by
      rw [p,add_mul,mul_add,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
        Matrix.mul_smul,one_mul,mul_one,facts.parityFlip,smul_neg] at ha
      linear_combination (norm := module) (1/2:ℂ) • ha
    exact (smul_eq_zero.mp q).resolve_right m
  have e : J = r • G := by simpa only [z,zero_smul,zero_add] using p
  have s : r^2 = Complex.I^2 := by
    rw [e,sq,smul_mul_assoc,mul_smul_comm,smul_smul,g] at h
    let w := occupation 5 (fun _ => true)
    simpa [sq] using congrArg (fun B : Mat 5 => B w w) h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with p|p <;> simp [e,p,G]

def evenAction (J : Mat 5) : Prop :=
  ∀ i j b c, Commute J (mode 5 i b * mode 5 j c)

/-- Complex structures commuting with quadratic products and reversing the marked normal. -/
def Compatible (J : Mat 5) : Prop :=
  J^2 = -1 ∧ evenAction J ∧
    J * M 4 = -(M 4 * J)

private theorem convention (J : Mat 5) :
    Compatible J ↔ J = Complex.I • grading 5 ∨ J = -(Complex.I • grading 5) := by
  refine ⟨fun h => twist J h.1 h.2.1 h.2.2, ?_⟩
  have g (i b) : grading 5 * mode 5 i b = -(mode 5 i b * grading 5) :=
    eq_neg_of_add_eq_zero_left (grading_anticomm 5 i b)
  have z : Compatible (Complex.I • grading 5) := by
    refine ⟨?_,?_,by rw [facts.graded,neg_neg]⟩
    · rw [sq,smul_mul_assoc,mul_smul_comm,smul_smul,grading_sq,Complex.I_mul_I,neg_smul,one_smul]
    · intro i j b c
      rw [Commute,SemiconjBy,smul_mul_assoc,mul_smul_comm,← mul_assoc,g,neg_mul,
        mul_assoc,g,mul_neg,neg_neg,mul_assoc]
  rintro (rfl|rfl)
  · exact z
  · exact ⟨by rw [neg_sq,z.1],fun i j b c => (z.2.1 i j b c).neg_left,
      by rw [neg_mul,mul_neg,z.2.2]⟩

/-- Compare the first-order word operator with the scalar level after
the universal kinetic shift. The square of J is determined by the comparison. -/
def dispersion (J : Mat 5) (m s w : ℝ) : Prop :=
  (-(w:ℂ) • J + (m:ℂ) • M 4)^2 = -(((w^2+s:ℝ):ℂ) • (1 : Mat 5))

private theorem mirror (J : Mat 5) (m s w : ℝ) (ev : evenAction J) :
    dispersion J m s w → dispersion J m s (-w) := by
  let T := M 0 * M 4
  have r : T = -(R 0 * R 4) := by
    change M 0 * (-grading 5 * R 4) = _
    rw [← mul_assoc,mul_neg,facts.parityFlip,neg_neg,M,neg_mul,mul_neg,← mul_assoc,
      grading_sq,one_mul,neg_mul]
  have j : Commute J T := by
    rw [r,R,R,add_mul,mul_add,mul_add]
    exact (((ev 0 4 true true).add_right (ev 0 4 true false)).add_right
      ((ev 0 4 false true).add_right (ev 0 4 false false))).neg_right
  have d : M 4 * T = -(T * M 4) := by
    change M 4 * (M 0 * M 4) = -(_ * _)
    rw [← mul_assoc,eq_neg_of_add_eq_zero_left (facts.anticomm 4 0 (by decide)),neg_mul]
  have u (i : Fin 5) : IsUnit (M i) := by
    rw [← isUnit_pow_iff (show (2:ℕ) ≠ 0 by decide),facts.square]
    exact isUnit_one.neg
  have t : SemiconjBy T (-(w:ℂ) • J + (m:ℂ) • M 4) (-(-((-w:ℝ):ℂ) • J + (m:ℂ) • M 4)) := by
    rw [SemiconjBy,mul_add,neg_mul,add_mul,mul_smul_comm,mul_smul_comm,
      smul_mul_assoc,smul_mul_assoc,d,j.eq]
    simp [add_comm]
  intro h
  unfold dispersion at h ⊢
  have e := (t.pow_right 2).eq
  rw [h,neg_sq] at e
  apply ((u 0).mul (u 4)).mul_right_cancel
  change _ * T = _ * T
  rw [← e,neg_sq,mul_neg,neg_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]

/-- The two signed frequencies over scalar levels zero and four suffice.
Agreement then holds at every real frequency. -/
def Spectrum : Prop :=
  ∀ (J : Mat 5) (m s : ℝ), 0 < s →
    ((evenAction J ∧ ∀ w, dispersion J m s w) ↔
      (J = Complex.I • grading 5 ∨ J = -(Complex.I • grading 5)) ∧ m^2 = s) ∧
    (evenAction J → dispersion J m s (-3/2) → dispersion J m s (-5/2) →
      ∀ w, dispersion J m s w)

set_option maxHeartbeats 2200000 in
private theorem spectrum : Spectrum := by
  intro J m s hs
  let A := J^2 + 1
  let B := (m:ℂ) • (J * M 4 + M 4 * J)
  let C := (((s - m^2:ℝ):ℂ) • (1 : Mat 5))
  have poly (w : ℝ) : dispersion J m s w ↔ (w:ℂ)^2 • A - (w:ℂ) • B + C = 0 := by
    unfold dispersion A B C
    rw [eq_neg_iff_add_eq_zero, sq, add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, ← sq (M 4), ← sq J, facts.square, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_pow]
    apply iff_of_eq
    congr 1
    module
  have recover (ev : evenAction J) (x : dispersion J m s (-3/2)) (y : dispersion J m s (-5/2)) :
      A = 0 ∧ B = 0 ∧ C = 0 := by
    have z : dispersion J m s (3/2) := by
      simpa only [neg_div, neg_neg] using mirror J m s _ ev x
    simp only [poly, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat] at x y z
    refine ⟨?_,?_,?_⟩
    · linear_combination (norm := module) (-1/3:ℂ) • x + (1/4:ℂ) • y + (1/12:ℂ) • z
    · linear_combination (norm := module) (1/3:ℂ) • x - (1/3:ℂ) • z
    · linear_combination (norm := module) (5/4:ℂ) • x - (9/16:ℂ) • y + (5/16:ℂ) • z
  have all (a : A = 0) (b : B = 0) (c : C = 0) (w : ℝ) : dispersion J m s w := by
    rw [poly,a,b,c,smul_zero,smul_zero,sub_zero,add_zero]
  refine ⟨⟨?_,?_⟩, fun ev x y => let e := recover ev x y; all e.1 e.2.1 e.2.2⟩
  · rintro ⟨ev,h⟩
    obtain ⟨a,b,c⟩ := recover ev (h _) (h _)
    have ms : m^2 = s := by
      have q := (smul_eq_zero.mp c).resolve_right one_ne_zero
      exact (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp q)).symm
    have nz : (m:ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]
      intro z
      rw [z,zero_pow (by decide)] at ms
      exact hs.ne ms
    exact ⟨(convention _).mp ⟨eq_neg_of_add_eq_zero_left a,ev,
      eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp b).resolve_left nz)⟩,ms⟩
  · rintro ⟨j,ms⟩
    obtain ⟨q,ev,anti⟩ := (convention _).mpr j
    exact ⟨ev,all (by simp [A,q]) (by simp [B,anti]) (by simp [C,ms])⟩

end
end Physics.Word

namespace Physics.Mass
noncomputable section
open FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylBasis
open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundEigenvalues
open Single

/-- Real off-diagonal coupling of opposite Weyl generators. -/
def block (m : ℝ) : Module.End ℂ (Spinor × Spinor) :=
  let a := LinearMap.fst ℂ Spinor Spinor
  let b := LinearMap.snd ℂ Spinor Spinor
  (dirac.comp a + (m:ℂ) • b).prod ((m:ℂ) • a - dirac.comp b)

def level (k : Mode) (m : ℝ) : ℝ := omega k ^ 2 + m^2

structure Facts : Prop where
  square : ∀ (m : ℝ) (x y : Spinor), block m (block m (x,y)) =
    (dirac (dirac x) + (m:ℂ)^2 • x, dirac (dirac y) + (m:ℂ)^2 • y)
  modes : ∀ k m (a b : ℂ), block m (block m (a • coreMode k,b • coreMode k)) =
    (level k m : ℂ) • (a • coreMode k,b • coreMode k)
  matching : ∀ (k : Mode) (n : ℕ), |omega k| = (n:ℝ)+3/2 →
    ∀ i : FieldTheory.Scalar.RoundBasis.Mode 5, FieldTheory.Scalar.RoundBasis.eigenvalue i = lambda 5 n →
    ∀ C ∈ Observables.massiveCovariances 5, ∀ p : Cal × Cal, Equilibrium.Round.readsPair C p → ∀ m : ℝ,
      coeff (C (FieldTheory.Scalar.RoundBasis.fullMode i)) i =
        ((p.1.val * (level k m - 9/4))⁻¹:ℝ) ↔ m^2 = p.2.val

set_option maxHeartbeats 1000000 in
private theorem facts : Facts := by
  have sq (m : ℝ) (x y : Spinor) : block m (block m (x,y)) =
      (dirac (dirac x) + (m:ℂ)^2 • x, dirac (dirac y) + (m:ℂ)^2 • y) := by
    change (dirac (dirac x + (m:ℂ) • y) + (m:ℂ) • ((m:ℂ) • x - dirac y),
      (m:ℂ) • (dirac x + (m:ℂ) • y) - dirac ((m:ℂ) • x - dirac y)) = _
    rw [map_add, map_sub, map_smul, map_smul]
    exact Prod.ext (by dsimp; module) (by dsimp; module)
  refine ⟨sq,?_,?_⟩
  · intro k m a b
    rw [sq]
    simp only [map_smul, coreMode_frequency, level, Complex.ofReal_add, Complex.ofReal_pow]
    exact Prod.ext (by dsimp; module) (by dsimp; module)
  · intro k n w i e C hc p hp m
    rw [Equilibrium.Round.readout (((Equilibrium.Round.parameters hc).2.1 p).mp hp), Equilibrium.Round.line, e,
      level, ← sq_abs, w, lambda, Complex.ofReal_inj, inv_inj, mul_right_inj' p.1.property.ne']
    push_cast
    constructor <;> intro h <;> linarith

end
end Physics.Mass

/-! ## The signed reading on the complex-affine Weyl sector -/
namespace Physics.Affine
noncomputable section
open FrameBoost FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.PolynomialDensity FieldTheory.Vacuum.PolynomialSymmetry
open FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.ModeReadings
open scoped Matrix
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

abbrev Fibre := Fin 2 → ℂ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
def chart (x : Fin 4 → ℝ) : Fibre :=
  ![(x 0 : ℂ) - Complex.I*x 1, (x 2 : ℂ) - Complex.I*x 3]
def triplet (u : Fin 3 → ℂ) : Mat :=
  u 0 • clifford 0 + u 1 • clifford 1 + u 2 • clifford 2

private theorem unit (x : S) : ∑ j, chart x.val j * star (chart x.val j) = (1:ℂ) := by
  have h := congrArg Complex.ofReal (sphere_coord x)
  simp [dot,Fin.sum_univ_succ] at h
  simp [chart,Fin.sum_univ_two]
  linear_combination h - ((x.val 1:ℂ)^2 + (x.val 3:ℂ)^2) * Complex.I_sq

/-- Point evaluation is well defined on the polynomial core, by full support. -/
private def read (x : S) (f : Scalar) : ℂ := valP (scalar_covered f).choose x

private theorem read_ev (x : S) (p : P) : read x (ev p) = valP p x := by
  have e : valP (scalar_covered (ev p)).choose = valP p :=
    (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ)
      (congrArg Subtype.val (scalar_covered (ev p)).choose_spec.symm)
  exact congrArg (fun f => f x) e

private def point (x : S) : Scalar →ₗ[ℂ] ℂ where
  toFun := read x
  map_add' f g := by
    obtain ⟨p,rfl⟩ := scalar_covered f
    obtain ⟨q,rfl⟩ := scalar_covered g
    rw [← map_add,read_ev,read_ev,read_ev,map_add]
    rfl
  map_smul' c f := by
    obtain ⟨p,rfl⟩ := scalar_covered f
    rw [← map_smul,read_ev,read_ev,map_smul]
    rfl

def atPoint (x : S) : Spinor →ₗ[ℂ] Fibre where
  toFun f := ![point x (unpack f).1, point x (unpack f).2]
  map_add' f g := by ext i; fin_cases i <;> simp
  map_smul' c f := by ext i; fin_cases i <;> simp

private theorem at_pair (x : S) (p q : P) :
    atPoint x (FrameBoost.pair p q) = ![valP p x,valP q x] := by
  change ![read x (unpack (FrameBoost.pair p q)).1,read x (unpack (FrameBoost.pair p q)).2] = _
  rw [FrameBoost.pair,unpack.apply_symm_apply]
  simp only [read_ev]

private theorem ext {f g : Spinor} (h : ∀ x, atPoint x f = atPoint x g) : f = g := by
  have scalar {p q : Scalar} (e : ∀ x, point x p = point x q) : p = q := by
    obtain ⟨a,rfl⟩ := scalar_covered p
    obtain ⟨b,rfl⟩ := scalar_covered q
    exact lift_eq (ContinuousMap.ext fun x => (read_ev x a).symm.trans ((e x).trans (read_ev x b)))
  exact unpack.injective (Prod.ext (scalar (fun x => congrFun (h x) 0))
    (scalar (fun x => congrFun (h x) 1)))

private def row (a : Fibre) (B : Mat) (i : Fin 2) : P :=
  a i • (1:P) + (B i 0 • (coord 0 - Complex.I • coord 1) +
    B i 1 • (coord 2 - Complex.I • coord 3))

def spin (a : Fibre) (B : Mat) : Spinor := FrameBoost.pair (row a B 0) (row a B 1)

private theorem evaluate (x : S) (a : Fibre) (B : Mat) :
    atPoint x (spin a B) = a + B *ᵥ chart x.val := by
  rw [spin,at_pair]
  funext i
  fin_cases i <;> simp [row,value_X,chart,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private theorem derivative (x : S) (a : Fibre) (B : Mat) (j : Fin 3) :
    atPoint x (deriv j (spin a B)) = B *ᵥ chart (axis j x.val) := by
  let L := linearField (ambientCoeffs (axis j))
  have e : deriv j (spin a B) = FrameBoost.pair (L (row a B 0)) (L (row a B 1)) := by
    apply unpack.injective
    simp [unpack_deriv,spin,FrameBoost.pair,axisD,roundGenerator_eval,L]
  have one : L 1 = 0 := by
    simp [L,linearField,coordDeriv]
  have d (i : Fin 4) : valP (L (coord i)) x = ((axis j x.val) i : ℂ) := value_axis j i x
  rw [e,at_pair]
  funext i
  fin_cases i <;> simp [row,one,d,chart,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private theorem symbol (x : S) (B : Mat) (f : Spinor) :
    atPoint x (pauli B f) = B *ᵥ atPoint x f := by
  funext i
  fin_cases i <;> simp [atPoint,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private theorem action (a : Fibre) (B : Mat) : dirac (spin a B) =
    (-3/2:ℂ) • spin a 0 + (-5/2:ℂ) • spin 0 B + (2*B.trace) • spin 0 1 := by
  apply ext
  intro x
  simp only [dirac,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.id_apply,principal,LinearMap.comp_apply,map_add,map_sub,map_smul,
    symbol,derivative,evaluate]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  fin_cases i <;> simp [Matrix.trace_fin_two,Matrix.one_apply,
    chart,axis_apply,axisTable,roundX,roundY,roundZ,clifford,spinA,spinB,spinC] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem traceless (B : Mat) : B.trace = 0 ↔ ∃! u, triplet u = B := by
  let inv (A : Mat) : Fin 3 → ℂ :=
    ![-Complex.I*A 0 0,(A 0 1 - A 1 0)/2,-Complex.I*(A 0 1 + A 1 0)/2]
  have left (u : Fin 3 → ℂ) : inv (triplet u) = u := by
    funext i
    fin_cases i <;> simp [inv,triplet,clifford,spinA,spinB,spinC] <;>
      ring_nf <;> simp [Complex.I_sq]
  constructor
  · intro h
    refine ⟨inv B,?_,fun u e => by rw [← e,left]⟩
    have d : B 1 1 = -B 0 0 := eq_neg_of_add_eq_zero_right (Matrix.trace_fin_two B ▸ h)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [inv,triplet,clifford,spinA,spinB,spinC,d] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  · rintro ⟨u,rfl,_⟩
    simp [Matrix.trace_fin_two,triplet,clifford,spinA,spinB,spinC]

private theorem origin : spin 0 0 = 0 := by
  apply ext
  intro x
  simp [evaluate]

private theorem constants (a : Fibre) : dirac (spin a 0) = (-3/2:ℂ) • spin a 0 := by
  rw [action,origin]
  simp only [Matrix.trace_zero, mul_zero]
  module

private theorem triples (B : Mat) (h : B.trace = 0) :
    dirac (spin 0 B) = (-5/2:ℂ) • spin 0 B := by
  rw [action,origin,h]
  module

private theorem singlet : dirac (spin 0 1) = (3/2:ℂ) • spin 0 1 := by
  rw [action,origin]
  norm_num [Matrix.trace_fin_two]
  module

private theorem orth (k : Mode) {f : Spinor} {w : ℝ} (h : dirac f = (w:ℂ) • f)
    (ne : omega k ≠ w) : inner ℂ (completedBasis k) (embed f) = 0 := by
  rw [completedBasis_apply]
  change inner ℂ (coreMode k) f = 0
  have t := dirac_symmetric (coreMode k) f
  rw [coreMode_frequency,h,inner_smul_left (𝕜:=ℂ) (E:=Spinor),inner_smul_right (𝕜:=ℂ) (E:=Spinor),Complex.conj_ofReal] at t
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr t))).resolve_left
    (sub_ne_zero.mpr (Complex.ofReal_injective.ne ne))

def reading (f : Spinor) :=
  completedWeylState (field (embed f) * star (field (embed f)))

/-- Parseval on the positive frequencies retains precisely the positive summand. -/
private theorem project (a : Fibre) (u v : Spinor)
    (low : dirac u = (-5/2:ℂ) • u) (high : dirac v = (3/2:ℂ) • v) :
    reading (spin a 0 + u + v) = inner ℂ v v := by
  have plus : dirac v = ((3/2:ℝ):ℂ) • v := by push_cast; exact high
  have neg3 : dirac (spin a 0) = ((-3/2:ℝ):ℂ) • spin a 0 := by push_cast; exact constants a
  have neg5 : dirac u = ((-5/2:ℝ):ℂ) • u := by push_cast; exact low
  rw [reading,Observables.SignedOccupation.completed_reading,← embed_inner,
    ← completedBasis.tsum_inner_mul_inner]
  refine tsum_congr fun k => ?_
  rw [HilbertBasis.repr_apply_apply]
  split
  · next pos =>
      rw [map_add,map_add,inner_add_right,inner_add_right,orth k neg3 (by linarith),
        orth k neg5 (by linarith),zero_add,zero_add]
      rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,inner_conj_symm,mul_comm]
  · next npos => rw [orth k plus (by linarith),mul_zero]

def mate (z : Fibre) : Fibre := ![-star (z 1),star (z 0)]

private theorem opposite (t : ℝ) (z : Fibre) :
    mate (Complex.exp (t * Complex.I) • z) = Complex.exp (-(t:ℂ) * Complex.I) • mate z := by
  funext i
  fin_cases i <;> simp [mate,← Complex.exp_conj,neg_mul]

private def barRow (B : Mat) (i : Fin 2) : P :=
  B i 0 • -(coord 2 + Complex.I • coord 3) + B i 1 • (coord 0 + Complex.I • coord 1)

def partner (B : Mat) : Spinor := FrameBoost.pair (barRow B 0) (barRow B 1)

private theorem companion (x : S) (B : Mat) :
    atPoint x (partner B) = B *ᵥ mate (chart x.val) := by
  rw [partner,at_pair]
  funext i
  fin_cases i <;> simp [barRow,value_X,mate,chart,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring

private theorem otherD (x : S) (B : Mat) (j : Fin 3) :
    atPoint x (deriv j (partner B)) = B *ᵥ mate (chart (axis j x.val)) := by
  let L := linearField (ambientCoeffs (axis j))
  have e : deriv j (partner B) = FrameBoost.pair (L (barRow B 0)) (L (barRow B 1)) := by
    apply unpack.injective
    simp [unpack_deriv,partner,FrameBoost.pair,axisD,roundGenerator_eval,L]
  have d (i : Fin 4) : valP (L (coord i)) x = ((axis j x.val) i : ℂ) := value_axis j i x
  rw [e,at_pair]
  funext i
  fin_cases i <;> simp [barRow,d,mate,chart,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring

private theorem partner_action (B : Mat) :
    dirac (partner B) = (-5/2:ℂ) • partner B + (2*B.trace) • partner 1 := by
    apply ext
    intro x
    simp only [dirac,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.id_apply,principal,LinearMap.comp_apply,map_add,map_sub,map_smul,
      symbol,otherD,companion]
    funext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    fin_cases i <;> simp [Matrix.trace_fin_two,Matrix.one_apply,mate,chart,axis_apply,axisTable,roundX,roundY,roundZ,clifford,
      spinA,spinB,spinC] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

def value (a : Fibre) (A C : Mat) (z : Fibre) := a + A *ᵥ z + C *ᵥ mate z

/-- Three readings for the visible modes, four for the traceless pair, five in general. -/
def Interpolation : Prop := ∀ (a b : Fibre) (A B C D : Mat),
  let same := fun z => value a A C z = value b B D z
  same ![1,0] → same ![-1,0] → same ![0,1] →
  (C = D ∨ same ![-Complex.I,0] ∧ (A.trace = B.trace ∧ C.trace = D.trace ∨ same ![0,-Complex.I])) →
  a = b ∧ A = B ∧ C = D

private theorem interpolate : Interpolation := by
  intro a b A B C D same p q r s
  simp [same,value,mate,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    funext_iff,Matrix.trace_fin_two,-Fin.forall_fin_two] at p q r s
  have h (i : Fin 2) : a i = b i := by linear_combination (p i + q i)/2
  have j (i : Fin 2) : A i 0 = B i 0 ∧ C i 1 = D i 1 := by
    rcases s with e | ⟨e,_⟩
    · subst D; exact ⟨by linear_combination p i - h i,rfl⟩
    have l : -A i 0 + C i 1 = -B i 0 + D i 1 := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      linear_combination e i - h i
    exact ⟨by linear_combination (p i - h i - l)/2,by linear_combination (p i - h i + l)/2⟩
  have c : C = D := by
    have col (i : Fin 2) : C i 0 = D i 0 := by
      rcases s with e | ⟨_,⟨t,u⟩ | e⟩
      · rw [e]
      · fin_cases i
        · change C 0 0 = D 0 0; linear_combination u - (j 1).2
        · change C 1 0 = D 1 0; linear_combination t - (j 0).1 - r 1 + h 1
      · apply mul_right_cancel₀ Complex.I_ne_zero
        linear_combination ((h i - e i) - Complex.I * (r i - h i))/2
    ext i k
    fin_cases k
    · exact col i
    · exact (j i).2
  refine ⟨funext h,?_,c⟩
  subst D
  ext i k
  fin_cases k
  · exact (j i).1
  · change A i 1 = B i 1; linear_combination r i - h i

private theorem independent (a b : Fibre) (A B C D : Mat)
    (h : spin a A + partner C = spin b B + partner D) : a = b ∧ A = B ∧ C = D := by
  have e (j : Fin 4) (c : ℝ) (u : ‖c‖ = 1) :
      let z := chart (EuclideanSpace.single j c)
      value a A C z = value b B D z := by
    let x : S := ⟨EuclideanSpace.single j c, mem_sphere_zero_iff_norm.mpr (by simpa using u)⟩
    simpa only [map_add,evaluate,companion,value,x] using congrArg (atPoint x) h
  refine interpolate a b A B C D ?_ ?_ ?_ (.inr ⟨?_,.inr ?_⟩)
  · simpa [chart,PiLp.single_apply] using e 0 1 (by simp)
  · simpa [chart,PiLp.single_apply] using e 0 (-1) (by simp)
  · simpa [chart,PiLp.single_apply] using e 2 1 (by simp)
  · simpa [chart,PiLp.single_apply] using e 1 1 (by simp)
  · simpa [chart,PiLp.single_apply] using e 3 1 (by simp)

private theorem unique (a b : Fibre) (A B : Mat) (h : spin a A = spin b B) :
    a = b ∧ A = B := by
  obtain ⟨u,v,_⟩ := independent a b A B 0 0 (by rw [h])
  exact ⟨u,v⟩

private theorem full (a : Fibre) (A B : Mat) :
    reading (spin a A + partner B) = 0 ↔ A.trace = 0 ∧ B.trace = 0 := by
  let L (M : Mat) := M - (M.trace/2) • (1:Mat)
  have t (M : Mat) : (L M).trace = 0 := by simp [L,Matrix.trace_fin_two]
  let u := spin 0 (L A) + partner (L B)
  let v := (A.trace/2) • spin 0 1 + (B.trace/2) • partner 1
  have e : spin a A + partner B = spin a 0 + u + v := by
    apply ext; intro x
    simp [u,v,evaluate,companion,L,Matrix.sub_mulVec,Matrix.smul_mulVec]
    abel
  have lo : dirac u = (-5/2:ℂ) • u := by
    unfold u
    rw [map_add,triples _ (t A),partner_action,t B]
    module
  have hi : dirac v = (3/2:ℂ) • v := by
    unfold v
    rw [map_add,map_smul,map_smul,singlet,partner_action]
    norm_num [Matrix.trace_fin_two]
    module
  rw [e,project a u v lo hi,inner_self_eq_zero (𝕜:=ℂ) (E:=Spinor)]
  constructor
  · intro h
    have z : spin 0 ((A.trace/2) • (1:Mat)) + partner ((B.trace/2) • (1:Mat)) =
        spin 0 0 + partner 0 := by
      apply ext; intro x
      simpa [v,evaluate,companion,Matrix.smul_mulVec] using congrArg (atPoint x) h
    obtain ⟨_,p,q⟩ := independent _ _ _ _ _ _ z
    simpa [Matrix.one_apply] using And.intro (congrFun (congrFun p 0) 0) (congrFun (congrFun q 0) 0)
  · rintro ⟨p,q⟩
    unfold v
    rw [p,q]
    module

private theorem vacuum (a : Fibre) (B : Mat) : reading (spin a B) = 0 ↔ B.trace = 0 := by
  have z : partner 0 = 0 := by apply ext; intro x; simp [companion]
  simpa only [z,add_zero,Matrix.trace_zero,and_true] using full a B 0

private theorem other (B : Mat) (h : B.trace = 0) :
    dirac (partner B) = (-5/2:ℂ) • partner B ∧ reading (partner B) = 0 := by
  refine ⟨?_,?_⟩
  · rw [partner_action,h]
    module
  · simpa only [origin,zero_add] using (full 0 0 B).mpr ⟨Matrix.trace_zero _ _,h⟩

/-- The traceless columns followed by the two constants, before common normalization. -/
def mode : Fin 5 → Spinor :=
  Fin.addCases (m:=3) (n:=2) (fun i => spin 0 (clifford i)) (fun j => spin ((1:Mat) j) 0)

private theorem columns (x : S) (j : Fin 5) :
    atPoint x (mode j) = ![clifford 0 *ᵥ chart x.val,clifford 1 *ᵥ chart x.val,
      clifford 2 *ᵥ chart x.val,(1:Mat) 0,(1:Mat) 1] j := by
  cases j using Fin.addCases (m:=3) (n:=2) with
  | left i => rw [mode,Fin.addCases_left,evaluate,zero_add]; fin_cases i <;> rfl
  | right i => rw [mode,Fin.addCases_right,evaluate,Matrix.zero_mulVec,add_zero]; fin_cases i <;> rfl

private theorem eigen (i : Fin 5) : dirac (mode i) =
    -( ![5/2,5/2,5/2,3/2,3/2] i : ℂ) • mode i ∧ reading (mode i) = 0 := by
  cases i using Fin.addCases (m:=3) (n:=2) with
  | left k =>
    have t : (clifford k).trace = 0 := by
      fin_cases k <;> simp [clifford,spinA,spinB,spinC,Matrix.trace_fin_two]
    rw [mode,Fin.addCases_left,triples _ t,vacuum]
    refine ⟨?_,t⟩
    rw [neg_div]
    fin_cases k <;> rfl
  | right k =>
    rw [mode,Fin.addCases_right,constants,vacuum]
    refine ⟨?_,Matrix.trace_zero _ _⟩
    rw [neg_div]
    fin_cases k <;> rfl

open MeasureTheory

private theorem common : inner ℂ (spin 0 1) (spin 0 1) = inner ℂ (ev 1) (ev 1) := by
  let f (p : P) (x : S) := valP p x * star (valP p x)
  have e (p : P) : inner ℂ (ev p) (ev p) = ∫ x, f p x ∂μ :=
    ContinuousMap.inner_toLp μ (valP p) (valP p)
  have g (p : P) : Integrable (f p) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold f
    fun_prop
  rw [spinor_inner,spin,FrameBoost.pair,unpack.apply_symm_apply]
  simp only [e]
  rw [← integral_add (g _) (g _)]
  apply integral_congr_ae
  filter_upwards with x
  simpa [f,row,Matrix.one_apply,value_X,chart,Fin.sum_univ_two] using unit x

private theorem basis_inner (i j : Fin 3) :
    inner ℂ (spin 0 (clifford i)) (spin 0 (clifford j)) =
      if i=j then inner ℂ (ev 1) (ev 1) else 0 := by
  have p (B : Mat) : spin 0 B = pauli B (spin 0 1) := by
    apply ext
    intro x
    simp [symbol,evaluate]
  have h (B : Mat) : inner ℂ (spin 0 1) (spin 0 B) = B.trace / 2 * inner ℂ (ev 1) (ev 1) := by
    have r := dirac_symmetric (spin 0 1) (spin 0 B)
    rw [singlet,action 0 B,origin] at r
    simp only [inner_smul_left (𝕜:=ℂ) (E:=Spinor),inner_smul_right (𝕜:=ℂ) (E:=Spinor),
      inner_add_right,inner_zero_right,common,map_div₀,map_ofNat] at r
    linear_combination r / 4
  have t : (clifford i * clifford j).trace = if i=j then -2 else 0 := by
    fin_cases i <;> fin_cases j <;>
      simp [clifford,spinA,spinB,spinC,Matrix.trace_fin_two] <;> ring
  rw [p (clifford i),p (clifford j),pauli_skew _ (clifford_skew i)]
  change -(inner ℂ _ ((pauli (clifford i) * pauli (clifford j)) (spin 0 1))) = _
  rw [← pauli_mul,← p,h,t]
  split <;> ring

private theorem gram (i j : Fin 5) :
    inner ℂ (mode i) (mode j) = if i=j then inner ℂ (ev 1) (ev 1) else 0 := by
  have cross (a : Fibre) (k : Fin 3) : inner ℂ (spin a 0) (spin 0 (clifford k)) = 0 := by
    have t : (clifford k).trace = 0 := by
      fin_cases k <;> simp [clifford,spinA,spinB,spinC,Matrix.trace_fin_two]
    have r := dirac_symmetric (spin a 0) (spin 0 (clifford k))
    rw [constants,triples _ t] at r
    simp only [inner_smul_left (𝕜:=ℂ) (E:=Spinor),inner_smul_right (𝕜:=ℂ) (E:=Spinor),
      map_div₀,map_neg,map_ofNat] at r
    linear_combination r
  have rev (a : Fibre) (k : Fin 3) : inner ℂ (spin 0 (clifford k)) (spin a 0) = 0 := by
    rw [← inner_conj_symm (𝕜:=ℂ) (E:=Spinor),cross,map_zero]
  have c (a b : Fin 2) : inner ℂ (spin ((1:Mat) a) 0) (spin ((1:Mat) b) 0) =
      if a=b then inner ℂ (ev 1) (ev 1) else 0 := by
    simp only [spinor_inner,spin,FrameBoost.pair,unpack.apply_symm_apply]
    fin_cases a <;> fin_cases b <;> simp [row,Matrix.one_apply]
  cases i using Fin.addCases (m:=3) (n:=2) <;> cases j using Fin.addCases (m:=3) (n:=2) <;>
    simp only [mode,Fin.addCases_left,Fin.addCases_right,basis_inner,c,cross,rev,
      Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd] <;>
    split_ifs <;> first | rfl | omega

/-- The second triplet has the same normalization as the first. -/
def eight : Fin 8 → Spinor := Fin.addCases (m:=5) (n:=3) mode (fun k => partner (clifford k))

private theorem mates :
    inner ℂ (partner 1) (partner 1) = inner ℂ (ev 1) (ev 1) ∧
    inner ℂ (spin 0 1) (partner 1) = 0 := by
  let f (p q : P) (x : S) := valP q x * star (valP p x)
  have e (p q : P) : inner ℂ (ev p) (ev q) = ∫ x, f p q x ∂μ :=
    ContinuousMap.inner_toLp μ (valP p) (valP q)
  have g (p q : P) : Integrable (f p q) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold f
    fun_prop
  simp only [spinor_inner,spin,partner,FrameBoost.pair,unpack.apply_symm_apply,e]
  rw [← integral_add (g _ _) (g _ _),← integral_add (g _ _) (g _ _)]
  constructor
  · apply integral_congr_ae
    filter_upwards with x
    have h := unit x
    simp [chart,Fin.sum_univ_two] at h
    simp [f,barRow,value_X]
    linear_combination h
  · apply integral_eq_zero_of_ae
    filter_upwards with x
    simp [f,row,barRow,value_X]
    ring

private theorem eightGram (i j : Fin 8) :
    inner ℂ (eight i) (eight j) = if i=j then inner ℂ (ev 1) (ev 1) else 0 := by
  have pa (B : Mat) : partner B = pauli B (partner 1) := by
    apply ext; intro x
    simp [symbol,companion]
  have hi : dirac (partner 1) = (3/2:ℂ) • partner 1 := by
    rw [partner_action]; norm_num [Matrix.trace_fin_two]; module
  have h (u : Spinor) (d : dirac u = (3/2:ℂ) • u) (B : Mat) :
      inner ℂ u (partner B) = B.trace/2 * inner ℂ u (partner 1) := by
    have r := dirac_symmetric u (partner B)
    rw [d,partner_action] at r
    simp only [inner_smul_left (𝕜:=ℂ) (E:=Spinor),inner_smul_right (𝕜:=ℂ) (E:=Spinor),
      inner_add_right,map_div₀,map_ofNat] at r
    linear_combination r / 4
  have tr (r s : Fin 3) : (clifford r * clifford s).trace = if r=s then -2 else 0 := by
    fin_cases r <;> fin_cases s <;> simp [clifford,spinA,spinB,spinC,Matrix.trace_fin_two] <;> ring
  have pair (r s : Fin 3) : inner ℂ (partner (clifford r)) (partner (clifford s)) =
      if r=s then inner ℂ (ev 1) (ev 1) else 0 := by
    rw [pa (clifford r),pa (clifford s),pauli_skew _ (clifford_skew r)]
    change -(inner ℂ _ ((pauli (clifford r) * pauli (clifford s)) (partner 1))) = _
    rw [← pauli_mul,← pa,h _ hi,tr,mates.1]
    split <;> ring
  have cross (r : Fin 5) (s : Fin 3) : inner ℂ (mode r) (partner (clifford s)) = 0 := by
    cases r using Fin.addCases (m:=3) (n:=2) with
    | left k =>
      have p : spin 0 (clifford k) = pauli (clifford k) (spin 0 1) := by
        apply ext; intro x; simp [symbol,evaluate]
      rw [mode,Fin.addCases_left,p,pa (clifford s),pauli_skew _ (clifford_skew k)]
      change -(inner ℂ _ ((pauli (clifford k) * pauli (clifford s)) (partner 1))) = _
      rw [← pauli_mul,← pa,h _ singlet,mates.2,mul_zero,neg_zero]
    | right k =>
      have t : (clifford s).trace = 0 := by
        fin_cases s <;> simp [clifford,spinA,spinB,spinC,Matrix.trace_fin_two]
      rw [mode,Fin.addCases_right]
      have r := dirac_symmetric (spin ((1:Mat) k) 0) (partner (clifford s))
      rw [constants,(other _ t).1] at r
      simp only [inner_smul_left (𝕜:=ℂ) (E:=Spinor),inner_smul_right (𝕜:=ℂ) (E:=Spinor),
        map_div₀,map_neg,map_ofNat] at r
      linear_combination r
  have rev (r : Fin 5) (s : Fin 3) : inner ℂ (partner (clifford s)) (mode r) = 0 := by
    rw [← inner_conj_symm (𝕜:=ℂ) (E:=Spinor),cross,map_zero]
  cases i using Fin.addCases (m:=5) (n:=3) <;> cases j using Fin.addCases (m:=5) (n:=3) <;>
    simp only [eight,Fin.addCases_left,Fin.addCases_right,gram,pair,cross,rev,
      Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd] <;>
    split_ifs <;> first | rfl | omega

def allModes (i : Fin 8) := field (embed ((‖ev 1‖:ℂ)⁻¹ • eight i))

private theorem exchange8 (i j : Fin 8) :
    allModes i * allModes j + allModes j * allModes i = 0 ∧
    allModes i * star (allModes j) + star (allModes j) * allModes i =
      if i=j then 1 else 0 := by
  have ne : ev 1 ≠ 0 := by
    intro h
    rw [← map_zero ev] at h
    have e := (read_ev (⟨EuclideanSpace.single (0:Fin 4) 1,mem_sphere_zero_iff_norm.mpr (by simp)⟩ : S) 1)
    rw [h,read_ev,map_one,map_zero] at e
    exact zero_ne_one (α:=ℂ) e
  have nz : (‖ev 1‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ne)
  refine ⟨Observables.SmearedCAR.ordinary _ _,?_⟩
  rw [allModes,allModes,Observables.SmearedCAR.mixed,embed_inner,inner_smul_left (𝕜:=ℂ) (E:=Spinor),
    inner_smul_right (𝕜:=ℂ) (E:=Spinor),eightGram,inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (E:=Scalar),
    map_inv₀,Complex.conj_ofReal]
  by_cases e : i=j
  · subst j
    simp only [ite_true]
    change ((‖ev 1‖:ℂ)⁻¹*((‖ev 1‖:ℂ)⁻¹*(‖ev 1‖:ℂ)^2)) • (1:FieldAlgebra) = 1
    rw [show (‖ev 1‖:ℂ)⁻¹*((‖ev 1‖:ℂ)⁻¹*(‖ev 1‖:ℂ)^2) = 1 by field_simp,one_smul]
  · simp [e,Ne.symm e]

def lower (i : Fin 8) := star (allModes i)

private theorem fermions : FieldTheory.Vacuum.FermionExchange lower := by
  rintro ⟨b,i⟩ ⟨d,j⟩
  cases b <;> cases d <;> simp [FieldTheory.Vacuum.letter,lower]
  · simpa [star_mul,add_comm] using congrArg star (exchange8 i j).1
  · simpa [add_comm,eq_comm] using (exchange8 j i).2
  · exact (exchange8 i j).2
  · exact (exchange8 i j).1

def normalized (i : Fin 5) := field (embed ((‖ev 1‖:ℂ)⁻¹ • mode i))

private theorem car (i j : Fin 5) :
    normalized i * normalized j + normalized j * normalized i = 0 ∧
    normalized i * star (normalized j) + star (normalized j) * normalized i =
      if i=j then 1 else 0 := by
  simpa only [allModes,eight,normalized,Fin.addCases_left,Fin.ext_iff,Fin.val_castAdd] using exchange8 (i.castAdd 3) (j.castAdd 3)

private theorem span (f : Spinor) :
    (∃ a B, f = spin a B ∧ reading f = 0) ↔
    ∃! c : Fin 5 → ℂ, f = ∑ i, c i • mode i := by
  let T (c : Fin 5 → ℂ) := ![c 0,c 1,c 2]
  let W (c : Fin 5 → ℂ) := ![c 3,c 4]
  have combo (c : Fin 5 → ℂ) : (∑ i, c i • mode i) = spin (W c) (triplet (T c)) := by
    apply ext; intro x
    rw [map_sum,evaluate]
    simp only [map_smul,columns,triplet,Matrix.add_mulVec,Matrix.smul_mulVec,Fin.sum_univ_succ]
    funext i
    fin_cases i <;> simp [W,T] <;> ring
  constructor
  · rintro ⟨a,B,rfl,r⟩
    obtain ⟨u,rfl,one⟩ := (traceless B).mp ((vacuum a B).mp r)
    refine ⟨![u 0,u 1,u 2,a 0,a 1],?_,?_⟩
    · simp only [combo]
      congr 2 <;> funext i <;> fin_cases i <;> rfl
    · intro c e
      rw [combo] at e
      obtain ⟨p,q⟩ := unique _ _ _ _ e.symm
      have t := one _ q
      funext i
      fin_cases i <;> first
        | exact congrFun t 0 | exact congrFun t 1 | exact congrFun t 2
        | exact congrFun p 0 | exact congrFun p 1
  · rintro ⟨c,rfl,_⟩
    rw [combo]
    refine ⟨_,_,rfl,(vacuum _ _).mpr ?_⟩
    simp [Matrix.trace_fin_two,triplet,clifford,spinA,spinB,spinC]

section
open Matrix
set_option maxHeartbeats 1800000
abbrev Trio := Fin 3 → ℂ
abbrev Six := Fin 6 → ℂ
private def sparse (x y z w : Trio) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![x 0,y 0,z 0,w 0,0,0; x 1,y 1,z 1,w 1,0,0; x 2,y 2,z 2,w 2,0,0;
     0,0,-y 0,-x 0,z 0,w 0; 0,0,-y 1,-x 1,z 1,w 1; 0,0,-y 2,-x 2,z 2,w 2]
private def products (x y z w : Trio) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of (fun i j => x i*z j+z i*x j-y i*w j-w i*y j)

private theorem formula (x y z w : Trio) :
    2 * (sparse x y z w).det = (products x y z w).det := by
  norm_num [sparse,products,det_succ_column_zero (n:=5),det_succ_column_zero (n:=4),
    det_succ_row_zero (n:=3),det_fin_three, Fin.sum_univ_succ,submatrix_apply,Fin.succAbove]
  ring
open Complex (I)
open FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.ConcreteWeyl
private def coef : Matrix (Fin 6) (Fin 6) ℂ :=
  !![0,0,0,1,0,I;0,0,1,0,I,0;I,0,0,0,0,0;0,I,0,0,0,0;0,0,-1,0,I,0;0,0,0,-1,0,I]

private theorem coef_det : coef.det = -4 := by
  norm_num [coef,det_succ_column_zero (n:=5),det_succ_column_zero (n:=4),
    det_succ_row_zero (n:=3),det_fin_three,Fin.sum_univ_succ,submatrix_apply,Fin.succAbove]
  ring_nf
  norm_num [Complex.I_sq,show Complex.I^4=1 by rw [show 4=2*2 by decide,pow_mul,Complex.I_sq]; norm_num]

def design (v : Fin 3 → Fibre) :=
  sparse (fun i => star (v i 0)) (fun i => v i 1) (fun i => v i 0)
    (fun i => -star (v i 1)) * coef

abbrev RealFour := Fin 4 → ℝ

private theorem design_det (d : Fin 3 → RealFour) :
    let D : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of (fun i j => d j i)
    (design (chart ∘ d)).det = -16 * ((Dᵀ * D).det : ℂ) := by
  intro D
  let v := chart ∘ d
  let G := (Dᵀ * D).map Complex.ofReal
  have e : products (fun i => star (v i 0)) (fun i => v i 1) (fun i => v i 0)
      (fun i => -star (v i 1)) = (2:ℂ) • G := by
    ext i j
    norm_num [products,v,chart,G,D,Matrix.mul_apply,Fin.sum_univ_succ]
    linear_combination -2 * ((d i 1:ℂ)*d j 1 + (d i 3:ℂ)*d j 3) * Complex.I_sq
  have h := formula (fun i => star (v i 0)) (fun i => v i 1) (fun i => v i 0)
      (fun i => -star (v i 1))
  rw [e,Matrix.det_smul,Fintype.card_fin,show G.det = ((Dᵀ*D).det:ℂ) from
    (Complex.ofRealHom.map_det _).symm] at h
  rw [design,Matrix.det_mul,coef_det]
  unfold v at h
  linear_combination -2*h

def first (u : Six) : Mat := triplet ![u 0,u 2,u 4]
def second (u : Six) : Mat := triplet ![u 1,u 3,u 5]
def pack (v : Fin 3 → Fibre) : Six := ![v 0 0,v 1 0,v 2 0,v 0 1,v 1 1,v 2 1]

private theorem design_apply (v : Fin 3 → Fibre) (u : Six) :
    design v *ᵥ u = pack (fun i => value 0 (first u) (second u) (v i)) := by
  rw [design,← Matrix.mulVec_mulVec]
  funext i
  fin_cases i <;>
    simp [pack,first,second,value,triplet,clifford,spinA,spinB,spinC,mate,coef,sparse,
      Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
/-- Evaluation at a base point and its n translates. -/
def samples {α : Type} {n : ℕ} (A C : α → Mat) (x : Fibre) (v : Fin n → Fibre)
    (p : Fibre × α) :=
  (value p.1 (A p.2) (C p.2) x,fun i => value p.1 (A p.2) (C p.2) (x + v i))

private theorem difference {α : Type} {n : ℕ} (A C : α → Mat) (x : Fibre) (v : Fin n → Fibre) :
    Function.Injective (samples A C x v) ↔ Function.Injective
      (fun u i => value 0 (A u) (C u) (v i)) := by
  have add (a : Fibre) (u : α) (i) :
      value a (A u) (C u) (x + v i) =
        value a (A u) (C u) x + value 0 (A u) (C u) (v i) := by
    have m : mate (x+v i) = mate x + mate (v i) := by
      funext j
      fin_cases j <;> simp [mate]
      abel
    rw [value,m,Matrix.mulVec_add,Matrix.mulVec_add,value,value]
    abel
  constructor
  · intro h u w e
    let b (u) := -(A u *ᵥ x) - C u *ᵥ mate x
    have z (u) : value (b u) (A u) (C u) x = 0 := by unfold b value; abel
    have f : samples A C x v (b u,u) = samples A C x v (b w,w) := by
      simp only [samples,add,z,zero_add]
      exact congrArg (Prod.mk (0:Fibre)) e
    exact congrArg Prod.snd (h f)
  · rintro h ⟨a,u⟩ ⟨b,w⟩ e
    obtain ⟨p,q⟩ := Prod.mk.inj e
    have f (i) := congrFun q i
    simp only [add,p,add_right_inj] at f
    obtain rfl := h (funext f)
    simp [value] at p
    rw [p]

abbrev Traceless := {A : Mat // A.trace = 0}

private theorem visible (x : Fibre) (v : Fin 2 → Fibre) :
    Function.Injective (samples (fun A : Traceless => A.val) (fun _ => 0) x v) ↔
      LinearIndependent ℂ v := by
  let M : Mat := Matrix.of (fun i j => v i j)
  change _ ↔ LinearIndependent ℂ M.row
  rw [difference,Matrix.linearIndependent_rows_iff_isUnit]
  simp only [value,Matrix.zero_mulVec,zero_add,add_zero]
  constructor
  · intro h
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    intro e
    obtain ⟨w,ne,k⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
    let a : Fibre := ![-w 1,w 0]
    let B : Mat := Matrix.of (fun i j => a i * w j)
    have t : B.trace = 0 := by simp [B,a,Matrix.trace_fin_two,mul_comm]
    have eq : (⟨B,t⟩ : Traceless) = ⟨0,Matrix.trace_zero _ _⟩ := by
      apply h
      funext i j
      have l : v i ⬝ᵥ w = 0 := congrFun k i
      change (B *ᵥ v i) j = ((0:Mat) *ᵥ v i) j
      rw [Matrix.zero_mulVec,Matrix.mulVec,show B j = a j • w by rfl,smul_dotProduct,
        dotProduct_comm w,l,smul_zero]
      rfl
    have zero : B = 0 := congrArg Subtype.val eq
    apply ne
    funext i
    have q (j k) := congrFun (congrFun zero j) k
    fin_cases i
    · exact sq_eq_zero_iff.mp (by simpa [B,a,sq] using q 1 0)
    · exact sq_eq_zero_iff.mp (by simpa [B,a,sq] using q 0 1)
  · intro h A C eq
    apply Subtype.ext
    ext i j
    apply congrFun _ j
    apply Matrix.mulVec_injective_iff_isUnit.mpr h
    funext k
    exact (dotProduct_comm (v k) (A.val i)).trans
      ((congrFun (congrFun eq k) i).trans (dotProduct_comm (C.val i) (v k)))

private theorem gram_test (d : Fin 3 → RealFour) :
    let D : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of (fun i j => d j i)
    (Dᵀ*D).det ≠ 0 ↔ LinearIndependent ℝ d := by
  intro D
  change _ ↔ LinearIndependent ℝ D.col
  rw [← Matrix.mulVec_injective_iff,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  have e : Dᴴ = Dᵀ := by ext; simp
  simp only [← Matrix.coe_mulVecLin,← LinearMap.ker_eq_bot,Matrix.ker_mulVecLin_eq_bot_iff,
    ← e]
  simp only [Matrix.mulVecLin_apply, Matrix.conjTranspose_mul_self_mulVec_eq_zero]
private theorem pack_injective : Function.Injective pack := by
  intro a b h
  funext i j
  fin_cases j
  · fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
    · exact congrFun h 2
  · fin_cases i
    · exact congrFun h 3
    · exact congrFun h 4
    · exact congrFun h 5


/-- Three visible samples depend on complex rank. Four samples on the
two triplets depend on real rank. The triplet coordinates alternate. -/
def Sampling : Prop :=
  (∀ x (v : Fin 2 → Fibre),
    Function.Injective (samples (fun A : Traceless => A.val) (fun _ => 0) x v) ↔
      LinearIndependent ℂ v) ∧
  (∀ v u, design v *ᵥ u = pack (fun i => value 0 (first u) (second u) (v i))) ∧
  ∀ d : Fin 3 → RealFour,
    let D : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of (fun i j => d j i)
    (design (chart ∘ d)).det = -16 * ((Dᵀ * D).det : ℂ) ∧
    ∀ x, Function.Injective (samples first second x (chart ∘ d)) ↔ LinearIndependent ℝ d

private theorem sampling : Sampling := by
  refine ⟨visible,design_apply,fun d => ⟨design_det d,?_⟩⟩
  intro x
  rw [difference]
  have k : Function.Injective (design (chart ∘ d)).mulVec ↔ LinearIndependent ℝ d := by
    have g := gram_test d
    dsimp only at g
    rw [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,
      design_det,← g]
    norm_num
  rw [← k]
  exact ⟨fun h u v e => h (pack_injective (by simpa only [design_apply] using e)),
    fun h u v e => h (by rw [design_apply,design_apply]; exact congrArg pack e)⟩

/-- The value and three real directional derivatives of the negative affine modes. -/
def jet (x : Fibre) (v : Fin 3 → Fibre) (p : Fibre × Six) :=
  let f := value p.1 (first p.2) (second p.2)
  (f x, fun i => deriv (fun t : ℝ => f (x + t • v i)) 0)

def Jets : Prop :=
  (∀ a A C x v, HasDerivAt (fun t : ℝ => value a A C (x + t • v)) (value 0 A C v) 0) ∧
  ∀ d : Fin 3 → RealFour,
    let D : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of (fun i j => d j i)
    Dᵀ * D = 1 → (design (chart ∘ d)).det = -16 ∧
      ∀ x, Function.Bijective (jet x (chart ∘ d))

private theorem jets : Jets := by
  have rate (a : Fibre) (A C : Mat) (x v : Fibre) :
      HasDerivAt (fun t : ℝ => value a A C (x + t • v)) (value 0 A C v) 0 := by
    have e (t : ℝ) : value a A C (x + t • v) = value a A C x + t • value 0 A C v := by
      have m : mate (x + t • v) = mate x + t • mate v := by
        funext i
        fin_cases i <;> simp [mate,Complex.real_smul]
        abel
      rw [value,m,Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
        value,value,zero_add,smul_add]
      abel
    simp_rw [e]
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const
      (value 0 A C v)).const_add (value a A C x))
  refine ⟨rate,?_⟩
  intro d D h
  have det : (design (chart ∘ d)).det = -16 := by rw [design_det,h,Matrix.det_one]; simp
  have unit : IsUnit (design (chart ∘ d)) := by
    rw [Matrix.isUnit_iff_isUnit_det,det]
    norm_num
  refine ⟨det,?_⟩
  intro x
  have dir (p : Fibre × Six) :
      pack (jet x (chart ∘ d) p).2 = design (chart ∘ d) *ᵥ p.2 := by
    simp only [jet, (rate _ _ _ _ _).deriv,design_apply]
  constructor
  · rintro ⟨a,u⟩ ⟨b,w⟩ e
    have r := congrArg Prod.fst e
    have eq := congrArg (fun q => pack q.2) e
    change pack (jet _ _ _).2 = pack (jet _ _ _).2 at eq
    rw [dir,dir] at eq
    obtain rfl : u = w := Matrix.mulVec_injective_iff_isUnit.mpr unit eq
    simp [jet,value] at r
    rw [r]
  · rintro ⟨b,f⟩
    obtain ⟨u,e⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr unit (pack f)
    refine ⟨(b - second u *ᵥ mate x - first u *ᵥ x,u),Prod.ext ?_ ?_⟩
    · simp [jet,value]
    · apply pack_injective
      rw [dir]
      exact e
end

/-- All negative affine spinors, compared with any larger or smaller segment. -/
def negativeAffine : Set Spinor :=
  { f | (∃ a A B, f = spin a A + partner B) ∧ reading f = 0 }

def frameJet (x : S) (f : Spinor) :=
  (atPoint x f,fun i => atPoint x (deriv i f))

def Segments : Prop := ∀ (x : S) (E : Set Spinor),
  E ⊆ negativeAffine ∨ negativeAffine ⊆ E →
  (Set.BijOn (frameJet x) E Set.univ ↔ E = negativeAffine)

private theorem segments : Segments := by
  intro x E nested
  let b (p : Fibre × Six) := spin p.1 (first p.2) + partner (second p.2)
  have range : negativeAffine = Set.range b := by
    ext f
    constructor
    · rintro ⟨⟨a,A,B,rfl⟩,h⟩
      obtain ⟨ta,tb⟩ := (full a A B).mp h
      obtain ⟨u,rfl,_⟩ := (traceless A).mp ta
      obtain ⟨v,rfl,_⟩ := (traceless B).mp tb
      refine ⟨(a,![u 0,v 0,u 1,v 1,u 2,v 2]),?_⟩
      simp [b,first,second,triplet]
    · rintro ⟨⟨a,w⟩,rfl⟩
      refine ⟨⟨a,first w,second w,rfl⟩,(full _ _ _).mpr ?_⟩
      simp [first,second,triplet,Matrix.trace_fin_two,clifford,spinA,spinB,spinC]
  let d : Fin 3 → RealFour := fun i j => axis i x.val j
  let D : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of (fun i j => d j i)
  have orth : Dᵀ * D = 1 := by
    have h := sphere_coord x
    simp [dot,Fin.sum_univ_succ] at h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D,d,Matrix.mul_apply,Fin.sum_univ_succ,axis_apply,axisTable,roundX,roundY,roundZ]
        <;> first | ring1 | linear_combination h
  have h : Function.Bijective (frameJet x ∘ b) := by
    have eq : frameJet x ∘ b = jet (chart x.val) (chart ∘ d) := by
      funext p
      simp only [Function.comp_apply,b,frameJet,map_add,evaluate,companion,derivative,otherD,
        jet,(jets.1 _ _ _ _ _).deriv,d]
      simp only [value,zero_add]
    rw [eq]
    exact (jets.2 d orth).2 _
  have ref : Set.BijOn (frameJet x) negativeAffine Set.univ := by
    rw [range,← Set.image_univ,← Set.bijOn_comp_iff (Function.Injective.of_comp h.1).injOn,
      Set.bijOn_univ]
    exact h
  refine ⟨fun r => ?_,fun e => e.symm ▸ ref⟩
  have eq := r.image_eq.trans ref.image_eq.symm
  exact nested.elim (fun s => (ref.injOn.image_eq_image_iff s (Set.Subset.refl _)).mp eq)
    (fun s => (r.injOn.image_eq_image_iff (Set.Subset.refl _) s).mp eq)

private theorem piece_one (f : Spinor) :
    f ∈ piece 1 ↔ ∃ a A B, f = spin a A + partner B := by
  let U := MvPolynomial.restrictTotalDegree (Fin 4) ℂ 1
  have rep (p : P) (hp : p ∈ U) :
      p = p.coeff 0 • (1:P) + ∑ i, p.coeff (.single i 1) • coord i := by
    apply MvPolynomial.ext
    intro d
    by_cases z : d = 0
    · subst d
      simp [coord,MvPolynomial.coeff_X]
    by_cases s : ∃ i, d = .single i 1
    · obtain ⟨i,rfl⟩ := s
      simp [MvPolynomial.coeff_one,
        coord,MvPolynomial.coeff_X,Finsupp.single_eq_single_iff,Ne.symm z]
    have e : p.coeff d = 0 := by
      by_contra ne
      have le : d.sum (fun _ n => n) ≤ 1 := hp (MvPolynomial.mem_support_iff.mpr ne)
      have h := mt (Finsupp.sum_eq_one_iff d).mp s
      have q : d.sum (fun _ n => n) = 0 := by omega
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => Nat.zero_le _)] at q
      exact z (Finsupp.ext fun i => q i (Finset.mem_univ _))
    push Not at s
    simp [e,MvPolynomial.coeff_one,
      coord,MvPolynomial.coeff_X,Ne.symm z,fun i => Ne.symm (s i)]
  constructor
  · intro hf
    obtain ⟨hp,hq⟩ := (mem_piece _ _).mp hf
    obtain ⟨p,hp,ep⟩ := hp
    obtain ⟨q,hq,eq⟩ := hq
    have pair : f = FrameBoost.pair p q := by
      apply unpack.injective
      rw [FrameBoost.pair,unpack.apply_symm_apply]
      exact Prod.ext (Subtype.ext ep.symm) (Subtype.ext eq.symm)
    let u (i : Fin 2) (j : Fin 4) := (![p,q] i).coeff (.single j 1)
    let A : Mat := Matrix.of (fun i j => ![(u i 0 + Complex.I*u i 1)/2,
      (u i 2 + Complex.I*u i 3)/2] j)
    let B : Mat := Matrix.of (fun i j => ![(-u i 2 + Complex.I*u i 3)/2,
      (u i 0 - Complex.I*u i 1)/2] j)
    refine ⟨![p.coeff 0,q.coeff 0],A,B,?_⟩
    apply ext
    intro x
    rw [pair,at_pair,map_add,evaluate,companion]
    conv_lhs => rw [rep p hp,rep q hq]
    unfold Matrix.mulVec dotProduct
    funext i
    simp only [Pi.add_apply]
    fin_cases i <;>
      simp [A,B,u,Fin.sum_univ_succ,chart,mate,value_X] <;>
        ring_nf <;> simp [Complex.I_sq]
  · rintro ⟨a,A,B,rfl⟩
    have c (i) : coord i ∈ U := by
      rw [MvPolynomial.mem_restrictTotalDegree]
      simp [coord]
    have one : (1 : P) ∈ U := by rw [MvPolynomial.mem_restrictTotalDegree]; simp
    have r (i) : row a A i + barRow B i ∈ U :=
      U.add_mem (U.add_mem (U.smul_mem _ one) (U.add_mem
        (U.smul_mem _ (U.sub_mem (c 0) (U.smul_mem _ (c 1))))
        (U.smul_mem _ (U.sub_mem (c 2) (U.smul_mem _ (c 3))))))
        (U.add_mem (U.smul_mem _ (U.neg_mem (U.add_mem (c 2) (U.smul_mem _ (c 3)))))
          (U.smul_mem _ (U.add_mem (c 0) (U.smul_mem _ (c 1)))))
    simp only [mem_piece,spin,partner,FrameBoost.pair,map_add,unpack.apply_symm_apply,
      Prod.fst_add,Prod.snd_add]
    rw [← map_add,← map_add]
    exact ⟨⟨_,r 0,rfl⟩,⟨_,r 1,rfl⟩⟩

/-- Initial segments of the negative modes in the polynomial filtration. -/
def segment (n : ℕ) : Set Spinor := { f | f ∈ piece n ∧ reading f = 0 }

def Cutoff : Prop := segment 1 = negativeAffine ∧ StrictMono segment ∧
  ∀ (x : S) (n : ℕ), Set.BijOn (frameJet x) (segment n) Set.univ ↔ n = 1

private theorem cutoff : Cutoff := by
  have e : segment 1 = negativeAffine := by
    ext f
    simp only [segment,negativeAffine,Set.mem_ofPred_eq,piece_one]
  have mono : Monotone segment := fun _ _ h _ hf => ⟨piece_mono h hf.1,hf.2⟩
  have strict : StrictMono segment := by
    apply strictMono_nat_of_lt_succ
    intro n
    refine lt_of_le_not_ge (mono (Nat.le_succ n)) ?_
    obtain ⟨k,hk⟩ := Frequency.attained (n+1)
    have idx : k.1 = n+1 := by
      rcases Frequency.roots k with w | w
      · exact_mod_cast (show (k.1:ℝ) = ((n+1:ℕ):ℝ) by linarith)
      · linarith
    have layer := Frequency.inLayer k
    rw [idx] at layer
    have zero : reading (coreMode k) = 0 := by
      rw [reading,Observables.SignedOccupation.completed_reading]
      refine (tsum_congr (g:=fun _ : Mode => (0:ℂ)) (fun i => ?_)).trans (by simp)
      rw [HilbertBasis.repr_apply_apply]
      split
      · rw [orth i (coreMode_frequency k) (by linarith)]
        simp
      · rfl
    intro sub
    have old := (sub (show coreMode k ∈ segment (n+1) from ⟨layer.1,zero⟩)).1
    apply orthonormal_coreMode.ne_zero k
    exact inner_self_eq_zero.mp (((piece n).mem_orthogonal _).mp layer.2 _ old)
  refine ⟨e,strict,?_⟩
  intro x n
  rw [← strict.injective.eq_iff,e]
  apply segments
  rw [← e]
  exact (le_total n 1).imp (fun h => mono h) (fun h => mono h)

structure Facts : Prop where
  interpolation : Interpolation
  sampling : Sampling
  jets : Jets
  segments : Segments
  cutoff : Cutoff
  full : ∀ a A B, reading (spin a A + partner B) = 0 ↔ A.trace = 0 ∧ B.trace = 0
  companion : ∀ x B, atPoint x (partner B) = B *ᵥ mate (chart x.val)
  opposite : ∀ (t : ℝ) (z : Fibre),
    mate (Complex.exp (t * Complex.I) • z) = Complex.exp (-(t:ℂ) * Complex.I) • mate z
  other : ∀ B : Mat, B.trace = 0 →
    dirac (partner B) = (-5/2:ℂ) • partner B ∧ reading (partner B) = 0
  independent : ∀ a b A B C D, spin a A + partner C = spin b B + partner D →
    a = b ∧ A = B ∧ C = D
  span : ∀ f, (∃ a B, f = spin a B ∧ reading f = 0) ↔
    ∃! c : Fin 5 → ℂ, f = ∑ i, c i • mode i
  columns : ∀ x j, atPoint x (mode j) = ![clifford 0 *ᵥ chart x.val,clifford 1 *ᵥ chart x.val,
    clifford 2 *ᵥ chart x.val,(1:Mat) 0,(1:Mat) 1] j
  eigen : ∀ i, dirac (mode i) = -(![5/2,5/2,5/2,3/2,3/2] i : ℂ) • mode i ∧
    reading (mode i) = 0
  eightGram : ∀ i j, inner ℂ (eight i) (eight j) = if i=j then inner ℂ (ev 1) (ev 1) else 0
  fermions : FieldTheory.Vacuum.FermionExchange lower
  gram : ∀ i j, inner ℂ (mode i) (mode j) = if i=j then inner ℂ (ev 1) (ev 1) else 0
  car : ∀ i j, normalized i * normalized j + normalized j * normalized i = 0 ∧
    normalized i * star (normalized j) + star (normalized j) * normalized i =
      if i=j then 1 else 0
  unit : ∀ x : S, ∑ j, chart x.val j * star (chart x.val j) = (1:ℂ)
  evaluate : ∀ x a B, atPoint x (spin a B) = a + B *ᵥ chart x.val
  unique : ∀ a b A B, spin a A = spin b B → a = b ∧ A = B
  action : ∀ a B, dirac (spin a B) =
    (-3/2:ℂ) • spin a 0 + (-5/2:ℂ) • spin 0 B + (2*B.trace) • spin 0 1
  constants : ∀ a, dirac (spin a 0) = (-3/2:ℂ) • spin a 0
  triples : ∀ B : Mat, B.trace = 0 → dirac (spin 0 B) = (-5/2:ℂ) • spin 0 B
  singlet : dirac (spin 0 1) = (3/2:ℂ) • spin 0 1
  vacuum : ∀ a B, reading (spin a B) = 0 ↔ B.trace = 0
  traceless : ∀ B : Mat, B.trace = 0 ↔ ∃! u, triplet u = B

private theorem facts : Facts :=
  ⟨interpolate,sampling,jets,segments,cutoff,full,companion,opposite,other,independent,
    span,columns,eigen,eightGram,fermions,gram,car,unit,evaluate,unique,action,constants,triples,singlet,vacuum,traceless⟩

end
end Physics.Affine

/-! ## Order-three charges on quadratic operators and even words -/
namespace Physics.Family
noncomputable section
set_option maxHeartbeats 1000000

/-- Orient the r moving letters alike. A charged word has holes S on
that block with doubled weight 2|S|−r congruent to 2 modulo three.
One of the m fixed letters stores the parity of the remaining bits. -/
abbrev Holes (r : ℕ) := {S : Finset (Fin r) // (2 * (S.card : ℤ) - r) % 3 = 2}
abbrev Words (r m : ℕ) := Holes r × (Fin (m-1) → Bool)
/-- Two signs for each moving/fixed pair, and one sign per moving pair. -/
abbrev Operators (r m : ℕ) := Fin (2*r*m) ⊕ Fin (r.choose 2)
abbrev Vertex (r m : ℕ) := Operators r m ⊕ Words r m

def weight {r m : ℕ} : Vertex r m → ℤ
  | .inl (.inl _) => 2
  | .inl (.inr _) => -4
  | .inr w => 2 * (w.1.1.card : ℤ) - r

/-- A quadratic operation can change at most two positions in the moving block. -/
def step {r : ℕ} (a b : Holes r) : Prop :=
  (a.1 \ b.1).card + (b.1 \ a.1).card ≤ 2

structure Comparison (r m : ℕ) (T : Vertex r m → Vertex r m → Vertex r m → ℂ) : Prop where
  connected : ∀ a b : Holes r, Relation.ReflTransGen step a b
  operators : ∃ i j k, T (.inl i) (.inl j) (.inl k) ≠ 0
  conserved : ∀ i j k, T i j k ≠ 0 → weight i + weight j + weight k = 0
  cyclic : ∀ i j k, T i j k = T j k i
  score : ∃ c : ℝ, 0 < c ∧ ∀ i, ∑ j, ∑ k, ‖T i j k‖ ^ 2 = c

variable {r m : ℕ} {T : Vertex r m → Vertex r m → Vertex r m → ℂ}

private theorem moment (h : Comparison r m T) : ∑ i : Vertex r m, weight i = 0 := by
  obtain ⟨c,hc,t⟩ := h.score
  -- Sum the weight conservation law against squared amplitudes.
  let w (i : Vertex r m) : ℝ := weight i
  have rot (f : Vertex r m → Vertex r m → Vertex r m → ℝ) :
      ∑ i, ∑ j, ∑ k, f i j k * ‖T i j k‖ ^ 2 =
      ∑ i, ∑ j, ∑ k, f k i j * ‖T i j k‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [h.cyclic k i j]
  have a : (∑ i, ∑ j, ∑ k, w i * ‖T i j k‖ ^ 2) = (∑ i, w i) * c := by
    simp_rw [← Finset.mul_sum,t,Finset.sum_mul]
  have p (i j k : Vertex r m) : (w i + w j + w k) * ‖T i j k‖ ^ 2 = 0 := by
    by_cases e : T i j k = 0
    · simp [e]
    exact mul_eq_zero_of_left (by unfold w; exact_mod_cast h.conserved i j k e) _
  have z : ∑ i, ∑ j, ∑ k, (w i + w j + w k) * ‖T i j k‖ ^ 2 = 0 := by simp [p]
  simp only [add_mul, Finset.sum_add_distrib] at z
  have e : (∑ i, w i) * c = 0 := by
    linarith only [a,rot (fun i _ _ => w i),rot (fun _ _ k => w k),z]
  have u := (mul_eq_zero.mp e).resolve_right hc.ne'
  unfold w at u
  exact_mod_cast u

private theorem range (h : Comparison r m T) : 0 < m ∧ (r = 2 ∨ r = 3) := by
  obtain ⟨i,j,k,v⟩ := h.operators
  have s := h.conserved _ _ _ v
  have d (x : Operators r m) :
      (0 < m ∧ weight (r := r) (m := m) (.inl x) = 2) ∨
      (2 ≤ r ∧ weight (r := r) (m := m) (.inl x) = -4) := by
    rcases x with x|x
    · left
      exact ⟨Nat.pos_of_ne_zero fun e => by have := x.isLt; simp [e] at this,rfl⟩
    right
    refine ⟨?_,rfl⟩
    by_contra! e
    have := x.isLt
    simp [Nat.choose_eq_zero_of_lt e] at this
  have dm := d i
  have dn := d j
  have dk := d k
  -- A jump by three holes cannot be generated by a two-letter operation.
  have eq (x y : Holes r) : x.1.card = y.1.card := by
    induction h.connected x y with
    | refl => rfl
    | @tail a b _ l ih =>
      have := a.2
      have := b.2
      have := Finset.card_le_card_sdiff_add_card (s := a.1) (t := b.1)
      have := Finset.card_le_card_sdiff_add_card (s := b.1) (t := a.1)
      unfold step at l
      omega
  have cap : r ≤ 3 := by
    by_contra! e
    obtain ⟨n,h₁,h₂⟩ : ∃ n : ℕ, n+3 ≤ r ∧ (2 * (n:ℤ) - r) % 3 = 2 := by
      by_cases a : (r:ℤ) % 3 = 1
      · exact ⟨0,by omega,by omega⟩
      by_cases b : (r:ℤ) % 3 = 0
      · exact ⟨1,by omega,by omega⟩
      exact ⟨2,by omega,by omega⟩
    have pick (u : ℕ) (hu : u ≤ r) : ∃ S : Finset (Fin r), S.card = u := by
      obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq (show u ≤ (Finset.univ : Finset (Fin r)).card by simpa)
      exact ⟨S,hs⟩
    obtain ⟨a,ha⟩ := pick n (by omega)
    obtain ⟨b,hb⟩ := pick (n+3) h₁
    have hh := eq ⟨a,by omega⟩ ⟨b,by omega⟩
    change a.card = b.card at hh
    omega
  omega

private theorem selected (h : Comparison r m T) : r = 3 ∧ m = 5 := by
  obtain ⟨p,q⟩ := range h
  have z := moment h
  rcases q with rfl|rfl
  · have e (x : Words 2 m) : weight (.inr x : Vertex 2 m) = 2 := by
      have := x.1.2
      have := Finset.card_le_univ x.1.1
      simp only [Fintype.card_fin] at this
      change 2 * (x.1.1.card : ℤ) - 2 = 2
      omega
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at z
    simp only [e] at z
    norm_num [weight, Finset.sum_const, Nat.choose_two_right] at z
    exfalso
    have u : 0 ≤ (Fintype.card (Holes 2) : ℤ) * 2 ^ (m - 1) := by positivity
    linarith only [u,z,show (1:ℤ) ≤ m by exact_mod_cast p]
  · have e (x : Words 3 m) : weight (.inr x : Vertex 3 m) = -1 := by
      have := x.1.2
      have := Finset.card_le_univ x.1.1
      simp only [Fintype.card_fin] at this
      change 2 * (x.1.1.card : ℤ) - 3 = -1
      omega
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at z
    simp only [e] at z
    have n : Fintype.card (Holes 3) = 3 := by decide +kernel
    norm_num [weight, Nat.choose_two_right,Fintype.card_prod,Fintype.card_fun,n] at z
    rcases m with _|l
    · omega
    simp only [Nat.add_sub_cancel] at z
    -- With l = m−1 free bits, vanishing of the block moment gives 4l = 2^l.
    have a : 4*l = 2^l := by
      have w : 4*(l:ℤ) = 2^l := by push_cast at z; linarith only [z]
      exact_mod_cast w
    have bound (k : ℕ) : 5 ≤ k → 4*k < 2^k := by
      intro u
      induction k, u using Nat.le_induction with
      | base => decide
      | succ k _ ih => rw [pow_succ]; omega
    have lt : l < 5 := by by_contra! t; have := bound l t; omega
    interval_cases l <;> norm_num at a
    norm_num

/-- The single hole marks the copy. The first off-block bit is fixed by even parity. -/
abbrev EvenFive := {x : Fin 5 → Bool // (Finset.univ.filter (fun i => x i)).card % 2 = 0}

def packet (x : Fin 3 × EvenFive) : Words 3 5 :=
  (⟨{x.1},by norm_num⟩, Fin.tail x.2.1)

set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 512
abbrev V := Vertex 3 5

/-- One family coordinate and one of 27 labels. The pair root omits
its family coordinate. The spin word has a hole there. -/
def slot : V → Fin 3 × Fin 27
  | .inl (.inl a) => (⟨a.val / 10,by omega⟩,⟨a.val % 10 + 1,by omega⟩)
  | .inl (.inr b) => (b,0)
  | .inr (⟨u,_⟩,x) => (if 0 ∈ u then 0 else if 1 ∈ u then 1 else 2,
      ⟨11 + (x 0).toNat + 2*(x 1).toNat + 4*(x 2).toNat + 8*(x 3).toNat,by
        have h (i : Fin 4) : (x i).toNat ≤ 1 := by cases x i <;> decide
        have := h 0; have := h 1; have := h 2; have := h 3; omega⟩)

/-- Pack doubled block weight and five doubled fixed coordinates into
balanced base 8. Each fixed digit has magnitude at most two, so triple sums have no carries. -/
def code (i : Fin 27) : ℤ :=
  if i.val = 0 then -4 * 8^5
  else if i.val ≤ 10 then 2 * 8^5 + (if i.val % 2 = 1 then 2 else -2) * 8^((i.val - 1)/2)
  else
    let w := i.val - 11
    let x (j : ℕ) : ℤ := if w.testBit j then 1 else -1
    x 0 + 8*x 1 + 64*x 2 + 512*x 3 - 4096 * (x 0*x 1*x 2*x 3) - 8^5

/-- A vanishing sum of three tags requires all three distinct family labels. -/
def tag (i : Fin 3) : ℤ := if i = 0 then 1 else if i = 1 then 2 else -3
def key (i : V) := (tag (slot i).1,code (slot i).2)

/-- Unit magnitude on the zero-sum triples. -/
def incidence (i j k : V) : ℂ :=
  if key i + key j + key k = 0 then (if (slot i).1 + 1 = (slot j).1 then 1 else -1) else 0

private theorem order {i j k : V} (e : key i + key j + key k = 0) :
    ((slot i).1 + 1 = (slot j).1 ↔ (slot j).1 + 1 = (slot k).1) ∧
    ((slot i).1 + 1 = (slot j).1 ↔ (slot j).1 + 1 ≠ (slot i).1) := by
  have t : ∀ a b c : Fin 3, tag a + tag b + tag c = 0 →
      (a + 1 = b ↔ b + 1 = c) ∧ (a + 1 = b ↔ b + 1 ≠ a) := by decide +kernel
  exact t _ _ _ (congrArg Prod.fst e)

private theorem skew (i j k : V) : incidence i j k = -incidence j i k := by
  unfold incidence
  rw [add_comm (key j)]
  split
  · rename_i e
    simp only [(order e).2]
    by_cases h : (slot j).1 + 1 = (slot i).1 <;> simp [h]
  · simp

private theorem slot_bijective : Function.Bijective slot := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by unfold Function.Injective; decide +kernel, by decide +kernel⟩

private theorem diagonal (i : V) : ∑ j, ∑ k, ‖incidence i j k‖ ^ 2 = 20 := by
  let pairs {n : ℕ} (v : Fin n → ℤ) (a : Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter fun p => v a + v p.1 + v p.2 = 0
  have d : ∀ a, (pairs code a).card = 10 := by unfold pairs; decide +kernel
  have t : ∀ a, (pairs tag a).card = 2 := by unfold pairs; decide +kernel
  let s := Equiv.ofBijective slot slot_bijective
  let e := (Equiv.prodCongr s s).trans (Equiv.prodProdProdComm _ _ _ _)
  let U := pairs tag (slot i).1 ×ˢ pairs code (slot i).2
  rw [← Fintype.sum_prod_type']
  have z : ∑ p : V × V, ‖incidence i p.1 p.2‖ ^ 2 =
      ∑ q, if q ∈ U then (1:ℝ) else 0 := by
    refine Fintype.sum_equiv e _ _ fun p => ?_
    change ‖incidence i p.1 p.2‖ ^ 2 = if (((slot p.1).1, (slot p.2).1),
      ((slot p.1).2, (slot p.2).2)) ∈ U then (1:ℝ) else 0
    simp [U,pairs,incidence,key,Prod.ext_iff,apply_ite]
  rw [z,Finset.sum_boole]
  rw [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.card_product,t,d]
  norm_num

private theorem witness : Comparison 3 5 incidence := by
  refine ⟨?_,?_,?_,?_,⟨20,by norm_num,diagonal⟩⟩
  · intro i j
    have u : ∀ a b : Holes 3, step a b := by unfold step; decide +kernel
    exact Relation.ReflTransGen.single (u i j)
  · exact ⟨.inr (0 : Fin 3),.inl 10,.inl 21,by unfold incidence; norm_num [key,slot,tag,code]⟩
  · intro i j k h
    have bound : ∀ a : V, |(key a).2 - 8^5 * weight a| ≤ 2 * 8^4 := by decide +kernel
    have z : key i + key j + key k = 0 := by by_contra e; simp [incidence,e] at h
    have s := congrArg Prod.snd z
    change (key i).2 + (key j).2 + (key k).2 = 0 at s
    have := abs_le.mp (bound i); have := abs_le.mp (bound j); have := abs_le.mp (bound k)
    omega
  · intro i j k
    unfold incidence
    rw [show key j + key k + key i = key i + key j + key k by abel]
    split
    · rename_i e
      simp only [(order e).1]
    · rfl

/-- The full contraction is unchanged by arbitrary phases on the incidence triples. -/
def Uniform : Prop :=
  ∀ (F : V → V → V → ℂ), (∀ i j k, ‖F i j k‖ = ‖incidence i j k‖) →
  ∀ x : V → ℂ, (∑ j, ∑ k, ‖∑ i, x i * F i j k‖ ^ 2) = 20 * ∑ i, ‖x i‖ ^ 2

private theorem uniform : Uniform := by
  have inj : Function.Injective key := by
    have t : Function.Injective tag := by unfold Function.Injective; decide +kernel
    have c : Function.Injective code := by unfold Function.Injective; decide +kernel
    exact fun i j h => slot_bijective.1 (Prod.ext (t (congrArg Prod.fst h)) (c (congrArg Prod.snd h)))
  intro F h x
  have row (j k : V) : ‖∑ i, x i * F i j k‖ ^ 2 =
      ∑ i, ‖x i‖ ^ 2 * ‖incidence i j k‖ ^ 2 := by
    simp_rw [← h, ← mul_pow, ← norm_mul]
    have e (a : V) (ha : key a + key j + key k ≠ 0) : F a j k = 0 :=
      norm_eq_zero.mp (by rw [h]; simp [incidence,ha])
    by_cases u : ∃ i, key i + key j + key k = 0
    · obtain ⟨i,hi⟩ := u
      have z (a : V) (_ : a ∈ Finset.univ) (n : a ≠ i) : x a * F a j k = 0 := by
        rw [e a (fun p => n (inj (add_right_cancel (add_right_cancel (p.trans hi.symm))))),mul_zero]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) z,
        Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      intro a ha n
      simp [z a ha n]
    push Not at u
    simp [fun a => e a (u a)]
  simp_rw [row]
  conv_lhs => enter [2,k]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,diagonal,mul_comm _ (20:ℝ),Finset.mul_sum]

structure Facts : Prop where
  selection : ∀ {r m} {T}, Comparison r m T → r = 3 ∧ m = 5
  existence : ∀ r m, (∃ T, Comparison r m T ∧ ∀ i j k, T i j k = -T j i k) ↔ r = 3 ∧ m = 5
  contraction : Uniform
  packets : Function.Bijective packet
  count : Fintype.card EvenFive = 16 ∧ Fintype.card (Words 3 5) = 48 ∧
    Fintype.card (Operators 3 5) = 33 ∧ Fintype.card (Vertex 3 5) = 81

private theorem facts : Facts := by
  have size : Fintype.card EvenFive = 16 := by decide +kernel
  have n : Fintype.card (Holes 3) = 3 := by decide +kernel
  refine ⟨selected,?_,uniform,?_,size,?_,?_,?_⟩
  · intro r m
    refine ⟨fun ⟨_,h,_⟩ => selected h, ?_⟩
    rintro ⟨rfl,rfl⟩
    exact ⟨incidence,witness,skew⟩
  · rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · have inj : Function.Injective (fun x : EvenFive => Fin.tail x.1) := by
        unfold Function.Injective
        decide +kernel
      rintro ⟨i,x⟩ ⟨j,y⟩ h
      have eq := congrArg (fun t : Words 3 5 => t.1.1) h
      exact Prod.ext (Finset.singleton_injective eq) (inj (congrArg Prod.snd h))
    · simp [Words,n,size]
  all_goals norm_num [Vertex,Operators,Words,Fintype.card_fun,n,Nat.choose_two_right]

end
end Physics.Family

/-! ## The order-three action on the charged even words -/
namespace Physics.Grade
noncomputable section
set_option maxHeartbeats 1200000

def omega3 : ℂ := (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2
abbrev Bits (n : ℕ) := Fin n → Bool
def count {n : ℕ} (x : Bits n) := (Finset.univ.filter fun i => x i).card
def odd {n : ℕ} (x : Bits n) := decide (count x % 2 = 1)
def flip {n : ℕ} (x a : Bits n) : Bits n := fun i => x i != a i
abbrev charged (x : Bits 5) (b : Bits 3) : Prop :=
  odd x = odd b ∧ (count b = 1 ∨ count b = 2)
def preserves (a : Bits 5) (d : Bits 3) : Prop :=
  ∀ x b, charged x b → charged (flip x a) (flip b d)

/-- Copy f occupies f alone on odd words and leaves f empty on even words. -/
def copy (p : Bool) (f : Fin 3) : Bits 3 := fun j => if j = f then p else !p

/-- Lower-bit signs for R₇, then R₆, then R₅, with p the visible parity. -/
def carry (p : Bool) (b : Bits 3) : ℤ :=
  (if ((p != b 0) != b 1) then -1 else 1) *
  (if (p != b 0) then -1 else 1) * (if p then -1 else 1)
def phase (p : Bool) (f : Fin 3) : ℤ := if p && f != 1 then -1 else 1

structure Facts : Prop where
  root : omega3 ^ 3 = 1 ∧ omega3 ≠ 1
  copies : ∀ x b, charged x b ↔ ∃! f, copy (odd x) f = b
  size : Fintype.card {z : Bits 5 × Bits 3 // charged z.1 z.2} = 96
  partner : ∀ p f, flip (copy p f) (fun _ => true) = copy (!p) f
  packet : ∀ x : Family.EvenFive, ∀ f, count (copy (odd x.1) f) = 2 ∧
    (Family.packet (f,x)).1.1 = Finset.univ.filter (fun j => !(copy (odd x.1) f j))
  signs : ∀ p f, phase p f * carry p (copy p f) = phase (!p) f
  grading : ∀ x b, charged x b →
    ((omega3 ^ count b)⁻¹ - omega3 ^ count b) / (Real.sqrt 3 : ℂ) =
      Complex.I * (if odd x then -1 else 1)
  masks : ∀ a d, preserves a d ↔ d = fun _ => odd a
  lift : ∀ i : Fin 5, ∀ d, preserves (fun j => decide (j = i)) d ↔ d = fun _ => true

private theorem facts : Facts := by
  have s : (Real.sqrt 3 : ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have w : omega3 ^ 2 = (-1 - (Real.sqrt 3 : ℂ) * Complex.I) / 2 := by
    unfold omega3
    linear_combination (norm := ring) (Complex.I^2 / 4) * s + (3/4:ℂ) * Complex.I_sq
  have c : omega3 ^ 3 = 1 := by
    rw [pow_succ,w,omega3]
    linear_combination (norm := ring) -(Complex.I^2 / 4) * s - (3/4:ℂ) * Complex.I_sq
  have xor : ∀ x a : Bits 5, odd (flip x a) = (odd x != odd a) := by decide +kernel
  have t : ∀ a d, preserves a d ↔ d = fun _ => odd a := by
    have key : ∀ (p : Bool) (d : Bits 3),
        (∀ b, (count b = 1 ∨ count b = 2) →
          ((odd b != p) = odd (flip b d) ∧ (count (flip b d) = 1 ∨ count (flip b d) = 2))) ↔
        d = fun _ => p := by decide +kernel
    intro a d
    rw [← key]
    constructor
    · intro h b hb
      have q : ∀ b : Bits 3, ∃ x : Bits 5, odd x = odd b := by decide +kernel
      obtain ⟨x,hx⟩ := q b
      simpa only [charged,xor,hx] using h x b ⟨hx,hb⟩
    · rintro h x b ⟨e,hb⟩
      simpa only [charged,xor,e] using h b hb
  refine ⟨⟨c,?_⟩,?_,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,?_,t,?_⟩
  · intro e
    have z := congrArg Complex.re e
    norm_num [omega3] at z
  · have u : ∀ (p : Bool) (b : Bits 3),
        (p = odd b ∧ (count b = 1 ∨ count b = 2)) ↔ ∃! f, copy p f = b := by
      unfold ExistsUnique
      decide +kernel
    exact fun x b => u (odd x) b
  · rintro x b ⟨e,h⟩
    have nz : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0)
    rw [e,odd,div_eq_iff nz]
    have h₁ : omega3⁻¹ = omega3 ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ',c])
    have h₂ : (omega3 ^ 2)⁻¹ = omega3 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ,c])
    rcases h with h|h
    · rw [h,pow_one,h₁,w,omega3]; norm_num; ring
    · rw [h,h₂,w,omega3]; norm_num; ring
  · intro i d
    rw [t,show odd (fun j => decide (j = i)) = true from
      (show ∀ k : Fin 5, odd (fun j => decide (j = k)) = true by decide +kernel) i]

end
end Physics.Grade

/-! ## Orthogonal projection and the relative energy phase -/
namespace Physics.Connection
noncomputable section
open scoped Matrix Matrix.Norms.Operator
open Complex (I)
set_option maxHeartbeats 550000

local notation "M" => Matrix (Fin 5) (Fin 5) ℂ
local notation "E" => Matrix (Fin 2) (Fin 5) ℂ

def comm (A B : M) := A * B - B * A

/-- The relative phase acts on the constant modes. A common phase cancels. -/
def phase (W : M) (t : ℝ) := 1 - W + Complex.exp (t * I) • W
def orbit (W P : M) (t : ℝ) := phase W t * P * phase W (-t)

private theorem vanishes {P X : M} (p : P*P = P) (x : P*X + X*P = X) :
    P*X*P = 0 := by
  have h := congrArg (P * ·) x
  rw [mul_add, ← mul_assoc, p, ← mul_assoc] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

private theorem product {P X Y : M} (p : P*P = P)
    (x : P*X + X*P = X) (y : P*Y + Y*P = Y) :
    comm P X * comm P Y = -(X*Y) := by
  let S := P + P - 1
  have sq : S*S = 1 := by simp [S, sub_mul, mul_sub, add_mul, mul_add, p]
  have l : comm P X = -(X*S) := by
    rw [comm, show X*S = X*P + X*P - X by simp [S, mul_sub, mul_add],
      eq_sub_of_add_eq x]
    abel
  have r : comm P Y = S*Y := by
    rw [comm, show S*Y = P*Y + P*Y - Y by simp [S, sub_mul, add_mul]]
    rw [eq_sub_of_add_eq' y]
    abel
  rw [l, r, neg_mul, mul_assoc, ← mul_assoc S, sq, one_mul]

private theorem phase_rate {W : M} (w : W*W = W) (t : ℝ) :
    HasDerivAt (phase W) (I • (W * phase W t)) t := by
  have h := (((hasDerivAt_id' t).ofReal_comp.mul_const I).cexp.fun_smul
    (hasDerivAt_const t W)).const_add (1-W)
  unfold phase
  simpa only [Matrix.mul_smul, mul_sub, mul_add, w, smul_smul, mul_comm I,
    mul_one, sub_self, zero_add, smul_zero, Complex.ofReal_one, one_mul] using! h

structure Facts : Prop where
  tangent : ∀ {p : ℝ → M} {X t}, (∀ u, p u * p u = p u) → HasDerivAt p X t →
    p t * X + X * p t = X
  unique : ∀ {P X : M}, P*P = P → P*X + X*P = X → ∀ A : M,
    (X + comm A P = 0 ∧ P*A*P = 0 ∧ (1-P)*A*(1-P) = 0) ↔ A = comm P X
  special : ∀ {P X : M}, Pᴴ = P → Xᴴ = X →
    (comm P X)ᴴ = -comm P X ∧ (comm P X).trace = 0
  projected : ∀ {P X : M} {T U : E}, P*P = P → P*X + X*P = X →
    T*P = T → U*P + T*X = U → U - T * comm P X = U*P
  derivative : ∀ {p y : ℝ → M} {X Z t}, HasDerivAt p X t → HasDerivAt y Z t →
    HasDerivAt (fun u => comm (p u) (y u)) (comm X (y t) + comm (p t) Z) t
  /-- X and Y are the first derivatives. Z is their common mixed derivative. -/
  curvature : ∀ {P X Y : M}, P*P = P → P*X + X*P = X → P*Y + Y*P = Y → ∀ Z,
    (comm X Y + comm P Z) - (comm Y X + comm P Z) + comm (comm P X) (comm P Y) = comm X Y
  time : ∀ {W : M}, W*W = W → ∀ P t,
    HasDerivAt (orbit W P) (I • comm W (orbit W P t)) t
  forcing : ∀ P W, (2*I) • comm P (I • comm W P) = (2:ℂ) • comm P (comm P W)

private theorem facts : Facts where
  tangent := by
    intro p X t q d
    have h := d.mul d
    rw [show p * p = p from funext q, add_comm] at h
    exact h.unique d
  unique := by
    intro P X p x A
    constructor
    · rintro ⟨e,f,g⟩
      rw [sub_mul, one_mul, mul_sub, mul_one, sub_mul, f, sub_zero, sub_sub] at g
      have z : X = P*A - A*P := by rw [comm, ← add_sub_assoc] at e; exact eq_sub_of_add_eq (sub_eq_zero.mp e)
      rw [z, comm, mul_sub, ← mul_assoc, p, ← mul_assoc, f, sub_zero,
        sub_mul, f, mul_assoc, p, zero_sub, sub_neg_eq_add]
      exact sub_eq_zero.mp g
    · rintro rfl
      have l : P * comm P X = P*X := by
        rw [comm, mul_sub, ← mul_assoc, p, ← mul_assoc, vanishes p x, sub_zero]
      have r : comm P X * P = -(X*P) := by
        rw [comm, sub_mul, vanishes p x, mul_assoc, p, zero_sub]
      refine ⟨?_, by rw [l, vanishes p x], ?_⟩
      · rw [comm, r, l, sub_eq_add_neg, ← neg_add, add_comm (X*P), x, add_neg_cancel]
      · rw [sub_mul, one_mul, l, mul_sub, mul_one, sub_mul, r, vanishes p x, comm]
        abel
  special := by
    intro P X p x
    simp [comm, Matrix.conjTranspose_mul, p, x, Matrix.trace_mul_comm P X]
  projected := by
    intro P X T U p x a b
    have v : T*X*P = 0 := by
      calc
        _ = T*(P*X*P) := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a]
        _ = 0 := by rw [vanishes p x, Matrix.mul_zero]
    rw [comm, Matrix.mul_sub, ← Matrix.mul_assoc, a, ← Matrix.mul_assoc, v, sub_zero]
    exact sub_eq_of_eq_add b.symm
  derivative := by
    intro p y X Z t h k
    have d := (h.mul k).sub (k.mul h)
    rw [show X*y t + p t*Z - (Z*p t + y t*X) = comm X (y t) + comm (p t) Z by
      unfold comm; abel] at d
    exact d
  curvature := by
    intro P X Y p x y Z
    have e : comm (comm P X) (comm P Y) = -comm X Y := by
      rw [comm, product p x y, product p y x, comm]
      abel
    rw [e, show comm Y X = -comm X Y from (neg_sub _ _).symm]
    abel
  time := by
    intro W w P t
    have l := (phase_rate w t).mul_const P
    have r := (phase_rate w (-t)).scomp t (hasDerivAt_id' t).fun_neg
    have e : W * phase W (-t) = phase W (-t) * W := by
      simp [phase, mul_add, add_mul, sub_mul, mul_sub]
    rw [e, neg_one_smul] at r
    have d := l.fun_mul r
    rw [Matrix.smul_mul, Matrix.smul_mul, mul_neg, Matrix.mul_smul, ← sub_eq_add_neg,
      ← smul_sub, mul_assoc W, mul_assoc W, ← mul_assoc _ _ W] at d
    exact d
  forcing := by
    intro P W
    rw [show I • comm W P = (-I) • comm P W by rw [neg_smul, ← smul_neg, comm, comm, neg_sub]]
    simp only [comm, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul,
      mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
end
end Physics.Connection

/-! ## Charge transport across a signed normal -/
namespace Physics.Gauge
noncomputable section
open FieldTheory.Vacuum.Finite
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

def lifted (q : Fin 5 → ℤ) : Mat 5 :=
  ∑ j, (q j : ℂ) • (mode 5 j true * mode 5 j false)

private theorem neutral (q : Fin 5 → ℤ) (i : Fin 5) :
    Commute (lifted q) (Word.M i) ↔ q i = 0 := by
  have g : Commute (lifted q) (-grading 5) := by
    apply Commute.neg_right
    refine Commute.sum_left _ _ _ fun j _ => Commute.smul_left ?_ _
    have a (b) := eq_neg_of_add_eq_zero_right (grading_anticomm 5 j b)
    rw [Commute, SemiconjBy, mul_assoc, a, mul_neg, ← mul_assoc, a, neg_mul, neg_neg, mul_assoc]
  have m : Commute (lifted q) (Word.M i) ↔ Commute (lifted q) (Word.R i) := by
    refine ⟨fun h => ?_, g.mul_right⟩
    have e : -grading 5 * Word.M i = Word.R i := by
      rw [Word.M, ← mul_assoc, neg_mul_neg, grading_sq, one_mul]
    rw [← e]
    exact g.mul_right h
  have car (j b) : mode 5 j b * Word.R i + Word.R i * mode 5 j b =
      if j = i then 1 else 0 := by
    rw [Word.R, mul_add, add_mul, add_add_add_comm, exchange, exchange]
    cases b <;> simp
  have step (j) : mode 5 j true * mode 5 j false * Word.R i -
      Word.R i * (mode 5 j true * mode 5 j false) =
      if j = i then mode 5 i true - mode 5 i false else 0 := by
    rw [mul_assoc, eq_sub_of_add_eq (car j false), ← mul_assoc,
      eq_sub_of_add_eq' (car j true)]
    split
    · subst j
      rw [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
      abel
    · rw [mul_sub, sub_mul, mul_zero, zero_mul, mul_assoc, sub_self]
  have ne : mode 5 i true - mode 5 i false ≠ 0 := by
    intro e
    have h := exchange 5 i i true false
    rw [sub_eq_zero.mp e, exchange] at h
    simp at h
  rw [m, Commute, SemiconjBy, ← sub_eq_zero, lifted, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, step, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_eq_zero, ne, or_false, Int.cast_eq_zero]

end
end Physics.Gauge

/-! ## The two planes of the five affine modes -/
namespace Physics.Gauge
noncomputable section
open Matrix FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.ConcreteWeyl
set_option maxHeartbeats 1500000

abbrev Pair := Fin 2 → ℂ
abbrev Five := Matrix (Fin 5) (Fin 5) ℂ
abbrev Two := Matrix (Fin 2) (Fin 2) ℂ
abbrev Rows := Matrix (Fin 2) (Fin 5) ℂ

def unitPoint (z : Pair) : Prop := ∑ j, z j * star (z j) = 1

def T (z : Pair) : Rows := fun i =>
  ![(clifford 0 *ᵥ z) i, (clifford 1 *ᵥ z) i, (clifford 2 *ᵥ z) i,
    (1 : Two) i 0, (1 : Two) i 1]

def constRows : Rows := T 0
def W : Five := constRowsᴴ * constRows
def R (z : Pair) : Five := (T z)ᴴ * T z
def P (z : Pair) : Five := (1/6:ℂ) • ((5:ℂ) • R z - R z * R z)
def N (z : Pair) : Five := (1/2:ℂ) • ((3:ℂ) • R z - R z * R z)
def Q (z : Pair) : Five := (4/3:ℂ) • P z - (1/3:ℂ) • (1 : Five) - N z

def line (z : Pair) : Two := fun i j => z i * star (z j)
private def basis (z : Pair) : Two := !![star (z 1), z 0; -star (z 0), z 1]
private def d (x y : ℂ) : Two := !![x,0;0,y]

private theorem gram {z : Pair} (h : unitPoint z) :
    T z * (T z)ᴴ = (3:ℂ) • (1 : Two) - line z := by
  rw [unitPoint, Fin.sum_univ_two] at h
  simp only [Complex.star_def] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [T,clifford,spinA,spinB,spinC,mul_apply,Fin.sum_univ_succ,
      mulVec,dotProduct,line,Complex.conj_I] <;> ring_nf <;>
    simp only [Complex.I_sq] <;> first | linear_combination 2*h | ring

private theorem right (z : Pair) : T z * constRowsᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T,constRows,Matrix.mul_apply,Fin.sum_univ_succ]

private theorem adapt {z : Pair} (h : unitPoint z) :
    basis z * (basis z)ᴴ = 1 ∧ (basis z).det = 1 ∧
    (basis z)ᴴ * (T z * (T z)ᴴ) * basis z = d 3 2 := by
  have hh := gram h
  rw [unitPoint, Fin.sum_univ_two] at h
  simp only [Complex.star_def] at h
  have u : basis z * (basis z)ᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [basis,mul_apply,Fin.sum_univ_two] <;> first | linear_combination h | ring
  refine ⟨u,by simp [basis,det_fin_two]; linear_combination h,?_⟩
  have e : line z = basis z * d 0 1 * (basis z)ᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [line,basis,d,mul_apply,Fin.sum_univ_two]
  have v := mul_eq_one_comm.mp u
  rw [hh,e,mul_sub,Matrix.mul_smul,mul_one,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,v,one_mul,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.mul_assoc,v,mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [d]

abbrev SU := Matrix.specialUnitaryGroup (Fin 5) ℂ

private theorem frame (F L : Rows) (k j : Two) (lf : L * Lᴴ = 1) (ff : F * Fᴴ = 1)
    (fl : F * Lᴴ = k) (hk : kᴴ = k) (hj : jᴴ = j) (ji : j * (1-k) = 1) :
    ∃ U ∈ SU, U * Lᴴ = Fᴴ := by
  let D := L-F
  have dl : j * (D * Lᴴ) = 1 := by rw [show D = L-F from rfl,Matrix.sub_mul,lf,fl,ji]
  have df : j * (D * Fᴴ) = -1 := by
    have a := congrArg conjTranspose fl
    rw [conjTranspose_mul,conjTranspose_conjTranspose,hk] at a
    rw [show D = L-F from rfl,Matrix.sub_mul,a,ff,← neg_sub, mul_neg,ji]
  have dd : j * (D * Dᴴ) = 1+1 := by
    rw [show Dᴴ = Lᴴ - Fᴴ by simp [D],Matrix.mul_sub,mul_sub,dl,df,sub_neg_eq_add]
  let U := (1 : Five) - Dᴴ * (j * D)
  have u : Uᴴ = U := by simp [U,hj,Matrix.mul_assoc]
  have l : U * Lᴴ = Fᴴ := by
    simp only [U,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,dl,Matrix.mul_one]
    simp [D]
  have r : U * Fᴴ = Lᴴ := by
    simp only [U,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,df,Matrix.mul_neg,Matrix.mul_one]
    simp [D]
  have b : U * Dᴴ = -Dᴴ := by simp [D,Matrix.mul_sub,l,r]
  refine ⟨U,mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_,?_⟩,l⟩
  · rw [star_eq_conjTranspose,u]
    change U * (1 - Dᴴ * (j * D)) = 1
    rw [mul_sub,mul_one,← Matrix.mul_assoc,b,Matrix.neg_mul,sub_neg_eq_add]
    exact sub_add_cancel _ _
  · unfold U
    rw [det_one_sub_mul_comm,Matrix.mul_assoc,dd,← sub_sub,sub_self,zero_sub,det_fin_two]
    simp

private theorem rotate {B : Two} (u : B * Bᴴ = 1) (b : B.det = 1) :
    ∃ V ∈ SU, V * constRowsᴴ = constRowsᴴ * B := by
  let E := constRows
  have ee : E * Eᴴ = 1 := right 0
  let V := (1 : Five) - Eᴴ * ((1-B) * E)
  have v : V * Eᴴ = Eᴴ * B := by
    simp [V,Matrix.sub_mul,Matrix.mul_assoc,ee,Matrix.mul_sub]
  refine ⟨V,mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_,?_⟩,v⟩
  · have a : Vᴴ = 1 - Eᴴ * ((1-Bᴴ) * E) := by simp [V,Matrix.mul_assoc]
    rw [star_eq_conjTranspose,a,mul_sub,mul_one,← Matrix.mul_assoc,v,
      Matrix.mul_assoc,← Matrix.mul_assoc B,mul_sub,mul_one,u,← neg_sub (1 : Two) B]
    rw [Matrix.neg_mul,Matrix.mul_neg,sub_neg_eq_add]; exact sub_add_cancel _ _
  · unfold V
    rw [det_one_sub_mul_comm,Matrix.mul_assoc,ee,mul_one,sub_sub_cancel,b]

private def lift (F : Rows) (X : Two) : Five := Fᴴ * X * F

def normal (z : Pair) := (T z)ᴴ *ᵥ ((↑(Real.sqrt (1/2)):ℂ) • z)

private theorem diagonalize {z : Pair} (h : unitPoint z) :
    ∃ F : Rows, F * Fᴴ = 1 ∧ R z = lift F (d 3 2) ∧ F * W * Fᴴ = d (1/3) (1/2) ∧
      ∃ G ∈ SU, F * G = constRows ∧ G.col 4 = normal z := by
  obtain ⟨u,b,t⟩ := adapt h
  have v := mul_eq_one_comm.mp u
  let x : ℂ := ↑(Real.sqrt (1/2))
  let y : ℂ := ↑(Real.sqrt (1/3))
  have xx : x^2 = 1/2 := by unfold x; rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]; norm_num
  have yy : y^2 = 1/3 := by unfold y; rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)]; norm_num
  let k := d y x
  let j := d (3/2*(1+y)) (2*(1+x))
  have hk : kᴴ = k := by ext i l; fin_cases i <;> fin_cases l <;> simp [k,d,x,y]
  have hj : jᴴ = j := by ext i l; fin_cases i <;> fin_cases l <;> simp [j,d,x,y]
  have ji : j * (1-k) = 1 := by
    ext i l
    fin_cases i <;> fin_cases l <;> norm_num [k,j,d,mul_apply,Fin.sum_univ_two]
    · linear_combination -3/2*yy
    · linear_combination -2*xx
  have kk : k * k = d (1/3) (1/2) := by
    ext i l
    fin_cases i <;> fin_cases l <;> norm_num [k,d,mul_apply,Fin.sum_univ_two,← sq,xx,yy]
  have r : k * d 3 2 * k = 1 := by
    ext i l
    fin_cases i <;> fin_cases l <;> norm_num [k,d,mul_apply,Fin.sum_univ_two]
    · linear_combination 3*yy
    · linear_combination 2*xx
  let L := (basis z)ᴴ * constRows
  let F := k * ((basis z)ᴴ * T z)
  have a : L * Lᴴ = 1 := by
    simp only [L,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc constRows,show constRows * constRowsᴴ = 1 from right 0,one_mul,v]
  have c : F * Lᴴ = k := by
    simp only [F,L,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (T z),right,one_mul,v,mul_one]
  have f : F * Fᴴ = 1 := by
    simp only [F,conjTranspose_mul,conjTranspose_conjTranspose,hk,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (T z),← Matrix.mul_assoc (T z * _),← Matrix.mul_assoc (basis z)ᴴ,
      ← Matrix.mul_assoc (basis z)ᴴ,t,← Matrix.mul_assoc,r]
  refine ⟨F,f,?_,?_,?_⟩
  · simp only [lift,F,conjTranspose_mul,conjTranspose_conjTranspose,hk,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (d 3 2),← Matrix.mul_assoc k,← Matrix.mul_assoc k,r,Matrix.one_mul,
      ← Matrix.mul_assoc (basis z),u,Matrix.one_mul,R]
  · have w : W = Lᴴ * L := by
      simp only [L,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (basis z),u,Matrix.one_mul,W]
    rw [w,← Matrix.mul_assoc,c,Matrix.mul_assoc,
      show L * Fᴴ = k by simpa [hk] using congrArg conjTranspose c,kk]
  · obtain ⟨U,hu,pu⟩ := frame F L k j a f c hk hj ji
    obtain ⟨V,hv,pv⟩ := rotate u b
    have s := SU.mul_mem hu hv
    have l : U * V * constRowsᴴ = Fᴴ := by rw [Matrix.mul_assoc,pv]; simpa [L] using pu
    have m : (U*V)ᴴ * (U*V) = 1 := Matrix.mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp s).1
    refine ⟨U*V,s,?_,?_⟩
    · rw [← conjTranspose_conjTranspose F,← l,conjTranspose_mul,conjTranspose_conjTranspose,
        Matrix.mul_assoc,m,Matrix.mul_one]
    · have e : constRowsᴴ.col 1 = (1:Five).col 4 := by
        ext i; fin_cases i <;> simp [Matrix.col,constRows,T]
      have t : (basis z * k).col 1 = x • z := by
        ext i; fin_cases i <;> simp [Matrix.col,basis,k,d,mul_comm]
      have q := congrArg (fun A => A.col 1) l
      simp only [F,conjTranspose_mul,conjTranspose_conjTranspose,hk,Matrix.mul_assoc] at q
      rw [← Matrix.mul_assoc U,Matrix.col_mul_eq_mulVec_col,e,← Matrix.col_mul_eq_mulVec_col,mul_one,
        Matrix.col_mul_eq_mulVec_col (M := (T z)ᴴ),t] at q
      exact q

def w : Fin 5 → ℂ := ![0,0,0,1,1]
def energy : Five := diagonal ![5/2,5/2,5/2,3/2,3/2]
def hypercharge : Fin 5 → ℤ := ![-2,-2,-2,3,3]
def charge : Fin 5 → ℤ := ![-1,-1,-1,3,0]

private theorem fixed : W = diagonal w := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W,T,constRows,mul_apply,Fin.sum_univ_two,w,diagonal]

private theorem poly (F : Rows) (f : F * Fᴴ = 1) (X : Two) (a b : ℂ) :
    a • (b • lift F X - lift F X * lift F X) = lift F (a • (b • X - X * X)) := by
  have e : lift F X * lift F X = lift F (X*X) := by
    simp only [lift,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F,f,Matrix.one_mul]
  rw [e]
  simp only [lift,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul]

/-- Inside SU(5) these are the determinant-one 3+2 blocks. -/
def blocks (U : Five) := ∀ i j, w i ≠ w j → U i j = 0

private theorem central (U : Five) : U * W = W * U ↔ blocks U := by
  rw [fixed]
  constructor
  · intro h i j ne
    have a := congrFun (congrFun h i) j
    rw [mul_diagonal,diagonal_mul] at a
    exact (mul_eq_zero.mp (show U i j * (w i - w j) = 0 by
      rw [mul_sub,mul_comm (U i j) (w i),a,sub_self])).resolve_right (sub_ne_zero.mpr ne)
  · intro h
    ext i j
    rw [mul_diagonal,diagonal_mul]
    by_cases e : w i = w j
    · rw [e,mul_comm]
    · rw [h i j e,mul_zero,zero_mul]

private theorem stabilize {G p : Five} (g : G ∈ SU) (eq : Gᴴ * p * G = W)
    (U : Five) : (U*p = p*U ↔ blocks (Gᴴ*U*G)) ∧
    (U *ᵥ G.col 4 = G.col 4 ↔ (Gᴴ*U*G).col 4 = (1:Five).col 4) := by
  have a : G * Gᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp g).1
  have b := mul_eq_one_comm.mp a
  have m (X Y : Five) : Gᴴ*X*G*(Gᴴ*Y*G) = Gᴴ*(X*Y)*G := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G,a,one_mul]
  have l (X : Five) : G * (Gᴴ * X * G) * Gᴴ = X := by
    simp only [← Matrix.mul_assoc,a,one_mul]
    rw [Matrix.mul_assoc,a,mul_one]
  constructor
  · rw [← central,← eq,m,m]
    exact ⟨fun h => by rw [h],fun h => by simpa only [l] using congrArg (fun A => G*A*Gᴴ) h⟩
  · rw [Matrix.col_mul_eq_mulVec_col,← Matrix.mulVec_mulVec]
    constructor
    · intro h
      rw [h,← Matrix.col_mul_eq_mulVec_col,b]
    · intro h
      have e := congrArg (G *ᵥ ·) h
      rw [Matrix.mulVec_mulVec,a,one_mulVec,← Matrix.col_mul_eq_mulVec_col (M := G),mul_one] at e
      exact e
private theorem w2 : W * W = W := by
  rw [W,Matrix.mul_assoc,← Matrix.mul_assoc constRows,
    show constRows * constRowsᴴ = 1 from right 0,Matrix.one_mul]

private theorem overlap {p : Five} {F : Rows} (e : p = Fᴴ * F) (f : F * Fᴴ = 1)
    (k : F * W * Fᴴ = d (1/3) (1/2)) :
    ((Connection.comm W p)ᴴ * Connection.comm W p).trace = 17/18 := by
  have h : Wᴴ = W := by simp [W]
  have g : pᴴ = p := by simp [e]
  have j : p * p = p := by rw [e,Matrix.mul_assoc,← Matrix.mul_assoc F,f,Matrix.one_mul]
  have a : (p*W).trace = 5/6 := by
    rw [e,Matrix.mul_assoc,trace_mul_comm,k]
    norm_num [d,trace_fin_two]
  have b : (p*W*(p*W)).trace = 13/36 := by
    rw [e,Matrix.mul_assoc Fᴴ F W,Matrix.mul_assoc Fᴴ,trace_mul_comm Fᴴ,
      ← Matrix.mul_assoc (F*W),k,Matrix.mul_assoc, k]
    norm_num [d,trace_fin_two,mul_apply,Fin.sum_univ_two]
  have c : (W*p*(W*p)).trace = 13/36 := by
    rw [Matrix.mul_assoc,trace_mul_comm W,Matrix.mul_assoc,Matrix.mul_assoc W,
      ← Matrix.mul_assoc p,b]
  rw [Connection.comm,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,h,g,
    sub_mul,mul_sub,mul_sub,trace_sub,trace_sub,trace_sub,b,c,
    Matrix.mul_assoc p W,← Matrix.mul_assoc W,w2,← Matrix.mul_assoc p,trace_mul_comm (p*W),← Matrix.mul_assoc,j,a,
    Matrix.mul_assoc W p,← Matrix.mul_assoc p,j,← Matrix.mul_assoc W,trace_mul_comm (W*p),← Matrix.mul_assoc,w2,
    trace_mul_comm W,a]
  norm_num

structure Point (z : Pair) : Prop where
  evaluation : T z * (T z)ᴴ = (3:ℂ) • (1 : Two) - line z
  hermitian : (P z)ᴴ = P z
  projection : P z * P z = P z
  support : T z * P z = T z
  recover : R z = (5:ℂ) • P z - (6:ℂ) • (P z * W * P z)
  reconstruct : constRows * R z = T z
  response : ((Connection.comm W (P z))ᴴ * Connection.comm W (P z)).trace = 17/18
  adapted : ∃ G ∈ SU, G.col 4 = normal z ∧ Gᴴ * R z * G = diagonal ![0,0,0,3,2] ∧
    Gᴴ * P z * G = W ∧ Gᴴ * N z * G = diagonal ![0,0,0,0,1] ∧
    Gᴴ * Q z * G = diagonal (fun i => (charge i : ℂ)/3) ∧ ∀ U : Five,
      (U*P z = P z*U ↔ blocks (Gᴴ*U*G)) ∧
      (U *ᵥ G.col 4 = G.col 4 ↔ (Gᴴ*U*G).col 4 = (1:Five).col 4)

private theorem spectral {z : Pair} (h : unitPoint z) : Point z := by
  obtain ⟨F,f,r,k,G,g,a,vn⟩ := diagonalize h
  have e : constRows * (T z)ᴴ = 1 := by simpa using congrArg conjTranspose (right z)
  have t : constRows * R z = T z := by rw [R,← Matrix.mul_assoc,e,Matrix.one_mul]
  have p : P z = Fᴴ * F := by
    rw [P,r,poly F f,show (1/6:ℂ) • ((5:ℂ) • d 3 2 - d 3 2 * d 3 2) = (1 : Two) by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [d,mul_apply,Fin.sum_univ_two],lift,Matrix.mul_one]
  have n : N z = lift F (d 0 1) := by
    rw [N,r,poly F f,show (1/2:ℂ) • ((3:ℂ) • d 3 2 - d 3 2 * d 3 2) = d 0 1 by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [d,mul_apply,Fin.sum_univ_two]]
  have m : Gᴴ * P z * G = W := by
    rw [p,← Matrix.mul_assoc,← conjTranspose_mul,Matrix.mul_assoc,a,W]
  have c (X : Two) : Gᴴ * lift F X * G = lift constRows X := by
    rw [lift,← Matrix.mul_assoc,← Matrix.mul_assoc,← conjTranspose_mul,Matrix.mul_assoc _ F,a,lift]
  refine ⟨gram h,by simp [p],by rw [p,Matrix.mul_assoc,← Matrix.mul_assoc F,f,Matrix.one_mul],?_,?_,t,
    overlap p f k,G,g,vn,?_,m,?_,?_,stabilize g m⟩
  · rw [← t,r,p,lift,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc F,f,Matrix.one_mul]
  · have v : P z * W * P z = lift F (d (1/3) (1/2)) := by
      rw [p,← k,lift]; simp only [Matrix.mul_assoc]
    rw [v,p,r,show d 3 2 = (5:ℂ) • (1 : Two) - (6:ℂ) • d (1/3) (1/2) by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [d]]
    simp only [lift,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
  · rw [r,c]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [lift,constRows,T,d,mul_apply,Fin.sum_univ_two,diagonal]
  · rw [n,c]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [lift,constRows,T,d,mul_apply,Fin.sum_univ_two,diagonal]
  · have b : Gᴴ * G = 1 := Matrix.mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp g).1
    simp only [Q,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,m,b,n,c]
    rw [fixed]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [lift,constRows,T,d,mul_apply,Fin.sum_univ_two,diagonal,w,charge]

open Connection

private theorem relative (z : Pair) (t : ℝ) :
    P (Complex.exp (t * Complex.I) • z) = orbit W (P z) t := by
  let a := Complex.exp (t * Complex.I)
  have h : star a = Complex.exp ((↑(-t:ℝ)) * Complex.I) := by
    simp [a,← Complex.exp_conj]
  have b : star a * a = 1 := by rw [h]; simp [a,← Complex.exp_add]
  have l : (phase W t)ᴴ = phase W (-t) := by
    have u : Wᴴ = W := by simp [W]
    simp only [phase,conjTranspose_add,conjTranspose_sub,conjTranspose_one,
      conjTranspose_smul,u,show star (Complex.exp ((t:ℂ)*Complex.I)) = _ from h]
  have o : phase W (-t) * phase W t = 1 := by
    have k : W * (1-W) = 0 := by rw [mul_sub,mul_one,w2,sub_self]
    have j : (1-W) * W = 0 := by rw [sub_mul,one_mul,w2,sub_self]
    rw [phase,phase,← h]
    change (1-W+star a • W)*(1-W+a • W) = 1
    simp only [mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,j,k,w2,smul_smul,mul_comm a (star a),b,one_smul,
      smul_zero,add_zero,zero_add]
    rw [mul_sub,mul_one,j,sub_zero,sub_add_cancel]
  have r : T (a • z) = a • (T z * phase W (-t)) := by
    have e : T z * W = constRows := by rw [W,← Matrix.mul_assoc,right,Matrix.one_mul]
    rw [phase,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,e,← h,
      smul_add,smul_smul,mul_comm a,b,one_smul]
    ext i j
    fin_cases j <;> simp [T,constRows,Matrix.mulVec_smul]
  have q : R (a • z) = phase W t * R z * phase W (-t) := by
    rw [R,r,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,b,one_smul,
      conjTranspose_mul,← l,conjTranspose_conjTranspose,R]
    simp only [Matrix.mul_assoc]
  change P (a • z) = _
  rw [P,q,orbit,P,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (phase W (-t)),o,one_mul]

/-- The projected overlap at relative phase π. -/
def halfPlane (z : Pair) := (1 - (2:ℂ) • W) * P z * (1 - (2:ℂ) • W)
def atHalf (z : Pair) := P z * P (-z) * P z

private theorem half {z : Pair} (h : Point z) (p : P (-z) = halfPlane z) :
    N z = P z - (9:ℂ) • atHalf z ∧
    Q z = (9:ℂ) • atHalf z + (1/3:ℂ) • (P z - 1) ∧
    ∀ b s : ℂ, P z * (b • (s • (1:Five) + (4:ℂ) • (1-W))) * P z =
      (b*(s+2)) • P z + (6*b) • atHalf z := by
  have rp : R z * P z = R z := by rw [R, Matrix.mul_assoc, h.support]
  have pr : P z * R z = R z := by
    simpa [R,h.hermitian] using congrArg conjTranspose rp
  have rr : R z * R z = (5:ℂ) • R z - (6:ℂ) • P z := by rw [P]; module
  have pw : P z * W * P z = (1/6:ℂ) • ((5:ℂ) • P z - R z) := by rw [h.recover]; module
  let J := 1 - (2:ℂ) • W
  have a : P z * J * P z = (1/3:ℂ) • (R z - (2:ℂ) • P z) := by
    rw [show J = 1 - (2:ℂ) • W from rfl, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      Matrix.sub_mul, h.projection, Matrix.smul_mul, pw]
    module
  have k : atHalf z = (P z * J * P z) * (P z * J * P z) := by
    rw [show (P z * J * P z) * (P z * J * P z) = (P z * J) * (P z * P z) * (J * P z) by
      simp only [Matrix.mul_assoc], h.projection, atHalf, p]
    simp only [halfPlane, J, Matrix.mul_assoc]
  have t : atHalf z = (1/9:ℂ) • (R z - (2:ℂ) • P z) := by
    rw [k, a]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      rp, pr, rr, h.projection]
    module
  refine ⟨?_, ?_, ?_⟩
  · rw [N, rr, t]
    module
  · rw [Q, N, rr, t]
    module
  · intro b s
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h.projection, pw, t]
    module

private theorem turn (z : Pair) : P (-z) = halfPlane z := by
  have a : phase W Real.pi = 1 - (2:ℂ) • W := by
    rw [phase,Complex.exp_pi_mul_I,neg_one_smul,two_smul]
    abel
  have b : phase W (-Real.pi) = phase W Real.pi := by
    simp [phase,Complex.exp_neg,Complex.exp_pi_mul_I]
  have e := relative z Real.pi
  rw [Complex.exp_pi_mul_I,neg_one_smul,orbit,b,a] at e
  exact e

private theorem rate {z : Pair} (h : Point z) (w : W*W = W) (r : T z * constRowsᴴ = 1) :
    let v := Complex.I • Connection.comm W (P z)
    let Y := (1/6:ℂ) • ((2:ℂ) • P z + N z) - Complex.I • (v * P z)
    N z = (36:ℂ) • (P z * (v*v) * P z) - (8:ℂ) • P z ∧ W = Y * R z * Yᴴ := by
  intro v Y
  have rp : R z * P z = R z := by rw [R, Matrix.mul_assoc, h.support]
  have pr : P z * R z = R z := by simpa [R,h.hermitian] using congrArg conjTranspose rp
  have rr : R z * R z = (5:ℂ) • R z - (6:ℂ) • P z := by rw [P]; module
  have pw : P z * W * P z = (1/6:ℂ) • ((5:ℂ) • P z - R z) := by rw [h.recover]; module
  have y : Y = W * P z := by
    simp only [Y,v,Connection.comm,Matrix.smul_mul,smul_smul,Complex.I_mul_I,neg_one_smul,
      Matrix.sub_mul, Matrix.mul_assoc W, h.projection,pw,N,rr]
    module
  constructor
  · have a : P z * (v*v) * P z = P z * W * P z - (P z * W * P z) * (P z * W * P z) := by
      have pp (B : Five) : P z * (P z * B) = P z * B := by rw [← mul_assoc, h.projection]
      have ww (B : Five) : W * (W * B) = W * B := by rw [← mul_assoc,w]
      simp only [v, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
      simp only [Connection.comm, mul_neg, neg_mul, mul_sub, sub_mul, mul_assoc, pp, ww, h.projection]
      abel
    rw [a,pw,N,rr]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, rp,pr,rr,h.projection]
    module
  · have wh : Wᴴ = W := by simp [W]
    rw [y,conjTranspose_mul,h.hermitian,wh,Matrix.mul_assoc W,pr,← Matrix.mul_assoc,
      Matrix.mul_assoc W,rp,W,Matrix.mul_assoc constRowsᴴ,h.reconstruct,
      Matrix.mul_assoc,← Matrix.mul_assoc (T z),r,Matrix.one_mul]

def total (q : Fin 5 → ℤ) (x : Family.EvenFive) : ℤ := ∑ i, if x.1 i then q i else 0

def counts (q : Fin 5 → ℤ) (values : List ℤ) :=
  values.map fun n => (Finset.univ.filter fun x => total q x = n).card

private theorem levels :
    energy = (5/2:ℂ) • (1 : Five) - W ∧
    (5:ℂ) • ((energy.trace / 5) • (1 : Five) - energy) =
      diagonal (fun i => (hypercharge i : ℂ)) := by
  have t : energy.trace = 21/2 := by norm_num [energy,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]
  rw [fixed,t]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [energy,w,hypercharge,diagonal]

/-- Integer weights are y = 6Y and q = 3Q, hence t = 6T₃. -/
def RelativeTrace : Prop :=
  let y := total hypercharge
  let q := total charge
  let t := fun x => 2*q x-y x
  let a := ∑ x, t x ^ 2
  let b := ∑ x, q x ^ 2
  a = 72 ∧ (∑ x, y x ^ 2) = 120 ∧ b = 48 ∧ (∑ x, t x * y x) = 0 ∧
  (a:ℚ)/36 = 2 ∧ (↑(∑ x : Fin 3 × Family.EvenFive, t x.2 ^ 2) : ℚ)/36 = 6 ∧
  ((a:ℚ)/36)/(b/9) = 3/8

private theorem relativeTrace : RelativeTrace := by
  unfold RelativeTrace
  decide +kernel

structure Facts : Prop where
  modes : ∀ (x : FieldTheory.Vacuum.PolynomialDensity.Round 4 1) j,
    Affine.atPoint x (Affine.mode j) = (T (Affine.chart x.val)).col j
  spectrum : ∀ {z}, unitPoint z → Point z
  split : W = diagonal w ∧ ∀ U : Five, U*energy = energy*U ↔ blocks U
  scale : energy = (5/2:ℂ) • (1 : Five) - W ∧
    (5:ℂ) • ((energy.trace / 5) • (1 : Five) - energy) =
      diagonal (fun i => (hypercharge i : ℂ))
  hypercharges : counts hypercharge [-4,-3,0,1,2,6] = [3,2,1,6,3,1]
  traceRatio : RelativeTrace
  charges : counts charge [-3,-2,-1,0,1,2,3] = [1,3,3,2,3,3,1]
  signed : ∀ q i, Commute (lifted q) (Word.M i) ↔ q i = 0
  normalCharge : ∀ i, (Commute (lifted charge) (Word.M i) ↔ i = 4) ∧
    ¬ Commute (lifted hypercharge) (Word.M i)
  halfTurn : ∀ z, P (-z) = halfPlane z
  half : ∀ {z}, unitPoint z →
    N z = P z - (9:ℂ) • atHalf z ∧
    Q z = (9:ℂ) • atHalf z + (1/3:ℂ) • (P z - 1) ∧
    ∀ b s : ℂ, P z * (b • (s • (1:Five) + (4:ℂ) • (1-W))) * P z =
      (b*(s+2)) • P z + (6*b) • atHalf z
  recoverR : ∀ z, R z = (3:ℂ) • P z - N z
  rate : ∀ {z}, unitPoint z →
    let v := Complex.I • Connection.comm W (P z)
    let Y := (1/6:ℂ) • ((2:ℂ) • P z + N z) - Complex.I • (v * P z)
    N z = (36:ℂ) • (P z * (v*v) * P z) - (8:ℂ) • P z ∧ W = Y * R z * Yᴴ
  phaseFlow : ∀ z (t : ℝ), HasDerivAt (fun u : ℝ => P (Complex.exp (u * Complex.I) • z))
    (Complex.I • comm W (P (Complex.exp (t * Complex.I) • z))) t

private theorem facts : Facts where
  modes := by
    intro x j
    rw [Affine.facts.columns]
    ext i
    fin_cases j <;> simp [Matrix.col,T,Matrix.one_apply,eq_comm]
  spectrum := spectral
  split := by
    refine ⟨fixed,fun U => ?_⟩
    rw [levels.1,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      Matrix.one_mul,sub_right_inj,central]
  scale := levels
  hypercharges := by decide +kernel
  traceRatio := relativeTrace
  charges := by decide +kernel
  signed := neutral
  normalCharge := by
    intro i
    refine ⟨(neutral charge i).trans ?_,mt (neutral hypercharge i).mp ?_⟩
    all_goals fin_cases i <;> norm_num [charge,hypercharge]
  halfTurn := turn
  half := fun h => half (spectral h) (turn _)
  recoverR := by intro z; rw [P,N]; module
  rate := fun h => rate (spectral h) w2 (right _)
  phaseFlow := by
    intro z t
    simp_rw [relative]
    exact Connection.facts.time w2 (P z) t

end
end Physics.Gauge

/-! ## Return of the visible amplitudes and the complementary triplet -/
namespace Physics.Clock
noncomputable section
open Matrix Gauge
set_option maxHeartbeats 750000

open PlaneRead in
private theorem marked (x : Fin 4 → ℝ) :
    Affine.chart ((trim Single.standard 0 - B Single.standard 0) *ᵥ x) =
      Complex.I • Affine.chart x := by
  funext i
  simp only [B,Matrix.sub_mulVec,← Matrix.mulVec_mulVec]
  fin_cases i <;> apply Complex.ext <;>
    simp [Affine.chart,PlaneRead.entry,nxt,-Matrix.mulVec_mulVec]

def phase (x : ℝ) := Complex.exp (x * Complex.I)
def period := 4 * Real.pi / 3
def visible (t s : ℝ) : Five :=
  phase (5*t/2+s) • (1 : Five) + (phase (3*t/2) - phase (5*t/2+s)) • W
def other (t s : ℝ) := phase (5*t/2-s)

private theorem add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase,add_mul,Complex.exp_add]

private theorem root : phase (7*period/2) = Grade.omega3 := by
  rw [show 7*period/2 = 2*Real.pi + (2*Real.pi + (Real.pi/3 + Real.pi/3)) by unfold period; ring,
    add,add,add,show phase (2*Real.pi) = 1 by simp [phase,Complex.exp_two_pi_mul_I]]
  simp only [phase,Complex.exp_ofReal_mul_I,Real.cos_pi_div_three,Real.sin_pi_div_three]
  simp only [
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Grade.omega3]
  have h : (↑(Real.sqrt 3):ℂ)^2 = 3 := by rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num
  linear_combination (Real.sqrt 3 : ℂ)^2 / 4 * Complex.I_sq - h / 4

private theorem multiples (t : ℝ) : phase (3*t/2) = 1 ↔ ∃ n : ℤ, t = n*period := by
  rw [phase,Complex.exp_eq_one_iff]
  apply exists_congr
  intro n
  constructor
  · intro h
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ Complex.I_ne_zero
    unfold period
    push_cast at h ⊢
    linear_combination 2/3*h
  · rintro rfl; unfold period; push_cast; ring

private theorem phases {t s : ℝ} (h : phase (t+s) = 1) :
    visible t s = phase (3*t/2) • (1 : Five) ∧ other t s = phase (7*t/2) := by
  constructor
  · rw [visible,show 5*t/2+s = 3*t/2+(t+s) by ring,add,h,mul_one,sub_self,zero_smul,add_zero]
  · rw [other,show 7*t/2 = (5*t/2-s)+(t+s) by ring,add,h,mul_one]

private theorem preserve {z : Pair} (r : Connection.comm W (P z) ≠ 0) (t s : ℝ) :
    Commute (visible t s) (P z) ↔ phase (t+s) = 1 := by
  unfold Connection.comm at r
  rw [Commute,SemiconjBy,visible,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,add_right_inj,
    ← sub_eq_zero,← smul_sub,smul_eq_zero,or_iff_left r,sub_eq_zero,
    show 5*t/2+s = 3*t/2+(t+s) by ring,add]
  exact ⟨fun h => mul_left_cancel₀ (show phase (3*t/2) ≠ 0 from Complex.exp_ne_zero _) (by rw [mul_one]; exact h.symm),fun h => by rw [h,mul_one]⟩

structure Facts : Prop where
  generator : ∀ x : Fin 4 → ℝ,
    Affine.chart ((PlaneRead.trim Single.standard 0 - PlaneRead.B Single.standard 0) *ᵥ x) =
      Complex.I • Affine.chart x
  plane : ∀ {z}, unitPoint z → ∀ t s, Commute (visible t s) (P z) ↔ phase (t+s) = 1
  circle : ∀ {t s}, phase (t+s) = 1 →
    visible t s = phase (3*t/2) • (1 : Five) ∧ other t s = phase (7*t/2)
  amplitudes : ∀ z {t s}, phase (t+s) = 1 →
    (T z * visible t s = T z ↔ ∃ n : ℤ, t = n*period)
  first : 0 < period ∧ ∀ z (t s : ℝ), 0 < t → phase (t+s) = 1 → T z * visible t s = T z → period ≤ t
  grading : visible period (-period) = 1 ∧ other period (-period) = Grade.omega3
  returns : ∀ n : ℤ, ∀ s, phase (n*period+s) = 1 → other (n*period) s = Grade.omega3 ^ n

private theorem facts : Facts := by
  have a (z : Pair) {t s : ℝ} (h : phase (t+s) = 1) :
      T z * visible t s = T z ↔ ∃ n : ℤ, t = n*period := by
    rw [(phases h).1,Matrix.mul_smul,Matrix.mul_one,← multiples]
    constructor
    · intro e
      have d := congrFun (congrFun e 0) 3
      simpa [T] using d
    · intro e; rw [e,one_smul]
  have hp : 0 < period := by unfold period; positivity
  refine ⟨marked,?_,fun h => phases h,a,⟨hp,?_⟩,?_,?_⟩
  · intro z u
    refine preserve ?_
    intro e
    have k := (Gauge.facts.spectrum u).response
    rw [e] at k
    norm_num at k
  · intro z t s t0 h e
    obtain ⟨n,rfl⟩ := (a z h).mp e
    have g := pos_of_mul_pos_left t0 hp.le
    exact le_mul_of_one_le_left hp.le (by exact_mod_cast Int.add_one_le_of_lt (show 0 < n by exact_mod_cast g))
  · obtain ⟨l,r⟩ := phases (t := period) (s := -period) (by simp [phase])
    rw [l,r,root,(multiples period).mpr ⟨1,by simp⟩,one_smul]
    exact ⟨rfl,rfl⟩
  · intro n s h
    rw [(phases h).2,← root,phase,phase,← Complex.exp_int_mul]
    congr 1; push_cast; ring

end
end Physics.Clock

/-! ## The two clocks on the exceptional lattice
Coordinates are doubled, in colour, weak and family order. -/
namespace Physics.TwoClocks
noncomputable section

abbrev Weight := Fin 8 → ℤ
def Lattice (x : Fin 8 → ℤ) : Prop :=
  (∀ i, x i % 2 = x 0 % 2) ∧ (∑ i, x i) % 4 = 0

def high (x : Weight) := x 0 + x 1 + x 2 + x 5 + x 6 + x 7
def low (x : Weight) := x 3 + x 4
def K (x : Weight) := (5 * high x + 3 * low x) / 4
def joint (x : Weight) := (x 5 + x 6 + x 7 + 3 * (x 0 % 2)) / 2
def electric (x : Weight) := (∑ i, Gauge.charge i * x (i.castAdd 3)) / 2
/-- The spare triple has frequencies -4 at j, 5 at k and -1 elsewhere. -/
def spare (x : Weight) (j k : Fin 3) :=
  (6*x (k.natAdd 5) - 3*x (j.natAdd 5) - (x 5 + x 6 + x 7)) / 2

private theorem integral {x : Weight} (h : Lattice x) :
    4*K x = 5*high x + 3*low x ∧ 2*electric x = -x 0-x 1-x 2+3*x 3 ∧
    2*joint x = x 5+x 6+x 7+3*(x 0 % 2) ∧ (K x + electric x - joint x) % 3 = 0 := by
  obtain ⟨p,t⟩ := h
  norm_num [Fin.sum_univ_succ] at t
  have c := p 3
  have k : 4*K x = 5*high x + 3*low x := by
    have d := p 4
    unfold K low high
    omega
  have q : 2*electric x = -x 0-x 1-x 2+3*x 3 := by
    have a := p 1; have b := p 2
    norm_num [electric,Gauge.charge,Fin.sum_univ_succ,Fin.castAdd]
    omega
  have j : 2*joint x = x 5+x 6+x 7+3*(x 0 % 2) := by
    have e := p 5; have f := p 6; have g := p 7
    unfold joint
    omega
  refine ⟨k,q,j,?_⟩
  unfold high low at k
  omega

def band (n : ℤ) := n = -5 ∨ n = 1 ∨ n = 4

def quadratic : List Weight := (List.finRange 8).flatMap fun i =>
  ((List.finRange 8).filter (i < ·)).flatMap fun j =>
    [(2,2),(2,-2),(-2,2),(-2,-2)].map fun (a,b) k => if k = i then a else if k = j then b else 0

def occupation : List Weight :=
  ((List.range 256).map fun n (i : Fin 8) => if n.testBit i.val then (1:ℤ) else -1).filter
    fun x => decide ((∑ i, x i) % 4 = 0)

def shell := quadratic ++ occupation
def spectrum (f : Weight → ℤ) (levels : List ℤ) :=
  let entries := List.replicate 8 0 ++ shell.map f
  levels.map fun n => entries.count n

/-- Encode the word or the two ordered masks (support, positive signs).
Strict increase certifies distinctness with just 239 comparisons. -/
private def code (x : Weight) : ℤ :=
  if x 0 % 2 = 1 then ∑ i, if x i = 1 then (2:ℤ)^i.val else 0
  else -∑ i, (if x i = 0 then 0 else if x i > 0 then 257 else 256 : ℤ) * 2^(7-i.val)

private theorem covers {x : Weight} (p : Lattice x) (h : ∑ i, x i ^ 2 = 8) : x ∈ shell := by
  rw [shell,List.mem_append]
  by_cases w : x 0 % 2 = 1
  · right
    have pos (i : Fin 8) (_ : i ∈ Finset.univ) : (1:ℤ) ≤ x i ^ 2 := by
      have ne : x i ≠ 0 := by have e := p.1 i; omega
      have := sq_pos_of_ne_zero ne
      omega
    have eq := (Finset.sum_eq_sum_iff_of_le pos).mp (by simp [h])
    have bits : ∀ b : Grade.Bits 8, let n := ∑ i, if b i then (2:ℕ)^i.val else 0
                  n < 256 ∧ ∀ i : Fin 8, n.testBit i.val = b i := by decide +kernel
    obtain ⟨hn,hb⟩ := bits (fun i => decide (x i = 1))
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,List.mem_range.mpr hn,?_⟩,decide_eq_true p.2⟩
    funext i
    rw [hb]
    rcases sq_eq_one_iff.mp (eq i (Finset.mem_univ _)).symm with e|e <;> simp [e]
  · left
    have pts (i : Fin 8) : x i = 0 ∨ x i = 2 ∨ x i = -2 := by
      have e := p.1 i
      have sq : x i ^ 2 ≤ 8 := (Finset.single_le_sum (fun j _ => sq_nonneg (x j))
        (Finset.mem_univ i)).trans_eq h
      have hi : x i < 3 := by nlinarith
      have lo : -3 < x i := by nlinarith
      omega
    let s := Finset.univ.filter (fun i => x i ≠ 0)
    have size : (s.card:ℤ)*4 = 8 := by
      calc
        _ = ∑ _i ∈ s, (4:ℤ) := by simp
        _ = ∑ i, x i ^ 2 := by
          unfold s; rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i _
          rcases pts i with e|e|e <;> norm_num [e]
        _ = _ := h
    obtain ⟨i,j,lt,e⟩ : ∃ i j, i < j ∧ s = {i,j} := by
      obtain ⟨a,b,ab,d⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
      exact (lt_or_gt_of_ne ab).elim (fun r => ⟨_,_,r,d⟩) (fun r => ⟨_,_,r,d.trans (by ext; simp [or_comm])⟩)
    have onPair (k) : x k ≠ 0 ↔ k = i ∨ k = j := by
      have t : k ∈ s ↔ k ∈ ({i,j} : Finset _) := by rw [e]
      simpa [s] using t
    refine List.mem_flatMap.mpr ⟨_,List.mem_finRange i,List.mem_flatMap.mpr
      ⟨_,List.mem_filter.mpr ⟨List.mem_finRange j,decide_eq_true lt⟩,List.mem_map.mpr ⟨(x i,x j),?_,?_⟩⟩⟩
    · have a := (pts i).resolve_left ((onPair i).mpr (.inl rfl))
      have b := (pts j).resolve_left ((onPair j).mpr (.inr rfl))
      rcases a with a|a <;> rcases b with b|b <;> simp [a,b]
    · funext k
      by_cases a : k = i
      · simp [a]
      by_cases b : k = j
      · simp [b,lt.ne']
      simp [a,b,not_ne_iff.mp (mt (onPair k).mp (by simp [a,b]))]

structure Statement : Prop where
  distinct : shell.Nodup
  roots : ∀ x, x ∈ shell ↔ Lattice x ∧ (∑ i, x i ^ 2) = 8
  size : quadratic.length = 112 ∧ occupation.length = 128
  levels : spectrum K [-9,-6,-5,-4,-3,-1,0,1,3,4,5,6,9] = [1,1,27,27,1,27,80,27,1,27,27,1,1]
  cells : spectrum (fun x => 3*(K x % 3) + joint x % 3) [0,1,2,3,4,5,6,7,8] =
    [32,27,27,27,27,27,27,27,27]
  words : ((occupation.map K).filter (fun n => n % 3 == 1)).length = 42 ∧
    ((occupation.map joint).filter (fun n => n % 3 == 2)).length = 48
  energy : ∀ x, Lattice x →
    (4:ℂ) * K x = 2 * (∑ i, Gauge.energy i i * x (i.castAdd 3)) + 5*(x 5 + x 6 + x 7)
  occupation : ∀ b : Grade.Bits 8, joint (fun i => if b i then 1 else -1) =
    Grade.count (fun j : Fin 3 => b (j.natAdd 5))
  turn : ∀ x, Lattice x →
    Grade.omega3 ^ (K x + electric x) = Clock.other Clock.period (-Clock.period) ^ joint x
  combined : ∀ x, Lattice x → ∀ j k,
    Grade.omega3 ^ (K x + spare x j k) = Grade.omega3 ^ (-electric x)
  conserved : ∀ x y z, Lattice x → Lattice y → Lattice z → x+y+z = 0 →
    K x + K y + K z = 0 ∧ electric x + electric y + electric z = 0 ∧ (joint x + joint y + joint z) % 3 = 0
  bands : ∀ x ∈ shell, K x % 3 = 1 ↔ band (K x)
  cubic : ∀ a b c, band a → band b → band c → (a+b+c = 0 ↔ a ≠ b ∧ b ≠ c ∧ c ≠ a)

private theorem proved (hc : Clock.Facts) (hg : Grade.Facts) : Statement := by
  have eq (a b : ℤ) (h : (a-b)%3 = 0) : Grade.omega3^a = Grade.omega3^b := by
    rw [show a = 3*((a-b)/3)+b by omega, zpow_add₀ (show Grade.omega3 ≠ 0 by
      intro e; have d := hg.root.1; simp [e] at d), zpow_mul, show Grade.omega3^(3:ℤ) = 1 by
        exact hg.root.1, one_zpow, one_mul]
  constructor
  · apply List.Nodup.of_map code
    apply List.Pairwise.nodup (r := (· < ·))
    apply List.IsChain.pairwise
    decide +kernel
  · have ok : ∀ x ∈ shell, Lattice x ∧ (∑ i, x i ^ 2) = 8 := by unfold Lattice; decide +kernel
    exact fun x => ⟨ok x,fun h => covers h.1 h.2⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x h
    have k := (integral h).1
    have e : (4:ℂ) * K x = 5 * (high x:ℂ) + 3 * low x := by exact_mod_cast k
    rw [e]
    norm_num [Gauge.energy, Fin.sum_univ_succ, Matrix.diagonal, Fin.castAdd, high, low]
    ring
  · decide +kernel
  · intro x h
    rw [hc.grading.2]
    exact eq _ _ (integral h).2.2.2
  · intro x h j k
    obtain ⟨_,_,a,b⟩ := integral h
    have p := h.1 (j.natAdd 5)
    apply eq
    unfold spare
    omega
  · intro x y z a b c h
    have e : z = -(x+y) := eq_neg_of_add_eq_zero_right h
    subst z
    obtain ⟨kx,qx,_,jx⟩ := integral a
    obtain ⟨ky,qy,_,jy⟩ := integral b
    obtain ⟨kz,qz,_,jz⟩ := integral c
    simp only [high, low, Pi.add_apply, Pi.neg_apply] at kx ky kz qz
    omega
  · unfold band; decide +kernel
  · unfold band
    omega

end
end Physics.TwoClocks

/-! ## Neutral exchange, the alternating contraction and scalar matching -/
namespace Physics.Pairing
noncomputable section
open scoped Matrix
set_option maxHeartbeats 900000
local notation "M" => Matrix (Fin 3) (Fin 3) ℂ

/-- The three clock families, in increasing frequency order. -/
def K : M := Matrix.diagonal ![-5,1,4]
def P : M := Matrix.diagonal ![0,1,0]
def Y : M := Matrix.diagonal ![1/6,-5/6,1/6]
def neutral (U : M) := (1-P)*U

/-- Three slices of the alternating family tensor. -/
def alt : Fin 3 → M :=
  ![!![0,0,0; 0,0,1; 0,-1,0], !![0,0,-1; 0,0,0; 1,0,0], !![0,1,0; -1,0,0; 0,0,0]]

/-- Multiplicity factor of the pairing. The five visible indices are spectators. -/
def L (S : M) : Matrix (Fin 3 × Fin 3) (Fin 3) ℂ :=
  fun ji k => (Sᵀ * alt ji.1) ji.2 k

/-- Positive right normalization of the multiplicity factor. -/
def normal (s : ℝ) : M := Matrix.diagonal ![Real.sqrt s,Real.sqrt (s/2),Real.sqrt s]

private theorem gram_general (S : M) :
    (L S)ᴴ * L S = (S*Sᴴ).trace • (1 : M) - S*Sᴴ := by
  have t : (Sᵀ)ᴴ * Sᵀ = (S*Sᴴ)ᵀ := (Matrix.transpose_mul _ _).symm
  have h : (L S)ᴴ * L S = ∑ i, (Sᵀ * alt i)ᴴ * (Sᵀ * alt i) := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]
    rfl
  rw [h]
  simp_rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (Sᵀ)ᴴ, t]
  generalize S*Sᴴ = G
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_three,Matrix.mul_apply,alt,Matrix.one_apply,Matrix.trace] <;> abel

private theorem gram_iff (S : M) : (L S)ᴴ * L S = 1+P ↔ S*Sᴴ = 1-P := by
  rw [gram_general]
  constructor
  · intro h
    have t := congrArg Matrix.trace h
    rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_add,Matrix.trace_one,
      Fintype.card_fin,smul_eq_mul] at t
    norm_num [P,Matrix.trace_diagonal,Fin.sum_univ_three] at t
    have x : (S*Sᴴ).trace = 2 := by linear_combination t/2
    rw [x,two_smul] at h
    rw [← sub_sub_cancel (1+1) (S*Sᴴ), h]
    abel
  · intro e
    rw [e,show (1-P).trace = 2 by
      norm_num [P,Matrix.trace,Fin.sum_univ_three,Matrix.one_apply], two_smul]
    abel

open scoped ComplexOrder Kronecker
local notation "I₅" => (1 : Matrix (Fin 5) (Fin 5) ℂ)
local notation "F" => Matrix (Fin 3 × Fin 5) (Fin 3 × Fin 5) ℂ

private theorem weights : 1+P = Matrix.diagonal ![1,2,1] := by
  rw [P,← Matrix.diagonal_one, Matrix.diagonal_add]
  congr 1; funext i; fin_cases i <;> norm_num

/-- The skew form in the 15, 45 and 21 coordinates of the three packets. -/
def extended (S : M) :
    Matrix (((Fin 3 × Fin 3) × Fin 5) ⊕ Fin 21) (Fin 3 × Fin 5) ℂ :=
  fun | .inl i => (L S ⊗ₖ I₅) i | .inr _ => fun _ => 0

def skew (S : M) := Matrix.fromBlocks 0 (-(extended S)ᵀ) (extended S) 0

open Polynomial (X)

def Spectrum (S : M) : Prop :=
  let G := (skew S)ᴴ * skew S
  G.charpoly = X^51 * (X-1)^20 * (X-2)^10

private theorem spectrum {S : M} (g : (L S)ᴴ * L S = 1+P) : Spectrum S := by
  let A := extended S
  let T := Aᴴ * A
  let B := A * Aᴴ
  have e : T = (1+P) ⊗ₖ I₅ := by
    have x : T = (L S ⊗ₖ I₅)ᴴ * (L S ⊗ₖ I₅) := by
      ext i j
      rw [show T = Aᴴ*A by rfl, Matrix.mul_apply, Fintype.sum_sum_type]
      simp [A,extended, Matrix.mul_apply]
    rw [x,Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one,one_mul,g]
  have c : (skew S)ᴴ * skew S = Matrix.fromBlocks T 0 0 Bᵀ := by
    simp [skew,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,
      T,B,A, Matrix.transpose_mul]
    rfl
  unfold Spectrum
  dsimp only
  rw [c]
  have h : T.charpoly = (X-1)^10 * (X-2)^5 := by
    rw [e,weights,← Matrix.diagonal_one,Matrix.diagonal_kronecker_diagonal,Matrix.charpoly_diagonal,
      Fintype.prod_prod_type, Fin.prod_univ_three]
    norm_num [map_ofNat]
    exact (show ∀ u v : Polynomial ℂ, u^5*v^5*u^5=u^10*v^5 by intros; ring) _ _
  have q := Matrix.charpoly_mul_comm_of_le A Aᴴ (by norm_num)
  norm_num only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at q
  rw [Matrix.charpoly_fromBlocks_zero₁₂,Matrix.charpoly_transpose]
  exact Eq.trans (congrArg₂ (· * ·) h (q.trans (congrArg (X^51 * ·) h))) (by
    exact (show ∀ u v w : Polynomial ℂ, u^10*v^5*(w^51*(u^10*v^5))=w^51*u^20*v^10 by
      intros; ring) _ _ _)

open scoped Matrix.Norms.Operator MatrixOrder in
private theorem polar {S : M} (g : (L S)ᴴ * L S = 1+P)
    {s : ℝ} (hs : 0 < s) (X : F) :
    (X.PosSemidef ∧ (L S ⊗ₖ I₅ * X)ᴴ * (L S ⊗ₖ I₅ * X) = (s : ℂ) • (1 : F)) ↔
      X = normal s ⊗ₖ I₅ := by
  have n : (normal s).PosSemidef := by
    rw [normal, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp
    positivity
  have f : (1+P).PosDef := by
    rw [weights, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have m : normal s * (1+P) * normal s = (s : ℂ) • (1 : M) := by
    rw [weights,normal,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one,← Matrix.diagonal_smul,Matrix.diagonal_injective.eq_iff]
    have x : (Real.sqrt s : ℂ)^2 = s := by exact_mod_cast Real.sq_sqrt hs.le
    have y : (Real.sqrt (s/2) : ℂ)^2 = (s : ℂ) / 2 := by
      exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ s/2)
    funext i
    fin_cases i
    · change (Real.sqrt s : ℂ) * 1 * (Real.sqrt s : ℂ) = (s : ℂ) * 1
      linear_combination x
    · change (Real.sqrt (s/2) : ℂ) * 2 * (Real.sqrt (s/2) : ℂ) = (s : ℂ) * 1
      linear_combination 2*y
    · change (Real.sqrt s : ℂ) * 1 * (Real.sqrt s : ℂ) = (s : ℂ) * 1
      linear_combination x
  have e : (normal s ⊗ₖ I₅) * ((1+P) ⊗ₖ I₅) * (normal s ⊗ₖ I₅) = (s : ℂ) • (1 : F) := by
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,m,one_mul, one_mul,
      Matrix.smul_kronecker,Matrix.one_kronecker_one]
  -- Reverse the inverse to place the two copies of B together.
  have turn (B : F) (b : B * ((1+P) ⊗ₖ I₅) * B = (s : ℂ) • (1 : F)) :
      B * B * ((1+P) ⊗ₖ I₅) = (s : ℂ) • (1 : F) := by
    have z : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have t : ((s : ℂ)⁻¹ • (B * ((1+P) ⊗ₖ I₅))) * B = 1 := by
      rw [Matrix.smul_mul,b,inv_smul_smul₀ z]
    have k := mul_eq_one_comm.mp t
    rw [Matrix.mul_smul, ← mul_assoc] at k
    simpa only [smul_inv_smul₀ z] using congrArg ((s : ℂ) • ·) k
  have p : (normal s ⊗ₖ I₅).PosSemidef := n.kronecker Matrix.PosSemidef.one
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (L S ⊗ₖ I₅)ᴴ,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,Matrix.conjTranspose_one,
    one_mul,g]
  constructor
  · rintro ⟨h,a⟩
    rw [h.isHermitian.eq] at a
    have u : ((1+P) ⊗ₖ I₅).PosDef := f.kronecker Matrix.PosDef.one
    have t := u.isUnit.mul_left_inj.mp ((turn X a).trans (turn _ e).symm)
    exact (CFC.sqrt_unique t h.nonneg).symm.trans (CFC.sqrt_unique rfl p.nonneg)
  · rintro rfl
    exact ⟨p, by rw [p.isHermitian.eq,e]⟩

private theorem recover {D : M} (h : Dᴴ = D) (t : D.trace = 0) (e : (1-P)*D = 0) :
    D = 0 := by
  have row (i j : Fin 3) (hi : i ≠ 1) : D i j = 0 := by
    rw [sub_mul,one_mul] at e
    have q := congrFun (congrFun e i) j
    fin_cases i <;> simp [P,Matrix.diagonal_mul] at q hi ⊢ <;> assumption
  ext i j
  by_cases a : i = 1
  · subst i
    by_cases b : j = 1
    · subst j
      simpa [Matrix.trace, Fin.sum_univ_three, row 0 0 (by decide), row 2 2 (by decide)] using t
    rw [← h, Matrix.conjTranspose_apply,row j 1 b,star_zero, Matrix.zero_apply]
  exact row i j a

private theorem compensate (U : M) (l : Uᴴ * U = 1) (r : U * Uᴴ = 1) (X : M) :
    (Xᴴ = X ∧ X.trace = 0 ∧ K * neutral U = neutral U * X) ↔ X = Uᴴ * K * U := by
  have kh : Kᴴ = K := by
    rw [K, Matrix.diagonal_conjTranspose, Matrix.diagonal_injective.eq_iff]
    funext i
    fin_cases i <;> simp
  have kt : K.trace = 0 := by norm_num [K,Matrix.trace_diagonal,Fin.sum_univ_three]
  have k : K*(1-P) = (1-P)*K := by
    rw [mul_sub,sub_mul,one_mul,mul_one,K,P,Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    simp [mul_comm]
  constructor
  · rintro ⟨h,t,e⟩
    have eq : U*X*Uᴴ = K := by
      apply sub_eq_zero.mp
      apply recover
      · simp [h,kh, Matrix.conjTranspose_mul, mul_assoc]
      · rw [Matrix.trace_sub, Matrix.trace_mul_comm, ← mul_assoc, l, one_mul,t,kt,sub_zero]
      · rw [mul_sub, ← mul_assoc, ← mul_assoc, ← neutral, ← e, mul_assoc,neutral,mul_assoc, r,
          mul_one, k, sub_self]
    rw [← eq, ← mul_assoc, ← mul_assoc, l, one_mul,mul_assoc,l,mul_one]
  · rintro rfl
    refine ⟨by simp [kh,Matrix.conjTranspose_mul,mul_assoc],?_,?_⟩
    · rw [Matrix.trace_mul_comm,← mul_assoc,r,one_mul,kt]
    · rw [neutral, ← mul_assoc, k, mul_assoc, mul_assoc (1-P) U,
        ← mul_assoc U, ← mul_assoc U, r, one_mul]

/-- Reciprocal transport fixes the Gram matrix on the nonzero clock levels.
The squared levels separate the axes, even for a clock of mixed sign. -/
private theorem support (X D : M) (d : Fin 3 → ℂ) (e : D = Matrix.diagonal d)
    (sep : ∀ i j, i ≠ j → d i * d i ≠ d j * d j)
    (h : (X * Xᴴ) * D * (X * Xᴴ) = D) : D * (X * Xᴴ) = D := by
  let G := X * Xᴴ
  change G * D * G = D at h
  have q : G * (D * D) = D * D * G := by
    calc
      _ = G * (D * (G * D * G)) := by rw [h]
      _ = G * D * G * D * G := by simp only [mul_assoc]
      _ = _ := by rw [h]
  have c : G * D = D * G := by
    ext i j
    have t := congrFun (congrFun q i) j
    rw [e,Matrix.diagonal_mul_diagonal,Matrix.mul_diagonal,Matrix.diagonal_mul] at t
    rw [e,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases a : i = j
    · rw [a,mul_comm]
    have z : G i j = 0 := by
      by_contra n
      exact sep i j a (mul_left_cancel₀ n (by rw [t,mul_comm]))
    rw [z,mul_zero,zero_mul]
  have u : (1+G).PosDef := Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_self_mul_conjTranspose X)
  change D * G = D
  apply u.isUnit.mul_right_inj.mp
  rw [add_mul,add_mul,one_mul,one_mul,← mul_assoc G D G,h,c,add_comm]

private theorem reciprocal (X : M) :
    X * (Xᴴ * K * X) * Xᴴ = K ↔ Xᴴ * X = 1 ∧ X * Xᴴ = 1 := by
  constructor
  · intro h
    have q := support X K ![-5,1,4] rfl (by
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num) (by simpa only [mul_assoc] using h)
    have u : IsUnit K := by
      rw [K,Matrix.isUnit_diagonal,Pi.isUnit_iff]
      intro i
      fin_cases i <;> norm_num [isUnit_iff_ne_zero]
    have v := u.mul_right_inj.mp (q.trans (mul_one K).symm)
    exact ⟨mul_eq_one_comm.mp v,v⟩
  · rintro ⟨_,r⟩
    rw [← mul_assoc, ← mul_assoc,r,one_mul,mul_assoc,r,mul_one]

/-- The return equation and the intertwinement of the completed clock are
independent characterizations of the neutral partial isometry. -/
private theorem neutral_tests (S : M) :
    (P*S = 0 ∧ (S*Sᴴ)*(K-1)*(S*Sᴴ) = K-1 ↔ S*Sᴴ = 1-P) ∧
    (P*S = 0 ∧ (∃ T : M, S*T = 1-P) ∧
      K*S = S*(Sᴴ*K*S + (1 - Sᴴ*S)) ↔ S*Sᴴ = 1-P) := by
  have d : K-1 = Matrix.diagonal ![-6,0,3] := by
    rw [K,← Matrix.diagonal_one,Matrix.diagonal_sub,Matrix.diagonal_injective.eq_iff]
    funext i
    fin_cases i <;> norm_num
  have u : (K-1)*(1-P) = K-1 ∧ (1-P)*(K-1) = K-1 := by
    rw [d,P,← Matrix.diagonal_one,Matrix.diagonal_sub,
      Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    constructor <;> rw [Matrix.diagonal_injective.eq_iff] <;>
      funext i <;> fin_cases i <;> norm_num
  have ps (e : S*Sᴴ = 1-P) : P*S = 0 := by
    rw [← Matrix.mul_self_mul_conjTranspose_eq_zero,e,mul_sub,mul_one,P,
      Matrix.diagonal_mul_diagonal,sub_eq_zero,Matrix.diagonal_injective.eq_iff]
    funext i
    fin_cases i <;> norm_num
  have sat (p : P*S = 0) (q : (K-1)*(S*Sᴴ) = K-1) : S*Sᴴ = 1-P := by
    have z : P*(S*Sᴴ) = 0 := by rw [← mul_assoc,p,zero_mul]
    ext i j
    have t := congrFun (congrFun q i) j
    have a := congrFun (congrFun z i) j
    rw [d,Matrix.diagonal_mul] at t
    rw [P,Matrix.diagonal_mul] at a
    fin_cases i <;> fin_cases j <;> norm_num [P,Matrix.diagonal_apply,Matrix.one_apply] at a t ⊢ <;>
      assumption
  have f : K*S = S*(Sᴴ*K*S + (1 - Sᴴ*S)) ↔ (K-1)*S = S*Sᴴ*(K-1)*S := by
    simp only [mul_add,sub_mul,mul_sub,mul_assoc,one_mul,mul_one]
    rw [sub_eq_iff_eq_add]
    abel_nf
  rw [f]
  refine ⟨⟨?_,fun e => ⟨ps e,by rw [e,u.2,u.1]⟩⟩,⟨?_,fun e => ⟨ps e,⟨Sᴴ,e⟩,by rw [e,u.2]⟩⟩⟩
  · rintro ⟨p,h⟩
    exact sat p (support S (K-1) ![-6,0,3] d (by
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num) h)
  · rintro ⟨p,⟨T,g⟩,z⟩
    have q : K-1 = S*Sᴴ*(K-1) := by
      simpa only [mul_assoc,g,u.1] using congrArg (·*T) z
    have dh : (K-1)ᴴ = K-1 := by
      rw [d,Matrix.diagonal_conjTranspose,Matrix.diagonal_injective.eq_iff]
      funext i
      fin_cases i <;> simp
    apply sat p
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,dh] using
      congrArg Matrix.conjTranspose q.symm

/-- The traceless intertwinement test forces the full neutral range. -/
private theorem trace_iff (S : M) :
    P*S = 0 ∧ K*S = S*(Sᴴ*K*S + (1 - Sᴴ*S)) ∧
      (Sᴴ*K*S + (1 - Sᴴ*S)).trace = 0 ↔ S*Sᴴ = 1-P := by
  let G := S*Sᴴ
  let D := K-1
  have d : D = Matrix.diagonal ![-6,0,3] := by
    rw [show D = K-1 from rfl,K,← Matrix.diagonal_one,Matrix.diagonal_sub,
      Matrix.diagonal_injective.eq_iff]
    funext i
    fin_cases i <;> norm_num
  have tr : (Sᴴ*K*S + (1 - Sᴴ*S)).trace = 3 + (D*G).trace := by
    rw [show Sᴴ*K*S + (1 - Sᴴ*S) = 1+Sᴴ*(D*S) by
      simp only [D,sub_mul,one_mul,mul_sub,mul_assoc]; abel,
      Matrix.trace_add,Matrix.trace_one,Fintype.card_fin,Matrix.trace_mul_comm Sᴴ,mul_assoc]
    norm_num [G]
  have f : K*S = S*(Sᴴ*K*S + (1 - Sᴴ*S)) ↔ D*S = G*D*S := by
    simp only [D,G,mul_add,sub_mul,mul_sub,mul_assoc,one_mul,mul_one]
    rw [sub_eq_iff_eq_add]
    abel_nf
  rw [f,tr]
  change _ ↔ G = 1-P
  constructor
  · rintro ⟨p,h,t⟩
    have m : P*G = 0 := by rw [show G = S*Sᴴ from rfl,← mul_assoc,p,zero_mul]
    have q : D*G = G*D*G := by simpa only [G,mul_assoc] using congrArg (·*Sᴴ) h
    have dh : Dᴴ = D := by
      rw [d,Matrix.diagonal_conjTranspose,Matrix.diagonal_injective.eq_iff]
      funext i; fin_cases i <;> simp
    have gh : Gᴴ = G := by simp [G]
    have c : D*G = G*D := by
      have r := congrArg Matrix.conjTranspose q
      rw [q]
      simpa only [Matrix.conjTranspose_mul,dh,gh,mul_assoc] using r.symm
    have diag : G = Matrix.diagonal ![G 0 0,0,G 2 2] := by
      ext i j
      have e := congrFun (congrFun c i) j
      have z := congrFun (congrFun m i) j
      rw [d,Matrix.diagonal_mul,Matrix.mul_diagonal] at e
      rw [P,Matrix.diagonal_mul] at z
      by_cases h : i = j
      · subst j
        fin_cases i <;> simp at z ⊢
        exact z
      rw [Matrix.diagonal_apply_ne _ h]
      by_contra n
      have eq := mul_right_cancel₀ n (e.trans (mul_comm _ _))
      fin_cases i <;> fin_cases j <;> first | exact h rfl | norm_num at eq
    rw [d,diag,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal,Matrix.diagonal_injective.eq_iff] at q
    rw [d,diag,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Fin.sum_univ_three] at t
    have a := congrFun q 0
    have b := congrFun q 2
    norm_num at a b t
    have u : G 0 0 = 1 := by
      have v : G 2 2 = 2*G 0 0-1 := by linear_combination t/3
      rw [v] at b
      rcases a with a|a
      · exact a
      norm_num [a] at b
    have v : G 2 2 = 1 := by linear_combination t/3+2*u
    rw [diag,u,v]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P,Matrix.diagonal_apply,Matrix.one_apply]
  · intro e
    rw [e,d]
    refine ⟨?_,?_,?_⟩
    · change S*Sᴴ = 1-P at e
      rw [← Matrix.mul_self_mul_conjTranspose_eq_zero,e,mul_sub,mul_one,P,
        Matrix.diagonal_mul_diagonal,sub_eq_zero,Matrix.diagonal_injective.eq_iff]
      funext i
      fin_cases i <;> norm_num
    · rw [sub_mul,one_mul,P,Matrix.diagonal_mul_diagonal,
        show Matrix.diagonal (fun i => ![0,1,0] i * ![-6,0,3] i : Fin 3 → ℂ) = 0 by
          rw [← Matrix.diagonal_zero,Matrix.diagonal_injective.eq_iff]; funext i; fin_cases i <;> norm_num,
        sub_zero]
    · norm_num [P,mul_sub,Matrix.diagonal_mul_diagonal,Matrix.trace_sub,
        Matrix.trace_diagonal,Fin.sum_univ_three]

private theorem neutral_ranks (S : M) (e : S*Sᴴ = 1-P) :
    P.rank = 1 ∧ S.rank = 2 ∧ (1-Sᴴ*S).IsHermitian ∧
    IsIdempotentElem (1-Sᴴ*S) ∧ (1-Sᴴ*S).rank = 1 := by
  have dim (A : M) (p : A*A=A) : A.trace = (A.rank : ℂ) := by
    have r : IsIdempotentElem A.toLin' := by
      unfold IsIdempotentElem
      rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, p]
    rw [← Matrix.trace_toLin'_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr r).trace, Matrix.rank, ← Matrix.toLin'_apply']
  have pp : P*P=P := by
    rw [P,Matrix.diagonal_mul_diagonal,Matrix.diagonal_injective.eq_iff]
    funext i; fin_cases i <;> norm_num
  have ps : P*S=0 := by
    rw [← Matrix.mul_self_mul_conjTranspose_eq_zero,e,mul_sub,mul_one,pp,sub_self]
  have q : Sᴴ*S*(Sᴴ*S) = Sᴴ*S := by
    rw [mul_assoc,← mul_assoc S Sᴴ, e,sub_mul,one_mul,ps,sub_zero]
  have r : (1-Sᴴ*S)*(1-Sᴴ*S) = 1-Sᴴ*S := by
    rw [sub_mul,one_mul,mul_sub,mul_one,q,sub_self,sub_zero]
  have t : P.trace = 1 := by norm_num [P,Matrix.trace_diagonal,Fin.sum_univ_three]
  have u : (Sᴴ*S).trace = 2 := by
    rw [Matrix.trace_mul_comm,e,Matrix.trace_sub,Matrix.trace_one,Fintype.card_fin,t]
    norm_num
  refine ⟨?_,?_,?_,r,?_⟩
  · exact_mod_cast (dim P pp).symm.trans t
  · rw [← Matrix.rank_conjTranspose_mul_self S]
    exact_mod_cast (dim _ q).symm.trans u
  · simp [Matrix.IsHermitian]
  · have w : (1-Sᴴ*S).trace = 1 := by
      rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, u]
      norm_num
    exact_mod_cast (dim _ r).symm.trans w

/-- For any reciprocal identification of the two triples, the same spectral
line fixes hypercharge, the pairing strengths and the scalar normalization. -/
def Statement (s : ℝ) : Prop :=
  (1/18 : ℂ) • (K * (K + 5) * (4-K)) = P ∧
  Y = (1/6 : ℂ) • (1 : M) - P ∧
  (∀ X : M, X * (Xᴴ * K * X) * Xᴴ = K ↔ Xᴴ * X = 1 ∧ X * Xᴴ = 1) ∧
  (∀ S : M, P * S = 0 ∧ (S*Sᴴ) * (K-1) * (S*Sᴴ) = K-1 ↔ S*Sᴴ = 1-P) ∧
  (∀ S : M, P*S = 0 ∧ (∃ T : M, S*T = 1-P) ∧
    K*S = S*(Sᴴ*K*S + (1 - Sᴴ*S)) ↔ S*Sᴴ = 1-P) ∧
  (∀ S : M, P*S = 0 ∧ K*S = S*(Sᴴ*K*S + (1 - Sᴴ*S)) ∧
    (Sᴴ*K*S + (1 - Sᴴ*S)).trace = 0 ↔ S*Sᴴ = 1-P) ∧
  (∀ S : M, S*Sᴴ = 1-P → P.rank = 1 ∧ S.rank = 2 ∧ (1-Sᴴ*S).IsHermitian ∧
    IsIdempotentElem (1-Sᴴ*S) ∧ (1-Sᴴ*S).rank = 1) ∧
  (∀ S : M, (L S)ᴴ * L S = (S*Sᴴ).trace • (1 : M) - S*Sᴴ) ∧
  (∀ S : M, (L S)ᴴ * L S = 1+P ↔ S*Sᴴ = 1-P) ∧
  (∀ S : M, S*Sᴴ = 1-P → Spectrum S ∧
    let A := L S ⊗ₖ I₅
    let J := A * (normal 1 ⊗ₖ I₅)
    Jᴴ * J = 1 ∧
    ∀ X : F, (X.PosSemidef ∧ (A * X)ᴴ * (A * X) = (s : ℂ) • (1 : F)) ↔
      X = normal s ⊗ₖ I₅) ∧
  ∀ U : M, U * (Uᴴ * K * U) * Uᴴ = K →
    let S := neutral U
    1 - S*Sᴴ = P ∧ 1 - Sᴴ*S = Uᴴ * P * U ∧
    Sᴴ*K*S + (1 - Sᴴ*S) = Uᴴ*K*U ∧
    (∀ X : M, (Xᴴ = X ∧ X.trace = 0 ∧ K*S = S*X) ↔ X = Uᴴ*K*U)

private theorem proved {s : ℝ} (hs : 0 < s) : Statement s := by
  refine ⟨?_,?_,reciprocal,fun S => (neutral_tests S).1,
    fun S => (neutral_tests S).2,trace_iff,neutral_ranks,gram_general,gram_iff,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [K,P,Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal_apply,Matrix.ofNat_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P,Y,Matrix.one_apply,Matrix.diagonal_apply]
  · intro S e
    have g := (gram_iff S).mpr e
    refine ⟨spectrum g,?_,polar g hs⟩
    simpa using ((polar g zero_lt_one (normal 1 ⊗ₖ I₅)).mpr rfl).2
  intro U back
  obtain ⟨l,r⟩ := (reciprocal U).mp back
  have p : (1-P)ᴴ = 1-P := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,P, Matrix.diagonal_conjTranspose]
    congr 2
    funext i
    fin_cases i <;> simp
  have q : (1-P)*(1-P) = 1-P := by
    rw [mul_sub,mul_one,sub_mul,one_mul]
    have pp : P*P=P := by
      rw [P,Matrix.diagonal_mul_diagonal]
      congr 1; funext i; fin_cases i <;> norm_num
    rw [pp,sub_self,sub_zero]
  have e : neutral U * (neutral U)ᴴ = 1-P := by
    rw [neutral,Matrix.conjTranspose_mul,p,← mul_assoc,mul_assoc _ U,r,mul_one,q]
  have f : 1 - (neutral U)ᴴ * neutral U = Uᴴ * P * U := by
    rw [neutral,Matrix.conjTranspose_mul,p,mul_assoc,← mul_assoc (1-P),q,sub_mul,
      one_mul,mul_sub,l,sub_sub_cancel, mul_assoc]
  refine ⟨by rw [e,sub_sub_cancel],f,?_,compensate U l r⟩
  rw [f,neutral,Matrix.conjTranspose_mul,p,mul_assoc, mul_assoc,
    mul_assoc Uᴴ,← mul_add, ← mul_assoc K, ← mul_assoc (1-P), ← add_mul]
  have d : (1-P)*(K*(1-P)) + P = K := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [K,P,Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal_apply,Matrix.one_apply]
  rw [d, mul_assoc]

end
end Physics.Pairing

/-! ## Restrict the two original generators to the colour and weak centralizer -/
namespace Physics.Pairing
noncomputable section
open TwoClocks

/-- Six covectors modulo common translation. Differences are doubled roots. -/
def six : Fin 6 → Weight :=
  ![![0,0,0,0,0,-2,-2,0], ![1,1,1,-1,-1,-1,-1,1], ![1,1,1,1,1,-1,-1,1],
    ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,-2,2], ![0,0,0,0,0,-2,0,2]]

def y6 (x : Weight) := (∑ i, Gauge.hypercharge i * x (i.castAdd 3)) / 2

/-- Product of the three orthogonal reflections matching the triples in order. -/
def exchange (x : Weight) : Weight :=
  let r (j : Fin 3) := six (j.castAdd 3) - six (j.natAdd 3)
  let h (j : Fin 3) := (∑ i, x i * r j i) / 4
  fun i => x i - ∑ j, h j * r j i

/-- The two Cartan readings on all thirty differences, with the traces fixed. -/
structure Restriction : Prop where
  exhaust : ∀ x ∈ shell, (x 0 = x 1 ∧ x 1 = x 2 ∧ x 3 = x 4) ↔
    ∃ i j, x = six i - six j
  differences : ∀ i j : Fin 6, i ≠ j →
    let x := six i - six j
    x ∈ shell ∧ TwoClocks.K x = ![-5,1,4,0,0,0] i - ![-5,1,4,0,0,0] j ∧
    y6 x = ![1,-5,1,1,1,1] i - ![1,-5,1,1,1,1] j
  rotation : ∀ x ∈ shell, let y := exchange x
    TwoClocks.Lattice y ∧ (∑ i, y i ^ 2) = 8 ∧ exchange y = x ∧
    TwoClocks.K y = spare x 0 2 ∧ (TwoClocks.K y + TwoClocks.joint x) % 3 = 0 ∧
    electric y % 3 = electric x % 3
  read : K = Matrix.diagonal (fun i : Fin 3 => (TwoClocks.K (six (i.castAdd 3)) : ℂ)) ∧
    Y = Matrix.diagonal (fun i : Fin 3 => ((y6 (six (i.castAdd 3)) : ℂ)+1)/6)

private theorem restriction : Restriction := by
  constructor
  · decide +kernel
  · decide +kernel
  · unfold TwoClocks.Lattice; decide +kernel
  · have k : ∀ i : Fin 3, TwoClocks.K (six (i.castAdd 3)) = ![-5,1,4] i := by decide +kernel
    have y : ∀ i : Fin 3, y6 (six (i.castAdd 3)) = ![0,-6,0] i := by decide +kernel
    rw [K,Y]
    constructor <;> rw [Matrix.diagonal_injective.eq_iff] <;>
      funext i <;> simp only [k,y] <;> fin_cases i <;> norm_num
end
end Physics.Pairing

/-! ## Occupation response on the five marked fields -/
namespace Physics.Response
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.ModeReadings
open FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.FieldEvolution FieldTheory.Vacuum.GlobalOccupation
open Equilibrium.Heat
open Physics.Affine (normalized)
open Physics.Gauge (Five W)
open scoped Matrix
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000

def gap5 : Fin 5 → ℝ := ![5/2,5/2,5/2,3/2,3/2]

private theorem eigen (a : Affine.Facts) (i : Fin 5) :
    Eigen fieldEvolution (normalized i) (-gap5 i) := by
  have e : dirac (Affine.mode i) = ((-gap5 i:ℝ):ℂ) • Affine.mode i := by
    rw [(a.eigen i).1]
    fin_cases i <;> norm_num [gap5]
  intro t
  let f := embed ((‖FrameBoost.ev 1‖:ℂ)⁻¹ • Affine.mode i)
  have k : physicalEvolution t f = Evolution.phase (-gap5 i) t • f := by
    apply completedBasis.repr.injective
    have h : completedBasis.repr (physicalEvolution t f) =
        Evolution.act omega t (completedBasis.repr f) := completedBasis.repr.apply_symm_apply _
    rw [h,map_smul]
    apply lp.ext
    funext j
    rw [Evolution.act_apply]
    change _ = Evolution.phase (-gap5 i) t * (completedBasis.repr f) j
    by_cases w : omega j = -gap5 i
    · rw [w]
    rw [HilbertBasis.repr_apply_apply]
    simp only [f,map_smul,inner_smul_right (𝕜:=ℂ),Physics.Affine.orth j e w,mul_zero]
  apply Subtype.ext
  change (fieldEvolution t ⟨physicalField f,physicalField_mem f⟩ : Operators) =
    Evolution.phase (-gap5 i) t • physicalField f
  rw [implements_physicalEvolution,k,map_smul]

/-- These negative-frequency fields create positive-gap excitations. -/
def pair (i j : Fin 5) := normalized i * star (normalized j)
def count (M : Five) := ∑ i, ∑ j, M i j • pair i j
def occ (b e : ℝ) := 1 / (1 + Real.exp (b*e))

private theorem expected (a : Affine.Facts) {b : ℝ} (hb : 0 < b) (i j : Fin 5) :
    state b (pair i j) = if i=j then (occ b (gap5 i) : ℂ) else 0 := by
  have h := (tested hb).2 _ _ (eigen a i) (star (normalized j))
  rw [show star (normalized j) * normalized i =
    (if i=j then 1 else 0) - normalized i * star (normalized j) from eq_sub_of_add_eq' (a.car i j).2,
    map_sub,rate, mul_neg,neg_neg] at h
  unfold pair
  split
  · next e =>
    rw [ite_eq_left e,(tested hb).1] at h
    rw [occ,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one]
    apply (eq_div_iff (by exact_mod_cast
      (show 1+Real.exp (b*gap5 i) ≠ 0 by positivity))).mpr
    linear_combination -h
  · next e =>
    rw [ite_eq_right e,map_zero] at h
    exact (mul_eq_zero.mp (show ((1 + Real.exp (b*gap5 i) : ℝ):ℂ) *
      state b (normalized i * star (normalized j)) = 0 by rw [Complex.ofReal_add, Complex.ofReal_one]; linear_combination -h)).resolve_left
      (by exact_mod_cast (show 1+Real.exp (b*gap5 i) ≠ 0 by positivity))

private theorem bracket (a : Affine.Facts) (i j k l : Fin 5) :
    pair i j * pair k l - pair k l * pair i j =
      (if j=k then pair i l else 0) - (if i=l then pair k j else 0) := by
  have swap (x y : Fin 5) : star (normalized y) * normalized x =
      (if y=x then 1 else 0) - normalized x * star (normalized y) := by
    simp only [eq_sub_of_add_eq' (a.car x y).2, show y=x ↔ x=y from eq_comm]
  have anti : star (normalized l) * star (normalized j) =
      -(star (normalized j) * star (normalized l)) := by
    simpa only [star_mul,star_neg] using congrArg star (eq_neg_of_add_eq_zero_left (a.car j l).1)
  have expand (x y p q : Fin 5) : pair x y * pair p q =
      (if y=p then pair x q else 0) - (normalized x * normalized p) *
      (star (normalized y) * star (normalized q)) := by
    rw [pair,pair,mul_assoc,← mul_assoc (star _),swap,sub_mul,mul_sub,
      mul_assoc,mul_assoc (normalized x) (normalized p)]
    split <;> simp [pair]
  rw [expand,expand,eq_neg_of_add_eq_zero_left (a.car k i).1,anti,neg_mul_neg]
  simp only [show i=l ↔ l=i from eq_comm]
  abel

private theorem reduce (a : Affine.Facts) {b : ℝ} (hb : 0 < b) (M N : Five) (t : ℝ) :
    kernel fieldEvolution (state b) (count M) (count N) t =
    ∑ i, ∑ j, M i j * (N j i * Evolution.phase (gap5 i-gap5 j) t *
      ((occ b (gap5 i):ℂ) - occ b (gap5 j))) := by
  have term (i j k l : Fin 5) :
      state b (pair i j * pair k l - pair k l * pair i j) =
      if j=k then (if i=l then ((occ b (gap5 i):ℂ) - occ b (gap5 j)) else 0) else 0 := by
    rw [bracket a]
    by_cases c : j=k <;> by_cases d : i=l
    · subst j; subst i; simp [expected a hb]
    · subst j; simp [d,expected a hb]
    · subst i; simp [c,Ne.symm c,expected a hb]
    · simp [c,d]
  have move (k l) : fieldEvolution t (pair k l) = Evolution.phase (gap5 l-gap5 k) t • pair k l := by
    have e := spectral_mul (eigen a k) (spectral_star (eigen a l)) t
    rwa [neg_neg,add_comm,← sub_eq_add_neg] at e
  have one (i j) :
      state b (pair i j * fieldEvolution t (count N) - fieldEvolution t (count N) * pair i j) =
      N j i * Evolution.phase (gap5 i-gap5 j) t * ((occ b (gap5 i):ℂ) - occ b (gap5 j)) := by
    simp only [count,map_sum,map_smul,move,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
      smul_smul,smul_mul_assoc,mul_smul_comm,← smul_sub,term,smul_eq_mul]
    simp [mul_ite]
  unfold kernel
  rw [count]
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,smul_mul_assoc,
    mul_smul_comm,← smul_sub,map_sum,map_smul,smul_eq_mul,one]

def amplitude (b : ℝ) := (17/18:ℝ) * (occ b (3/2) - occ b (5/2))

private theorem response (a : Affine.Facts) (g : Gauge.Facts) {b : ℝ} (hb : 0 < b)
    {z} (hz : Gauge.unitPoint z) (t : ℝ) :
    Complex.I * kernel fieldEvolution (state b)
      (count (Gauge.P z)) (count (1-Gauge.P z)) t = ((amplitude b * Real.sin t:ℝ):ℂ) := by
  let P := Gauge.P z
  let C := Connection.comm W P
  let d : ℂ := (occ b (3/2) : ℂ) - occ b (5/2)
  let r := fun i j => P i j * ((1-P) j i * Evolution.phase (gap5 i-gap5 j) t *
    ((occ b (gap5 i):ℂ) - occ b (gap5 j)))
  have skew : Cᴴ = -C := by
    have w : Wᴴ = W := by simp [Gauge.W]
    simp [C,Connection.comm,P,w,(g.spectrum hz).hermitian]
  have bands (i : Fin 5) : (gap5 i=5/2 ∧ Gauge.w i=0) ∨ (gap5 i=3/2 ∧ Gauge.w i=1) := by
    fin_cases i <;> norm_num [gap5,Gauge.w]
  have one (i j : Fin 5) :
      Complex.I * (r i j + r j i) = 2*d*(Real.sin t:ℂ) * (Cᴴ i j * C j i) := by
    rw [skew]
    by_cases e : i=j
    · subst j
      simp [r,C,Connection.comm,g.split.1,Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]
    rcases bands i with ⟨u,v⟩|⟨u,v⟩ <;> rcases bands j with ⟨m,n⟩|⟨m,n⟩ <;>
      simp only [r,C,Connection.comm,g.split.1,Matrix.diagonal_mul,Matrix.mul_diagonal,
        Matrix.neg_apply,Matrix.sub_apply,Matrix.one_apply,e,Ne.symm e,ite_false,
        u,v,m,n,d] <;> simp only [Evolution.phase, Complex.exp_ofReal_mul_I] <;> norm_num <;>
      ring_nf <;> simp [Complex.I_sq]
    ring
  have h := congrArg (fun f : Fin 5 → Fin 5 → ℂ => ∑ i, ∑ j, f i j)
    (funext fun i => funext fun j => one i j)
  have sw : (∑ i, ∑ j, r j i) = ∑ i, ∑ j, r i j := Finset.sum_comm
  have tr : (∑ i, ∑ j, Cᴴ i j * C j i) = 17/18 := by
    simpa only [Matrix.trace,Matrix.diag,Matrix.mul_apply] using (g.spectrum hz).response
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, sw, tr] at h
  rw [reduce a hb]
  change Complex.I * (∑ i, ∑ j, r i j) = _
  unfold amplitude
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.ofReal_ofNat]
  unfold d at h
  linear_combination h / 2

structure Facts (p : Profile) : Prop where
  adjoint : ∀ M, star (count M) = count Mᴴ
  half : ∀ {z}, Gauge.unitPoint z →
    Gauge.P z * (1-Gauge.P (-z)) * Gauge.P z =
      Gauge.N z + (8/9:ℂ) • (Gauge.P z-Gauge.N z)
  kernel : ∀ (b : Temp) {z}, Gauge.unitPoint z → ∀ t : ℝ,
    Complex.I * Equilibrium.Heat.kernel p.flow (p.family b)
      (count (Gauge.P z)) (count (1-Gauge.P z)) t = ((amplitude b.val * Real.sin t:ℝ):ℂ)
  pulse : ∀ (b : Temp) {z}, Gauge.unitPoint z →
    0 < amplitude b.val ∧ HasDerivAt (fun s => p.family b
      (Equilibrium.Heat.pulse (count (Gauge.P z)) (p.flow (Real.pi/2) (count (1-Gauge.P z))) s))
      (amplitude b.val : ℂ) 0

private theorem facts (a : Affine.Facts) (g : Gauge.Facts) : Facts resolved := by
  refine ⟨?_,?_,fun b _ u t => response a g b.property u t,?_⟩
  · intro M
    simp only [count,star_sum,star_smul,pair,star_mul,star_star,Matrix.conjTranspose_apply]
    exact Finset.sum_comm
  · intro z u
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,(g.spectrum u).projection,(g.half u).1,Gauge.atHalf]
    module
  · intro b z u
    constructor
    · apply mul_pos (by norm_num : (0:ℝ) < 17/18) (sub_pos.mpr _)
      exact one_div_lt_one_div_of_lt (by positivity)
        (add_lt_add_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by norm_num) b.property)) _)
    · have r := response a g b.property u (Real.pi/2)
      rw [Real.sin_pi_div_two,mul_one] at r
      rw [← r]
      exact observed _ _ _

end
end Physics.Response

/-! ## Mass and temperature on the same two lines -/
namespace Physics.Response
noncomputable section
open Matrix Physics.Gauge Equilibrium.Heat
set_option maxHeartbeats 1200000

def neutral (b : ℝ) := (occ b (3/2) + occ b (5/2)) / 2
def charged (b : ℝ) := (occ b (3/2) + 2*occ b (5/2)) / 3

private theorem mean (a : Affine.Facts) (g : Gauge.Facts) (b : Temp) (M : Five) :
    state b.val (count M) = (occ b.val (5/2) : ℂ) * M.trace +
      ((occ b.val (3/2) : ℂ) - occ b.val (5/2)) * (M*W).trace := by
  simp only [count,map_sum,map_smul,Physics.Response.expected a b.property,smul_eq_mul,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,g.split.1]
  norm_num [trace,diag,Matrix.mul_diagonal,Fin.sum_univ_succ,gap5,w]
  ring

private theorem lines (a : Affine.Facts) (g : Gauge.Facts) (b : Temp) {z} (h : unitPoint z) :
    state b.val (count (N z)) = (neutral b.val : ℂ) ∧
    state b.val (count (P z - N z)) = (charged b.val : ℂ) := by
  have v := g.spectrum h
  obtain ⟨G,hG,_,_,p,_⟩ := v.adapted
  have u : G * Gᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp hG).1
  have tp : (P z).trace = 2 := by
    have e := congrArg Matrix.trace p
    rw [Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,u,Matrix.mul_one,g.split.1] at e
    norm_num [trace,diag,Fin.sum_univ_succ,w] at e ⊢
    exact e
  have tr : (R z).trace = 5 := by
    rw [R,trace_mul_comm,v.evaluation,trace_sub,trace_smul,smul_eq_mul]
    have e : (line z).trace = 1 := h
    rw [e]
    norm_num
  have tw : (R z*W).trace = 2 := by
    rw [W,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,v.reconstruct,Physics.Gauge.right]
    norm_num
  have tpw : (P z*W).trace = 5/6 := by
    rw [v.recover,trace_sub,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
      trace_mul_comm (P z * W),← Matrix.mul_assoc,v.projection,tp] at tr
    linear_combination -tr / 6
  have n : N z = (3:ℂ) • P z - R z := by rw [g.recoverR z]; module
  rw [mean a g,mean a g,n]
  simp only [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,tp,tpw,tr,tw,
    smul_eq_mul,neutral,charged,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_ofNat]
  constructor <;> ring

structure Readout (p : Profile) : Prop where
  precision : ∀ {z}, unitPoint z → ∀ b s : ℂ, P z * (b • (s • (1:Five) + (4:ℂ) • (1-W))) * P z =
    (b*(s+2)) • N z + (b*(s+8/3)) • (P z - N z)
  shift : ∀ b s : ℝ, 0 < b → 0 < s → 2 / (3 * (b*(s+8/3) / (b*(s+2)) - 1)) - 2 = s
  means : ∀ b : Temp, ∀ {z}, unitPoint z → p.family b (count (N z)) = (neutral b.val : ℂ) ∧
    p.family b (count (P z - N z)) = (charged b.val : ℂ)
  temperature : StrictAnti neutral ∧ StrictAnti charged
  recover : ∀ b, occ b (3/2) = 4*neutral b - 3*charged b ∧
    occ b (5/2) = 3*charged b - 2*neutral b ∧ amplitude b = 17/3*(neutral b-charged b)

private theorem readout (a : Affine.Facts) (g : Gauge.Facts) : Readout resolved := by
  have dec (e : ℝ) (h : 0 < e) : StrictAnti (fun b => occ b e) := by
    intro b c k
    exact one_div_lt_one_div_of_lt (by positivity)
      (add_lt_add_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right k h)) _)
  refine ⟨?_,?_,fun b _ h => lines a g b h,⟨?_,?_⟩,?_⟩
  · intro z h b s
    rw [(g.half h).2.2,(g.half h).1]
    module
  · intro b s hb hs
    have e : b*(s+8/3) / (b*(s+2)) - 1 = 2/(3*(s+2)) := by field_simp; ring
    rw [e]
    field_simp
    ring
  · intro b c h
    exact div_lt_div_of_pos_right (add_lt_add (dec (3/2) (by norm_num) h)
      (dec (5/2) (by norm_num) h)) (by norm_num)
  · intro b c h
    exact div_lt_div_of_pos_right (add_lt_add (dec (3/2) (by norm_num) h)
      (mul_lt_mul_of_pos_left (dec (5/2) (by norm_num) h) (by norm_num))) (by norm_num)
  · intro b
    unfold amplitude neutral charged
    exact ⟨by ring,by ring,by ring⟩

end
end Physics.Response

namespace Physics.Clock
noncomputable section
open Matrix

/-- Restrict the joint return to the two triplets at gap 5/2. -/
abbrev Six := Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ
def highReturn : Six := diagonal (Sum.elim
  (fun i : Fin 3 => visible period (-period) (i.castAdd 2) (i.castAdd 2))
  (fun _ => other period (-period)))
def triplet : Six := diagonal (Sum.elim (fun _ => 1) (fun _ => 0))

def average (Z : Six) := (1/3 : ℂ) • (1 + Z + Z^2)

private theorem recover (c : Clock.Facts) (g : Grade.Facts) :
    average highReturn = triplet ∧ average (highReturn ^ 2) = triplet := by
  have r := g.root
  have z : 1 + Grade.omega3 + Grade.omega3^2 = 0 := by
    apply (mul_eq_zero.mp (show (1+Grade.omega3+Grade.omega3^2)*(Grade.omega3-1) = 0 by
      linear_combination r.1)).resolve_right (sub_ne_zero.mpr r.2)
  have a : Grade.omega3*Grade.omega3* (Grade.omega3*Grade.omega3) = Grade.omega3 := by
    rw [← mul_assoc,← sq,← pow_succ,r.1,one_mul]
  unfold average highReturn triplet
  rw [c.grading.1,c.grading.2]
  simp only [sq,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one,Matrix.diagonal_add,
    ← Matrix.diagonal_smul,diagonal_injective.eq_iff]
  constructor <;> funext i <;> cases i <;> norm_num [a]
  all_goals linear_combination z

end
end Physics.Clock

/-! ## Recovering position from electric charge -/
namespace Physics.Position
noncomputable section
open Matrix Gauge FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.ConcreteWeyl

def gram (A : Five) : Five :=
  (2:ℂ) • (1:Five) + (1/4:ℂ) • ((19:ℂ) • A - (15:ℂ) • (A^2))

def decode (B : Gauge.Rows) : Pair := -(spinB *ᵥ B.col 1)

def point (A : Five) : Pair := decode (constRows * gram A)

structure Facts : Prop where
  inverse : ∀ {z}, unitPoint z → R z = gram (Q z)
  recover : ∀ {z}, unitPoint z → point (Q z) = z
  injective : Set.InjOn Q {z | unitPoint z}
  relative : ∀ {z w}, unitPoint z → unitPoint w →
    star w ⬝ᵥ z = (W * R z * (1-W) * R w).trace / 3

set_option maxHeartbeats 1500000
private theorem facts (g : Gauge.Facts) : Facts := by
  have inv {z} (h : unitPoint z) : R z = gram (Q z) := by
    obtain ⟨G,u,_,r,_,_,q,_⟩ := (g.spectrum h).adapted
    have a := Matrix.mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp u).1
    rw [star_eq_conjTranspose] at a
    have b := mul_eq_one_comm.mp a
    suffices e : Gᴴ * R z * G = Gᴴ * gram (Q z) * G by
      have back (M : Five) : G * (Gᴴ * M * G) * Gᴴ = M := by
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,a,one_mul,Matrix.mul_assoc,a,mul_one]
      simpa only [back] using congrArg (fun M => G * M * Gᴴ) e
    have s : Gᴴ * Q z ^ 2 * G = (Gᴴ * Q z * G) ^ 2 := by
      rw [sq,sq,Matrix.mul_assoc _ G,← Matrix.mul_assoc G,← Matrix.mul_assoc G,a,one_mul]
      simp only [Matrix.mul_assoc]
    simp only [r,gram,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,b,s,q]
    rw [sq,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases e : i = j
    · subst j
      fin_cases i <;> norm_num [charge]
    · simp [e]
  have raw (z : Pair) : decode (T z) = z := by
    have b : spinB * spinB = -1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [spinB,mul_apply,Fin.sum_univ_two]
    have c : (T z).col 1 = spinB *ᵥ z := rfl
    rw [decode,c,Matrix.mulVec_mulVec,b,Matrix.neg_mulVec,one_mulVec,neg_neg]
  have recov {z} (h : unitPoint z) : point (Q z) = z := by
    exact (congrArg decode ((congrArg (constRows * ·) (inv h).symm).trans
      (g.spectrum h).reconstruct)).trans (raw z)
  refine ⟨inv,recov,fun z hz w hw e => (recov hz).symm.trans ((congrArg point e).trans (recov hw)),?_⟩
  intro z w hz hw
  have d : R w * constRowsᴴ = (T w)ᴴ := by
    simpa [R] using congrArg conjTranspose (g.spectrum hw).reconstruct
  rw [show W = constRowsᴴ * constRows from rfl,Matrix.mul_assoc _ _ (R z),
    (g.spectrum hz).reconstruct,Matrix.mul_assoc constRowsᴴ,Matrix.mul_assoc constRowsᴴ,
    trace_mul_comm constRowsᴴ,Matrix.mul_assoc _ (R w),d,← show W = constRowsᴴ * constRows from rfl,g.split.1]
  norm_num [trace_fin_two,mul_apply,Fin.sum_univ_succ,diagonal,T,Gauge.w,clifford,spinA,
    spinB,spinC,mulVec,dotProduct]
  ring_nf
  simp [Complex.I_sq, Finset.filter_singleton]
  ring

end
end Physics.Position

/-! ## Physical consequences on the determined law -/

namespace Physics
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open FieldTheory.Vacuum.FieldEvolution FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.ModeReadings
open Single hiding Report
open Dynamics.SolutionLaw Equilibrium.Heat Equilibrium.ThermalTable MeasureTheory Filter
open scoped ComplexOrder Topology
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

/-- Evaluate both scalar comparisons on the data at a single real H. -/
def sampleAt (z : AllScales) (H : ℝ) : Candidate := (fun _ => z.1 H, fun _ => z.2 H)

section
open Equilibrium.Boson
open FieldTheory.Scalar.GaussianHilbert FieldTheory.Scalar.RealGaussianHilbert FieldTheory.Scalar.FockDirectSum
open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundDetermination

private theorem scalarFacts (H : ℝ) : Equilibrium.Boson.ScalarFacts (sampleAt determinedLaw H) := by
  refine ⟨fun h C hc => ?_, fun h b => ?_⟩
  · change C ∈ Observables.massiveCovariances 5 at hc
    obtain ⟨a,s,ha,hs,k⟩ := hc
    have r := link_form C s hs a⁻¹ (inv_pos.mpr ha).le (link_real C s hs a⁻¹ k)
    refine ⟨⟨_,r,fun D hd => only_form _ _ _ hd r⟩,fun D hd => ⟨completed_all _,?_,wick D⟩⟩
    obtain ⟨n,hn⟩ := live s hs
    refine ⟨n,?_⟩
    rw [hd]
    unfold covReal
    rw [k,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_pos (inv_pos.mpr ha) hn
  · have id (w) : Balanced fieldEvolution w (state b.val) ↔ w = boltzmann b.val := by
      rw [classify]
      constructor
      · rintro ⟨d,⟨_,e,u⟩,_⟩
        rwa [many u]
      · intro e
        exact ⟨b.val,⟨b.property,e,rfl⟩,fun _ k => (many k.2.2).symm⟩
    refine ⟨⟨_,(id _).mpr rfl,fun w => (id w).mp⟩,?_⟩
    intro w hw
    have e := (id w).mp hw
    refine ⟨e,fun _ _ D _ => ?_⟩
    rw [e]
    exact fun f => planck D f b.property
end

open Equilibrium.Round in
private theorem heatFacts (H : ℝ) : Equilibrium.Round.HeatFacts (sampleAt determinedLaw H) :=
  ⟨fun _ _ h => parameters h, fun _ _ h f => ⟨unique_path h f, exact_solutions h f⟩,
    heat_zero, contract, fun _ _ => heat_add, strong, fun _ ht => derivative ht,
    fun _ ht => heat_equation ht⟩

/-- Work and fluctuations for the joint measurement probabilities. -/
structure Measurements (b : Temp) {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : ι ↪ Mode) (g : (ι → Bool) → ℝ) : Prop extends TableFacts b.val e g where
  path : ∀ (F : (ι → Bool) → ℝ) (K : (ι → Bool) → (ι → Bool) → ℝ) i j,
    g i * K i j * Real.exp (-(b.val * Equilibrium.Work.work (levels e) F i j)) =
      Z b.val F / Z b.val (levels e) * (gibbs b.val F j * K i j)
  protocol : ∀ {K : (ι → Bool) → (ι → Bool) → ℝ}, Channel K →
    ((∀ F : (ι → Bool) → ℝ, (∑ i, ∑ j, g i * K i j *
      Real.exp (-(b.val * Equilibrium.Work.work (levels e) F i j))) =
      Z b.val F / Z b.val (levels e)) ↔ Channel (fun j i => K i j))
  response : ∀ U V : (ι → Bool) → ℝ,
    HasDerivAt (fun u => energy U (gibbs b.val (perturbed (levels e) V u)))
      (b.val * covariance U V g) 0
  cumulants : HasDerivAt (fun u => Real.log (Z u (levels e))) (-energy (levels e) g) b.val ∧
    HasDerivAt (fun u => deriv (fun t => Real.log (Z t (levels e))) u)
      (variance (levels e) g) b.val

open Single.Dimension (Pass)
open FieldTheory.RealForm FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.ReflectedLieAction FieldTheory.Scalar.ReflectedFixedPoints
attribute [local instance] LieRing.ofAssociativeRing
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra

structure Consequences (z : AllScales) : Prop where
  dimension : ∀ h d, Pass (RealContinuation.formulation h d) ↔ d + 2 = 4
  coverage : ∀ {h C}, Equilibrium.Wide.Coverage h C → ∀ d, Pass (C d) ↔ d + 2 = 4
  geometry : GeometryFacts z
  meeting : Meeting.Exact z
  continuousLambda : ∀ f, Continues f ↔ f = FieldTheory.Projections.vacuumLambda
  finite : ∀ H, Tree.Facts H (z.1 H).coefficient ∧ Adjoint.Facts H (z.1 H).coefficient
  lambda : ∀ H, ∀ C ∈ (z.1 H).scalars, ∀ a,
    measuredBracket H C a ↔ FieldTheory.Projections.vacuumLambda H = -3*a
  contraction : RealContinuation.minkowski ∈ (z.1 0).patches ∧
    (∀ H : ℝ, H ≠ 0 → SignedSpin.normal H = nearby H) ∧
    (∀ F, ¬fits (SignedSpin.normal 0) F)
  reflection : ∀ H K, (z.1 H,z.2 H) = (z.1 K,z.2 K) ↔ H = K ∨ H = -K
  words : Word.Facts
  convention : ∀ J, Word.Compatible J ↔
    J = Complex.I • FieldTheory.Vacuum.Finite.grading 5 ∨ J = -(Complex.I • FieldTheory.Vacuum.Finite.grading 5)
  twoLevels : Word.Spectrum
  mass : Mass.Facts
  affine : Affine.Facts
  gauge : Gauge.Facts
  connection : Connection.Facts
  clock : Clock.Facts
  grade : Grade.Facts
  occupationResponse : ∀ H, Response.Facts (z.2 H)
  readout : ∀ H, Response.Readout (z.2 H)
  position : Position.Facts
  triplet : Clock.average Clock.highReturn = Clock.triplet ∧
    Clock.average (Clock.highReturn ^ 2) = Clock.triplet
  families : Family.Facts
  closure : Closure.Facts 8
  turns : TwoClocks.Statement
  centralizer : Pairing.Restriction
  pairing : ∀ H, ∀ C ∈ (z.1 H).scalars, ∃! p : Cal × Cal,
    Equilibrium.Round.readsPair C p ∧ Pairing.Statement p.2.val
  rescaling : Scale.Transport z
  coordinates : ∀ v (p : Cal × Cal), (∃ h, vacuumAt h v) ↔
    ∃! y : {h : ℝ // 0 ≤ h} × Cov, v ∈ (z.1 y.1.val).patches ∧
      y.2 ∈ (z.1 y.1.val).scalars ∧ Equilibrium.Round.readsPair y.2 p
  displacement : ∀ h, ∀ C ∈ (z.1 h).scalars, ∀ n u v : Vec,
    polarized (z.1 h).pair n n = 1 → polarized (z.1 h).pair n u = 0 →
    polarized (z.1 h).pair n v = 0 → ∃ X Y : Alg 5,
      realizes C (fromSeed (z.1 h).pair h u n) X ∧
      realizes C (fromSeed (z.1 h).pair h v n) Y ∧
      realizes C (fromSeed (z.1 h).pair (z.1 h).coefficient u v) ⁅X,Y⁆
  spin : ∀ h, PlaneRead.generator (z.1 h).planes = dirac
  solutions : ∀ h u, nearby h u ↔ ∀ t : FrameBoost.Transport.strip,
    HasDerivAt u (PlaneRead.read (z.1 h).planes t (u t.val)) t.val
  kinetic : Kinetic.K + (9/4:ℂ) • (1:FrameBoost.Op) = dirac ^ 2
  roots : ∀ k : Mode, omega k = -((k.1:ℝ)+3/2) ∨ omega k = (k.1:ℝ)+1/2
  spectrum : ∀ k : Mode, ∃ n : ℕ, |omega k| = (n:ℝ)+3/2 ∧
    Kinetic.K (coreMode k) = (FieldTheory.Scalar.RoundEigenvalues.lambda 5 n:ℂ) • coreMode k ∧
    ∃ i : FieldTheory.Scalar.RoundBasis.Mode 5,
      FieldTheory.Scalar.RoundBasis.eigenvalue i = FieldTheory.Scalar.RoundEigenvalues.lambda 5 n
  realized : ∀ n : ℕ, ∃ k, omega k = -((n:ℝ)+3/2)
  parity : ∀ h k, (z.2 h).flow (2 * Real.pi) (algebraMode k) = -algebraMode k
  period : ∀ h t, (z.2 h).flow (t + 4 * Real.pi) = (z.2 h).flow t
  least : ∀ h s, 0 < s → (z.2 h).flow s = (z.2 h).flow 0 → 4 * Real.pi ≤ s
  anomaly : ∀ h d, Pass (RealContinuation.formulation h d) → ∀ {ι L : Type} [Fintype ι] [DecidableEq ι]
    (T : L → Matrix ι ι ℂ) x, Equilibrium.Anomaly.order (d+2) = 3 ∧
    (Equilibrium.Anomaly.Decouples (d+2) T x ↔ ∀ y w, Equilibrium.Anomaly.cubicTrace (T x) (T y) (T w) = 0)
  scalar : ∀ H, Equilibrium.Boson.ScalarFacts (sampleAt z H)
  heat : ∀ H, Equilibrium.Round.HeatFacts (sampleAt z H)
  generator : ∀ h {s : Finset Mode} {x : A}, x ∈ observables s → ∀ t : ℝ,
    HasDerivAt (fun r => (z.2 h).flow r x)
      (Complex.I • (localH s * (z.2 h).flow t x - (z.2 h).flow t x * localH s)) t
  response : ∀ h (b : Temp) (Z X : A) {f : ℝ → ℝ}, Continuous f → ∀ t : ℝ,
    HasDerivAt (fun s => (z.2 h).family b
      (pulse (impulse (z.2 h).flow Z f t) ((z.2 h).flow t X) s))
      (Complex.I * ∫ u in (0:ℝ)..t, (f u : ℂ) *
        Equilibrium.Heat.kernel (z.2 h).flow ((z.2 h).family b) Z X (t-u)) 0
  capacity : ∀ h {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ Mode)
    (p : ℝ → (ι → Bool) → ℝ),
    (∀ t (ht : 0 < t), p t = table ((z.2 h).family ⟨t⁻¹,inv_pos.mpr ht⟩) e) →
    ∀ {T : ℝ}, 0 < T → HasDerivAt (fun t => energy (levels e) (p t))
      (variance (levels e) (p T) / T^2) T
  differential : ∀ {ι : Type} [Fintype ι] [Nonempty ι] {B : ℝ → ℝ} {L : ℝ → ι → ℝ}
    {t r : ℝ} {v : ι → ℝ}, HasDerivAt B r t →
    (∀ i, HasDerivAt (fun s => L s i) (v i) t) → 0 < B t →
    deriv (fun s => energy (L s) (gibbs (B s) (L s))) t =
      (B t)⁻¹ * deriv (fun s => entropy (gibbs (B s) (L s))) t +
      energy v (gibbs (B t) (L t))
  flow : ∀ h α, HeatFlow (z.1 h).report.1 α ↔ α = (z.2 h).flow
  states : ∀ h (b : Temp) φ, KMS (z.2 h).flow b.val φ ↔ φ = (z.2 h).family b
  intrinsic : ∀ h w φ, Balanced (z.2 h).flow w φ ↔
    ∃! b : Temp, w = boltzmann b.val ∧ φ = (z.2 h).family b
  car : Exchange Equilibrium.Heat.lower
  schedules : ∀ q : Mode → ℝ, (∀ i, 0 ≤ q i) → ∃! φ, Fits q φ
  temperature : ∀ h i, Function.Injective (fun b => (z.2 h).family b (Equilibrium.Heat.number i))
  coldLimit : ∀ h x, Tendsto (fun b => (z.2 h).family b x) atTop
    (𝓝 ((z.1 h).report.2.1 x))
  hotLimit : ∀ h φ, TraceLaw φ ↔ ∀ x, Tendsto (fun b => (z.2 h).family b x) atBot (𝓝 (φ x))
  uniqueTrace : ∃! φ, TraceLaw φ
  fields : ∀ h (b : Temp) i, (z.2 h).family b (Equilibrium.Heat.number i) = (fermi b.val i : ℂ)
  measurement : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ Mode),
    (∀ n, IsStarProjection (block e n) ∧ block e n ≠ 0) ∧
    (∀ m n, m ≠ n → block e m * block e n = 0) ∧ (∑ n, block e n) = 1 ∧
    (∀ φ : St, φ 1 = 1 → Prob (table φ e))
  finiteTables : ∀ h (b : Temp) {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ Mode),
    Measurements b e (table ((z.2 h).family b) e)
  extremes : ∀ h {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ Mode) n,
    ((z.1 h).report.2.1 (block e n) = if n = (fun _ => false) then 1 else 0) ∧
    (∀ φ, TraceLaw φ → table φ e n = 1 / (2:ℝ)^Fintype.card ι)
  zeroth : ∀ i b d s, 0 < s →
    ((1-s)*fermi b i + s*fermi d i = fermi b i ↔ b = d)
  exchange : ∀ {ι : Type} [Fintype ι] s (E : ι → ℝ) J,
    (left (swapMix s J) = mix s (left J) (right J) ∧
     right (swapMix s J) = mix s (right J) (left J)) ∧
     energy E (left (swapMix s J)) + energy E (right (swapMix s J)) =
       energy E (left J) + energy E (right J)
  finiteWarm : ∀ i p, 0 ≤ p → ∀ l, l ≠ [] → 0 < after i p l
  composition : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] b (E : ι → ℝ) (F : κ → ℝ) i j,
    gibbs b (fun x : ι × κ => E x.1 + F x.2) (i,j) = gibbs b E i * gibbs b F j
  update : ∀ {ι κ δ : Type} [Fintype ι] [Fintype κ] [Nonempty κ] [Fintype δ]
    (r : κ ↪ ι) g l, Full g → (∀ j, 0 < l j) → ∀ (u : δ ↪ κ) w,
    posterior (posterior g r l) u w = posterior g (u.trans r) (fun j => l (u j)*w j)

private theorem physical : Consequences determinedLaw where
  dimension := RealContinuation.dimensionCriterion
  coverage := by intro h C cover d; rw [Equilibrium.Wide.dimension cover d]; omega
  geometry := geometryFacts
  meeting := Meeting.exact_reading
  continuousLambda := continues_iff
  finite := fun H => ⟨Tree.facts H _ rfl, Adjoint.facts H _ rfl⟩
  lambda := by
    intro H C hc a
    rw [bracket_iff H C hc, FieldTheory.Projections.lambda_from_displacement,
      mul_right_inj' (show (-3:ℝ) ≠ 0 by norm_num)]
    exact eq_comm
  contraction := by
    refine ⟨?_,fun H h => ?_, SignedSpin.normal_zero⟩
    · change einstein ground (-((0:ℝ)^2)) _
      simpa using RealContinuation.flat
    · rw [nearby_solution H ⟨1,one_pos⟩, SignedSpin.normal_iff h ⟨1,one_pos⟩]
  reflection := by
    intro H K
    rw [← sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · intro e
      exact neg_injective (congrArg (fun p : Equilibrium.Law × Profile => p.1.coefficient) e)
    · intro e
      simp only [determinedLaw, atScale, e]
  words := Word.facts
  convention := Word.convention
  twoLevels := Word.spectrum
  mass := Mass.facts
  affine := Affine.facts
  gauge := Gauge.facts
  connection := Connection.facts
  clock := Clock.facts
  grade := Grade.facts
  occupationResponse := fun _ => Response.facts Affine.facts Gauge.facts
  readout := fun _ => Response.readout Affine.facts Gauge.facts
  position := Position.facts Gauge.facts
  triplet := Clock.recover Clock.facts Grade.facts
  families := Family.facts
  closure := Closure.facts rfl
  turns := TwoClocks.proved Clock.facts Grade.facts
  centralizer := Pairing.restriction
  pairing := by
    intro H C hc
    obtain ⟨p,hp,unique⟩ := (Equilibrium.Round.parameters (C := C) hc).1
    exact ⟨p,⟨hp,Pairing.proved p.2.property⟩,fun q hq => unique q hq.1⟩
  rescaling := Scale.transport
  coordinates := by
    intro v p
    constructor
    · rintro ⟨h, hv⟩
      let C : Cov := ((p.1.val⁻¹ : ℝ) : ℂ) • massiveResolvent p.2.val p.2.property
      have hp : Equilibrium.Round.presents C p := fun _ => rfl
      have ok := (geometryFacts.fields h v).mpr hv
      have ok' : v ∈ (atScale |h|).patches := by
        change einstein ground (-(|h|^2)) v
        rw [sq_abs]
        exact ok
      refine ⟨(⟨|h|,abs_nonneg _⟩,C), ⟨ok', ⟨_, _, p.1.property, p.2.property, hp⟩,
        (Equilibrium.Round.probes_exact hp p).mpr rfl⟩, ?_⟩
      rintro ⟨k,D⟩ ⟨hk,hd,e⟩
      have eq := ((Equilibrium.Round.parameters hd).2.1 p).mp e
      have ke := abs_eq_abs.mpr ((geometryFacts.shared k.val h).mp ⟨v,hk,ok⟩)
      rw [abs_of_nonneg k.property] at ke
      exact Prod.ext (Subtype.ext ke)
        (ContinuousLinearMap.ext fun f => (eq f).trans (hp f).symm)
    · rintro ⟨y, ⟨hv, _⟩, _⟩
      exact ⟨y.1.val, (geometryFacts.fields y.1.val v).mp hv⟩
  displacement := by
    intro h C hc n u v hn hu hv
    change polarized ground n n = 1 at hn
    change polarized ground n u = 0 at hu
    change polarized ground n v = 0 at hv
    rw [signed_chart] at hn hu hv
    change ∃ X Y : Alg 5, realizes C (fromSeed ground h u n) X ∧
      realizes C (fromSeed ground h v n) Y ∧ realizes C (fromSeed ground (-(h^2)) u v) ⁅X,Y⁆
    simp only [from_ground]
    refine ⟨_,_,measuredZ C hc _ _ _,measuredZ C hc _ _ _,?_⟩
    rw [bracketZ _ _ _ _ hn hu hv]
    exact measuredZ C hc _ _ _
  spin := fun _ => PlaneRead.direct
  solutions := by
    intro h u
    change nearby h u ↔ ∀ t : FrameBoost.Transport.strip,
      HasDerivAt u (PlaneRead.read standard t (u t.val)) t.val
    rw [PlaneRead.read_standard, nearby_solution h ⟨1,one_pos⟩]
    exact Dynamics.SolutionLaw.transport _ u
  kinetic := Kinetic.gap
  roots := Frequency.roots
  spectrum := Frequency.levels
  realized := Frequency.attained
  parity := fun _ => Frequency.parity
  period := fun _ => Frequency.full
  least := fun _ => Frequency.least
  anomaly := by
    intro h d pass _ _ _ _ T x
    rw [(RealContinuation.dimensionCriterion h d).mp pass]
    exact ⟨rfl,Equilibrium.Anomaly.at_four T x⟩
  scalar := scalarFacts
  heat := heatFacts
  generator := by
    intro h s x hx t
    have hf := ((Equilibrium.complete ⟨1,one_pos⟩ Equilibrium.answer).mpr rfl).1
    exact heisenberg hf ((flow_iff hf fieldEvolution).mpr rfl) hx t
  response := fun _ b Z X _ hf t => Equilibrium.Heat.response (fixed b.property) Z X hf t
  capacity := by
    intro h ι _ _ e p matchesTable T ht
    have eq (t : ℝ) (hp : 0 < t) : p t = gibbs t⁻¹ (levels e) :=
      (matchesTable t hp).trans (table_eq e t⁻¹)
    rw [eq T ht]
    apply (heat_capacity ht (levels e)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with t hp
    exact congrArg (energy (levels e)) (eq t hp)
  differential := fun b e h => first_law b e h
  flow := fun _ => flow_iff ((Equilibrium.complete ⟨1,one_pos⟩ Equilibrium.answer).mpr rfl).1
  states := fun _ b => kms_iff b.property
  intrinsic := by
    intro h w φ
    change Balanced fieldEvolution w φ ↔
      ∃! b : Temp, w = boltzmann b.val ∧ φ = state b.val
    rw [classify]
    constructor
    · rintro ⟨b,⟨hb,hb'⟩,one⟩
      exact ⟨⟨b,hb⟩,hb',fun c hc => Subtype.ext (one _ ⟨c.property,hc⟩)⟩
    · rintro ⟨b,hb,one⟩
      exact ⟨b.val,⟨b.property,hb⟩,fun c hc => congrArg Subtype.val (one ⟨c,hc.1⟩ hc.2)⟩
  car := Equilibrium.Heat.exchange
  schedules := schedule
  temperature := fun _ i _ _ e => Subtype.ext (separated i e)
  coldLimit := fun _ => cold_end
  hotLimit := by
    intro h φ
    rw [endpoint]
    apply forall_congr'
    intro x
    exact (tendsto_comp_coe_Ioi_atBot (a := (0:ℝ)) (f := fun b => state b x)
      (l := 𝓝 (φ x))).symm
  uniqueTrace := ⟨state 0,(trace_iff _).mpr rfl,fun φ => (trace_iff φ).mp⟩
  fields := fun _ b => occupation b.val
  measurement := fun e => ⟨fun n => ⟨block_proj e n,block_nonzero e n⟩,
    fun _ _ hn => disjoint e hn,exhaustive e,prob_any e⟩
  finiteTables := by
    intro _ b _ _ _ e
    change Measurements b e (table (state b.val) e)
    have q := table_facts e b
    refine ⟨q, ?_, ?_, ?_, ?_⟩ <;> rw [q.gibbsLaw]
    · exact fun F K i j => Equilibrium.Work.crooks b.val (levels e) F K i j
    · intro K hk
      exact Equilibrium.Work.protocol_iff b.property (levels e) hk
    · exact fun _ _ => static_response _ _ _ _
    · exact ⟨log_partition _ _, partition_curvature _ _⟩
  extremes := by
    intro h ι _ _ e n
    refine ⟨cold_block e n,fun φ hp => ?_⟩
    rw [(trace_iff φ).mp hp,uniform]
  zeroth := same_gap
  exchange := fun s E J => ⟨Equilibrium.ThermalTable.exchange s J,balance_joint s E J⟩
  finiteWarm := fun i _ hp l => (finite_contact i hp l).2
  composition := product_law
  update := fun r _ _ hg hl => successive r hg hl

end
end Physics

namespace Physics
noncomputable section
open Single hiding Report
open Dynamics.OneStructure Dynamics.SolutionLaw Equilibrium.Heat

/-- All claims here are conclusions. The two inputs give the tests
on the internal table and the relation on the original configurations. -/
structure Determination (s : Source) (T : Rows) : Prop where
  step : ∀ h, Local s h
  prefix_iff : ∀ h J, Prefix J → ∀ x, Passes s h J x ↔ ∀ i ∈ J, x i = values h i
  next : ∀ h J, Prefix J → ∀ x, Passes s h J x →
    ∀ i, (∀ j, prev j i → j ∈ J) → ∃! v, test s h i (Function.update x i v)
  complete : ∀ (J : ℝ → Set Node) (x : ℝ → Trial),
    (∀ h, Prefix (J h)) → (∀ h, Passes s h (J h) (x h)) →
    ∃! y, solved s y ∧ ∀ h i, i ∈ J h → y h i = x h i
  earliest : ∀ h x, x ≠ values h → ∃ i, x i ≠ values h i ∧ ¬test s h i x ∧
    ∀ j, number j < number i → x j = values h j ∧ test s h j x
  full : ∀ h x, (∀ i, test s h i x) ↔ x = values h
  simultaneous : ∀ x, solved s x ↔ x = values
  attained : ∀ h, ∃ n p C g r a, T h n p C g r a
  reconstruction : ∀ h x, (∀ i, test s h i x) → ∃! y, builds x y
  row : ∀ h n p C g r a, T h n p C g r a ↔
    ∃! x, (∀ i, test s h i x) ∧ presents x n p C g r a
  law : ∀ z, z ∈ models T ↔ ∃! x, solved s x ∧ Assembles x z
  answer : ∀ z, z ∈ models T ↔ z = determinedLaw
  physics : ∀ z, z ∈ models T → Consequences z
  excludes : ∀ z : AllScales, z ≠ determinedLaw →
    ∃ h n p C g r a, ¬(T h n p C g r a ↔ (z.1 h).covers n p C g r ∧ a = z.2 h)

/-- Direct determination on full Boolean cubes. -/
private theorem closed : Determination allWords raw where
  step := local_iff
  prefix_iff := fun h _ cl => prefix_iff h cl
  next := by
    intro h J cl x ok i ready
    have e := next_value h cl ok ready
    exact ⟨values h i, (e _).mpr rfl, fun v hv => (e v).mp hv⟩
  complete := by
    intro J x cl ok
    refine ⟨values, ⟨(sequence_iff _).mpr rfl, ?_⟩, fun y q => (sequence_iff y).mp q.1⟩
    exact fun h i e => ((prefix_iff h (cl h) _).mp (ok h) i e).symm
  earliest := obstruction
  full := full_iff
  simultaneous := sequence_iff
  attained := has_row
  reconstruction := by
    intro h x hx
    rw [(full_iff h x).mp hx]
    exact ⟨_, (builds_iff h _).mpr rfl, fun _ => (builds_iff h _).mp⟩
  row := projects_iff
  law := lifts
  answer := raw_answer
  physics := fun z hz => ((raw_answer z).mp hz).symm ▸ physical
  excludes := by
    intro z ne
    by_contra no
    apply ne
    refine (raw_answer z).mp ⟨has_row, fun h n p C g r a => ?_⟩
    exact Classical.byContradiction fun b => no ⟨h, n, p, C, g, r, a, b⟩

/-! ## The determination theorem -/

open Foundation.Root
universe u v

def source {L : Type u} {G : Type v} (S : Consequence L G) : Source :=
  fun _ f => Equilibrium.Context.Attainable S f

open Single.Dimension (Comparison reference)
variable {L : Type u} {G : Type v} (S : Consequence L G)

private theorem cube_eq (m : S.MU) : Equilibrium.Context.patterns S = cube := by
  funext n
  apply Finset.eq_univ_of_forall
  intro f
  simp only [Equilibrium.Context.patterns, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Equilibrium.Context.all_of_mu S m f

private theorem scored (d : ℕ) (p : M d × M d) :
    InferenceOpening.matchesScores (Equilibrium.Context.patterns S (d+3)) p ↔ S.MU ∧ p = pair d := by
  constructor
  · intro q
    have m : S.MU := by
      rw [Equilibrium.Context.bridge_patterns] at q
      exact (Equilibrium.Context.bridge_mu S).mp (necessary (Equilibrium.Context.premise S) (Equilibrium.Context.step S) q.2)
    rw [cube_eq S m] at q
    exact ⟨m, (each_pair d p).mp q⟩
  · rintro ⟨m,rfl⟩
    rw [cube_eq S m]
    exact (each_pair d _).mpr rfl

/-- At width d+3, compare the entire pair and the complete vacuum set
in the native field type. Both coordinates precede transport. -/
def joint (d : ℕ) (C : Comparison) (z : (M d × M d) × Set C.Field) : Prop :=
  InferenceOpening.matchesScores (Equilibrium.Context.patterns S (d+3)) z.1 ∧ realized C z.2

private theorem factor (d : ℕ) (C : Comparison) :
    (∃! z, joint S d C z) ↔ S.MU ∧ ∃! V, realized C V := by
  constructor
  · rintro ⟨⟨p,V⟩,⟨hp,hV⟩,one⟩
    exact ⟨((scored S d p).mp hp).1,V,hV,fun W hw => congrArg Prod.snd (one (p,W) ⟨hp,hw⟩)⟩
  · rintro ⟨live,V,hV,one⟩
    exact ⟨(pair d,V),⟨(scored S d _).mpr ⟨live,rfl⟩,hV⟩,
      fun z hz => Prod.ext ((scored S d _).mp hz.1).2 (one z.2 hz.2)⟩

open RealContinuation

/-- Only the four-dimensional component needs to be represented for
uniqueness over the entire class. The other components can vary freely. -/
structure Cover (H : ℝ) (C : Comparison) where
  patch : C.Field ≃ (fourDimensional H).Field
  represented : ∀ r, C.admissible r → ∀ f, C.vacuum r f ↔
    einstein ground (-(H^2)) (patch f).val
  live : ∃ r, C.admissible r

private def coverRef (H : ℝ) : Cover H (formulation H 2) :=
  ⟨Equiv.refl _,fourEquation H,((dimensionCriterion H 2).mpr rfl).1⟩

private theorem surviving {h : ℝ} {C : Comparison} (c : Cover h C)
    (V : Set C.Field) :
    realized C V ↔ V = {f | einstein ground (-(h^2)) (c.patch f).val} := by
  have eq (r : C.Response) (hr : C.admissible r) :
      {f | C.vacuum r f} = {f | einstein ground (-(h^2)) (c.patch f).val} :=
    Set.ext (c.represented r hr)
  constructor
  · rintro ⟨r,hr,e⟩
    exact e.trans (eq r hr)
  · intro e
    obtain ⟨r,hr⟩ := c.live
    exact ⟨r,hr,e.trans (eq r hr).symm⟩

/-- Uniqueness throughout the covered class quantifies over formulations
inside the left side of the equivalence. -/
structure Continuation (h : ℝ) : Prop where
  factorization : ∀ d C, (∃! z, joint S d C z) ↔ S.MU ∧ ∃! V, realized C V
  dimension : ∀ k d, ((∃! V, realized (formulation h d) V) ↔ d = 2) ∧
    ((∃! V, realized (formulation h d) V) ↔ ∃! V, realized (formulation k d) V)
  tangent : ∀ p, InferenceOpening.matchesScores (Equilibrium.Context.patterns S 5) p →
    ∀ i j, tangentMetric p i j = FieldTheory.Cartan.lorentzMetric i j
  native : ∀ d, (∃! z, joint S d (formulation h d) z) ↔ S.MU ∧ d + 2 = 4
  covered : ∀ d, (∀ C : ℕ → Comparison, Cover h (C 2) → ∃! z, joint S d (C d) z) ↔
    S.MU ∧ d + 2 = 4
  surviving : ∀ C : ℕ → Comparison, ∀ cov : Cover h (C 2), ∀ z,
    joint S 2 (C 2) z ↔ S.MU ∧ z.1 = pair 2 ∧
      z.2 = {f | einstein ground (-(h^2)) (cov.patch f).val}

private theorem continuation (h : ℝ) : Continuation S h := by
  have ref (d : ℕ) : (∃! z, joint S d (formulation h d) z) ↔ S.MU ∧ d + 2 = 4 := by
    rw [factor, uniqueVacuum]
    exact and_congr_right fun _ => by omega
  refine ⟨factor S,fun k d => ⟨uniqueVacuum h d,(uniqueVacuum h d).trans (uniqueVacuum k d).symm⟩,
    ?_,ref,fun d => ⟨fun a => (ref d).mp (a _ (coverRef h)),?_⟩,?_⟩
  · intro p hp i j
    rw [((scored S 2 p).mp hp).2]
    exact tangent_metric i j
  · rintro ⟨m,hd⟩ C cov
    obtain rfl : d = 2 := by omega
    rw [factor, and_iff_right m]
    simp_rw [surviving cov]
    exact existsUnique_eq
  · intro C cov z
    rw [joint, scored, surviving cov, and_assoc]

abbrev rows := comparison (Equilibrium.Context.patterns S)

private theorem live {H : ℝ} (row : ∃ n p C g r a, rows S H n p C g r a) : S.MU := by
  obtain ⟨_,_,_,_,_,_,⟨⟨_,_,_,_,q,_⟩,_⟩,_⟩ := row
  exact ((scored S _ _).mp q).1

private theorem original (h : Cal) (n p C g r a) :
    rows S h.val n p C g r a ↔ Equilibrium.Context.comparison S h n p C g r a := by
  rw [Equilibrium.Context.case_iff]
  by_cases m : S.MU
  · rw [rows, cube_eq S m, and_iff_right m]
    exact projected ..
  exact ⟨fun w => (m (live S ⟨_,_,_,_,_,_,w⟩)).elim,fun w => (m w.1).elim⟩

private theorem contextual : Determination (source S) (rows S) ↔ S.MU := by
  refine ⟨fun d => live S (d.attained 0),?_⟩
  intro m
  have all : source S = allWords := by
    funext n f
    exact propext ⟨fun _ => trivial, fun _ => Equilibrium.Context.all_of_mu S m f⟩
  change Determination (source S) (comparison (Equilibrium.Context.patterns S))
  rw [all, cube_eq S m]
  exact closed

open FieldTheory.Foundation in
/-- The reflection separates the sphere of trial radius H⁻¹. -/
def separates {d : ℕ} (H : ℝ) (p : M d × M d) : Prop :=
  twoComponents (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+3))) H⁻¹ ∩
    (fixed (euclideanAction (m := d) p.2) : Set (EuclideanSpace ℝ (Fin (d+3))))ᶜ)

private theorem separates_positive {d : ℕ} {H : ℝ} {p : M d × M d} :
    separates H p → 0 < H := by
  rintro ⟨a,b,_,eq⟩
  obtain ⟨x,⟨hx,out⟩,_⟩ := (Set.ext_iff.mp eq a).mpr (by simp)
  have nz : x ≠ 0 := by
    intro e
    subst x
    exact out (Submodule.zero_mem _)
  exact inv_pos.mp ((Metric.mem_sphere.mp hx) ▸ dist_pos.mpr nz)

private theorem pair_separates (H : ℝ) (d : ℕ) :
    separates H (pair d) ↔ 0 < H :=
  ⟨separates_positive,fun h => (FieldTheory.Foundation.thetaMatrix_realizes (m := d) (inv_pos.mpr h)).2⟩

/-! ## The signed Cauchy volume fixes the orientation of the scale -/
section
open FieldTheory.Vacuum.ModeReadings FrameBoost.Transport
def conformal (H : ℝ) (t : strip) : ℝ := 1 / (H * Real.cos t.val)

/-- Preserve one nonzero Cauchy density by a real spinor weight. -/
def preserves (H : ℝ) (t : strip) (w : ℝ) : Prop :=
  ∃ ρ : ℝ, ρ ≠ 0 ∧ conformal H t ^ 3 * (w^2 * ρ) = ρ

private theorem oriented (H : ℝ) (t : strip) (w : ℝ) :
    preserves H t w ↔ 0 < H ∧ |w| = conformal H t ^ (-3/2 : ℝ) := by
  have c := Real.cos_pos_of_mem_Ioo t.property
  have norm (h : 0 < H) (ρ : ℝ) :
      conformal H t ^ 3 * ((conformal H t ^ (-3/2 : ℝ))^2 * ρ) = ρ := by
    have hp : 0 < conformal H t := by unfold conformal; positivity
    rw [← mul_assoc,← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast (conformal H t) 3,
      ← Real.rpow_add hp]
    norm_num
  constructor
  · rintro ⟨ρ,hρ,e⟩
    have d : conformal H t ^ 3 * w^2 = 1 := by
      apply mul_right_cancel₀ hρ
      rw [mul_assoc, e, one_mul]
    have h : 0 < H := by
      by_contra! hn
      have m : conformal H t ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos zero_le_one (mul_nonpos_of_nonpos_of_nonneg hn c.le)
      have a : conformal H t ^ 3 ≤ 0 := by rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) m
      exact (ne_of_lt (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg a (sq_nonneg w)) one_pos)) d
    have hp : 0 < conformal H t := by unfold conformal; positivity
    have eq := norm h 1
    rw [mul_one] at eq
    have sq := mul_left_cancel₀ (pow_ne_zero 3 hp.ne') (d.trans eq.symm)
    exact ⟨h,by rw [← Real.sqrt_sq_eq_abs, sq, Real.sqrt_sq (by positivity)]⟩
  · rintro ⟨h,e⟩
    refine ⟨1,one_ne_zero,?_⟩
    rw [← sq_abs w,e]
    exact norm h 1

/-! ## The scale seen by the five labels -/

/-- A signed displacement parameter has a positive representative exactly
when the ten matrices are independent. The score uses the coefficient
read off the commutator, before any spacetime patch is supplied. -/
structure Intrinsic (h : ℝ) : Prop where
  displacements : LinearIndependent ℝ (Adjoint.gen h) ↔ h ≠ 0
  score : ∀ a, Adjoint.represents h a → (7/3 < Tree.reading a ↔ h ≠ 0)
  killing : ∀ a, Adjoint.represents h a → (0 < (Adjoint.ad a ^ 2).trace ↔ h ≠ 0)
  lambda : 0 < FieldTheory.Projections.vacuumLambda h ↔ h ≠ 0
  fits_iff : ∀ F, fits (SignedSpin.normal h) F ↔ h ≠ 0 ∧ F = weyl
  evolution : (∃! F, fits (SignedSpin.normal h) F) ↔ h ≠ 0
  scale : ∀ H : Cal, (fixedLaw.1 H,fixedLaw.2 H) = (atScale h,resolved) ↔ H.val = |h|
  representative : (∃! H : Cal, (fixedLaw.1 H,fixedLaw.2 H) = (atScale h,resolved)) ↔ h ≠ 0

private theorem intrinsic (h : ℝ) : Intrinsic h := by
  have fit (F) : fits (SignedSpin.normal h) F ↔ h ≠ 0 ∧ F = weyl := by
    by_cases e : h = 0
    · subst h
      exact iff_of_false (physical.contraction.2.2 F) (fun k => k.1 rfl)
    rw [SignedSpin.normal_iff e ⟨1,one_pos⟩,Dynamics.SolutionLaw.determined,and_iff_right e]
  have rep (H : Cal) : (fixedLaw.1 H,fixedLaw.2 H) = (atScale h,resolved) ↔ H.val = |h| := by
    exact (physical.reflection H.val h).trans (by
      simpa only [abs_of_pos H.property] using (abs_eq_abs (a := H.val) (b := h)).symm)
  obtain ⟨t,d⟩ := physical.finite h
  refine ⟨d.faithful,?_,?_,?_,fit,?_,rep,?_⟩
  · intro a u
    rw [(d.unique a).mp u,t.value]
    constructor
    · rintro x rfl
      norm_num at x
    intro e
    nlinarith [sq_pos_of_ne_zero e, sq_nonneg (h^2)]
  · intro a u
    rw [(d.unique a).mp u]
    exact d.positive
  · rw [FieldTheory.Projections.vacuumLambda,mul_pos_iff_of_pos_left (by norm_num),sq_pos_iff]
  · exact ⟨fun ⟨F,hF,_⟩ => ((fit F).mp hF).1, fun e =>
      ⟨weyl,(fit _).mpr ⟨e,rfl⟩,fun F u => ((fit F).mp u).2⟩⟩
  · constructor
    · rintro ⟨H,k,_⟩
      exact abs_pos.mp (by rw [← (rep H).mp k]; exact H.property)
    intro e
    exact ⟨⟨|h|,abs_pos.mpr e⟩,(rep _).mpr rfl,fun H k => Subtype.ext ((rep H).mp k)⟩

/-- The geometric equation acts at the specified parameter itself. -/
def geometric (S : Consequence L G) : Rows := fun H n p C g r a =>
  (starts (Equilibrium.Context.patterns S) H n p g.patch ∧ ScalarTest p C ∧
    measuredBracket H C g.coefficient ∧ readPlanes p C g.planes) ∧
  fits (SignedSpin.normal H) r.1 ∧ Extends r.1 r.2.1 a ∧
    ∀ u, r.2.2 u = r.2.1 (field u * star (field u))

def physicalModels (S : Consequence L G) : Set Candidate :=
  {z | (∀ h : Cal, ∃ n p C g r a, geometric S h.val n p C g r a) ∧
    ∀ (h : Cal) n p C g r a, geometric S h.val n p C g r a ↔
      (z.1 h).covers n p C g r ∧ a = z.2 h}

private theorem physical_iff (H n p C g r a) :
    geometric S H n p C g r a ↔ H ≠ 0 ∧ rows S H n p C g r a := by
  by_cases h : H = 0
  · subst H
    exact iff_of_false (fun e => physical.contraction.2.2 _ e.2.1) (fun e => e.1 rfl)
  rw [and_iff_right h,geometric,physical.contraction.2.1 H h]
  rfl

private theorem admissible (H : ℝ) :
    (∃ n p C g r a, geometric S H n p C g r a) ↔ S.MU ∧ H ≠ 0 := by
  constructor
  · rintro ⟨n,p,C,g,r,a,u⟩
    have e := (physical_iff S H n p C g r a).mp u
    exact ⟨live S ⟨n,p,C,g,r,a,e.2⟩,e.1⟩
  · rintro ⟨m,h⟩
    obtain ⟨n,p,C,g,r,a,u⟩ := ((contextual S).mpr m).attained H
    exact ⟨n,p,C,g,r,a,(physical_iff S H n p C g r a).mpr ⟨h,u⟩⟩

private theorem exact_answer (z : Candidate) :
    z ∈ physicalModels S ↔ S.MU ∧ z = fixedLaw := by
  have eq (h : Cal) (n p C g r a) : geometric S h.val n p C g r a ↔
      Equilibrium.Heat.comparison (Equilibrium.Context.premise S) (Equilibrium.Context.step S) h n p C g r a := by
    rw [physical_iff S,and_iff_right h.property.ne',original S,Equilibrium.Context.bridge_comparison]
  simp only [physicalModels, Set.mem_ofPred_eq, eq]
  exact (Equilibrium.Heat.exact_class (Equilibrium.Context.premise S) (Equilibrium.Context.step S) z).trans
    (and_congr_left fun _ => Equilibrium.Context.bridge_mu S)

open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundBasis

/-- An actual diagonal matrix element at the specified scalar level. -/
def precision (C : Cov) (e x : ℝ) : Prop :=
  ∃ i : FieldTheory.Scalar.RoundBasis.Mode 5, eigenvalue i = e ∧ coeff (C (fullMode i)) i = ((x⁻¹ : ℝ) : ℂ)

/-- One finite tree score and two scalar precisions on the same geometric row. -/
def readings (T x y : ℝ) (u : ℝ × Cov) : Prop :=
  (∃ h, u.1 = |h| ∧ ∃ n p g r a, geometric S h n p u.2 g r a ∧
      InferenceOpening.profile (d:=0) (Equilibrium.Context.patterns S 3)
        ![g.coefficient, 1-g.coefficient, 0] 0 = T) ∧
    precision u.2 0 x ∧ precision u.2 4 y

private theorem readings_iff (T x y H : ℝ) (C : Cov) :
    readings S T x y (H,C) ↔ S.MU ∧ 0 < H ∧ 2*(1+H^2)^2+1/3 = T ∧
      ∃ p, Equilibrium.Round.presents C p ∧ Equilibrium.Round.line p 0 = x ∧ Equilibrium.Round.line p 4 = y := by
  have obs {p} (hp : Equilibrium.Round.presents C p) (e v : ℝ) (n : ℕ)
      (hn : FieldTheory.Scalar.RoundEigenvalues.lambda 5 n = e) :
      precision C e v ↔ Equilibrium.Round.line p e = v := by
    constructor
    · rintro ⟨i,hi,d⟩
      rw [Equilibrium.Round.readout hp,hi,Complex.ofReal_inj,inv_inj] at d
      exact d
    · rintro rfl
      obtain ⟨i,hi⟩ := FieldTheory.Scalar.RoundSpectrum.realized (d:=5) (by decide) n
      exact ⟨i,hi.trans hn,by rw [Equilibrium.Round.readout hp,hi,hn]⟩
  have score (H : ℝ) : Tree.reading (-(H^2)) = 2*(1+H^2)^2+1/3 := (physical.finite H).1.value
  constructor
  · rintro ⟨⟨k,hk,n,p,g,r,a,u,hT⟩,hx,hy⟩
    change H = |k| at hk
    subst H
    obtain ⟨m,h⟩ := (admissible S k).mp ⟨n,p,C,g,r,a,u⟩
    have z := (((contextual S).mpr m).answer _).mpr rfl
    obtain ⟨⟨_,_,hc,e,_⟩,_⟩ := (z.2 k n p C g r a).mp ((physical_iff S _ _ _ _ _ _ _).mp u).2
    obtain ⟨b,s,hb,hs,hr⟩ := hc
    let q : Cal × Cal := (⟨b,hb⟩,⟨s,hs⟩)
    have hp : Equilibrium.Round.presents C q := hr
    rw [cube_eq S m,e] at hT
    exact ⟨m,abs_pos.mpr h,by rw [sq_abs,← score k]; exact hT,q,hp,
      (obs hp _ _ 0 (by norm_num [FieldTheory.Scalar.RoundEigenvalues.lambda])).mp hx,
      (obs hp _ _ 1 (by norm_num [FieldTheory.Scalar.RoundEigenvalues.lambda])).mp hy⟩
  · rintro ⟨m,h,hT,q,hq,hx,hy⟩
    have z := (((contextual S).mpr m).answer _).mpr rfl
    obtain ⟨n,p,D,g,r,a,u⟩ := z.1 H
    obtain ⟨⟨hn,hp,_,e,rest⟩,ha⟩ := (z.2 H n p D g r a).mp u
    have hc : C ∈ Observables.massiveCovariances 5 := ⟨_,_,q.1.property,q.2.property,hq⟩
    exact ⟨⟨H,(abs_of_pos h).symm,n,p,g,r,a,(physical_iff S _ _ _ _ _ _ _).mpr
      ⟨h.ne',(z.2 H n p C g r a).mpr ⟨⟨hn,hp,hc,e,rest⟩,ha⟩⟩,by rw [cube_eq S m,e]; exact (score H).trans hT⟩,
      (obs hq _ _ 0 (by norm_num [FieldTheory.Scalar.RoundEigenvalues.lambda])).mpr hx,
      (obs hq _ _ 1 (by norm_num [FieldTheory.Scalar.RoundEigenvalues.lambda])).mpr hy⟩

private theorem three_readings (T x y : ℝ) :
    (∃! u : ℝ × Cov, readings S T x y u) ↔ S.MU ∧ 7/3 < T ∧ 0 < x ∧ x < y := by
  constructor
  · rintro ⟨⟨H,C⟩,r,_⟩
    obtain ⟨m,h,rfl,p,_,rfl,rfl⟩ := (readings_iff S T x y H C).mp r
    refine ⟨m,?_,?_,?_⟩
    · nlinarith [sq_pos_of_pos h,sq_nonneg (H^2)]
    · exact mul_pos p.1.property (by simpa using p.2.property)
    · exact mul_lt_mul_of_pos_left (by linarith : 0+p.2.val < 4+p.2.val) p.1.property
  · rintro ⟨m,t,h,e⟩
    let k := (T-1/3)/2
    have v : 1 < Real.sqrt k := Real.lt_sqrt_of_sq_lt (by unfold k; linarith)
    let H := Real.sqrt (Real.sqrt k - 1)
    have hH : 0 < H := Real.sqrt_pos.mpr (by linarith)
    have s : 2*(1+H^2)^2+1/3 = T := by
      rw [show H^2 = _ from Real.sq_sqrt (sub_nonneg.mpr v.le),add_sub_cancel,
        Real.sq_sqrt (show 0 ≤ k by unfold k; linarith)]
      unfold k; ring
    have d := sub_pos.mpr e
    let p : Cal × Cal := (⟨(y-x)/4,by positivity⟩,⟨4*x/(y-x),by positivity⟩)
    let C : Cov := ((p.1.val⁻¹ : ℝ) : ℂ) • massiveResolvent p.2.val p.2.property
    have hp : Equilibrium.Round.presents C p := fun _ => rfl
    have hx : Equilibrium.Round.line p 0 = x := by unfold Equilibrium.Round.line; dsimp [p]; field_simp; ring
    have hy : Equilibrium.Round.line p 4 = y := by unfold Equilibrium.Round.line; dsimp [p]; field_simp; ring
    refine ⟨(H,C),(readings_iff S T x y H C).mpr ⟨m,hH,s,p,hp,hx,hy⟩,?_⟩
    rintro ⟨K,D⟩ a
    obtain ⟨_,hK,u,q,hq,f,g⟩ := (readings_iff S T x y K D).mp a
    have eq : q = p := by
      unfold Equilibrium.Round.line at hx hy f g
      have b : q.1.val = p.1.val := by linarith
      rw [b] at f
      exact Prod.ext (Subtype.ext b) (Subtype.ext (mul_left_cancel₀ p.1.property.ne' (by linarith)))
    subst q
    refine Prod.ext ?_ (ContinuousLinearMap.ext fun x => (hq x).trans (hp x).symm)
    have a : 1+K^2 = 1+H^2 := (sq_eq_sq₀ (by positivity) (by positivity)).mp (by linarith)
    exact (sq_eq_sq₀ hK.le hH.le).mp (by linarith)

end

end
end Physics

/-! ## From the signed vacuum to the scalar family -/
namespace Physics.Zonal
noncomputable section
open Filter Topology Real
set_option maxHeartbeats 1000000
open scoped ComplexConjugate
/-- The degree n character on the two phases z, conjugate z. -/
def character (n : ℕ) (z : ℂ) := ∑ k ∈ Finset.range (n+1), z^k * conj z^(n-k)

def weight (n : ℕ) : ℝ := 1 / (2 * (n+1:ℝ))

def projected (n : ℕ) (z : ℂ) : ℂ := (n+1 : ℂ) * character n z / (2*(π:ℂ)^2)

private theorem generate {z : ℂ} (hz : ‖z‖ = 1) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n => (r:ℂ)^n * weight n * projected n z)
      ((1/(4*π^2*(1-2*r*z.re+r^2)) : ℝ) : ℂ) := by
  have g (w : ℂ) (h : ‖w‖ = 1) : HasSum (fun n : ℕ => ((r:ℂ)*w)^n) (1 - (r:ℂ)*w)⁻¹ :=
    hasSum_geometric_of_norm_lt_one (by simpa [norm_mul,h] using hr)
  have p := g z hz
  have q := g (conj z) (by simpa)
  have c := hasSum_sum_range_mul_of_summable_norm p.summable.norm q.summable.norm
  have d : (1-(r:ℂ)*z) * (1-(r:ℂ)*conj z) = ((1-2*r*z.re+r^2:ℝ):ℂ) := by
    have l : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,hz]; norm_num
    have e := Complex.add_conj z
    push_cast at e ⊢
    linear_combination (r:ℂ)^2 * l - r * e
  rw [p.tsum_eq,q.tsum_eq,← mul_inv,d] at c
  convert! (c.div_const (4 * (π:ℂ)^2)) using 1
  · funext n
    have a : (∑ k ∈ Finset.range (n+1), ((r:ℂ)*z)^k * ((r:ℂ)*conj z)^(n-k)) =
        (r:ℂ)^n * character n z := by
      rw [character,Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have le := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le le]
    rw [a, weight,projected]
    push_cast
    have h : (n:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
    ring
  · push_cast
    rw [one_div,div_eq_mul_inv,← mul_inv,mul_comm (4*(π:ℂ)^2)]

def G (u : ℝ) := 1 / (8*π^2*(1-u))

/-- Radial form of the Laplacian on the unit four-sphere, in the inner product variable. -/
def radial (g : ℝ → ℝ) (u : ℝ) := (1-u^2) * deriv (deriv g) u - 4*u * deriv g u

private theorem shifted {u : ℝ} (hu : u < 1) (s : ℝ) :
    -radial G u + s * G u = (s-2) * G u := by
  let c := 8 * π ^ 2
  have pos : 0 < c := by unfold c; positivity
  have d {x : ℝ} (hx : x < 1) (n : ℕ) : HasDerivAt (fun v => 1/(c*(1-v)^n))
      ((n:ℝ)/(c*(1-x)^(n+1))) x := by
    have p : 0 < 1 - x := by linarith
    convert! (hasDerivAt_const x (1:ℝ)).div ((((hasDerivAt_id' x).const_sub 1).pow n).const_mul c)
      (by dsimp; positivity) using 1
    rcases n with _|n
    · simp
    · simp only [Pi.pow_apply,Nat.succ_sub_one,Nat.cast_succ,pow_succ]
      field_simp
      ring
  have eq : deriv G =ᶠ[𝓝 u] (fun v => 1/(c*(1-v)^2)) := by
    filter_upwards [gt_mem_nhds hu] with v hv
    unfold G
    simpa only [c,pow_one,Nat.cast_one] using (d hv 1).deriv
  rw [radial,eq.deriv_eq,(d hu 2).deriv,eq.eq_of_nhds]
  have k : 0 < 1-u := by linarith
  unfold G
  dsimp [c]
  norm_num
  field_simp
  ring

private theorem boundary {z : ℂ} (hz : ‖z‖ = 1) (hu : z.re < 1) :
    Tendsto (fun r : ℝ => ∑' n, (r:ℂ)^n * weight n * projected n z) (𝓝[<] 1) (𝓝 (G z.re : ℂ)) := by
  let f := fun r : ℝ => ((1/(4*π^2*(1-2*r*z.re+r^2)) : ℝ) : ℂ)
  have d : 1 - 2*1*z.re+(1:ℝ)^2 ≠ 0 := by linarith
  have h : ContinuousAt f 1 := by
    unfold f
    fun_prop (disch := exact mul_ne_zero (by positivity) d)
  have ht : f 1 = G z.re := by
    unfold f G
    congr 2
    ring
  rw [← ht]
  refine h.continuousWithinAt.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with r hr hp
  exact (generate hz (r := r) (by rwa [abs_of_pos hp])).tsum_eq.symm

private theorem mode (n : ℕ) (s : ℝ) (hs : 0 < s) :
    4*weight n*weight (n+1) = 1/((n:ℝ)*(n+3)+s) ↔ s = 2 := by
  unfold weight
  push_cast
  field_simp
  constructor <;> intro h <;> linarith

/-- Zonal profiles are compared off the diagonal, including antipodal pairs. -/
def Extends (g : ℝ → ℝ) : Prop := ∀ z : ℂ, ‖z‖ = 1 → z.re < 1 →
    Tendsto (fun r : ℝ => ∑' n, (r:ℂ)^n * weight n * projected n z) (𝓝[<] 1) (𝓝 (g z.re : ℂ))

private theorem extend (g : ℝ → ℝ) :
    Extends g ↔ Set.EqOn g G (Set.Ico (-1) 1) := by
  constructor
  · intro f u h
    let z : ℂ := ⟨u, √(1-u^2)⟩
    have b : 0 ≤ 1-u^2 := by nlinarith [h.1,h.2]
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_def]
      have e : Complex.normSq z = 1 := by
        simp only [Complex.normSq_apply,z,← sq,sq_sqrt b]
        ring
      rw [e,sqrt_one]
    exact Complex.ofReal_inj.mp (tendsto_nhds_unique (f z hz h.2) (boundary hz h.2))
  · intro e z hz h
    have t : -1 ≤ z.re := by
      have a := Complex.abs_re_le_norm z
      rw [hz] at a
      exact (abs_le.mp a).1
    rw [e ⟨t,h⟩]
    exact boundary hz h

private theorem detect {u : ℝ} (hu : u < 1) (s : ℝ) :
    -radial G u + s * G u = 0 ↔ s = 2 := by
  have a : 0 < G u := by
    unfold G
    have : 0 < 1-u := sub_pos.mpr hu
    positivity
  rw [shifted hu,mul_eq_zero,or_iff_left a.ne',sub_eq_zero]

open Submodule
open scoped RealInnerProductSpace

abbrev Point := EuclideanSpace ℝ (Fin 5)

/-- Values on a single equator determine any orthogonally invariant two-point
kernel on the four-sphere, even without a postulated radial form. -/
def Equator : Prop := ∀ (n : Point), ‖n‖ = 1 → ∀ K : Point → Point → ℝ,
  (∀ R : Point ≃ₗᵢ[ℝ] Point, ∀ x y, K (R x) (R y) = K x y) →
  (∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → x ≠ y → ⟪n,x⟫ = 0 → ⟪n,y⟫ = 0 →
    K x y = G ⟪x,y⟫) →
  ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → x ≠ y → K x y = G ⟪x,y⟫

private theorem equator : Equator := by
  classical
  intro n hn K inv given x y hx hy ne
  let V := span ℝ ({x,y} : Set Point)
  have dim : Module.finrank ℝ V ≤ 2 := by
    have a := finrank_span_le_card (R := ℝ) ({x,y} : Set Point)
    simpa [V,ne] using a
  have pos : 0 < Module.finrank ℝ Vᗮ := by
    have a := finrank_add_finrank_orthogonal V
    rw [show Module.finrank ℝ Point = 5 by simp [Point]] at a
    omega
  have := Module.nontrivial_of_finrank_pos pos
  obtain ⟨v,hv⟩ := exists_ne (0:Vᗮ)
  let u : Vᗮ := ‖v‖⁻¹ • v
  have unit : ‖(u:Point)‖ = ‖n‖ := by
    change ‖u‖ = ‖n‖
    rw [hn]
    simp [u,norm_smul,hv]
  let R := (ℝ ∙ ((u:Point)-n))ᗮ.reflection
  have on (z : Point) (hz : z ∈ V) : ⟪n,R z⟫ = 0 := by
    have turn : R u = n := reflection_sub unit
    rw [← turn,R.inner_map_map]
    exact inner_left_of_mem_orthogonal hz u.property
  rw [← inv R x y, given (R x) (R y) ((R.norm_map _).trans hx) ((R.norm_map _).trans hy)
    (R.injective.ne ne) (on x (subset_span (by simp))) (on y (subset_span (by simp))), R.inner_map_map]

/-- The pole has unit mass for the radial four-sphere volume. -/
def Identity (g : ℝ → ℝ) (s : ℝ) : Prop := ∀ f : ℝ → ℝ, ContDiff ℝ 2 f →
  (∫ u in (-1:ℝ)..1, 2*π^2*(1-u^2)*g u*(-radial f u + s*f u)) = f 1

private theorem weak : Identity G 2 := by
  intro f hf
  let P := fun u : ℝ => (1+u)^2 * (f u - (1-u) * deriv f u)/4
  let L := fun u : ℝ => (1+u)/4 * (-radial f u + 2*f u)
  obtain ⟨d,_,c⟩ := (contDiff_succ_iff_deriv (n:=1)).mp hf
  have l : Continuous L := by
    have a := hf.continuous
    have b := c.continuous
    have b' := c.continuous_deriv le_rfl
    unfold L radial
    fun_prop
  have eq (u : ℝ) : HasDerivAt P (L u) u := by
    have a := hasDerivAt_id' u
    have b := (d u).hasDerivAt
    have e := (c.differentiable one_ne_zero u).hasDerivAt
    convert! ((((a.const_add 1).pow 2).mul (b.sub ((a.const_sub 1).mul e))).div_const 4) using 1
    simp only [L,radial,Pi.pow_apply,Pi.sub_apply,Pi.mul_apply]
    ring
  calc
    _ = ∫ u in (-1:ℝ)..1, L u := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro u h
      have ne : 0 < 1-u := sub_pos.mpr h.2
      unfold L G
      field_simp
      ring
    _ = P 1 - P (-1) := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => eq u) (l.intervalIntegrable _ _)
    _ = f 1 := by simp [P]; ring

private theorem normalized {g : ℝ → ℝ} (h : Extends g) (s : ℝ) : Identity g s ↔ s = 2 := by
  have id : Identity g 2 := by
    intro f hf
    rw [← weak f hf]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro u hu
    simp only [(extend g).mp h ⟨hu.1.le,hu.2⟩]
  constructor
  · intro a
    have q := id (fun _ => 1) contDiff_const
    have p := a (fun _ => 1) contDiff_const
    simp [radial,intervalIntegral.integral_mul_const] at q p
    linear_combination 2 * p - s * q
  · rintro rfl
    exact id

/-- Raising the degree preserves normalization at the pole. -/
private theorem zonalModes (n : ℕ) :
    ∃ p : ℝ → ℝ, ContDiff ℝ 2 p ∧ p 1 = 1 ∧
      ∀ u, -radial p u = (n:ℝ)*(n+3)*p u := by
  induction n with
  | zero => exact ⟨fun _ => 1,contDiff_const,rfl,by simp [radial]⟩
  | succ n h =>
    obtain ⟨p,s,v,e⟩ := h
    have dp : ContDiff ℝ 1 (deriv p) := s.deriv'
    let q := fun u : ℝ => u*p u - (1-u^2)*deriv p u/(n+3)
    let a := fun u : ℝ => ((n:ℝ)+1)*p u + ((n:ℝ)+1)/(n+3)*u*deriv p u
    have h3 : (n:ℝ)+3 ≠ 0 := by positivity
    have d (u : ℝ) : HasDerivAt q (a u) u := by
      have j := hasDerivAt_id' u
      convert (j.mul ((s.differentiable (by norm_num) u).hasDerivAt)).sub
        ((((j.pow 2).const_sub 1).mul ((s.differentiable_deriv_two u).hasDerivAt)).div_const (n+3)) using 1
      have op := e u
      unfold radial at op
      unfold a
      simp only [Pi.pow_apply]
      field_simp
      linear_combination -op
    have da : deriv q = a := funext fun u => (d u).deriv
    refine ⟨q,?_,by simp [q,v],?_⟩
    · apply (contDiff_succ_iff_deriv (n:=1)).mpr
      refine ⟨fun u => (d u).differentiableAt,by simp,?_⟩
      rw [da]
      have p1 : ContDiff ℝ 1 p := s.of_le (by norm_num)
      unfold a
      fun_prop
    intro u
    have j := hasDerivAt_id' u
    have a' := (((s.differentiable (by norm_num) u).hasDerivAt).const_mul ((n:ℝ)+1)).add
      ((j.const_mul (((n:ℝ)+1)/(n+3))).mul ((s.differentiable_deriv_two u).hasDerivAt))
    have op := e u
    unfold radial at *
    rw [da]
    rw [show deriv a u = _ from a'.deriv]
    unfold a q
    push_cast
    field_simp
    linear_combination u*op

/-- Normalized zonal tests exist at every degree. Their integrals against
the Abel profile recover exactly the adjacent scalar multipliers. -/
def Harmonics : Prop := ∀ (g : ℝ → ℝ), Extends g → ∀ n : ℕ,
    ∃ p : ℝ → ℝ, ContDiff ℝ 2 p ∧ p 1 = 1 ∧
    (∀ u, -radial p u = (n:ℝ)*(n+3)*p u) ∧
    (∫ u in (-1:ℝ)..1, 2*π^2*(1-u^2)*g u*p u) = 4*weight n*weight (n+1)

private theorem harmonics : Harmonics := by
  intro g hg n
  obtain ⟨p,h,v,e⟩ := zonalModes n
  refine ⟨p,h,v,e,?_⟩
  have a := (normalized hg 2).mpr rfl p h
  rw [v] at a
  have op (u : ℝ) : 2*π^2*(1-u^2)*g u*(-radial p u + 2*p u) =
      2*π^2*(1-u^2)*g u*p u*((n:ℝ)*(n+3)+2) := by rw [e]; ring
  simp_rw [op] at a
  rw [intervalIntegral.integral_mul_const] at a
  rw [(mode n 2 (by norm_num)).mpr rfl]
  exact (eq_div_iff (by positivity)).mpr a

structure Facts : Prop where
  harmonics : Harmonics
  equatorial : Equator
  source : ∀ {g}, Extends g → ∀ s, Identity g s ↔ s = 2
  modes : ∀ n s, 0 < s → (4*weight n*weight (n+1) = 1/((n:ℝ)*(n+3)+s) ↔ s = 2)
  generating : ∀ {z : ℂ}, ‖z‖ = 1 → ∀ {r : ℝ}, |r| < 1 →
    HasSum (fun n => (r:ℂ)^n * weight n * projected n z)
      ((1/(4*π^2*(1-2*r*z.re+r^2)) : ℝ) : ℂ)
  abel : Extends G
  unique : ∀ g, Extends g ↔ Set.EqOn g G (Set.Ico (-1) 1)
  equation : ∀ {u}, u < 1 → ∀ s, -radial G u + s * G u = (s-2) * G u
  shift : ∀ {u}, u < 1 → ∀ s, -radial G u + s * G u = 0 ↔ s = 2

private theorem facts : Facts := ⟨harmonics,equator,normalized,mode,generate,fun _ => boundary,extend,shifted,detect⟩

end
end Physics.Zonal

/-! ## The scalar reading of the signed vacuum on the three-sphere -/
namespace Physics.VacuumScalar
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open FieldTheory.Vacuum.ModeReadings FieldTheory.Vacuum.GlobalOccupation FieldTheory.Vacuum.PolynomialDensity
open FieldTheory.Vacuum.PolynomialSymmetry FieldTheory.Vacuum.Geometry
open scoped ComplexOrder
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

def project (n : ℕ) : Spinor →ₗ[ℂ] Spinor :=
  (1/(2*(n+1)):ℂ) • (dirac + (n+3/2:ℂ) • LinearMap.id)

private theorem mode (k : Mode) :
    project k.1 (coreMode k) = if 0 < omega k then coreMode k else 0 := by
  have p := Physics.closed.physics _ ((Physics.closed.answer _).mpr rfl)
  rw [project,LinearMap.smul_apply,LinearMap.add_apply,coreMode_frequency,LinearMap.smul_apply,
    LinearMap.id_apply,← add_smul (omega k:ℂ) (k.1+3/2:ℂ) (coreMode k),smul_smul]
  rcases p.roots k with e|e <;> rw [e]
  · rw [ite_eq_right (by have h : 0 ≤ (k.1:ℝ) := Nat.cast_nonneg _; linarith)]
    push_cast
    rw [neg_add_cancel,mul_zero,zero_smul ℂ (coreMode k)]
  · rw [ite_eq_left (by positivity)]
    push_cast
    rw [show (k.1:ℂ)+1/2+(k.1+3/2) = 2*(k.1+1) by ring,
      one_div,inv_mul_cancel₀ (by exact_mod_cast (show (2*(k.1+1):ℝ) ≠ 0 by positivity)),one_smul]

/-- The signed vacuum on the completed field algebra, including off-diagonal probes. -/
def Positive : Prop := ∀ {n : ℕ} {x : Spinor} (_ : x ∈ layer piece n) (v : FullSpinor),
    completedWeylState (field (embed x) * star (field v)) = inner ℂ v (embed (project n x))

private theorem positive : Positive := by
  intro n x hx v
  classical
  have core (k : Mode) (w : FullSpinor) :
      vacuumState (physicalField (embed (coreMode k)) * star (physicalField w)) =
        inner ℂ w (embed (project k.1 (coreMode k))) := by
    refine embed_dense.induction_on (p:=fun w =>
      vacuumState (physicalField (embed (coreMode k)) * star (physicalField w)) =
        inner ℂ w (embed (project k.1 (coreMode k)))) w ?_ ?_
    · apply isClosed_eq
      · change Continuous (fun u : FullSpinor => inner ℂ vacuum
          ((physicalField (embed (coreMode k)) * star (physicalField u)) vacuum))
        fun_prop (disch := exact physicalField.continuous)
      · fun_prop
    intro y
    have a : y ∈ Submodule.span ℂ (Set.range coreMode) := by rw [coreMode_span]; trivial
    induction a using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      rw [mode]
      change completedWeylState (field (fullMode k) * star (field (fullMode j))) = _
      rw [← completedBasis_apply,← completedBasis_apply,Observables.SignedOccupation.signed_covariance]
      by_cases h : 0 < omega k
      · rw [ite_eq_left h,embed_inner,orthonormal_iff_ite.mp orthonormal_coreMode]
        simp [h,eq_comm]
      · simp [h]
    | zero => simp only [map_zero,star_zero Operators,mul_zero,inner_zero_left]
    | add a b _ _ ha hb => rw [map_add,map_add,star_add (physicalField (embed a)) (physicalField (embed b)),mul_add,map_add,ha,hb,inner_add_left]
    | smul c y _ h => rw [map_smul,map_smul,star_smul,mul_smul_comm,map_smul,h,inner_smul_left]; rfl
  let b := (layerBasis piece dirac dirac_symmetric (fun m _ h => dirac_preserves m h) n).toBasis
  let u : layer piece n := ⟨x,hx⟩
  have e := congrArg (layer piece n).subtype (b.sum_repr u)
  change _ = x at e
  rw [map_sum] at e
  change vacuumState (physicalField (embed x) * star (physicalField v)) = _
  rw [← e]
  simp only [map_sum,map_smul,Finset.sum_mul,smul_mul_assoc,smul_eq_mul,inner_sum,inner_smul_right]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (core ⟨n,i⟩ v)

def up (f : Scalar) := unpack.symm (f,0)
def down (f : Scalar) := unpack.symm (0,f)
def traceSpin (n : ℕ) (f : Scalar) :=
  (unpack (project n (up f))).1 + (unpack (project n (down f))).2

private theorem pair_layer {n} {x y : Scalar}
    (a : x ∈ layer (roundCorePiece μ) n) (b : y ∈ layer (roundCorePiece μ) n) :
    unpack.symm (x,y) ∈ layer piece n := by
  cases n with
  | zero =>
    rw [layer,mem_piece,ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨a,b⟩
  | succ n =>
    refine ⟨?_,((piece n).mem_orthogonal _).mpr ?_⟩
    · refine (mem_piece _ _).mpr ?_
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨a.1,b.1⟩
    intro z hz
    obtain ⟨l,r⟩ := (mem_piece _ _).mp hz
    rw [spinor_inner,ContinuousLinearEquiv.apply_symm_apply]
    rw [((roundCorePiece μ n).mem_orthogonal _).mp a.2 _ l,
      ((roundCorePiece μ n).mem_orthogonal _).mp b.2 _ r,add_zero]

def measure (x y : Spinor) := completedWeylState (field (embed x) * star (field (embed y)))

def SpinTrace : Prop := ∀ {n} {f : Scalar} (_ : f ∈ layer (roundCorePiece μ) n),
    (∀ g, measure (up f) (up g) + measure (down f) (down g) = inner ℂ g (traceSpin n f)) ∧
    (1/2:ℂ) • f - (1/2:ℂ) • traceSpin n f = (Zonal.weight n : ℂ) • f

private theorem spin_trace : SpinTrace := by
  intro n f hf
  constructor
  · intro g
    have h : (0 : Scalar) ∈ layer (roundCorePiece μ) n := Submodule.zero_mem _
    unfold measure up down
    rw [positive (pair_layer hf h),positive (pair_layer h hf),embed_inner,embed_inner,
      spinor_inner,spinor_inner,traceSpin,inner_add_right (𝕜:=ℂ) (E:=Scalar)]
    simp only [up,down,ContinuousLinearEquiv.apply_symm_apply,inner_zero_left (𝕜:=ℂ) (E:=Scalar),
      zero_add,add_zero]
  · have q : traceSpin n f = (1/(2*(n+1)):ℂ) • ((2*n:ℂ) • f) := by
      simp [traceSpin,project,dirac,principal,up,down,clifford,spinA,spinB,spinC]
      module
    rw [q,smul_smul,smul_smul,← sub_smul (1/2:ℂ) _ f]
    congr 1
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show (n:ℝ)+1 ≠ 0 by positivity)
    unfold Zonal.weight
    push_cast
    field_simp
    ring

end
end Physics.VacuumScalar

namespace Physics.VacuumScalar
noncomputable section
open Single Equilibrium.Round
open FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundEigenvalues

/-- Adjacent readings, on the entire scalar Hilbert basis. -/
def adjacent (C : Cov) : Prop :=
  ∀ k : Mode 5, coeff (C (fullMode k)) k = (4 * Zonal.weight k.1 * Zonal.weight (k.1+1) : ℝ)

/-- Every positive pair occurs. The adjacent product selects precisely the
unit-amplitude shift two, with precisions two and six at levels zero and four. -/
def Spectrum : Prop := ∀ (z : AllScales) (_ : z ∈ models raw) (H : ℝ),
    let p : Cal × Cal := (⟨1,one_pos⟩,⟨2,by norm_num⟩)
    (∀ n : ℕ, (∃ k : Mode 5, eigenvalue k = lambda 5 n) ∧
      4 * Zonal.weight n * Zonal.weight (n+1) = 1 / ((n:ℝ)*((n:ℝ)+3)+2)) ∧
    (∀ q : Cal × Cal, ∃! C : Cov, C ∈ (z.1 H).scalars ∧ readsPair C q) ∧
    (∃! C : Cov, C ∈ (z.1 H).scalars ∧ adjacent C) ∧
    (∀ C ∈ (z.1 H).scalars, adjacent C ↔ ∀ q, readsPair C q ↔ q = p) ∧
    ∃ i j : Mode 5, eigenvalue i = 0 ∧ eigenvalue j = 4 ∧
      ∀ C, adjacent C → (coeff (C (fullMode i)) i)⁻¹ = 2 ∧ (coeff (C (fullMode j)) j)⁻¹ = 6

private theorem reconstruction : Spectrum := by
  intro z hz H
  obtain rfl := (Physics.closed.answer z).mp hz
  intro p
  have product (n : ℕ) : 4 * Zonal.weight n * Zonal.weight (n+1) = 1 / ((n:ℝ)*((n:ℝ)+3)+2) :=
    (Zonal.facts.modes n 2 (by norm_num)).mpr rfl
  have all (q : Cal × Cal) : ∃! C : Cov, C ∈ (determinedLaw.1 H).scalars ∧ readsPair C q := by
    let C : Cov := ((q.1.val⁻¹ : ℝ) : ℂ) • massiveResolvent q.2.val q.2.property
    have h : Equilibrium.Round.presents C q := fun _ => rfl
    refine ⟨C,⟨⟨_,_,q.1.property,q.2.property,h⟩,(probes_exact h q).mpr rfl⟩,?_⟩
    rintro D ⟨hd,rd⟩
    have t := ((parameters hd).2.1 q).mp rd
    exact ContinuousLinearMap.ext fun f => (t f).trans (h f).symm
  have a (k : Mode 5) : 4 * Zonal.weight k.1 * Zonal.weight (k.1+1) = (line p (eigenvalue k))⁻¹ := by
    rw [product,eigenvalue_exact,one_div]
    congr 1
    simp only [line,p,lambda,one_mul,Nat.cast_ofNat]
    ring
  have eq (C : Cov) (hc : C ∈ (determinedLaw.1 H).scalars) : adjacent C ↔ readsPair C p := by
    constructor
    · intro e
      obtain ⟨i,j,hi,hj⟩ := two_points
      exact ⟨i,j,hi,hj,by rw [e i,a],by rw [e j,a]⟩
    intro e k
    rw [a]
    exact readout (((parameters hc).2.1 p).mp e) k
  obtain ⟨C,⟨hc,r⟩,unique⟩ := all p
  refine ⟨fun n => ⟨FieldTheory.Scalar.RoundSpectrum.realized (by decide) n,product n⟩,all,
    ⟨C,⟨hc,(eq C hc).mpr r⟩,fun D h => unique D ⟨h.1,(eq D h.1).mp h.2⟩⟩,?_,?_⟩
  · intro D h
    rw [eq D h]
    exact ⟨fun e => probes_exact (((parameters h).2.1 p).mp e), fun e => (e p).mpr rfl⟩
  obtain ⟨i,hi⟩ := FieldTheory.Scalar.RoundSpectrum.realized (d:=5) (by decide) 0
  obtain ⟨j,hj⟩ := FieldTheory.Scalar.RoundSpectrum.realized (d:=5) (by decide) 1
  norm_num [lambda] at hi hj
  refine ⟨i,j,hi,hj,?_⟩
  intro D h
  rw [h i,h j,a,a,hi,hj]
  norm_num [line,p]

/-- The adjacent product generates the entire positive family by a bounded
operator shift. Its inverse is explicit on the full Hilbert space. -/
def Resolvent : Prop := ∀ (z : AllScales) (_ : z ∈ models raw) (H : ℝ)
    (V C : Cov) (_ : V ∈ (z.1 H).scalars) (_ : adjacent V)
    (_ : C ∈ (z.1 H).scalars) (p : Cal × Cal) (_ : readsPair C p),
    let d := ((p.2.val - 2 : ℝ) : ℂ)
    let A := 1 + d • V
    let J := 1 - d • ((p.1.val : ℂ) • C)
    A * J = 1 ∧ J * A = 1 ∧ C = (p.1.val : ℂ)⁻¹ • (V * J)

private theorem generate : Resolvent := by
  intro z hz H V C hv v hc p r
  have w := (((reconstruction z hz H).2.2.2.1 V hv).mp v _).mpr rfl
  obtain rfl := (Physics.closed.answer z).mp hz
  let R (s : ℝ) (hs : 0 < s) : Cov := massiveResolvent s hs
  have shift (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      R a ha * (1 - ((b-a : ℝ) : ℂ) • R b hb) = R b hb := by
    apply ContinuousLinearMap.ext
    intro x
    change R a ha (x - ((b-a : ℝ) : ℂ) • R b hb x) = R b hb x
    apply Eq.symm
    unfold R
    rw [← massiveResolvent_iff]
    rw [Complex.ofReal_sub,sub_smul,sub_sub,sub_add_cancel]
    exact (massiveResolvent_iff b hb x (R b hb x)).mpr rfl
  have e : V = R 2 (by norm_num) := by
    apply ContinuousLinearMap.ext
    intro x
    simpa [R] using (((parameters hv).2.1 _).mp w x)
  have t : C = (p.1.val : ℂ)⁻¹ • R p.2.val p.2.property := by
    apply ContinuousLinearMap.ext
    intro x
    simpa [R] using (((parameters hc).2.1 p).mp r x)
  have f : (p.1.val : ℂ) • C = R p.2.val p.2.property := by
    rw [t,smul_inv_smul₀ (by exact_mod_cast p.1.property.ne')]
  have q := shift 2 p.2.val (by norm_num) p.2.property
  have g := shift p.2.val 2 p.2.property (by norm_num)
  rw [← neg_sub p.2.val 2,Complex.ofReal_neg,
    neg_smul ((p.2.val-2:ℝ):ℂ) (R 2 (by norm_num)),sub_neg_eq_add] at g
  dsimp only
  rw [f,e]
  refine ⟨?_,?_,by rw [q,t]⟩
  · erw [add_mul,one_mul,smul_mul_assoc,q,sub_add_cancel]
  · erw [sub_mul,one_mul,smul_mul_assoc,g,add_sub_cancel_right]

structure Facts : Prop where
  positive : Positive
  spinTrace : SpinTrace
  transform : Zonal.Facts
  spectrum : Spectrum
  resolvent : Resolvent

private theorem facts : Facts := ⟨positive,spin_trace,Zonal.facts,reconstruction,generate⟩

end
end Physics.VacuumScalar

/-! ## Equivalence of the clock and word presentations -/
namespace Physics.Rotation
noncomputable section
open TwoClocks
open Pairing (exchange six y6)
set_option maxHeartbeats 1200000

def axis (j : Fin 3) : Weight := six (j.castAdd 3) - six (j.natAdd 3)
def height (x : Weight) (j : Fin 3) := (∑ i, x i * axis j i) / 4

/-- The middle reflection transports the two charge readings. -/
def transportedY (x : Weight) := y6 x + 6 * height x 1
def transportedQ (x : Weight) := electric x + 3 * height x 1

def clockGrade : Set Weight := {x | x ∈ shell ∧ K x % 3 = 1}
def wordGrade : Set Weight := {x | x ∈ shell ∧ TwoClocks.joint x % 3 = 2}

private theorem integral : ∀ x ∈ shell, ∀ j, 4 * height x j = ∑ i, x i * axis j i := by
  decide +kernel

private theorem add {x : Weight} (hx : x ∈ shell) (y : Weight) :
    exchange (x+y) = exchange x + exchange y := by
  have h (j : Fin 3) : height (x+y) j = height x j + height y j := by
    unfold height
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    have := integral x hx j
    omega
  funext i
  change x i + y i - ∑ j, height (x+y) j * axis j i =
    x i - (∑ j, height x j * axis j i) + (y i - ∑ j, height y j * axis j i)
  simp only [h,add_mul,Finset.sum_add_distrib]
  ring

structure Facts : Prop where
  roots : Set.BijOn exchange {x | x ∈ shell} {x | x ∈ shell}
  grades : Set.BijOn exchange clockGrade wordGrade
  count : clockGrade.ncard = 81 ∧ wordGrade.ncard = 81
  weights : ∀ x ∈ shell, let y := exchange x
    y 0-y 1 = x 0-x 1 ∧ y 1-y 2 = x 1-x 2 ∧ y 3-y 4 = x 3-x 4 ∧
    y6 y = transportedY x ∧ electric y = transportedQ x ∧
    Grade.omega3 ^ electric y = Grade.omega3 ^ electric x
  sums : ∀ x ∈ shell, ∀ y ∈ shell, ∀ z ∈ shell,
    (x+y=z ↔ exchange x+exchange y=exchange z) ∧
    (x+y+z=0 ↔ exchange x+exchange y+exchange z=0)

private theorem facts (c : Statement) (p : Pairing.Restriction) (g : Grade.Facts) : Facts := by
  have mem {x : Weight} (h : x ∈ shell) : exchange x ∈ shell := by
    obtain ⟨l,n,_⟩ := p.rotation x h
    exact (c.roots _).mpr ⟨l,n⟩
  have inv {x : Weight} (h : x ∈ shell) : exchange (exchange x) = x :=
    (p.rotation x h).2.2.1
  have inj {x y : Weight} (h : x ∈ shell) (k : y ∈ shell) (e : exchange x = exchange y) : x = y :=
    (inv h).symm.trans ((congrArg exchange e).trans (inv k))
  have bij : Set.BijOn exchange clockGrade wordGrade := by
    refine ⟨?_,fun _ h _ k => inj h.1 k.1,?_⟩
    · intro x h
      refine ⟨mem h.1,?_⟩
      have q := (p.rotation (exchange x) (mem h.1)).2.2.2.2.1
      rw [inv h.1] at q
      have := h.2
      omega
    · intro y h
      refine ⟨exchange y,⟨mem h.1,?_⟩,inv h.1⟩
      have q := (p.rotation y h.1).2.2.2.2.1
      have := h.2
      omega
  refine ⟨⟨fun _ h => mem h, fun _ h _ k => inj h k,fun x h => ⟨exchange x,mem h,inv h⟩⟩,
    bij,?_,?_,?_⟩
  · have e : clockGrade = ((shell.filter fun x => K x % 3 == 1).toFinset : Set Weight) := by
      ext x
      simp [clockGrade]
    rw [← bij.ncard_eq, and_self, e, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup (c.distinct.filter _)]
    decide +kernel
  · have w : ∀ x ∈ shell, let y := exchange x
        y 0-y 1 = x 0-x 1 ∧ y 1-y 2 = x 1-x 2 ∧ y 3-y 4 = x 3-x 4 ∧
        y6 y = transportedY x ∧ electric y = transportedQ x := by decide +kernel
    intro x hx
    obtain ⟨a,b,d,e,f⟩ := w x hx
    refine ⟨a,b,d,e,f,?_⟩
    have nz : Grade.omega3 ≠ 0 := by
      intro h
      have := g.root.1
      rw [h,zero_pow (by decide)] at this
      exact zero_ne_one this
    rw [f,transportedQ,zpow_add₀ nz,zpow_mul,show Grade.omega3^(3:ℤ) = 1 by exact g.root.1,
      one_zpow,mul_one]
  · intro x hx y hy z hz
    have back (a b d : Weight) (ha : a ∈ shell) (hb : b ∈ shell) :
        (a+b=d → exchange a+exchange b=exchange d) ∧
        (a+b+d=0 → exchange a+exchange b+exchange d=0) := by
      constructor
      · rintro rfl; exact (add ha b).symm
      · intro h
        rw [add_assoc,← add hb,← add ha,← add_assoc,h]
        funext i
        simp [exchange]
    obtain ⟨l,r⟩ := back x y z hx hy
    obtain ⟨s,t⟩ := back (exchange x) (exchange y) (exchange z) (mem hx) (mem hy)
    rw [inv hx,inv hy,inv hz] at s t
    exact ⟨⟨l,s⟩,⟨r,t⟩⟩

end
end Physics.Rotation

namespace Physics.Rotation
noncomputable section
open TwoClocks
open Pairing (exchange)
set_option maxHeartbeats 3600000

/-- Four times the coordinates in a simple-root basis of the doubled lattice. -/
private def raw (x : Weight) : Weight :=
  let t := ∑ i, x i
  ![4*x 5-t, 2*x 0+6*x 5-t, 8*x 5-t, 10*x 5-2*(x 2+x 3+x 4+x 6+x 7),
    8*x 5-2*(x 3+x 4+x 6+x 7),6*x 5-2*(x 4+x 6+x 7),
    4*x 5-2*(x 6+x 7),2*(x 5-x 6)]
def coord (x : Weight) : Weight := fun i => raw x i / 4

/-- Unit diagonal and the strictly lower triangular part of the Cartan matrix. -/
def cocycle (x y : Weight) : ℤ :=
  x 0*y 0+x 1*y 1+x 2*(y 2-y 0)+x 3*(y 3-y 1-y 2)+x 4*(y 4-y 3)+
    x 5*(y 5-y 4)+x 6*(y 6-y 5)+x 7*(y 7-y 6)

private def changeBasis (x : Weight) : Weight :=
  let p := x 0-x 2+x 7
  let q := -x 2+x 4-x 7
  let r := -x 0+x 6
  ![x 0+p+q,x 1+2*p+q-r,x 2+3*p+2*q-r,x 3+4*p+2*q-2*r,
    x 4+3*p+q-2*r,x 5+2*p+q-2*r,x 6+p+q-2*r,x 7+q-r]

/-- The three root heights times the successive sign readings. -/
def twist (x y : Weight) : ℤ :=
  (x 0-x 2+x 7)*(2*y 0+2*y 1+y 2-y 3-y 4-y 5-y 6) +
  (-x 2+x 4-x 7)*(y 1+y 2-y 3-2*y 7) +
  (-x 0+x 6)*(-6*y 0-y 1+6*y 2-2*y 4+y 6-2*y 7)

def phase (x : Weight) := twist (coord x) (coord x)
def sign (x y : Weight) := cocycle (coord x) (coord y)

/-- Signs are exponents of −1. The square is the weak centre. -/
structure Lift : Prop where
  square : ∀ x ∈ shell, (phase x + phase (exchange x)) % 2 = ((x 3-x 4)/2) % 2
  bracket : ∀ x ∈ shell, ∀ y ∈ shell,
    (phase (x+y) + sign x y) % 2 =
      (phase x + phase y + sign (exchange x) (exchange y)) % 2
  cubic : ∀ x ∈ shell, ∀ y ∈ shell, ∀ z ∈ shell, x+y+z = 0 →
    (phase x + phase y + phase z + sign (exchange x) (exchange y)) % 2 = sign x y % 2

private theorem lift : Lift := by
  have cert : ∀ x ∈ shell, ∀ i, 4 * coord x i = raw x i ∧
      coord (exchange x) i = changeBasis (coord x) i := by decide +kernel
  have add (x : Weight) (hx : x ∈ shell) (y : Weight) : coord (x+y) = coord x + coord y := by
    funext i
    have e : raw (x+y) i = raw x i + raw y i := by
      fin_cases i <;> simp [raw,Finset.sum_add_distrib] <;> ring
    change raw (x+y) i / 4 = coord x i + raw y i / 4
    have := (cert x hx i).1
    omega
  have rot (x : Weight) (hx : x ∈ shell) : coord (exchange x) = changeBasis (coord x) :=
    funext fun i => (cert x hx i).2
  have b (x : Weight) (hx : x ∈ shell) (y : Weight) (hy : y ∈ shell) :
      phase (x+y) + sign x y =
      phase x + phase y + sign (exchange x) (exchange y) + 2*twist (coord x) (coord y) := by
    unfold phase sign
    rw [add x hx,rot x hx,rot y hy]
    generalize coord x = u
    generalize coord y = v
    simp [cocycle,twist,changeBasis]
    ring
  constructor
  · decide +kernel
  · intro x hx y hy
    have := b x hx y hy
    omega
  · intro x hx y hy z hz e
    have t : phase (x+y) = phase z := by
      have eq : coord (x+y) = -coord z := by
        rw [add x hx]
        apply eq_neg_of_add_eq_zero_left
        rw [add_assoc,← add y hy,← add x hx,← add_assoc,e]
        funext i
        fin_cases i <;> simp [coord,raw]
      unfold phase
      rw [eq]
      simp [twist]
      ring
    have := b x hx y hy
    omega
end
end Physics.Rotation

namespace Physics.Pairing
noncomputable section
open scoped Matrix
open Clock (phase)
open Real (pi)
set_option maxHeartbeats 1400000
local notation "M" => Matrix (Fin 3) (Fin 3) ℂ

def tau := 2*pi/9
def timed (t : ℝ) : M := Matrix.diagonal ![phase (-5*t),phase t,phase (4*t)]

private theorem plus (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase,add_mul,Complex.exp_add]

/-- Two samples extract the neutral part of every matrix. -/
def Extraction : Prop := ∀ U : M,
    phase (4*tau) ≠ phase tau ∧
    (phase (4*tau)-phase tau)⁻¹ • (timed tau*U - phase tau • U) = neutral U

private theorem extraction : Extraction := by
  intro U
  have d : phase (4*tau) ≠ phase tau := by
    rw [show 4*tau = 2*pi/3 + tau by unfold tau; ring,plus]
    intro e
    have r := mul_right_cancel₀ (show phase tau ≠ 0 by exact Complex.exp_ne_zero _) (e.trans (one_mul _).symm)
    have j := congrArg Complex.im r
    rw [phase,Complex.exp_ofReal_mul_I_im,Complex.one_im] at j
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]) : 0 < Real.sin (2*pi/3)).ne' j
  have q : phase (4*tau) = phase (-5*tau) := by
    rw [show 4*tau = 2*pi + (-5*tau) by unfold tau; ring,plus,
      show phase (2*pi) = 1 by simp [phase,Complex.exp_two_pi_mul_I],one_mul]
  have dm : timed tau = phase tau • (1 : M) + (phase (4*tau) - phase tau) • (1-P) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [timed,P,q]
  refine ⟨d,?_⟩
  rw [dm,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,add_sub_cancel_left,
    inv_smul_smul₀ (sub_ne_zero.mpr d),neutral]

abbrev Six := Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ
def E (S : M) : Six := Matrix.fromBlocks 0 S 0 0
def br (X Y : Six) := X*Y-Y*X

private theorem bracket (S : M) : br (br (E S) (E S)ᴴ) (E S) = (2:ℂ) • E S ↔ S*Sᴴ*S = S := by
  simp [br,E,Matrix.fromBlocks_multiply,Matrix.fromBlocks_conjTranspose,sub_eq_add_neg,
    Matrix.fromBlocks_neg,Matrix.fromBlocks_add,Matrix.mul_assoc,two_smul,Matrix.fromBlocks_inj]
  constructor
  · intro h
    apply_fun (fun X : M => (1/2 : ℂ) • X) at h
    simpa [← two_smul ℂ,smul_smul] using h
  · intro h
    rw [h]

/-- Neutrality and full image make the partial isometry criterion exact. -/
private theorem onto (S : M) (h : P*S=0) (r : ∃ T : M, S*T=1-P) :
    S*Sᴴ*S = S ↔ S*Sᴴ = 1-P := by
  obtain ⟨T,e⟩ := r
  have f : Sᴴ*P=0 := by
    have p : Pᴴ=P := by simp [P]; intro i; fin_cases i <;> simp
    simpa [p] using congrArg Matrix.conjTranspose h
  constructor
  · intro a
    have b := congrArg (· * T) a
    rwa [mul_assoc _ S T,e,mul_sub,mul_one,mul_assoc _ Sᴴ P,f,mul_zero,sub_zero] at b
  intro a
  rw [a,sub_mul,one_mul,h,sub_zero]

def move (d : Fin 3 → ℂ) (S : M) : Matrix (Fin 3 × Fin 3) (Fin 3) ℂ :=
  fun ji k => d ji.1 * L S ji k

/-- The compression is independent of the chosen neutral identification. -/
def Compression : Prop := ∀ S : M, S*Sᴴ=1-P → ∀ d : Fin 3 → ℂ,
    (L S)ᴴ * move d S = Matrix.diagonal ![d 1,d 0+d 2,d 1]

private theorem compression : Compression := by
  intro S h d
  have t : (Sᵀ)ᴴ * Sᵀ = (1-P)ᵀ := (Matrix.transpose_mul _ _).symm.trans (congrArg Matrix.transpose h)
  have g : (L S)ᴴ * move d S = ∑ i, d i • ((Sᵀ * alt i)ᴴ * (Sᵀ * alt i)) := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [move,L,Matrix.conjTranspose_apply]
    ring
  rw [g]
  simp_rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (Sᵀ)ᴴ, t]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_three,Matrix.mul_apply,alt,Matrix.one_apply,P,Matrix.diagonal_apply]

private theorem rate (t : ℝ) : ‖(phase (-5*t)-phase (4*t))/2‖^2 = Real.sin (9*t/2)^2 := by
  have q : (phase (-5*t)-phase (4*t))/2 =
      phase (-t/2)*(-Complex.I * Real.sin (9*t/2)) := by
    rw [show -5*t = -t/2 + -(9*t/2) by ring,show 4*t = -t/2 + 9*t/2 by ring, plus,plus]
    simp only [phase,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg]
    rw [Complex.ofReal_neg]
    ring
  rw [q,norm_mul,norm_mul,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    show ‖phase (-t/2)‖ = 1 from Complex.norm_exp_ofReal_mul_I _,one_mul,one_mul,sq_abs]

section
set_option maxHeartbeats 430000
open scoped Kronecker
open Matrix
local notation "V" => Fin 3 × Fin 3 → ℂ

def leg (S : M) (r q : Fin 3) : V :=
  fun a => if a.1 = r then Sᴴ a.2 q else 0

def outputGram (S : M) := (L S)ᴴᵀ * (L S)ᵀ

def completedClock (S : M) := Sᴴ * K * S + (1 - Sᴴ * S)

/-- The two independent output legs of the frequency-one column. -/
def TwoChannels : Prop := ∀ S : M, S*Sᴴ=1-P →
  let u := leg S 2 0
  let v := leg S 0 2
  let G := outputGram S
  let D := K ⊗ₖ (1:M)
  let H := D + (1:M) ⊗ₖ completedClock S
  star u ⬝ᵥ u = 1 ∧ star v ⬝ᵥ v = 1 ∧ star u ⬝ᵥ v = 0 ∧
  G *ᵥ (u+v) = 0 ∧ G *ᵥ (u-v) = (2:ℂ) • (u-v) ∧
  D *ᵥ u = (4:ℂ) • u ∧ D *ᵥ v = (-5:ℂ) • v ∧
  H *ᵥ u = -u ∧ H *ᵥ v = -v ∧
  ∀ t : ℝ, let c := (phase (4*t) - phase (-5*t))/2
    (1/2:ℂ) • (G *ᵥ ((timed t ⊗ₖ (1:M)) *ᵥ (u+v))) = c • (u-v) ∧
    ‖c‖^2 = Real.sin (9*t/2)^2 ∧ G *ᵥ (phase (-t) • (u+v)) = 0

private theorem twoChannels : TwoChannels := by
  intro S h u v G D H
  have row (q : Fin 3) (e : q ≠ 1) (a : Fin 3) :
      (∑ i, S a i * Sᴴ i q) = if a=q then 1 else 0 := by
    rw [← Matrix.mul_apply,h]
    fin_cases q <;> norm_num at e <;> fin_cases a <;> norm_num [P]
  have unit (r q : Fin 3) (e : q ≠ 1) : star (leg S r q) ⬝ᵥ leg S r q = 1 := by
    simp [leg,dotProduct,Fintype.sum_prod_type,mul_ite]
    simpa using row q e q
  have read (r q : Fin 3) (e : q ≠ 1) (k : Fin 3) :
      ((L S)ᵀ *ᵥ leg S r q) k = alt r q k := by
    simp only [mulVec,dotProduct,transpose_apply,Fintype.sum_prod_type,leg]
    simp only [mul_ite,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,L,mul_apply,transpose_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_right_comm (S _ _) (alt _ _ _),← Finset.sum_mul,row q e]
    simp [ite_mul]
  have back : (L S)ᴴᵀ.col 1 = u-v := by
    ext ⟨r,i⟩
    fin_cases r <;> simp [u,v,leg,L,col,alt,mul_apply,Fin.sum_univ_three]
  have gu : G *ᵥ u = u-v := by
    have m : (L S)ᵀ *ᵥ u = Pi.single 1 1 := by
      funext k
      rw [read 2 0 (by decide)]
      fin_cases k <;> simp [alt]
    unfold G
    rw [outputGram,← mulVec_mulVec,m,mulVec_single_one,back]
  have gv : G *ᵥ v = -(u-v) := by
    have m : (L S)ᵀ *ᵥ v = -Pi.single 1 1 := by
      funext k
      rw [read 0 2 (by decide)]
      fin_cases k <;> simp [alt]
    unfold G
    rw [outputGram,← mulVec_mulVec,m,mulVec_neg,mulVec_single_one,back]
  have act (d : Fin 3 → ℂ) (r q) :
      (diagonal d ⊗ₖ (1:M)) *ᵥ leg S r q = d r • leg S r q := by
    funext ⟨a,b⟩
    simp [mulVec,dotProduct,Fintype.sum_prod_type,leg,Matrix.one_apply,diagonal_apply,ite_mul,
      mul_ite,smul_eq_mul]
    split <;> simp [*]
  have comp (r q : Fin 3) (e : q ≠ 1) :
      ((1:M) ⊗ₖ completedClock S) *ᵥ leg S r q = K q q • leg S r q := by
    have c (i) : (completedClock S * Sᴴ) i q = K q q * Sᴴ i q := by
      rw [completedClock,add_mul,sub_mul,one_mul,mul_assoc _ S Sᴴ,mul_assoc _ S Sᴴ,h]
      fin_cases q <;> norm_num at e <;> norm_num [mul_apply,K,P,Fin.sum_univ_three,mul_comm]
    funext ⟨a,b⟩
    simp [mulVec,dotProduct,Fintype.sum_prod_type,leg,Matrix.one_apply,ite_mul,mul_ite,
      smul_eq_mul]
    split
    · simpa [Matrix.mul_apply] using c b
    · rfl
  have du : D *ᵥ u = (4:ℂ) • u := act ![-5,1,4] 2 0
  have dv : D *ᵥ v = (-5:ℂ) • v := act ![-5,1,4] 0 2
  have dark : G *ᵥ (u+v) = 0 := by rw [mulVec_add,gu,gv,add_neg_cancel]
  refine ⟨unit 2 0 (by decide),unit 0 2 (by decide),?_,dark,?_,du,dv,?_,?_,?_⟩
  · simp [u,v,leg,dotProduct,Fintype.sum_prod_type,mul_ite]
  · rw [mulVec_sub,gu,gv,sub_neg_eq_add,two_smul]
  · unfold H
    rw [add_mulVec,du]
    change _ + _ *ᵥ leg S 2 0 = _
    rw [comp _ _ (by decide),show K 0 0 = -5 from rfl]
    unfold u
    module
  · unfold H
    rw [add_mulVec,dv]
    change _ + _ *ᵥ leg S 0 2 = _
    rw [comp _ _ (by decide),show K 2 2 = 4 from rfl]
    unfold v
    module
  intro t c
  refine ⟨?_,?_,by rw [mulVec_smul,dark,smul_zero]⟩
  · have a : (timed t ⊗ₖ (1:M)) *ᵥ u = phase (4*t) • u := act ![phase (-5*t),phase t,phase (4*t)] 2 0
    have b : (timed t ⊗ₖ (1:M)) *ᵥ v = phase (-5*t) • v := act ![phase (-5*t),phase t,phase (4*t)] 0 2
    rw [mulVec_add,a,b,mulVec_add,mulVec_smul,mulVec_smul,gu,gv]
    unfold c
    module
  · rw [show c = -((phase (-5*t)-phase (4*t))/2) by unfold c;ring,norm_neg,rate]
end

open TwoClocks
set_option maxHeartbeats 4800000

/-- Match the two neutral rows with different spare letters. -/
def root (a i : Fin 3) : Weight := six (a.castAdd 3) - six (i.natAdd 3)

def partner (a i : Fin 3) (x : Weight) : Weight := -(root a i + x)

def transported (i j : Fin 3) (x : Weight) : Weight :=
  let r := fun a : Fin 3 => root a (![i,-i-j,j] a)
  fun k => x k - ∑ a, ((∑ b, x b * r a b) / 4) * r a k

def simpleWeights (y : Weight) :=
  ((y 0-y 1)/2,(y 1-y 2)/2,(y 3-y 4)/2)

/-- Two colour weights, weak weight, then 6Y and 3Q in the fixed and
transported presentations. -/
def outcome (i j : Fin 3) (y : Weight) :=
  (simpleWeights y, y6 y, electric y, y6 (transported i j y), electric (transported i j y))

def pairs (i j : Fin 3) :=
  (shell.filter fun x => decide (TwoClocks.K x % 3 = 1 ∧
    (∑ m, partner 0 i x m ^ 2) = 8 ∧ (∑ m, partner 2 j x m ^ 2) = 8)).map fun x =>
      (x,partner 0 i x,partner 2 j x)

/-- Six choices of the two ordered, different spare letters. The transported
charge is evaluated using the exchange for each matching. -/
def Inventory : Prop := ∀ i j : Fin 3, i ≠ j →
    let p := pairs i j
    (∀ t ∈ p, TwoClocks.K t.1 = 1 ∧ TwoClocks.K t.2.1 = 4 ∧
      TwoClocks.K t.2.2 = -5 ∧ Lattice t.2.1 ∧ Lattice t.2.2 ∧
      simpleWeights (transported i j t.2.1) = simpleWeights t.2.1 ∧
      outcome i j t.2.1 = outcome i j t.2.2) ∧
    let w := p.map (fun t => outcome i j t.2.1)
    w.length = 5 ∧ w.count ((-1,0,0),2,1,2,1) = 1 ∧
    w.count ((1,-1,0),2,1,2,1) = 1 ∧ w.count ((0,1,0),2,1,2,1) = 1 ∧
    w.count ((0,0,-1),3,0,-3,-3) = 1 ∧ w.count ((0,0,1),3,3,-3,0) = 1

private theorem inventory : Inventory := by
  unfold Inventory TwoClocks.Lattice
  decide +kernel

structure ExchangeFacts : Prop where
  extraction : Extraction
  bracket : ∀ S : M, br (br (E S) (E S)ᴴ) (E S) = (2:ℂ) • E S ↔ S*Sᴴ*S = S
  plane : ∀ S : M, P*S=0 → (∃ T : M, S*T=1-P) →
    (br (br (E S) (E S)ᴴ) (E S) = (2:ℂ) • E S ↔ S*Sᴴ = 1-P)
  compression : Compression
  channels : TwoChannels
  inventory : Inventory

private theorem exchanges : ExchangeFacts :=
  ⟨extraction,bracket,fun S h r => (bracket S).trans (onto S h r),compression,twoChannels,inventory⟩

end
end Physics.Pairing

/-! ## The root pairing in the 15 + 45 + 21 coordinates

The spare letters matched with the two nonzero neutral rows are i and j.
In the target basis these are numbered zero and two, respectively. -/
namespace Physics.Pairing
open TwoClocks
open scoped Matrix
noncomputable section
set_option maxHeartbeats 8000000

abbrev Input := Fin 3 × Fin 5
abbrev Output := ((Fin 3 × Fin 3) × Fin 5) ⊕ Fin 21
abbrev Addr := Input ⊕ Output

def matter := shell.filter fun x => TwoClocks.K x % 3 == 1
def hit (a i : Fin 3) (x : Weight) := (∑ m, partner a i x m ^ 2) == 8
/-- The K=1 members with only the second partner, both partners,
or only the first partner, respectively. -/
def centers (i j k : Fin 3) := matter.filter fun x =>
  TwoClocks.K x == 1 && hit 0 i x == (k != 0) && hit 2 j x == (k != 2)
def lone (i j : Fin 3) := matter.filter fun x => !(hit 0 i x || hit 2 j x)

/-- Assign the three incoming frequencies and the output slots
of the alternating contraction to distinct roots. -/
def vertex (i j : Fin 3) (u : Addr) : Weight :=
  let c (k : Fin 3) (l : Fin 5) := (centers i j k).getD l.val 0
  let q (n : ℕ) := (lone i j).getD n 0
  match u with
  | .inl (k,l) => ![partner 2 j (c 0 l), c 1 l, partner 0 i (c 2 l)] k
  | .inr (.inl ((r,f),l)) =>
    !![q l.val,q (5+l.val),partner 2 j (c 1 l);
       c 2 l,q (10+l.val),c 0 l;
       partner 0 i (c 1 l),q (15+l.val),q (20+l.val)] r f
  | .inr (.inr l) => q (25+l.val)

def index : Output → Option Input
  | .inl ((r,f),l) => !![none,none,some (1,l);some (2,l),none,some (0,l);
                         some (1,l),none,none] r f
  | .inr _ => none

def indices : List Addr :=
  let p := (List.finRange 3).flatMap fun r => (List.finRange 5).map fun l => (r,l)
  p.map Sum.inl ++
   ((List.finRange 3).flatMap fun f => p.map fun x => Sum.inr (Sum.inl ((x.1,f),x.2))) ++
   (List.finRange 21).map fun l => Sum.inr (Sum.inr l)

/-- Distinct integer labels certify distinct roots. -/
def hash (x : Weight) : ℤ := ∑ m, (x m + 2) * 5^m.val

private theorem census : ∀ i j : Fin 3, i ≠ j →
    matter.length = 81 ∧ (centers i j 0).length = 5 ∧ (centers i j 1).length = 5 ∧
    (centers i j 2).length = 5 ∧ (lone i j).length = 46 ∧
    (indices.map (hash ∘ vertex i j)).Nodup ∧
    ∀ u ∈ indices, let x := vertex i j u
      Lattice x ∧ (∑ m, x m ^ 2) = 8 ∧ TwoClocks.K x % 3 = 1 := by
  unfold TwoClocks.Lattice
  decide +kernel

def leaves (k : Fin 3) (l : Fin 5) : List Output :=
  ![[.inl ((1,2),l)], [.inl ((2,0),l),.inl ((0,2),l)], [.inl ((1,0),l)]] k

def neighbors : Addr → List Addr
  | .inl (k,l) => (leaves k l).map Sum.inr
  | .inr r => (index r).toList.map Sum.inl

def rootsAt (i j : Fin 3) (x : Weight) :=
  (if hit 0 i x then [partner 0 i x] else []) ++
  (if hit 2 j x then [partner 2 j x] else [])

private theorem links : ∀ i j : Fin 3, i ≠ j → ∀ u ∈ indices,
    rootsAt i j (vertex i j u) = (neighbors u).map (vertex i j) := by decide +kernel

private theorem all_indices (u : Addr) : u ∈ indices := by
  rcases u with (⟨k,l⟩|⟨⟨r,f⟩,l⟩|l) <;> simp [indices]

/-- Ten isolated edges and five stars with two leaves. Each output has at
most one neighbor by construction. The other 46 vertices are isolated. -/
private theorem components :
    (indices.filter fun u => u.isLeft && (neighbors u).length == 1).length = 10 ∧
    (indices.filter fun u => u.isLeft && (neighbors u).length == 2).length = 5 ∧
    (indices.filter fun u => (neighbors u).isEmpty).length = 46 := by decide +kernel

private theorem labeling (turns : TwoClocks.Statement) (i j : Fin 3) (h : i ≠ j) :
    (indices.map (vertex i j)).Perm matter := by
  obtain ⟨e,_,_,_,_,q,t⟩ := census i j h
  rw [← List.map_map] at q
  apply List.Subperm.perm_of_length_le
  · apply (List.Nodup.of_map hash q).subperm
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,b,k⟩ := t u hu
    exact List.mem_filter.mpr ⟨(turns.roots _).mpr ⟨l,b⟩,beq_iff_eq.mpr k⟩
  rw [List.length_map,e]
  decide +kernel

private theorem locate (i j : Fin 3) (h : i ≠ j) (u v : Addr) :
    vertex i j v ∈ rootsAt i j (vertex i j u) ↔ v ∈ neighbors u := by
  have d := (census i j h).2.2.2.2.2.1
  have e : Function.Injective (vertex i j) := by
    intro x y a
    exact List.inj_on_of_nodup_map d (all_indices x) (all_indices y) (congrArg hash a)
  rw [links i j h u (all_indices u),List.mem_map_of_injective e]

def orientation : Output → ℂ
  | .inl ((r,f),_) => !![1,1,(-1:ℂ);-1,1,1;1,1,1] r f
  | .inr _ => 1
private theorem rect (r : Output) (k : Input) :
    extended (1-P) r k = if index r = some k then orientation r else 0 := by
  rcases r with ⟨⟨a,b⟩,l⟩|l
  · rcases k with ⟨k,t⟩
    fin_cases a <;> fin_cases b <;> fin_cases k <;>
      norm_num [extended,Matrix.kroneckerMap_apply,Matrix.kronecker_apply,L,Matrix.mul_apply,
        Fin.sum_univ_three,index,orientation,alt,P,Matrix.one_apply]
  · simp [extended,index]

private theorem root_sum (i j : Fin 3) (x y : Weight) (n : (∑ m, y m ^ 2) = 8) :
    y ∈ rootsAt i j x ↔ root 0 i + x + y = 0 ∨ root 2 j + x + y = 0 := by
  have one (a l : Fin 3) : y ∈ (if hit a l x then [partner a l x] else []) ↔
      root a l + x + y = 0 := by
    rw [add_comm _ y,← eq_neg_iff_add_eq_zero]
    change _ ↔ y = partner a l x
    by_cases e : y = partner a l x
    · have t : hit a l x = true := by simp [hit,← e,n]
      simp [t,e]
    · split <;> simp [e]
  rw [rootsAt,List.mem_append,one,one]

/-- Every alternating form with signed units on the two root sums and
zero elsewhere is a diagonal sign congruence of the actual skew form. -/
private theorem signed (turns : TwoClocks.Statement) (i j : Fin 3) (h : i ≠ j) (B : Weight → Weight → ℂ)
    (sk : ∀ x y, B x y = - B y x)
    (support : ∀ x ∈ matter, ∀ y ∈ matter,
      if root 0 i + x + y = 0 ∨ root 2 j + x + y = 0 then B x y = 1 ∨ B x y = -1 else B x y = 0) :
    ∃ d : Addr → ℂ, (∀ u, d u ^ 2 = 1) ∧ ∀ u v,
      B (vertex i j u) (vertex i j v) = d u * skew (1-P) u v * d v := by
  classical
  have shape (u v : Addr) :
      if v ∈ neighbors u then B (vertex i j u) (vertex i j v) = 1 ∨ B (vertex i j u) (vertex i j v) = -1
      else B (vertex i j u) (vertex i j v) = 0 := by
    have mem (a : Addr) : vertex i j a ∈ matter := by
      obtain ⟨t,n,k⟩ := (census i j h).2.2.2.2.2.2 a (all_indices a)
      exact List.mem_filter.mpr ⟨(turns.roots _).mpr ⟨t,n⟩,beq_iff_eq.mpr k⟩
    have m := ((turns.roots _).mp (List.mem_filter.mp (mem v)).1).2
    simpa only [← root_sum i j _ _ m,locate i j h u v] using support _ (mem u) _ (mem v)
  have o (r : Output) : orientation r ^ 2 = 1 := by
    rcases r with ⟨⟨a,b⟩,l⟩|l
    · fin_cases a <;> fin_cases b <;> norm_num [orientation]
    · simp [orientation]
  let t (r : Output) (k : Input) := B (vertex i j (.inr r)) (vertex i j (.inl k))
  let z (r : Output) := match index r with | none => (1:ℂ) | some k => t r k * orientation r
  have a (r : Output) (k : Input) :
      if index r = some k then t r k = 1 ∨ t r k = -1 else t r k = 0 := by
    have m := shape (.inr r) (.inl k)
    cases e : index r <;> simpa [neighbors,e,t,eq_comm] using m
  have eq (r : Output) (k : Input) : t r k = z r * extended (1-P) r k := by
    rw [rect]
    split
    · next u => simp [z,u,mul_assoc,← sq,o]
    · next u => rw [mul_zero]; simpa [u] using a r k
  refine ⟨Sum.elim (fun _ => 1) z,?_,?_⟩
  · rintro (k|r)
    · simp
    simp only [Sum.elim_inr,z]
    split
    · simp
    · next k e =>
      have f := a r k
      rw [ite_eq_left e] at f
      rw [mul_pow,o]
      rcases f with f|f <;> simp [f]
  rintro (k|r) (l|s)
  · simpa [neighbors,skew] using shape (.inl k) (.inl l)
  · rw [sk]
    simpa [skew,t,mul_comm] using congrArg Neg.neg (eq s k)
  · simpa [skew,t] using eq r l
  · simpa [neighbors,skew] using shape (.inr r) (.inr s)


/-- Two colour differences, weak difference and integral hypercharge. -/
abbrev Label := (ℤ × ℤ × ℤ) × ℤ
def label (x : Weight) : Label := (simpleWeights x,y6 x)
def five (r : Fin 5) : Weight := fun k => if k.val = r.val then 2 else 0

/-- Λ²5, the dual five and two singlets. -/
def generation : List Label :=
  let f := List.finRange 5
  let ten := f.flatMap fun i => ((f.filter (i < ·)).map fun j => label (five i + five j))
  ten ++ (f.map fun i => label (-five i)) ++ [0,0]

/-- Each isolated root gives one kernel direction. Each two-edge component
gives one more, because its two leaves have the same transported weight. -/
def Residual : Prop := ∀ i j : Fin 3, i ≠ j →
  let R := transported i j
  let time := fun x => TwoClocks.K x + TwoClocks.K (R x)
  let middle := centers i j 1
  (∀ x ∈ middle, let a := partner 0 i x; let b := partner 2 j x
    label (R a) = label (R b) ∧ time a = time b ∧ time x + time a = 0) ∧
  let reps := lone i j ++ middle.map (partner 0 i)
  (reps.map fun x => label (R x)).Perm (generation ++ generation ++ generation)

private theorem residual : Residual := by
  unfold Residual
  decide +kernel

structure GraphFacts : Prop where
  weights : Residual
  labeling : ∀ i j : Fin 3, i ≠ j → (indices.map (vertex i j)).Perm matter
  links : ∀ i j : Fin 3, i ≠ j → ∀ u,
    rootsAt i j (vertex i j u) = (neighbors u).map (vertex i j)
  components :
    (indices.filter fun u => u.isLeft && (neighbors u).length == 1).length = 10 ∧
    (indices.filter fun u => u.isLeft && (neighbors u).length == 2).length = 5 ∧
    (indices.filter fun u => (neighbors u).isEmpty).length = 46
  signed : ∀ i j : Fin 3, i ≠ j → ∀ B : Weight → Weight → ℂ,
    (∀ x y, B x y = - B y x) →
    (∀ x ∈ matter, ∀ y ∈ matter,
      if root 0 i + x + y = 0 ∨ root 2 j + x + y = 0 then B x y = 1 ∨ B x y = -1 else B x y = 0) →
    ∃ d : Addr → ℂ, (∀ u, d u ^ 2 = 1) ∧ ∀ u v,
      B (vertex i j u) (vertex i j v) = d u * skew (1-P) u v * d v

private theorem graphFacts (turns : TwoClocks.Statement) : GraphFacts :=
  ⟨residual,labeling turns,fun i j h u => links i j h u (all_indices u),components,signed turns⟩

end
end Physics.Pairing

namespace Physics.Rotation
noncomputable section
open TwoClocks Pairing
set_option maxHeartbeats 5200000

/-- Put the spare triple in matching order before reading Cartan signs. -/
def perm (i j : Fin 3) : Fin 8 → Fin 8 :=
  let b := fun k : Fin 3 => (2-k).natAdd 5
  ![0,1,2,3,4,b j,b (-i-j),b i]
def order (i j : Fin 3) (x : Weight) : Weight := x ∘ perm i j

def Matchings : Prop := ∀ i j : Fin 3, i ≠ j → ∀ x ∈ shell,
  let R := transported i j
  let a := order i j
  let f := phase ∘ a
  let c := fun u v => sign (a u) (a v)
  R (R x) = x ∧ R x ∈ shell ∧ a (R x) = exchange (a x) ∧
  TwoClocks.K (R x) % 3 = (-TwoClocks.joint x) % 3 ∧
  y6 (R x) = y6 x + 6 * ((∑ k, x k * root 1 (-i-j) k)/4) ∧
  electric (R x) % 3 = electric x % 3 ∧
  (f x + f (R x)) % 2 = ((x 3-x 4)/2) % 2 ∧
  ∀ y ∈ shell, (f (x+y) + c x y) % 2 = (f x + f y + c (R x) (R y)) % 2 ∧
    ∀ z ∈ shell, x+y+z=0 → (f x + f y + f z + c (R x) (R y)) % 2 = c x y % 2

private theorem matchings (s : TwoClocks.Statement) (p : Restriction) (t : Lift) (hyp : Facts) : Matchings := by
  have cert : ∀ i j : Fin 3, i ≠ j →
      (∀ x y, perm i j x = perm i j y → x = y) ∧
      ∀ m k, order i j (root (![0,1,2] m) (![i,-i-j,j] m)) k = axis m k := by decide +kernel
  intro i j h x hx R a f c
  let e := Equiv.ofBijective _ (_root_.Finite.injective_iff_bijective.mp
    (show Function.Injective (perm i j) from fun _ _ eq => (cert i j h).1 _ _ eq))
  have vis (u : Weight) (k : Fin 5) : a u (k.castAdd 3) = u (k.castAdd 3) := by
    fin_cases k <;> rfl
  have charge (u : Weight) : y6 (a u) = y6 u ∧ electric (a u) = electric u := by
    simp only [y6,electric,vis,and_self]
  have back (u v : Weight) (eq : a u = a v) : u = v :=
    funext fun k => by obtain ⟨n,rfl⟩ := e.surjective k; exact congrFun eq n
  have mem (w : Weight) : a w ∈ shell ↔ w ∈ shell := by
    rw [s.roots,s.roots]
    have l : TwoClocks.Lattice (a w) ↔ TwoClocks.Lattice w := by
      change ((∀ n, w (e n) % 2 = w 0 % 2) ∧ (∑ n, w (e n)) % 4 = 0) ↔ _
      rw [e.sum_comp]
      exact and_congr (e.surjective.forall (p:=fun n => w n % 2 = w 0 % 2)).symm Iff.rfl
    have sq : (∑ k, a w k ^ 2) = ∑ k, w k ^ 2 := e.sum_comp (fun k => w k ^ 2)
    rw [l,sq]
  have id3 (m : Fin 3) : ![0,1,2] m = m := by fin_cases m <;> rfl
  have r (m : Fin 3) : a (root m (![i,-i-j,j] m)) = axis m := by
    simpa only [id3] using funext ((cert i j h).2 m)
  have dot (w : Weight) (m : Fin 3) : (∑ k, a w k * axis m k) =
      ∑ k, w k * root m (![i,-i-j,j] m) k := by
    rw [← r]
    exact e.sum_comp (fun k => w k * root m (![i,-i-j,j] m) k)
  have swap (w : Weight) : a (R w) = exchange (a w) := by
    funext n
    change w (e n) - ∑ m, _ = a w n - ∑ m, ((∑ k, a w k * axis m k)/4)*axis m n
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [dot,← r]
    rfl
  have grade (w : Weight) : TwoClocks.K (a w) = TwoClocks.K w ∧
      TwoClocks.joint (a w) = TwoClocks.joint w := by
    have z : (∑ k, a w k) = ∑ k, w k := e.sum_comp w
    have v : a w 5 + a w 6 + a w 7 = w 5 + w 6 + w 7 := by
      simp only [Fin.sum_univ_succ] at z
      change w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (a w 5 + (a w 6 + (a w 7 + 0))))))) = w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + 0))))))) at z
      omega
    simp only [TwoClocks.K,TwoClocks.joint,high,low]
    change (5*(w 0+w 1+w 2+a w 5+a w 6+a w 7)+3*(w 3+w 4))/4 = _ ∧
      (a w 5+a w 6+a w 7+3*(w 0%2))/2 = _
    omega
  have mx := (mem x).mpr hx
  obtain ⟨l,n,b,_,k,q⟩ := p.rotation _ mx
  have m : R x ∈ shell := (mem _).mp (by rw [swap];exact (s.roots _).mpr ⟨l,n⟩)
  rw [← swap,(grade _).1,(grade _).2] at k
  rw [← swap,(charge _).2,(charge _).2] at q
  refine ⟨back _ _ (by rw [swap,swap,b]),m,swap x,by omega,?_,q,?_,?_⟩
  · have y : y6 (exchange (a x)) = y6 (a x)+6*height (a x) 1 := by
      obtain ⟨_,_,_,g,_,_⟩ := hyp.weights _ mx
      exact g
    rw [← swap,(charge _).1,(charge _).1,height,dot] at y
    exact y
  · change (phase (a x) + phase (a (R x))) % 2 = _
    rw [swap x]
    exact t.square _ mx
  · intro y hy
    dsimp only [c,f,Function.comp_apply]
    have add (u v : Weight) : a (u+v) = a u+a v := rfl
    rw [add,swap x,swap y]
    refine ⟨t.bracket _ mx _ ((mem y).mpr hy),?_⟩
    intro z hz d
    apply t.cubic _ mx _ ((mem y).mpr hy) _ ((mem z).mpr hz)
    rw [← add,← add,d]
    funext r
    fin_cases r <;> rfl

end
end Physics.Rotation

/-! ## Finite occupation response at arbitrary strength and time -/
namespace Physics.Response
noncomputable section
open FieldTheory.Vacuum.WeylOccupation Equilibrium.Heat NormedSpace
open Gauge (Five)
open scoped Matrix Matrix.Norms.Operator
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

private theorem count_comm (a : Affine.Facts) (M N : Five) :
    count M * count N - count N * count M = count (Connection.comm M N) := by
  have one (i j) : pair i j * count N - count N * pair i j =
      (∑ l, N j l • pair i l) - ∑ k, N k i • pair k j := by
    simp only [count, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      smul_mul_assoc, mul_smul_comm, ← smul_sub, bracket a]
    simp [smul_sub,smul_ite,Finset.sum_sub_distrib,Finset.sum_ite_irrel]
  rw [show count M = ∑ i, ∑ j, M i j • pair i j from rfl]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    smul_mul_assoc, mul_smul_comm, ← smul_sub, one]
  simp only [count, Connection.comm, Matrix.sub_apply, Matrix.mul_apply, sub_smul,
    smul_sub, Finset.smul_sum, smul_smul, Finset.sum_smul, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · rw [Finset.sum_comm (f := fun i j => ∑ k, (N i k * M k j) • pair i j)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_comm]

/-- A finite pulse by an occupation projection acts by the same rotation on the five modes. -/
private theorem pulse_count (a : Affine.Facts) (c : Connection.Facts) {P : Five}
    (p : P*P=P) (M : Five) (s : ℝ) :
    Equilibrium.Heat.pulse (count P) (count M) s = count (Connection.orbit P M s) := by
  let L : Five →ₗ[ℂ] FieldAlgebra := {
    toFun := count
    map_add' := by intro X Y; simp [count,add_smul,Finset.sum_add_distrib]
    map_smul' := by intro r X; simp [count,Finset.smul_sum,smul_smul] }
  let B := Complex.I • count P
  let X := fun t => count (Connection.orbit P M t)
  let f := fun t : ℝ => exp (t • (-B)) * X t * exp (t • B)
  have d (t : ℝ) : HasDerivAt f 0 t := by
    have h := (L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (c.time p M t)
    change HasDerivAt X (L (Complex.I • Connection.comm P (Connection.orbit P M t))) t at h
    rw [map_smul] at h
    change HasDerivAt X (Complex.I • count (Connection.comm P (Connection.orbit P M t))) t at h
    rw [← count_comm a, smul_sub, ← smul_mul_assoc, ← mul_smul_comm] at h
    change HasDerivAt X (B * X t - X t * B) t at h
    have k := ((hasDerivAt_exp_smul_const (-B) t).fun_mul h).fun_mul (hasDerivAt_exp_smul_const' B t)
    simpa only [f,mul_neg,neg_mul,mul_add,mul_assoc,sub_eq_add_neg,neg_add_cancel_left,neg_add_cancel] using k
  have e := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 0 s
  have z : X 0 = count M := by simp [X, Connection.orbit, Connection.phase]
  have u : exp (s • B) * exp (s • (-B)) = 1 := by
    have ball (x : FieldAlgebra) : x ∈ Metric.eball 0 (expSeries ℝ FieldAlgebra).radius :=
      (expSeries_radius_eq_top ℝ FieldAlgebra).symm ▸ edist_lt_top _ _
    rw [smul_neg, ← exp_add_of_commute_of_mem_ball (Commute.refl _).neg_right (ball _) (ball _),
      add_neg_cancel, exp_zero]
  simp only [f,zero_smul,exp_zero,z,one_mul,mul_one] at e
  change exp (s • B) * count M * exp (s • (-B)) = X s
  rw [e,← mul_assoc,← mul_assoc,u,one_mul,mul_assoc,u,mul_one]

end
end Physics.Response

namespace Physics.Response
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.FieldEvolution
open Equilibrium.Heat Physics.Gauge
open scoped Matrix
set_option maxHeartbeats 950000

private theorem later (a : Affine.Facts) (g : Gauge.Facts) (M : Five) (t : ℝ) :
    fieldEvolution t (count (1-M)) = count (1-Connection.orbit W M (-t)) := by
  have move (k l) : fieldEvolution t (pair k l) = Evolution.phase (gap5 l-gap5 k) t • pair k l := by
    have e := spectral_mul (eigen a k) (spectral_star (eigen a l)) t
    rwa [neg_neg,add_comm,← sub_eq_add_neg] at e
  have ph (r : ℝ) : Connection.phase W r =
      Matrix.diagonal (fun i => Complex.exp (↑(r * (5/2-gap5 i)) * Complex.I)) := by
    rw [Connection.phase,g.split.1]
    ext i j
    by_cases e : i=j
    · subst j
      fin_cases i <;> norm_num [gap5,w,Matrix.one_apply]
    simp [e]
  simp only [count,map_sum,map_smul,move,smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Connection.orbit,ph,ph,Matrix.sub_apply,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
    mul_right_comm _ (M i j),← Complex.exp_add,sub_mul]
  have eq : Complex.exp (↑(-t * (5/2-gap5 i)) * Complex.I + ↑(- -t * (5/2-gap5 j)) * Complex.I) =
      Evolution.phase (gap5 j-gap5 i) t := by
    unfold Evolution.phase
    congr 1
    push_cast
    ring
  rw [eq,Matrix.one_apply]
  by_cases u : i=j
  · subst j; simp [Evolution.phase]
  simp [u,mul_comm]
end
end Physics.Response

namespace Physics.Response
noncomputable section
open Matrix Physics.Gauge
set_option maxHeartbeats 320000

private theorem moments (g : Gauge.Facts) {z : Gauge.Pair} (hz : Gauge.unitPoint z) :
    let A := P z * W
    A.trace = 5/6 ∧ (A*A).trace = 13/36 ∧ (A*A*A).trace = 35/216 := by
  let p := P z
  let A := p * W
  let D := A * p
  let d : Fin 5 → ℂ := ![0,0,0,1/3,1/2]
  have v := g.spectrum hz
  obtain ⟨G,hG,_,r,y,_⟩ := v.adapted
  have u : G * Gᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp hG).1
  have k : Gᴴ * D * G = diagonal d := by
    have e := r
    rw [v.recover,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_mul,y.trans g.split.1] at e
    change (5:ℂ) • diagonal w - (6:ℂ) • (Gᴴ*D*G) = _ at e
    have a : (5:ℂ) • diagonal w - (6:ℂ) • diagonal d = diagonal ![(0:ℂ),0,0,3,2] := by
      rw [← Matrix.diagonal_smul,← Matrix.diagonal_smul,Matrix.diagonal_sub,Matrix.diagonal_injective.eq_iff]
      funext i
      fin_cases i <;> norm_num [w,d]
    exact smul_right_injective Five (by norm_num : (6:ℂ) ≠ 0) (sub_right_inj.mp (e.trans a.symm))
  have mul (X Y : Five) : Gᴴ * (X*Y) * G = (Gᴴ*X*G) * (Gᴴ*Y*G) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G,u,one_mul]
  have tr (X : Five) : X.trace = (Gᴴ * X * G).trace := by
    rw [trace_mul_comm (_*_),← Matrix.mul_assoc,u,one_mul]
  have pa : p*A = A := by unfold A p; rw [← Matrix.mul_assoc,v.projection]
  have e (X : Five) (h : p*X = X) : X.trace = (X*p).trace := by rw [trace_mul_comm X,h]
  have b : p*(A*A) = A*A := by rw [← Matrix.mul_assoc,pa]
  have c : p*(A*A*A) = A*A*A := by rw [← Matrix.mul_assoc,b]
  change A.trace = _ ∧ (A*A).trace = _ ∧ (A*A*A).trace = _
  have b' : D*D = A*A*p := by
    unfold D
    rw [← Matrix.mul_assoc,Matrix.mul_assoc A p A,pa]
  have c' : D*D*D = A*A*A*p := by
    rw [b']
    unfold D
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (A*A) p A,pa]
  rw [e A pa,e _ b,e _ c,← b',← c',tr D,tr (D*D),tr (D*D*D),mul D D,mul (D*D),mul D D,k]
  norm_num [Matrix.diagonal_mul_diagonal,trace_diagonal,d,Fin.sum_univ_succ]

private def step (s : ℝ) := Clock.phase s - 1

private theorem phase_step (p : Five) (t : ℝ) :
    Connection.phase p t = 1 + step t • p := by
  unfold Connection.phase step Clock.phase
  rw [sub_smul,one_smul]
  abel

private theorem turn (t : ℝ) :
    step t * step (-t) = -(step t + step (-t)) := by
  have e : Clock.phase t * Clock.phase (-t) = 1 := by
    simp [Clock.phase,← Complex.exp_add]
  unfold step
  linear_combination e

private theorem pulse_trig (t u : ℝ) :
    -(step u * step t + step (-u) * step (-t)) * (17/36) +
      (step u + step (-u)) * (step t + step (-t)) * (43/216) =
      ((17/18*Real.sin u*Real.sin t - 4/27*(1-Real.cos u)*(1-Real.cos t) : ℝ) : ℂ) := by
  simp only [step,Clock.phase,Complex.exp_ofReal_mul_I,Real.sin_neg,Real.cos_neg]
  push_cast
  linear_combination (-17/18 : ℂ)*Complex.sin u*Complex.sin t*Complex.I_sq

private theorem finiteTrace (g : Gauge.Facts) {z : Gauge.Pair} (hz : Gauge.unitPoint z) (t u : ℝ) :
    let X := 1 - Connection.orbit W (P z) (-t)
    let Y := Connection.orbit (P z) X u - X
    Y.trace = 0 ∧ (Y*W).trace =
      ((17/18 * Real.sin u * Real.sin t - 4/27 * (1-Real.cos u) * (1-Real.cos t) : ℝ) : ℂ) := by
  intro X Y
  have p := (g.spectrum hz).projection
  have w : W*W = W := by
    rw [g.split.1,Matrix.diagonal_mul_diagonal,Matrix.diagonal_injective.eq_iff]
    funext i
    fin_cases i <;> norm_num [Gauge.w]
  have inv : Connection.phase (P z) (-u) * Connection.phase (P z) u = 1 := by
    rw [phase_step,phase_step,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,
      Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,p,smul_smul,mul_comm (step (-u)),turn,
      neg_smul,add_smul]
    abel
  constructor
  · unfold Y Connection.orbit
    rw [trace_sub,trace_mul_comm (_*_),← Matrix.mul_assoc,inv,one_mul,sub_self]
  obtain ⟨a,b,c⟩ := moments g hz
  rw [← Matrix.mul_assoc] at b
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at c
  have pw : (W * P z * W).trace = 5/6 := by
    rw [trace_mul_comm (_*_),← Matrix.mul_assoc,w,trace_mul_comm,a]
  have pwpw : (W * P z * W * P z * W).trace = 13/36 := by
    rw [trace_mul_comm (_*_),← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,w,
      Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm W,← Matrix.mul_assoc,b]
  have pp (Q : Five) : Q * P z * P z = Q * P z := by rw [Matrix.mul_assoc,p]
  have ww (Q : Five) : Q * W * W = Q * W := by rw [Matrix.mul_assoc,w]
  have h : (Y*W).trace =
      step u * (P z * X * W).trace + step (-u) * (X * P z * W).trace +
      (step u * step (-u)) * (P z * X * P z * W).trace := by
    unfold Y Connection.orbit
    simp only [phase_step,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_sub,trace_smul,smul_eq_mul]
    ring
  rw [h,turn,← pulse_trig]
  simp only [X,Connection.orbit,phase_step,neg_neg,Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,
    pp,ww,p,trace_add,trace_sub,trace_smul,smul_eq_mul,a,b,c,pw,pwpw]
  linear_combination -(step u + step (-u)) * (43/216) * turn t

end
end Physics.Response

namespace Physics.Response
noncomputable section
open Physics.Gauge Equilibrium.Heat
open FieldTheory.Vacuum.FieldEvolution
open Real (pi)

def contrast (b : Temp) := occ b.val (3/2) - occ b.val (5/2)

def changeOfMean (p : Profile) (b : Temp) (z : Gauge.Pair) (u t : ℝ) :=
  let X := p.flow t (count (1-P z))
  p.family b (pulse (count (P z)) X u) - p.family b X

structure PulseFacts (p : Profile) : Prop where
  exact : ∀ (b : Temp) {z}, unitPoint z → ∀ u t : ℝ, changeOfMean p b z u t =
    (↑(contrast b * (17/18*Real.sin u*Real.sin t - 4/27*(1-Real.cos u)*(1-Real.cos t))) : ℂ)
  readings : ∀ (b : Temp) {z}, unitPoint z →
    0 < contrast b ∧
    changeOfMean p b z (pi/2) (pi/2) = 43 * (contrast b : ℂ)/54 ∧
    changeOfMean p b z (-(pi/2)) (pi/2) = -59 * (contrast b : ℂ)/54 ∧
    changeOfMean p b z pi pi = -32 * (contrast b : ℂ)/54
  /-- The two quarter-turn readings determine the unordered squared principal cosines. -/
  inverse : ∀ (b : Temp) {z}, unitPoint z → ∀ r s : ℝ,
    let A := 2 * (r*(1-r) + s*(1-s))
    let B := 2 * (r*(1-r)*(1-2*r) + s*(1-s)*(1-2*s))
    (changeOfMean p b z (pi/2) (pi/2) = (↑(contrast b * (A-B)) : ℂ) ∧
     changeOfMean p b z (-(pi/2)) (pi/2) = (↑(contrast b * (-A-B)) : ℂ)) ↔
      (r = 1/3 ∧ s = 1/2) ∨ (r = 1/2 ∧ s = 1/3)

private theorem pulseFacts (a : Affine.Facts) (g : Gauge.Facts) (c : Connection.Facts) :
    PulseFacts resolved := by
  have calcMean (b : Temp) {z} (h : unitPoint z) (u t : ℝ) : changeOfMean resolved b z u t =
      (↑(contrast b * (17/18*Real.sin u*Real.sin t - 4/27*(1-Real.cos u)*(1-Real.cos t))) : ℂ) := by
    let X := 1 - Connection.orbit W (P z) (-t)
    change state b.val (pulse _ (fieldEvolution t _) _) - state b.val (fieldEvolution t _) = _
    rw [later a g,pulse_count a c (g.spectrum h).projection]
    have sub (Y : Five) : count Y - count X = count (Y-X) := by
      simp only [count, Matrix.sub_apply, sub_smul,Finset.sum_sub_distrib]
    rw [← map_sub,sub,mean a g]
    obtain ⟨tr,tw⟩ := finiteTrace g h t u
    rw [tr,tw,mul_zero,zero_add,Complex.ofReal_mul,contrast,Complex.ofReal_sub (occ _ _) (occ _ _)]
  have pos (b : Temp) : 0 < contrast b := by
    apply sub_pos.mpr
    exact one_div_lt_one_div_of_lt (by positivity)
      (add_lt_add_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by norm_num) b.property)) _)
  refine ⟨fun b _ h u t => calcMean b h u t,?_,?_⟩
  · intro b z h
    refine ⟨pos b,?_⟩
    rw [calcMean b h,calcMean b h,calcMean b h]
    refine ⟨?_,?_,?_⟩ <;> push_cast <;> norm_num <;> ring
  intro b z h r s A B
  rw [calcMean b h,calcMean b h]
  simp only [Real.sin_neg,Real.cos_neg,Real.sin_pi_div_two,Real.cos_pi_div_two,
    Complex.ofReal_inj,mul_right_inj' (pos b).ne']
  constructor
  · rintro ⟨p,q⟩
    have a : A = 17/18 := by linarith
    have c : B = 4/27 := by linarith
    have u : r+s = 5/6 := by
      have e : (r+s-5/6)*(2*(r+s-13/12)^2+7/8) = 0 := by
        unfold A at a
        unfold B at c
        linear_combination -3*(r+s-1)*a - c
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by positivity))
    have f : (r-1/3)*(r-1/2) = 0 := by
      unfold A at a
      rw [show s = 5/6-r by linarith] at a
      linarith
    rcases mul_eq_zero.mp f with k|k
    · exact .inl ⟨sub_eq_zero.mp k,by linarith⟩
    · exact .inr ⟨sub_eq_zero.mp k,by linarith⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num [A,B]
end
end Physics.Response

namespace Physics.Transfer
noncomputable section
open Pairing
set_option maxHeartbeats 2000000
open scoped Matrix Kronecker
open Complex (I)
local notation "M" => Matrix (Fin 3) (Fin 3) ℂ

/-- The clock `K` acting for a time `t` on the first triple. -/
def turn (t : ℝ) : M := Matrix.diagonal fun j => Complex.exp (t * K j j * I)

/-- The 15 inputs, the 45 outputs and the 21 zero directions of `Pairing.skew`. -/
abbrev Coordinate := Pairing.Addr
local notation "N" => Matrix Coordinate Coordinate ℂ

/-- The clock on the 81 coordinates: input `k` and output `(j,i)` carry the phases of levels
`k` and `j`, and the 21 zero directions have arbitrary frequencies `r`. -/
def clock (r : Fin 21 → ℝ) (t : ℝ) : N :=
  Matrix.diagonal (Sum.elim (fun k => turn t k.1 k.1)
    (Sum.elim (fun j => turn t j.1.1 j.1.1) fun n => Complex.exp (t * r n * I)))

/-- Squared strengths of the pairing.  Their eigenvalues are 0, 1 and 2 (`Pairing.Spectrum`). -/
def strength (S : M) : N := (skew S)ᴴ * skew S
/-- The projection on squared strength 0. -/
def zero (S : M) : N := (1/2 : ℂ) • ((strength S - 1) * (strength S - 2))
/-- The projection on squared strength 2. -/
def two (S : M) : N := (1/2 : ℂ) • (strength S * (strength S - 1))

/-- One weight for each level of the inputs and of the outputs, and any on the rest. -/
private def lev (x y : Fin 3 → ℂ) (z : Fin 21 → ℂ) : N :=
  Matrix.fromBlocks (Matrix.diagonal fun k => x k.1) 0 0
    (Matrix.diagonal (Sum.elim (fun j => y j.1.1) z))
/-- The conjugate contraction as an operator from the inputs to the outputs. -/
private def B (U : M) : N := Matrix.fromBlocks 0 0 ((extended (neutral U)).map star) 0

private theorem lev_mul (x y x' y' : Fin 3 → ℂ) (z z' : Fin 21 → ℂ) :
    lev x y z * lev x' y' z' = lev (x*x') (y*y') (z*z') := by
  simp only [lev,Matrix.fromBlocks_multiply,Matrix.diagonal_mul_diagonal,Matrix.mul_zero,
    Matrix.zero_mul,add_zero,zero_add]
  congr 2
  funext s; rcases s with s | s <;> rfl

private theorem lev_star (x y : Fin 3 → ℂ) (z : Fin 21 → ℂ) :
    (lev x y z)ᴴ = lev (star x) (star y) (star z) := by
  simp only [lev,Matrix.fromBlocks_conjTranspose,Matrix.diagonal_conjTranspose,
    Matrix.conjTranspose_zero]
  congr 2
  funext s; rcases s with s | s <;> rfl

/-- The contraction of a neutral exchange, written out. -/
private theorem table (U : M) (j i k : Fin 3) : L (neutral U) (j,i) k =
    (![![0,-U 2 i,0],![U 2 i,0,-U 0 i],![0,U 0 i,0]] : Fin 3 → Fin 3 → ℂ) j k := by
  fin_cases j <;> fin_cases k <;>
    simp [L,neutral,P,alt,Matrix.mul_apply,Fin.sum_univ_three,Matrix.sub_mul,Matrix.diagonal_apply]

/-- Gram matrix of the contraction with a weight on each output level. -/
private theorem weigh {U : M} (u : U * Uᴴ = 1) (x y : Fin 3 → ℂ) (z : Fin 21 → ℂ) :
    (B U)ᴴ * (lev x y z * B U) = lev ![y 1, y 0 + y 2, y 1] 0 0 := by
  have h (m m' : Fin 3) := congrFun (congrFun u m) m'
  simp only [Matrix.mul_apply,Fin.sum_univ_three,Matrix.conjTranspose_apply] at h
  have a := h 0 0; have b := h 0 2; have c := h 2 0; have d := h 2 2
  simp at a b c d
  simp only [B,lev,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.mul_zero,
    Matrix.zero_mul,add_zero,zero_add,Matrix.conjTranspose_zero]
  congr 1
  · ext ⟨k,v⟩ ⟨k',v'⟩
    rw [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_prod_type]
    by_cases e : v = v'
    · subst e
      simp only [Matrix.diagonal_mul,Matrix.conjTranspose_apply,Matrix.map_apply,extended,
        Matrix.kroneckerMap_apply,Fintype.sum_prod_type,Fin.sum_univ_three,table,
        Matrix.diagonal_apply,Prod.mk.injEq]
      fin_cases k <;> fin_cases k' <;> simp [Matrix.one_apply]
      · linear_combination y 1 * d
      · linear_combination (-y 1) * c
      · linear_combination y 0 * d + y 2 * a
      · linear_combination (-y 1) * b
      · linear_combination y 1 * a
    · rw [Matrix.diagonal_apply_ne _ (by simp [e])]
      simp [Matrix.diagonal_mul,extended,Matrix.kroneckerMap_apply,Matrix.one_apply,e]
  · ext (s | s) (s' | s') <;> simp [Matrix.diagonal_apply]

/-- The inputs of level 1, all inputs, and the sign separating the outputs of level -5 and 4. -/
private def p : N := lev ![0,1,0] 0 0
private def q : N := lev 1 0 0
private def J : N := lev 0 ![1,0,-1] 0

/-- Input level 1 feeds the output levels -5 and 4, the other two inputs feed level 1. -/
private theorem split (U : M) (x y : Fin 3 → ℂ) (z : Fin 21 → ℂ) :
    lev x y z * B U = y 1 • (B U * (q - p)) + ((y 0 + y 2)/2) • (B U * p) +
      ((y 0 - y 2)/2) • (J * (B U * p)) := by
  ext (⟨⟨j,i⟩,v⟩ | s) (⟨k,v'⟩ | s') <;>
    simp only [B,q,p,J,lev,Matrix.mul_sub,Matrix.fromBlocks_multiply,Matrix.add_apply,
      Matrix.sub_apply,Matrix.smul_apply,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂]
  · simp
  · simp
  · rcases s with ⟨⟨j,i⟩,v⟩ | s
    · simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.mul_zero,Matrix.zero_mul,
        Matrix.add_apply,Matrix.zero_apply,Matrix.map_apply,
        extended,Matrix.kroneckerMap_apply,table,Sum.elim_inl,smul_eq_mul]
      fin_cases j <;> fin_cases k <;> simp <;> ring
    · simp [extended]
  · simp

private theorem relations {U : M} (u : U * Uᴴ = 1) :
    p * p = p ∧ q * p = p ∧ p * q = p ∧ q * q = q ∧ pᴴ = p ∧ qᴴ = q ∧ Jᴴ = J ∧ q * J = 0 ∧
    B U * q = B U ∧ q * B U = 0 ∧ (B U)ᴴ * B U = q + p ∧
    (B U)ᴴ * (J * B U) = 0 ∧ (B U)ᴴ * (J * (J * B U)) = (2:ℂ) • p := by
  have w := weigh u
  have z : lev 0 0 0 = 0 := by ext (s | s | s) (s' | s' | s') <;> simp [lev,Matrix.diagonal_apply]
  have o : lev 1 1 1 = 1 := by
    ext (s | s | s) (s' | s' | s') <;> simp [lev,Matrix.diagonal_apply,Matrix.one_apply]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [p,lev_mul]; congr 1 <;> funext i <;> fin_cases i <;> simp
  · rw [p,q,lev_mul]; simp
  · rw [p,q,lev_mul]; simp
  · rw [q,lev_mul]; simp
  · rw [p,lev_star]; congr 1 <;> funext i <;> fin_cases i <;> simp
  · rw [q,lev_star]; simp
  · rw [J,lev_star]; congr 1 <;> funext i <;> fin_cases i <;> simp
  · rw [q,J,lev_mul]; simp [z]
  · simp [B,q,lev,Matrix.fromBlocks_multiply]
  · have h := split U 0 0 0
    simpa [z,q,lev,B,Matrix.fromBlocks_multiply] using h
  · have h := w 1 1 1
    rw [o,Matrix.one_mul] at h
    rw [h,q,p]
    ext (⟨k,v⟩ | s | s) (⟨k',v'⟩ | s' | s') <;>
      simp [lev,Matrix.diagonal_apply,Matrix.one_apply]
    fin_cases k <;> split_ifs <;> norm_num
  · rw [J,w]
    convert z using 2
    funext k; fin_cases k <;> simp
  · rw [← Matrix.mul_assoc J,J,lev_mul,w,p]
    ext (⟨k,v⟩ | s | s) (⟨k',v'⟩ | s' | s') <;> simp [lev,Matrix.diagonal_apply]
    fin_cases k <;> simp
    norm_num

/-- The moving states as images of the inputs of level 1, the projection on strength 0 and the
projection on the moving states. -/
private def W (U : M) : N := J * (B U * p)
private def Z (U : M) : N := 1 - q - B U * (q - (1/2:ℂ) • p) * (B U)ᴴ
private def F (U : M) : N := (1/2:ℂ) • (W U * (W U)ᴴ)

private theorem algebra {U : M} (u : U * Uᴴ = 1) :
    let G := strength (neutral U)
    G * (G * G) = (3:ℂ) • (G * G) - (2:ℂ) • G ∧ G = q + p + B U * (B U)ᴴ ∧
    zero (neutral U) = Z U ∧
    two (neutral U) = p + (1/2:ℂ) • (B U * p * (B U)ᴴ) ∧
    (W U)ᴴ * W U = (2:ℂ) • p ∧ W U * p = W U ∧ Z U * W U = W U ∧ Z U * B U = 0 ∧ Z U * q = 0 ∧
    Z U * Z U = Z U ∧ (Z U)ᴴ = Z U := by
  obtain ⟨pp,qp,pq,qq,ph,qh,jh,qj,bq,qb,g,j1,j2⟩ := relations u
  have f {a b c : N} (h : a * b = c) (x : N) : a * (b * x) = c * x := by rw [← Matrix.mul_assoc,h]
  have qb' : (B U)ᴴ * q = 0 := by simpa [qh] using congrArg Matrix.conjTranspose qb
  have s : strength (neutral U) = q + p + B U * (B U)ᴴ := by
    have h := congrArg Matrix.transpose g
    rw [show (q + p)ᵀ = q + p by simp [q,p,lev,Matrix.fromBlocks_transpose]] at h
    rw [← h,strength,skew]
    simp only [B,Matrix.fromBlocks_transpose,Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply,Matrix.fromBlocks_add]
    congr 1 <;> simp <;> congr 1 <;> ext <;> simp
  have two' : (2 : N) = (2:ℂ) • 1 := by rw [two_smul,one_add_one_eq_two]
  have pb : p * B U = 0 := by rw [← pq,Matrix.mul_assoc,qb,Matrix.mul_zero]
  have pb' : (B U)ᴴ * p = 0 := by simpa [ph] using congrArg Matrix.conjTranspose pb
  have bq' : q * (B U)ᴴ = (B U)ᴴ := by simpa [qh] using congrArg Matrix.conjTranspose bq
  have z0 : zero (neutral U) = Z U := by
    rw [zero,s,two',Z]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,
      Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,pp,qp,pq,qq,f pb,f qb,pb',qb',
      bq',f g,Matrix.mul_zero,Matrix.zero_mul]
    module
  have t0 : two (neutral U) = p + (1/2:ℂ) • (B U * p * (B U)ᴴ) := by
    rw [two,s]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_one,
      Matrix.mul_assoc,pp,qp,pq,qq,f pb,f qb,pb',qb',bq',f g,Matrix.mul_zero,Matrix.zero_mul]
    module
  have zq : Z U * q = 0 := by
    simp only [Z,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,qq,qb',Matrix.mul_zero]
    simp
  have zb : Z U * B U = 0 := by
    simp only [Z,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,qb,g,Matrix.mul_add,Matrix.mul_sub,
      Matrix.mul_smul,Matrix.smul_mul,pq,pp,bq]
    module
  refine ⟨?_,s,z0,t0,?_,?_,?_,zb,zq,?_,?_⟩
  · rw [s]
    simp only [Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_assoc,pp,qp,pq,qq,f pp,f qp,f pb,f qb,pb',qb',bq',f g,Matrix.mul_zero,Matrix.zero_mul]
    module
  · simp only [W,Matrix.conjTranspose_mul,ph,jh,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J (B U),← Matrix.mul_assoc J (J * B U),f j2,Matrix.smul_mul,pp,
      Matrix.mul_smul,pp]
  · simp only [W,Matrix.mul_assoc,pp]
  · rw [W,Z,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,f qj,Matrix.mul_assoc _ (B U)ᴴ,
      ← Matrix.mul_assoc J,f j1]
    simp
  · nth_rw 2 [Z]
    simp only [Matrix.mul_sub,Matrix.mul_one,zq,← Matrix.mul_assoc,zb,Matrix.zero_mul,sub_zero]
  · simp [Z,ph,qh,Matrix.mul_assoc]

private theorem idem_rank {f : N} (h : IsIdempotentElem f) : (f.rank : ℂ) = f.trace := by
  have e : IsIdempotentElem f.mulVecLin := by
    rw [IsIdempotentElem,Module.End.mul_eq_comp,← Matrix.mulVecLin_mul,h]
  rw [Matrix.rank,← (LinearMap.IsIdempotentElem.isProj_range _ e).trace]
  exact Matrix.trace_toLin'_eq f

/-- The law for any phases `y` on the levels and any phases on the 21 zero directions. -/
private theorem law {U : M} (u : U * Uᴴ = 1) {y : Fin 3 → ℂ} {ρ : Fin 21 → ℂ}
    (c : (lev y y ρ)ᴴ * lev y y ρ = 1) :
    let C := lev y y ρ
    let β := (star (y 0) - star (y 2))/2
    Z U * Cᴴ * two (neutral U) * C * Z U = (β * star β) • F U ∧
    Z U * Cᴴ * Z U * C * Z U = Z U - (β * star β) • F U ∧
    strength (neutral U) * C * (Z U - F U) = 0 := by
  intro C β
  obtain ⟨pp,qp,pq,qq,ph,qh,jh,qj,bq,qb,g,j1,j2⟩ := relations u
  obtain ⟨-,s,-,t0,ww,wp,zw,zb,zq,zz,zh⟩ := algebra u
  have f {a b c : N} (h : a * b = c) (x : N) : a * (b * x) = c * x := by rw [← Matrix.mul_assoc,h]
  have d : Z U * (Cᴴ * B U) = β • W U := by
    rw [lev_star,split]
    simp only [Matrix.mul_add,Matrix.mul_smul,f zb,Matrix.zero_mul,smul_zero,zero_add]
    rw [show J * (B U * p) = W U from rfl,zw]
    rfl
  have d' : (B U)ᴴ * (C * Z U) = star β • (W U)ᴴ := by
    simpa [zh,Matrix.mul_assoc] using congrArg Matrix.conjTranspose d
  have k : Cᴴ * q = q * Cᴴ := by
    simp only [C,q,lev_star,lev_mul,mul_comm]
  have wq : W U * q = W U := by rw [← wp,Matrix.mul_assoc,pq]
  have e : Z U * (Cᴴ * q) = 0 := by rw [k,f zq,Matrix.zero_mul]
  have e' : Z U * (Cᴴ * p) = 0 := by rw [← qp,← Matrix.mul_assoc Cᴴ,f e,Matrix.zero_mul]
  refine ⟨?_,?_,?_⟩
  · rw [t0]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,d']
    rw [← Matrix.mul_assoc Cᴴ p,f e',← Matrix.mul_assoc Cᴴ (B U),f d]
    simp only [Matrix.zero_mul,Matrix.smul_mul,f wp,F]
    module
  · nth_rw 2 [Z]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,d',
      Matrix.one_mul]
    rw [f c,Matrix.one_mul,zz,← Matrix.mul_assoc Cᴴ q,f e,← Matrix.mul_assoc Cᴴ (B U),f d,
      ← Matrix.mul_assoc Cᴴ (B U),f d]
    simp only [Matrix.zero_mul,Matrix.smul_mul,f wp,f wq,F]
    module
  · have wb : (W U)ᴴ * B U = 0 := by simp [W,jh,Matrix.mul_assoc,j1]
    have wj : (W U)ᴴ * q = 0 := by
      have h : J * q = 0 := by simpa [jh,qh] using congrArg Matrix.conjTranspose qj
      simp [W,jh,Matrix.mul_assoc,h]
    have fw : F U * W U = W U := by
      simp only [F,Matrix.smul_mul,Matrix.mul_assoc,ww,Matrix.mul_smul,wp]; module
    have fb : F U * B U = 0 := by simp [F,Matrix.mul_assoc,wb]
    have fq : F U * q = 0 := by simp [F,Matrix.mul_assoc,wj]
    have l : (Z U - F U) * (Cᴴ * B U) = 0 := by
      rw [Matrix.sub_mul,d,lev_star,split]
      simp only [Matrix.mul_add,Matrix.mul_smul,f fb,Matrix.zero_mul,smul_zero,zero_add]
      rw [show J * (B U * p) = W U from rfl,fw]
      exact sub_self _
    have l' : (Z U - F U) * (Cᴴ * q) = 0 := by
      rw [k,← Matrix.mul_assoc,Matrix.sub_mul,zq,fq,sub_self,Matrix.zero_mul]
    have h : (Z U - F U) * (Cᴴ * strength (neutral U)) = 0 := by
      rw [s,← qp]
      simp only [Matrix.mul_add]
      rw [← Matrix.mul_assoc Cᴴ q p,← Matrix.mul_assoc Cᴴ (B U),f l',f l,l']
      simp
    simpa [zh,F,strength,Matrix.mul_assoc] using congrArg Matrix.conjTranspose h

private def phase (t : ℝ) (j : Fin 3) : ℂ := Complex.exp (t * K j j * I)

private theorem phase_star (t : ℝ) (j : Fin 3) :
    star (phase t j) = Complex.exp (-(t * K j j * I)) := by
  fin_cases j <;> simp [phase,K,← Complex.exp_conj,Complex.conj_ofNat]

private theorem unit (t : ℝ) (j : Fin 3) : star (phase t j) * phase t j = 1 := by
  rw [phase_star,phase,← Complex.exp_add]; simp

private theorem clock_lev (r : Fin 21 → ℝ) (t : ℝ) :
    clock r t = lev (phase t) (phase t) fun n => Complex.exp (t * r n * I) := by
  rw [lev,Matrix.fromBlocks_diagonal,clock]
  simp [turn,phase]

private theorem clock_unit (r : Fin 21 → ℝ) (t : ℝ) : (clock r t)ᴴ * clock r t = 1 := by
  rw [clock_lev,lev_star,lev_mul,lev,Matrix.fromBlocks_diagonal,← Matrix.diagonal_one]
  congr 1
  funext x
  rcases x with x | x | x
  · exact unit t _
  · exact unit t _
  · simp [← Complex.exp_conj,← Complex.exp_add]

private theorem chance (t : ℝ) :
    ((star (phase t 0) - star (phase t 2))/2) * star ((star (phase t 0) - star (phase t 2))/2) =
      ((Real.sin (9*t/2)^2 : ℝ) : ℂ) := by
  have a := unit t 0
  have b := unit t 2
  have x : star (phase t 0) * phase t 2 = Complex.exp (9*t*I) := by
    rw [phase_star,phase,← Complex.exp_add]; simp [K]; ring_nf
  have y : star (phase t 2) * phase t 0 = Complex.exp (-(9*t)*I) := by
    rw [phase_star,phase,← Complex.exp_add]; simp [K]; ring_nf
  push_cast
  rw [Complex.sin_sq,Complex.cos_sq,show 2*(9*(t:ℂ)/2) = 9*t by ring,Complex.cos,
    star_div₀,star_sub,star_star,star_star,show star (2:ℂ) = 2 from Complex.conj_ofNat 2]
  linear_combination (a+b-x-y)/4

private theorem covariant (U : M) (r : Fin 21 → ℝ) (t : ℝ) :
    skew (neutral (turn t * U)) = (clock r t)ᴴ * skew (neutral U) * (clock r t)ᴴ := by
  have q (j i k : Fin 3) : L (neutral (turn t * U)) (j,i) k =
      star (phase t j) * L (neutral U) (j,i) k * star (phase t k) := by
    rw [table,table]
    simp only [phase_star,turn,Matrix.diagonal_mul]
    have a : Complex.exp (t*4*I) = Complex.exp (t*5*I) * Complex.exp (-(t*I)) := by
      rw [← Complex.exp_add]; ring_nf
    have b : Complex.exp (-(t*5*I)) = Complex.exp (-(t*I)) * Complex.exp (-(t*4*I)) := by
      rw [← Complex.exp_add]; ring_nf
    fin_cases j <;> fin_cases k <;> simp [K] <;> first | (rw [a]; ring) | (rw [b]; ring)
  rw [clock_lev,lev_star,lev,Matrix.fromBlocks_diagonal]
  ext x y
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  rcases x with ⟨k,v⟩ | ⟨⟨j,i⟩,v⟩ | n <;> rcases y with ⟨k',v'⟩ | ⟨⟨j',i'⟩,v'⟩ | n' <;>
    simp [skew,extended,Matrix.kroneckerMap_apply,q] <;> ring

/-- `zero` and `two` project on squared strengths 0 and 2 once 0, 1, 2 are the only ones. -/
private theorem projections {S : M} (h : strength S * (strength S * strength S) =
      (3:ℂ) • (strength S * strength S) - (2:ℂ) • strength S) :
    (IsStarProjection (zero S) ∧ ∀ v, zero S *ᵥ v = v ↔ strength S *ᵥ v = 0) ∧
    (IsStarProjection (two S) ∧ ∀ v, two S *ᵥ v = v ↔ strength S *ᵥ v = (2:ℂ) • v) := by
  have s : (strength S)ᴴ = strength S := by simp [strength]
  have t : (2 : N) = (2:ℂ) • 1 := by rw [two_smul,one_add_one_eq_two]
  have gz : strength S * zero S = 0 := by
    simp only [zero,t,Matrix.mul_smul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,h]
    module
  have gw : strength S * two S = (2:ℂ) • two S := by
    simp only [two,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,h]
    module
  refine ⟨⟨⟨?_,?_⟩,fun v => ⟨fun e => ?_,fun e => ?_⟩⟩,⟨⟨?_,?_⟩,fun v => ⟨fun e => ?_,fun e => ?_⟩⟩⟩
  · rw [IsIdempotentElem]
    nth_rw 1 [zero]
    simp only [t,Matrix.smul_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,Matrix.one_mul,gz,
      Matrix.mul_smul,Matrix.mul_zero]
    module
  · simp [IsSelfAdjoint,Matrix.star_eq_conjTranspose,zero,t,s,Matrix.mul_sub,Matrix.sub_mul]
  · rw [← e,Matrix.mulVec_mulVec,gz,Matrix.zero_mulVec]
  · rw [zero,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,t,Matrix.sub_mulVec,Matrix.sub_mulVec,
      Matrix.mulVec_sub,e]
    simp only [Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_smul,Matrix.mulVec_zero,e]
    module
  · rw [IsIdempotentElem]
    nth_rw 1 [two]
    simp only [Matrix.smul_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,Matrix.one_mul,gw,
      Matrix.mul_smul]
    module
  · simp [IsSelfAdjoint,Matrix.star_eq_conjTranspose,two,s,Matrix.mul_sub]
  · rw [← e,Matrix.mulVec_mulVec,gw,Matrix.smul_mulVec]
  · rw [two,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.mulVec_sub,e]
    simp only [Matrix.one_mulVec,Matrix.mulVec_smul,e]
    module

private theorem carried (U : M) (r : Fin 21 → ℝ) (t : ℝ) :
    two (neutral (turn t * U)) = clock r t * two (neutral U) * (clock r t)ᴴ := by
  have a := clock_unit r t
  have b := mul_eq_one_comm.mp a
  have f {a b : N} (h : a * b = 1) (x : N) : a * (b * x) = x := by
    rw [← Matrix.mul_assoc,h,Matrix.one_mul]
  simp only [two,strength,covariant U r t]
  generalize clock r t = C at *
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,f a,f b]

private theorem inputTrace : p.trace = 5 := by
  simp [p,lev,Matrix.trace,Fintype.sum_prod_type,Fin.sum_univ_three]

private theorem moving {U : M} (u : U * Uᴴ = 1) : IsStarProjection (F U) ∧ (F U).rank = 5 := by
  obtain ⟨-,-,-,-,ww,wp,-⟩ := algebra u
  have i : IsIdempotentElem (F U) := by
    rw [IsIdempotentElem,F]
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (W U)ᴴ,ww,Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc (W U) p,wp]
    module
  refine ⟨⟨i,by simp [IsSelfAdjoint,Matrix.star_eq_conjTranspose,F]⟩,?_⟩
  have e := idem_rank i
  nth_rw 2 [F] at e
  rw [Matrix.trace_smul,Matrix.trace_mul_comm,ww,Matrix.trace_smul,inputTrace] at e
  norm_num at e
  exact_mod_cast e

/-- The moving part of the kernel, read by turning the exchange through π/9. -/
def movingProjector (U : M) : N :=
  zero (neutral U) * two (neutral (turn (Real.pi/9) * U)) * zero (neutral U)

/-- The transfer law on all 81 coordinates, for arbitrary phases on the unused 21. -/
def Law : Prop := (∀ t, turn t = Pairing.timed t) ∧ ∀ U : M, Uᴴ * U = 1 →
    let S := neutral U
    let R := movingProjector U
    (∀ r t, skew (neutral (turn t * U)) = (clock r t)ᴴ * skew S * (clock r t)ᴴ) ∧
    (IsStarProjection (zero S) ∧ ∀ v, zero S *ᵥ v = v ↔ strength S *ᵥ v = 0) ∧
    (IsStarProjection (two S) ∧ ∀ v, two S *ᵥ v = v ↔ strength S *ᵥ v = (2:ℂ) • v) ∧
    IsStarProjection R ∧ R.rank = 5 ∧ zero S * R = R ∧
    (zero S).rank = 51 ∧ (two S).rank = 10 ∧
    IsStarProjection (zero S - R) ∧ (zero S - R).rank = 46 ∧
    IsLeast {t : ℝ | 0 < t ∧ zero S * two (neutral (turn t * U)) * zero S = R} (Real.pi/9) ∧
    ∀ (r : Fin 21 → ℝ) (t : ℝ),
      let C := clock r t
      let chance : ℂ := (Real.sin (9*t/2)^2 : ℝ)
      zero S * Cᴴ * two S * C * zero S = chance • R ∧
      zero S * Cᴴ * zero S * C * zero S = zero S - chance • R ∧
      strength S * C * (zero S - R) = 0 ∧
      zero S * two (neutral (turn t * U)) * zero S = chance • R

private theorem proved : Law := by
  constructor
  · intro t
    ext i j
    fin_cases i <;> fin_cases j <;> simp [turn,K,timed,Clock.phase] <;> ring_nf
  intro U u S R
  have u' : U * Uᴴ = 1 := mul_eq_one_comm.mp u
  obtain ⟨h,-,z0,t0,-,-,zw,-⟩ := algebra u'
  obtain ⟨hz,ht⟩ := projections h
  obtain ⟨fs,rank⟩ := moving u'
  have zf : zero S * F U = F U := by rw [z0,F,Matrix.mul_smul,← Matrix.mul_assoc,zw]
  have key (r : Fin 21 → ℝ) (t : ℝ) := law u' (y := phase t)
    (ρ := fun n => Complex.exp (t * r n * I)) (by simpa only [clock_lev] using clock_unit r t)
  simp only [← clock_lev,chance,← z0] at key
  have read (t : ℝ) : zero S * two (neutral (turn t * U)) * zero S =
      (↑(Real.sin (9*t/2)^2) : ℂ) • F U := by
    let r := fun _ : Fin 21 => (0 : ℝ)
    have k := law u' (y := star (phase t)) (ρ := star fun n => Complex.exp (t * r n * I))
      (by rw [← lev_star,← clock_lev,Matrix.conjTranspose_conjTranspose]
          exact mul_eq_one_comm.mp (clock_unit r t))
    simp only [← lev_star,← clock_lev,Matrix.conjTranspose_conjTranspose,← z0] at k
    rw [carried U r t]
    simp only [Matrix.mul_assoc] at k ⊢
    rw [k.1,← chance,mul_comm]
    simp
  have eq : R = F U := by
    unfold R movingProjector
    rw [read,show 9*(Real.pi/9)/2 = Real.pi/2 by ring,Real.sin_pi_div_two,one_pow,
      Complex.ofReal_one,one_smul]
  rw [eq]
  have fixed := fs.sub_of_mul_eq_right hz.1 zf
  obtain ⟨pp,qp,pq,qq,-,-,-,-,-,-,g,-⟩ := relations u'
  have tq : q.trace = 15 := by
    simp [q,lev,Matrix.trace]
  have tz : (zero S).trace = 51 := by
    rw [z0,Z,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_one,
      Matrix.trace_mul_comm _ (B U)ᴴ,← Matrix.mul_assoc,g]
    simp only [Matrix.add_mul,Matrix.mul_sub,Matrix.mul_smul,qp,pp,pq,qq,Matrix.trace_add,
      Matrix.trace_sub,Matrix.trace_smul,inputTrace,tq,smul_eq_mul]
    norm_num [Coordinate,Addr,Input,Output]
  have tt : (two S).trace = 10 := by
    rw [t0,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_mul_comm _ (B U)ᴴ,
      ← Matrix.mul_assoc,g,Matrix.add_mul,qp,pp,Matrix.trace_add,inputTrace]
    norm_num
  have td : (zero S - F U).trace = 46 := by
    rw [Matrix.trace_sub,tz,← idem_rank fs.1,rank]
    norm_num
  refine ⟨covariant U,hz,ht,fs,rank,zf,?_,?_,fixed,?_,?_,fun r t =>
    ⟨(key r t).1,(key r t).2.1,(key r t).2.2,read t⟩⟩
  · exact_mod_cast (idem_rank hz.1.1).trans tz
  · exact_mod_cast (idem_rank ht.1.1).trans tt
  · exact_mod_cast (idem_rank fixed.1).trans td
  refine ⟨⟨by positivity,eq⟩,?_⟩
  rintro t ⟨ht,full⟩
  have ne : F U ≠ 0 := by intro h; rw [h,Matrix.rank_zero] at rank; omega
  rw [read] at full
  have one : Real.sin (9*t/2)^2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_one]
    exact smul_left_injective ℂ ne (full.trans (one_smul ℂ _).symm)
  by_contra! early
  have hcos : 0 < Real.cos (9*t/2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith⟩
  nlinarith [Real.sin_sq_add_cos_sq (9*t/2),sq_pos_of_pos hcos]
end
end Physics.Transfer

/-! # The temperature of the vacuum kernel on a free fall

The kernel `Zonal.G` of the unit four-sphere, scaled by H² to radius 1/H, is read
on a great circle of length 2π/H and continued to the clock time of a free fall. -/

namespace Physics.FreeFall
noncomputable section
open Set Filter Topology Complex
open Single hiding Report
open scoped Real RealInnerProductSpace

/-- The two-point function at complex clock time on a free fall. The bridge below shows that the
kernel on the circle forces this formula. -/
def W (H : ℝ) (τ : ℂ) : ℂ := -((H:ℂ)^2 / (16*(π:ℂ)^2)) / sinh (H*τ/2)^2

/-- The open strip of width β below the real clock. -/
def strip (β : ℝ) : Set ℂ := {τ | -β < τ.im ∧ τ.im < 0}

/-- The strip with both edges, without the two coincident points. -/
def edges (β : ℝ) : Set ℂ := {τ | -β ≤ τ.im ∧ τ.im ≤ 0} \ {0, -(β*I)}

/-- Heat balance: lowering the clock by β exchanges the two readings. -/
def Balance (f : ℂ → ℂ) (β : ℝ) : Prop := ∀ τ : ℝ, τ ≠ 0 → f (τ - β*I) = f (-τ)

variable {H : ℝ}

/-- The kernel formula itself, at the argument cosh Hτ. -/
private theorem same (H : ℝ) (τ : ℂ) : W H τ = (H:ℂ)^2 * (1 / (8*(π:ℂ)^2*(1 - cosh (H*τ)))) := by
  have e : cosh (H*τ) = 1 + 2*sinh (H*τ/2)^2 := by
    rw [show (H:ℂ)*τ = 2*(H*τ/2) by ring, cosh_two_mul, cosh_sq]
    ring_nf
  rw [W, e]
  ring


/-- Recover the curvature scale from the ratio at two nonzero time separations. -/
def scale (t r : ℝ) :=
  let c := r/2-1
  Real.log (c + Real.sqrt (c^2-1)) / |t|

private theorem onReal (H t : ℝ) :
    W H t = ((H^2 * Zonal.G (Real.cosh (H*t)) : ℝ) : ℂ) := by
  rw [same]
  unfold Zonal.G
  push_cast
  rfl

private theorem ratio (h : 0 < H) (t : ℝ) (ht : t ≠ 0) :
    W H t / W H ((2*t:ℝ):ℂ) = ((2+2*Real.cosh (H*t):ℝ):ℂ) ∧
    scale t (W H t / W H ((2*t:ℝ):ℂ)).re = H := by
  have a := (Real.one_lt_cosh.mpr (mul_ne_zero h.ne' ht)).ne
  have b := (Real.one_lt_cosh.mpr (mul_ne_zero h.ne' (mul_ne_zero two_ne_zero ht))).ne
  have e : W H t / W H ((2*t:ℝ):ℂ) = ((2+2*Real.cosh (H*t):ℝ):ℂ) := by
    rw [onReal,onReal,← ofReal_div,ofReal_inj]
    unfold Zonal.G
    have sa := sub_ne_zero.mpr a
    have sb := sub_ne_zero.mpr b
    field_simp
    rw [mul_comm (H*t) 2, Real.cosh_two_mul]
    linear_combination Real.cosh_sq (H*t)
  refine ⟨e,?_⟩
  rw [e,ofReal_re]
  unfold scale
  dsimp only
  rw [show (2+2*Real.cosh (H*t))/2-1 = Real.cosh (H*t) by ring,
    ← Real.cosh_abs,show Real.cosh |H*t| ^2 -1 = Real.sinh |H*t| ^2 by rw [Real.cosh_sq];ring,
    Real.sqrt_sq (Real.sinh_nonneg_iff.mpr (abs_nonneg _)),Real.cosh_add_sinh,
    Real.log_exp,abs_mul,abs_of_pos h,mul_div_cancel_right₀ _ (abs_ne_zero.mpr ht)]

private theorem circle (H s : ℝ) : W H (-(s*I)) = ((H^2 * Zonal.G (Real.cos (H*s)) : ℝ) : ℂ) := by
  rw [same, show (H:ℂ)*-(s*I) = -((H*s : ℝ) * I) by push_cast; ring, cosh_neg, cosh_mul_I]
  unfold Zonal.G
  push_cast
  ring

private theorem coincide (h : 0 < H) {τ : ℂ} (e : cosh (H*τ) = 1) :
    ∃ n : ℤ, τ = -((n*(2*π/H) : ℝ) * I) := by
  rw [← cos_mul_I, cos_eq_one_iff] at e
  obtain ⟨n, e⟩ := e
  refine ⟨n, ?_⟩
  have k : (H:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  push_cast
  field_simp
  linear_combination I*e + H*τ*I_sq

private theorem smooth {τ : ℂ} (e : cosh (H*τ) ≠ 1) : DifferentiableAt ℂ (W H) τ := by
  rw [show W H = _ from funext (same H)]
  have p : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have q := sub_ne_zero.mpr e.symm
  fun_prop (disch := simp [p, q])

/-- With both edges the strip up to one turn meets the coincident points only at its corners. -/
private theorem apart (h : 0 < H) {β : ℝ} (hβ : β ≤ 2*π/H) {τ : ℂ} (m : τ ∈ edges β) :
    cosh (H*τ) ≠ 1 := by
  intro e
  obtain ⟨n, rfl⟩ := coincide h e
  obtain ⟨⟨a, b⟩, c⟩ := m
  have p : 0 < 2*π/H := by positivity
  simp only [neg_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, mul_zero, add_zero] at a b
  have l : (0:ℝ) ≤ n := by
    by_contra! u
    nlinarith
  have r : (n:ℝ) ≤ 1 := by
    by_contra! u
    nlinarith
  norm_cast at l r
  apply c
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · simp
  · have : β = 2*π/H := le_antisymm hβ (by push_cast at a; linarith)
    simp [this]

private theorem inside {β : ℝ} : strip β ⊆ edges β := by
  rintro τ ⟨a, b⟩
  refine ⟨⟨a.le, b.le⟩, ?_⟩
  rintro (rfl | rfl)
  · simp at b
  · simp at a

private theorem segment {β s : ℝ} (hs : s ∈ Ioo 0 β) : -((s:ℂ)*I) ∈ strip β := by
  simpa [strip] using hs.symm

private theorem opened (β : ℝ) : IsOpen (strip β) :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)

private theorem joined (β : ℝ) : IsPreconnected (strip β) :=
  ((convex_Ioo (-β) 0).linear_preimage imLm).isPreconnected

/-- Agreement on the imaginary segment is agreement on the strip. -/
private theorem identity {β : ℝ} (hβ : 0 < β) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (strip β))
    (hg : DifferentiableOn ℂ g (strip β)) (e : ∀ s ∈ Ioo 0 β, f (-(s*I)) = g (-(s*I))) :
    EqOn f g (strip β) := by
  have m : β/2 ∈ Ioo 0 β := ⟨by positivity, by linarith⟩
  refine (hf.analyticOnNhd (opened β)).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd (opened β)) (joined β) (segment m) ?_
  have c : Tendsto (fun s : ℝ => -((s:ℂ)*I)) (𝓝[≠] (β/2)) (𝓝[≠] (-(((β/2:ℝ):ℂ)*I))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs q
      exact hs (by exact_mod_cast mul_right_cancel₀ I_ne_zero (neg_injective q))
  refine c.frequently (Eventually.frequently ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds m.1 m.2)] with s hs using e s hs

/-- The kernel is unbounded where the circle closes. -/
private theorem pole (h : 0 < H) {f : ℂ → ℂ} (c : ContinuousAt f (-((2*π/H : ℝ)*I)))
    (e : ∀ s ∈ Ioo 0 (2*π/H), f (-(s*I)) = W H (-(s*I))) : False := by
  have p : 0 < 2*π/H := by positivity
  let g := fun s : ℝ => f (-(s*I)) * (1 - cosh (H*-(s*I)))
  have t : Tendsto g (𝓝[<] (2*π/H)) (𝓝 (g (2*π/H))) := by
    have a : ContinuousAt (fun s : ℝ => f (-((s:ℂ)*I))) (2*π/H) :=
      ContinuousAt.comp (g := f) (f := fun s : ℝ => -((s:ℂ)*I)) c (by fun_prop)
    exact (a.mul (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
  have z : g (2*π/H) = 0 := by
    have k : (H:ℂ) ≠ 0 := by exact_mod_cast h.ne'
    have u : (H:ℂ)*-((2*π/H : ℝ)*I) = -(2*π*I) := by push_cast; field_simp
    simp only [g]
    rw [u, cosh_neg, cosh_mul_I, cos_two_pi, sub_self, mul_zero]
  have q : ∀ᶠ s in 𝓝[<] (2*π/H), g s = (H:ℂ)^2/(8*(π:ℂ)^2) := by
    filter_upwards [Ioo_mem_nhdsLT p] with s hs
    have n := sub_ne_zero.mpr (apart h le_rfl (inside (segment hs))).symm
    simp only [g]
    rw [e s hs, same]
    generalize (1:ℂ) - cosh _ = x at n ⊢
    field_simp
  rw [z] at t
  have o := tendsto_nhds_unique (t.congr' q) tendsto_const_nhds
  exact (by positivity : (H^2/(8*π^2) : ℝ) ≠ 0) (by exact_mod_cast o.symm)

/-- Lowering the clock by a whole number of turns reverses it. -/
private theorem turn (h : 0 < H) (n : ℕ) (τ : ℂ) :
    W H (τ - (n*(2*π/H) : ℝ)*I) = W H (-τ) := by
  have k : (H:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have e : (H:ℂ)*(τ - (n*(2*π/H) : ℝ)*I) = H*τ - (n*(2*π) : ℂ)*I := by push_cast; field_simp
  rw [same, same, e, cosh_sub, cosh_mul_I, sinh_mul_I, mul_neg, cosh_neg]
  have c := cos_nat_mul_two_pi n
  have s : sin (n*(2*π) : ℂ) = 0 := by
    have := sin_nat_mul_pi (n*2)
    push_cast at this
    rwa [mul_assoc] at this
  rw [c, s]
  ring_nf

private theorem multiples (h : 0 < H) {β : ℝ} (hβ : 0 < β) :
    Balance (W H) β ↔ ∃ n : ℕ, β = n*(2*π/H) := by
  constructor
  · intro b
    have e := b 1 one_ne_zero
    have k : (H:ℂ)^2 ≠ 0 := by exact_mod_cast (pow_pos h 2).ne'
    have k' : 8*(π:ℂ)^2 ≠ 0 := by exact_mod_cast (by positivity : 8*π^2 ≠ 0)
    rw [same, same, mul_right_inj' k, one_div, one_div, inv_inj, mul_right_inj' k', sub_right_inj,
      show (H:ℂ)*((1:ℝ) - β*I) = (H:ℝ) - (H*β : ℝ)*I by push_cast; ring,
      show (H:ℂ)*-(1:ℝ) = -(H:ℝ) by push_cast; ring, cosh_neg, cosh_sub, cosh_mul_I, sinh_mul_I,
      ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin] at e
    have e := congrArg re e
    simp only [sub_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul,
      add_zero, sub_zero] at e
    replace e := mul_left_cancel₀ (Real.cosh_pos H).ne' (e.trans (mul_one _).symm)
    obtain ⟨n, e⟩ := (Real.cos_eq_one_iff _).mp e
    have n0 : 0 ≤ n := by
      by_contra! u
      have u : (n:ℝ) < 0 := by exact_mod_cast u
      nlinarith [mul_pos h hβ, Real.pi_pos]
    lift n to ℕ using n0
    exact ⟨n, by field_simp; push_cast at e; linarith⟩
  · rintro ⟨n, rfl⟩ τ -
    exact turn h n τ

/-- At clock time -is with 0 < s < β, off the source, f is the kernel at length s on the circle. -/
def Reads (H : ℝ) (f : ℂ → ℂ) (β : ℝ) : Prop := ∀ s ∈ Ioo 0 β, Real.cos (H*s) ≠ 1 →
  f (-(s*I)) = ((H^2 * Zonal.G (Real.cos (H*s)) : ℝ) : ℂ)

/-- A two-point function at inverse temperature β. It is holomorphic in the strip,
continuous up to both edges away from coincidence, and in heat balance. -/
structure Warm (f : ℂ → ℂ) (β : ℝ) : Prop where
  holomorphic : DifferentiableOn ℂ f (strip β)
  edge : ContinuousOn f (edges β)
  balance : Balance f β

/-- T is a temperature of the vacuum kernel on the fall: some continuation is warm at 1/T. -/
def Temperature (H T : ℝ) : Prop := 0 < H ∧ 0 < T ∧ ∃ f, Reads H f T⁻¹ ∧ Warm f T⁻¹

private theorem reads {f : ℂ → ℂ} {β : ℝ} (h : 0 < H) (hβ : β ≤ 2*π/H) :
    Reads H f β ↔ ∀ s ∈ Ioo 0 β, f (-(s*I)) = W H (-(s*I)) := by
  refine forall₂_congr fun s hs => ?_
  rw [circle]
  refine ⟨fun a => a fun e => apart h hβ (inside (segment hs)) ?_, fun a _ => a⟩
  rw [show (H:ℂ)*-(s*I) = -((H*s : ℝ) * I) by push_cast; ring, cosh_neg, cosh_mul_I,
    ← ofReal_cos, e, ofReal_one]

private theorem holomorphic (h : 0 < H) {β : ℝ} (hβ : β ≤ 2*π/H) :
    DifferentiableOn ℂ (W H) (strip β) :=
  fun _ m => (smooth (apart h hβ (inside m))).differentiableWithinAt

private theorem forced (h : 0 < H) {β : ℝ} (p : 0 < β) (hβ : β ≤ 2*π/H) (f : ℂ → ℂ) :
    (DifferentiableOn ℂ f (strip β) ∧ Reads H f β) ↔ EqOn f (W H) (strip β) := by
  rw [reads h hβ]
  exact ⟨fun a => identity p a.1 (holomorphic h hβ) a.2,
    fun e => ⟨(holomorphic h hβ).congr e, fun s hs => e (segment hs)⟩⟩

private theorem sides {β τ : ℝ} (p : 0 < β) (t : τ ≠ 0) :
    (τ - β*I : ℂ) ∈ edges β ∧ (-τ : ℂ) ∈ edges β := by
  refine ⟨⟨by simp [p.le], ?_⟩, ⟨by simp [p.le], ?_⟩⟩ <;> rintro (q | q) <;>
    exact t (by simpa using congrArg re q)

/-- Below one full turn the only whole multiple is one turn. -/
private theorem single (h : 0 < H) {β : ℝ} (p : 0 < β) (hβ : β ≤ 2*π/H)
    (b : Balance (W H) β) : β = 2*π/H := by
  obtain ⟨n, k⟩ := (multiples h p).mp b
  have p' : 0 < 2*π/H := by positivity
  have l : 0 < (n:ℝ) := by
    by_contra! u
    nlinarith
  have r : (n:ℝ) < 2 := by nlinarith
  norm_cast at l r
  obtain rfl : n = 1 := by omega
  simpa using k

private theorem only (h : 0 < H) {β : ℝ} (p : 0 < β) (f : ℂ → ℂ) :
    (Reads H f β ∧ Warm f β) ↔ β = 2*π/H ∧ EqOn f (W H) (edges β) := by
  have p' : 0 < 2*π/H := by positivity
  have cont {β : ℝ} (hβ : β ≤ 2*π/H) : ContinuousOn (W H) (edges β) :=
    fun _ m => (smooth (apart h hβ m)).continuousAt.continuousWithinAt
  constructor
  · rintro ⟨r, d, c, b⟩
    have hβ : β ≤ 2*π/H := by
      by_contra! u
      refine pole h (d.differentiableAt ((opened β).mem_nhds (segment ⟨p', u⟩))).continuousAt ?_
      exact (reads h le_rfl).mp fun s hs => r s ⟨hs.1, hs.2.trans u⟩
    have e : EqOn f (W H) (edges β) := by
      refine ((forced h p hβ f).mp ⟨d, r⟩).of_subset_closure c (cont hβ) inside ?_
      rintro τ ⟨m, -⟩
      change τ ∈ closure (im ⁻¹' Ioo (-β) 0)
      rw [closure_preimage_im, closure_Ioo (by linarith)]
      exact m
    exact ⟨single h p hβ fun τ t => by rw [← e (sides p t).1, ← e (sides p t).2, b τ t], e⟩
  · rintro ⟨rfl, e⟩
    have i := (forced h p le_rfl f).mpr (e.mono inside)
    refine ⟨i.2, i.1, (cont le_rfl).congr e, fun τ t => ?_⟩
    rw [e (sides p t).1, e (sides p t).2]
    exact (multiples h p).mpr ⟨1, by simp⟩ τ t

private theorem temperature (h : 0 < H) (T : ℝ) : Temperature H T ↔ T = H/(2*π) := by
  constructor
  · rintro ⟨_, p, f, w⟩
    rw [← inv_inv T, ((only h (inv_pos.mpr p) f).mp w).1, inv_div]
  · rintro rfl
    refine ⟨h, by positivity, W H, ?_⟩
    rw [inv_div]
    exact (only h (by positivity) _).mpr ⟨rfl, fun _ _ => rfl⟩

private theorem sharp (h : 0 < H) {β : ℝ} (p : 0 < β) :
    (DifferentiableOn ℂ (W H) (strip β) ∧ Balance (W H) β) ↔ β = 2*π/H := by
  have p' : 0 < 2*π/H := by positivity
  constructor
  · rintro ⟨d, b⟩
    have hβ : β ≤ 2*π/H := by
      by_contra! u
      exact pole h (d.differentiableAt ((opened β).mem_nhds (segment ⟨p', u⟩))).continuousAt
        fun _ _ => rfl
    exact single h p hβ b
  · rintro rfl
    exact ⟨holomorphic h le_rfl, (multiples h p).mpr ⟨1, by simp⟩⟩

/-- Unit axes of a free fall in a signed pairing: velocity a, position n. -/
def Axes (p : Mat × Mat) (a n : Vec) : Prop :=
  polarized p a a = -1 ∧ polarized p n n = 1 ∧ polarized p a n = 0

/-- The free fall through n/H with velocity a, in the five labels. -/
def path (H : ℝ) (a n : Vec) (τ : ℝ) : Vec :=
  H⁻¹ • (Real.sinh (H*τ) • a + Real.cosh (H*τ) • n)

private theorem velocity (h : 0 < H) (a n : Vec) :
    deriv (path H a n) = fun τ => Real.cosh (H*τ) • a + Real.sinh (H*τ) • n := by
  funext τ
  have l : HasDerivAt (fun τ => H*τ) H τ := by simpa using (hasDerivAt_id τ).const_mul H
  convert! (((l.sinh.smul_const a).add (l.cosh.smul_const n)).const_smul H⁻¹).deriv using 1
  rw [smul_add, smul_smul, smul_smul, mul_comm _ H, mul_comm _ H, inv_mul_cancel_left₀ h.ne',
    inv_mul_cancel_left₀ h.ne']

private theorem acceleration (h : 0 < H) (a n : Vec) :
    deriv (deriv (path H a n)) = H^2 • path H a n := by
  rw [velocity h]
  funext τ
  have l : HasDerivAt (fun τ => H*τ) H τ := by simpa using (hasDerivAt_id τ).const_mul H
  convert! ((l.cosh.smul_const a).add (l.sinh.smul_const n)).deriv using 1
  rw [Pi.smul_apply, path, smul_smul, smul_add, smul_smul, smul_smul]
  congr 2 <;> field_simp

private theorem speed (h : 0 < H) {a n : Vec} (x : Axes ground a n) (τ : ℝ) :
    polarized ground (deriv (path H a n) τ) (deriv (path H a n) τ) = -1 := by
  obtain ⟨u, v, w⟩ := x
  rw [signed_chart] at *
  rw [velocity h]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, u, v, w,
    (q_sym n a).trans w]
  linear_combination -(Real.cosh_sq (H*τ))

private theorem along (h : 0 < H) {a n : Vec} (x : Axes ground a n) (τ σ : ℝ) :
    H^2 * polarized ground (path H a n τ) (path H a n σ) = Real.cosh (H*(τ-σ)) := by
  obtain ⟨u, v, w⟩ := x
  rw [signed_chart] at *
  simp only [path, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, u, v,
    w, (q_sym n a).trans w]
  rw [mul_sub, Real.cosh_sub]
  field_simp
  ring

private theorem frame : Axes ground (axis 0) (axis 4) := by
  simp only [Axes, signed_chart, q_axis]
  simp [sg, mark, axis, FieldTheory.RealForm.sign]

/-- The vacuum kernel of the four-sphere, a free fall at scale H, and its temperature. -/
structure Bridge (z : AllScales) (H : ℝ) : Prop where
  /-- On any great circle an invariant kernel that reads the vacuum on one equator is `Zonal.G`. -/
  sphere : ∀ (K : Zonal.Point → Zonal.Point → ℝ) (g : ℝ → ℝ) (n : Zonal.Point), Zonal.Extends g →
    (∀ R : Zonal.Point ≃ₗᵢ[ℝ] Zonal.Point, ∀ x y, K (R x) (R y) = K x y) → ‖n‖ = 1 →
    (∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → x ≠ y → ⟪n,x⟫ = 0 → ⟪n,y⟫ = 0 → K x y = g ⟪x,y⟫) →
    ∀ e f, ‖e‖ = 1 → ‖f‖ = 1 → ⟪e,f⟫ = 0 → ∀ s : ℝ, Real.cos (H*s) ≠ 1 →
      K (Real.cos (H*s) • e + Real.sin (H*s) • f) e = Zonal.G (Real.cos (H*s))
  /-- At imaginary clock time the function W is the kernel on the circle of length 2π/H. -/
  circle : ∀ s : ℝ, Real.cos (H*s) ≠ 1 →
    W H (-(s*I)) = ((H^2 * Zonal.G (Real.cos (H*s)) : ℝ) : ℂ)
  /-- The kernel on the circle has exactly one holomorphic continuation to the strip. -/
  forced : ∀ f : ℂ → ℂ, (DifferentiableOn ℂ f (strip (2*π/H)) ∧ Reads H f (2*π/H)) ↔
    EqOn f (W H) (strip (2*π/H))
  /-- Heat balance alone, at all complex times off the poles or at real times only, leaves
  every whole multiple of 2π/H. -/
  multiples : ∀ β : ℝ, 0 < β → List.TFAE [
    ∀ τ : ℂ, sinh (H*τ/2) ≠ 0 → W H (τ - β*I) = W H (-τ), Balance (W H) β,
    ∃ n : ℕ, β = n*(2*π/H)]
  /-- With holomorphy in the strip, only one turn of the circle remains. -/
  balance : ∀ β : ℝ, 0 < β →
    ((DifferentiableOn ℂ (W H) (strip β) ∧ Balance (W H) β) ↔ β = 2*π/H)
  /-- The same without naming W: any warm continuation of the kernel is W at β = 2π/H. -/
  only : ∀ β : ℝ, 0 < β → ∀ f : ℂ → ℂ,
    (Reads H f β ∧ Warm f β) ↔ β = 2*π/H ∧ EqOn f (W H) (edges β)
  /-- The two edges agree with the same regulator. The limits exist at separated times. -/
  boundary : (∀ t ε : ℝ, W H (t-(((2*π/H-ε:ℝ):ℂ)*I)) = W H (-(t:ℂ)-ε*I)) ∧
    (∀ t : ℝ, t ≠ 0 → Tendsto (fun ε : ℝ => W H ((t:ℂ)-ε*I)) (𝓝[>] 0) (𝓝 (W H t)))
  /-- Two separated readings determine H. -/
  ratio : ∀ t : ℝ, t ≠ 0 → W H t / W H ((2*t:ℝ):ℂ) = ((2+2*Real.cosh (H*t):ℝ):ℂ) ∧
    scale t (W H t / W H ((2*t:ℝ):ℂ)).re = H
  /-- The curvature of every patch and the cosmological constant, read from the temperature. -/
  curvature : ∀ T, Temperature H T →
    (∀ v ∈ (z.1 H).patches, ∀ x ∈ v.U, scalarCurvature v x = 48*π^2*T^2) ∧
    FieldTheory.Projections.vacuumLambda H = 12*π^2*T^2
  /-- The clock is proper time on a free fall in the hyperboloid (x,x) = 1/H² of the law's own
  pairing: unit speed, and an acceleration H²x normal to it. There W is the same kernel formula
  at the signed inner product, and depends only on elapsed time. -/
  fall : (∃ a n, Axes (z.1 H).pair a n) ∧ ∀ a n, Axes (z.1 H).pair a n →
    (∀ τ, polarized (z.1 H).pair (deriv (path H a n) τ) (deriv (path H a n) τ) = -1) ∧
    deriv (deriv (path H a n)) = H^2 • path H a n ∧
    ∀ τ σ, H^2 * polarized (z.1 H).pair (path H a n τ) (path H a n σ) = Real.cosh (H*(τ-σ)) ∧
      (τ ≠ σ → W H (τ-σ) = ((H^2 * Zonal.G
        (H^2 * polarized (z.1 H).pair (path H a n τ) (path H a n σ)) : ℝ) : ℂ))

private theorem bridge (d : Determination allWords raw) (t : Zonal.Facts)
    (z : AllScales) (hz : z ∈ models raw) (H : ℝ) (h : 0 < H) : Bridge z H := by
  have c := d.physics z hz
  obtain rfl := (d.answer z).mp hz
  refine ⟨?_, fun s _ => circle H s, forced h (by positivity) le_rfl, ?_, fun β p => sharp h p,
    fun β p => only h p, ⟨?_,?_⟩, ratio h, ?_, ⟨_, _, frame⟩, fun a n x => ⟨speed h x,
      acceleration h a n, fun τ σ => ⟨along h x τ σ, fun _ => ?_⟩⟩⟩
  · intro K g n hg inv hn on e f he hf o s hs
    have ip : ⟪Real.cos (H*s) • e + Real.sin (H*s) • f, e⟫ = Real.cos (H*s) := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, he,
        real_inner_comm, o]
      simp
    have unit : ‖Real.cos (H*s) • e + Real.sin (H*s) • f‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real, norm_smul, norm_smul, he, hf,
        inner_smul_left, inner_smul_right, o]
      simp
    have apart : Real.cos (H*s) • e + Real.sin (H*s) • f ≠ e := by
      intro q
      rw [q, real_inner_self_eq_norm_sq, he] at ip
      exact hs (by simpa using ip.symm)
    refine (t.equatorial n hn K inv (fun x y hx hy ne nx ny => ?_) _ e unit he apart).trans
      (congrArg _ ip)
    rw [on x y hx hy ne nx ny]
    refine (t.unique g).mp hg ⟨?_, (inner_lt_one_iff_real_of_norm_eq_one hx hy).mpr ne⟩
    have := neg_le_of_abs_le (abs_real_inner_le_norm x y)
    rwa [hx, hy, one_mul] at this
  · intro β p
    tfae_have 1 → 2 := fun a τ t => a τ (by
      rw [← ofReal_mul, ← ofReal_ofNat, ← ofReal_div, ← ofReal_sinh, Ne, ofReal_eq_zero,
        Real.sinh_eq_zero]
      have := h.ne'
      positivity)
    tfae_have 2 → 3 := (multiples h p).mp
    tfae_have 3 → 1 := by
      rintro ⟨n, rfl⟩
      exact fun τ _ => turn h n τ
    tfae_finish
  · intro u ε
    convert turn h 1 ((u:ℂ) + ε*I) using 2 <;> push_cast <;> ring
  · intro u hu
    have ne : cosh ((H:ℂ)*u) ≠ 1 := by
      rw [← ofReal_mul, ← ofReal_cosh]
      exact_mod_cast (Real.one_lt_cosh.mpr (mul_ne_zero h.ne' hu)).ne'
    have lim : Tendsto (fun ε : ℝ => (u:ℂ)-ε*I) (𝓝[>] 0) (𝓝 (u:ℂ)) := by
      simpa using (Continuous.tendsto
        (show Continuous (fun ε : ℝ => (u:ℂ)-ε*I) by fun_prop) 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact (smooth ne).continuousAt.tendsto.comp lim
  · intro T w
    obtain rfl := (temperature h T).mp w
    refine ⟨fun v hv x hx => ?_, ?_⟩
    · rw [c.geometry.scalar H v hv x hx]
      field_simp
      norm_num
    · unfold FieldTheory.Projections.vacuumLambda
      field_simp
      norm_num
  · change _ = ((H^2 * Zonal.G (H^2 * polarized ground _ _) : ℝ) : ℂ)
    rw [along h x, ← ofReal_sub, onReal]

structure Facts : Prop where
  temperature : ∀ H T, Temperature H T ↔ 0 < H ∧ T = H/(2*π)
  bridge : ∀ z, z ∈ models raw → ∀ H, 0 < H → Bridge z H

private theorem facts (d : Determination allWords raw) (t : Zonal.Facts) : Facts where
  temperature _ T := ⟨fun q => ⟨q.1,(temperature q.1 T).mp q⟩,
    fun q => (temperature q.1 T).mpr q.2⟩
  bridge := bridge d t

end
end Physics.FreeFall

namespace Physics.Response
noncomputable section
open Physics.Gauge Equilibrium.Heat
open Real (pi)
def Prediction (p : Profile) : Prop := ∀ (b : Temp) {z}, unitPoint z →
    changeOfMean p b z pi pi =
      -(32/9:ℂ) * (p.family b (count (N z)) - p.family b (count (P z - N z)))

private theorem prediction {p : Profile} (r : Readout p) (f : PulseFacts p) : Prediction p := by
  intro b z h
  obtain ⟨n,c⟩ := r.means b h
  rw [(f.readings b h).2.2.2,n,c,contrast,neutral,charged]
  push_cast
  ring
end
end Physics.Response

namespace Physics.Axes
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.CoefficientExtraction
open FieldTheory.Cartan.RawRestrictions FieldTheory.Cartan.ProperEquivariance FieldTheory.Cartan.Naturality
open FieldTheory.Cartan.VectorContraction FieldTheory.Cartan.Continue FieldTheory.Cartan.RealCoefficients
set_option maxHeartbeats 900000

def bare (V : RawVec) : Curvature :=
  fun i j a k => V a (combined (axis ∘ ![i,j,k]) 0 0)

private theorem intercept (V : RawVec) (n : ∀ a, NaturalAlt (V a))
    (hB : ∀ b, b ≠ 0 → ∀ s : ℝ, 0 < s → VectorEqAt (realBoost b s) V)
    (hS : ∀ a b, a ≠ b → a ≠ 0 → b ≠ 0 → VectorEqAt (realTurn a b) V) :
    bare V = fun i j a k => bare V 0 1 2 3 * epsilon i j a k := by
  let e : Idx ≃ Option (Fin 3) := finSuccEquiv 3
  let d : Input (Option (Fin 3)) Internal (Idx ⊕ (Idx × Idx) → ℝ) := ⟨axis ∘ e.symm,0⟩
  let b (i : Idx) : Carrier (Fin 3) := Pi.single (e i) 1
  choose A ha using fun a => n a d (fun _ => rfl) (fun _ _ => by simp [d])
  have ev (x : Fin 3 → Idx) (a) : V a (combined (axis ∘ x) 0 0) = A a (b ∘ x) := by
    rw [← ha]
    congr 1
    simp [combined,b,d,pullback,Pi.single_apply,ite_smul,show Sum.elim (0:Internal) (0:InternalTwo) = 0
      by funext z; cases z <;> rfl]
    rfl
  have skew : SkewLeft (bare V) := by
    intro i j a k
    rw [bare,bare,ev,ev,← (A a).map_swap (b ∘ ![j,i,k]) (show (0:Fin 3) ≠ 1 by decide)]
    congr 1
    funext r
    fin_cases r <;> rfl
  have z : bare V 0 1 0 1 = 0 := by
    rw [bare,ev]
    exact (A 0).map_eq_zero_of_eq _ (show (b ∘ ![0,1,1]) 1 = (b ∘ ![0,1,1]) 2 from rfl)
      (by decide)
  suffices step : ∀ M, VectorEqAt M V → ∀ i j a k, transform M (bare V) i j a k = bare V i j a k by
    simpa only [z,neg_zero,zero_mul,zero_add] using invariant_real_tensor _ skew
      (boostTest_of_real _ fun b hb s hs => step _ (hB b hb s hs))
      (spatialTest_of_real _ fun a b hab ha hb => step _ (hS a b hab ha hb))
  intro M hm i j a k
  let x := ![i,j,k]
  have act (c : Idx) : V c (mapData (actOne M) (actJoint M) (combined (axis ∘ x) 0 0)) =
      (A c).toMultilinearMap (fun r => ∑ l, M l (x r) • b l) := by
    rw [AlternatingMap.coe_multilinearMap,← ha]
    congr 1
    have base : Sum.elim (0:Internal) (0:InternalTwo) = 0 := by funext z; cases z <;> rfl
    simp only [combined,base,d,mapData,pullback,Pi.zero_apply,map_zero,smul_zero,Finset.sum_const_zero]
    congr 1
    funext r
    rw [Function.comp_apply,Function.comp_apply,CanonicalResponse.axis_expand]
    apply Fintype.sum_equiv e
    intro p
    simp [b,Pi.single_apply,mul_ite]
  have eq := hm (combined (axis ∘ x) 0 0) a
  simp_rw [act,MultilinearMap.map_sum,MultilinearMap.map_smul_univ,smul_eq_mul,Finset.mul_sum] at eq
  refine Eq.trans ?_ eq
  rw [Finset.sum_comm]
  let t : (Fin 3 → Idx) ≃ Idx × Idx × Idx :=
    ⟨fun f => (f 0,f 1,f 2), fun p => ![p.1,p.2.1,p.2.2],
      fun f => by funext r; fin_cases r <;> rfl,fun _ => rfl⟩
  rw [← Equiv.sum_comp t.symm]
  simp only [Fintype.sum_prod_type,transform]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun c _ => ?_
  rw [bare,ev,Fin.prod_univ_three]
  change _ = M c a * (M u i * M v j * M w k * A c (b ∘ ![u,v,w]))
  ring

private theorem wedge (c : ℝ) (i j : Idx) :
    raised (constantCurvature c) i j = c • wedgeAxis i j := by
  have e (a b : Idx) : sign a * lorentzMetric a b = if a=b then 1 else 0 := by
    change sign a * (if a=b then sign a else 0) = _
    unfold sign
    split_ifs <;> norm_num
  funext ⟨a,b⟩
  calc
    _ = c * ((sign a * lorentzMetric a i)*(sign b * lorentzMetric b j) -
      (sign a * lorentzMetric a j)*(sign b * lorentzMetric b i)) := by
        unfold raised constantCurvature; ring
    _ = _ := by simp [e,wedgeAxis,Pi.single_apply,ite_and]; split_ifs <;> simp

private theorem cycle (i j a k : Idx) : epsilon i j a k = epsilon j k a i := by
  rw [← CanonicalResponse.vol_axis,← CanonicalResponse.vol_axis]
  let d := ![axis i,axis j,axis a,axis k]
  have h := (Matrix.detRowAlternating (n:=Idx) (R:=ℝ)).map_swap d (show (0:Idx) ≠ 1 by decide)
  have l := (Matrix.detRowAlternating (n:=Idx) (R:=ℝ)).map_swap
    (d ∘ Equiv.swap 0 1) (show (1:Idx) ≠ 3 by decide)
  rw [h,neg_neg] at l
  rw [show (d ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 3 = ![axis j,axis k,axis a,axis i] by
    funext t;fin_cases t <;> rfl] at l
  exact l.symm

def response (V : RawVec) (c : ℝ) (a : Idx) (x : Fin 3 → Idx) :=
  V a (combined (axis ∘ x) 0 (fun p q => raised (constantCurvature c) (x p) (x q)))

def Free : Prop := ∀ V : RawVec, (∀ a, NaturalAlt (V a)) →
    (∀ b, b ≠ 0 → ∀ s : ℝ, 0 < s → VectorEqAt (realBoost b s) V) →
    (∀ a b, a ≠ b → a ≠ 0 → b ≠ 0 → VectorEqAt (realTurn a b) V) →
    (∃ K : Curvature, SkewLeft K ∧ SkewRight K ∧ (∀ a i j d, bianchiRow K a i j d = 0) ∧
      ∃ s a, rawVolume (restrictVec V) K s a ≠ 0) →
    let z := bare V 0 1 2 3
    let t := tensor (restrictVec V) 0 1 2 3
    t ≠ 0 ∧
    (∀ c a x, response V c a x = (z+3*t*c) * epsilon (x 0) (x 1) a (x 2)) ∧
    (∃! c : ℝ, ∀ a x, response V c a x = 0) ∧
    (∀ H : ℝ, CalibratedAxes V H ↔ H^2 = -z/(3*t))

private theorem free : Free := by
  intro V n hB hS nz
  have m := natural_restrictVec V n
  obtain ⟨l,r⟩ := tests_of_raw_equivariance V n hB hS
  let T := tensor (restrictVec V)
  let z := bare V 0 1 2 3
  let t := T 0 1 2 3
  have nt : t ≠ 0 := RawVacuum.volume_coefficient_ne_zero _ m l r nz
  have fit := invariant_real_tensor T (tensor_skew _ m) l r
  have norm (c : ℝ) (a : Idx) (x : Fin 3 → Idx) :
      response V c a x = (z+3*t*c) * epsilon (x 0) (x 1) a (x 2) := by
    let i := x 0
    let j := x 1
    let k := x 2
    let v := fun p q => c • wedgeAxis (x p) (x q)
    have hd p : v p p = 0 := by simp [v,wedgeAxis]
    have hs p q : v p q = -v q p := by simp [v,wedgeAxis,neg_sub,← smul_neg]
    have b := centered_eq_cyclic _ (m a) (axis ∘ x) v hd hs
    have unit (p q s : Fin 3) :
        coefficient (restrictVec V a) (axis (x p)) (v q s) = c * T (x q) (x s) a (x p) :=
      map_smul (coefficientBilinear _ (m a) (axis (x p))) c (wedgeAxis (x q) (x s))
    simp only [Function.comp_apply,unit] at b
    have e : response V c a x - bare V i j a k =
        c*T j k a i + c*T k i a j + c*T i j a k := by
      unfold response bare
      simp only [wedge,show ![i,j,k] = x by funext p;fin_cases p <;> rfl]
      exact b
    have base : bare V i j a k = z * epsilon i j a k := by rw [intercept V n hB hS]
    have sym (a b : Idx) : lorentzMetric a b = lorentzMetric b a := by
      by_cases e : a=b
      · rw [e]
      · simp [lorentzMetric,e,Ne.symm e]
    rw [base,fit] at e
    dsimp only at e
    rw [← cycle i j a k,← cycle j k a i,← cycle i j a k] at e
    simp only [constantCurvature,sym k i,sym j i,sym k j] at e
    change _ = (z + 3 * T 0 1 2 3 * c) * epsilon i j a k
    linear_combination e
  have eq (c : ℝ) : (∀ a x, response V c a x = 0) ↔ c = -z/(3*t) := by
    refine ⟨fun e => ?_, ?_⟩
    swap
    · rintro rfl a x
      rw [norm,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) nt),add_neg_cancel,zero_mul]
    have q := e 2 ![0,1,3]
    rw [norm] at q
    change (z+3*t*c)*epsilon 0 1 2 3 = 0 at q
    have ep : epsilon 0 1 2 3 = 1 := by change (-1:ℝ)^0 = 1; simp
    rw [ep,mul_one] at q
    apply (eq_div_iff (mul_ne_zero (by norm_num) nt)).mpr
    linarith
  exact ⟨nt,norm,⟨_,(eq _).mpr rfl,fun c => (eq c).mp⟩,fun H => eq (H^2)⟩

end
end Physics.Axes

namespace Physics.Closure
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.Finite Module
open scoped Matrix
set_option maxHeartbeats 900000
variable {n : ℕ}

/-- Adjoining one letter at most doubles a subspace closed under the preceding letters. -/
private theorem bound {B : Type*} [Ring B] [Algebra ℂ B]
    (x : Bool × Fin n → B)
    (h : ∀ i j, x i*x j + x j*x i = if (i.1 != j.1) && decide (i.2 = j.2) then 1 else 0)
    (s : Finset (Bool × Fin n)) :
    ∃ V : Submodule ℂ B, FiniteDimensional ℂ V ∧ finrank ℂ V ≤ 2^s.card ∧
      1 ∈ V ∧ ∀ i ∈ s, ∀ y ∈ V, x i * y ∈ V := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Submodule.span ℂ {1},inferInstance,?_,Submodule.subset_span rfl,by simp⟩
    exact (finrank_span_le_card {(1:B)}).trans (by simp)
  | @insert i s hi ih =>
    obtain ⟨V,hV,d,o,a⟩ := ih
    let W := V.map (LinearMap.mulLeft ℂ (x i))
    have left (y : B) (hy : y ∈ V) : x i * y ∈ W := Submodule.mem_map.mpr ⟨y,hy,rfl⟩
    refine ⟨V ⊔ W,inferInstance,?_,Submodule.mem_sup_left o,?_⟩
    · rw [Finset.card_insert_of_notMem hi,pow_succ,mul_two]
      exact (V.finrank_add_le_finrank_add_finrank W).trans
        (Nat.add_le_add d ((Submodule.finrank_map_le _ V).trans d))
    · intro j hj y hy
      obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hw
      change x j * (v + x i*z) ∈ V ⊔ W
      rw [mul_add,← mul_assoc]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · have sq : x j*x j = 0 := by
          have q := h j j
          simp only [bne_self_eq_false,Bool.false_and,Bool.false_eq_true,ite_false,
            ← two_smul ℂ] at q
          exact (smul_eq_zero.mp q).resolve_left two_ne_zero
        rw [sq,zero_mul,add_zero]
        exact Submodule.mem_sup_right (left _ hv)
      · apply Submodule.add_mem _ (Submodule.mem_sup_left (a j hj _ hv))
        rw [eq_sub_of_add_eq (h j i),sub_mul,mul_assoc]
        refine Submodule.sub_mem _ (Submodule.mem_sup_left ?_)
          (Submodule.mem_sup_right (left _ (a j hj _ hz)))
        split <;> simp [hz]

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

def Realizes (f : Fin n → A) : Prop :=
  ∃! φ : Mat n →ₐ[ℂ] A, Function.Injective φ ∧
    (∀ i b, φ (mode n i b) = letter f (b,i)) ∧
    (∀ M, φ (star M) = star (φ M)) ∧ φ.range = Algebra.adjoin ℂ (Set.range (letter f))

/-- The paired letters generate a graph. Their first projection is onto the full
occupation algebra and the dimension bound makes it one-to-one. -/
private theorem realizes [StarModule ℂ A] [Nontrivial A] (f : Fin n → A) (h : FermionExchange f) :
    Realizes f := by
  let x := fun i : Bool × Fin n => (mode n i.2 i.1,letter f i)
  have q (i j) : x i*x j + x j*x i =
      if (i.1 != j.1) && decide (i.2 = j.2) then 1 else 0 := by
    apply Prod.ext
    · change mode n i.2 i.1 * mode n j.2 j.1 + mode n j.2 j.1 * mode n i.2 i.1 = _
      rw [exchange]
      split <;> rfl
    · change letter f i * letter f j + letter f j * letter f i = _
      rw [h]
      split <;> rfl
  obtain ⟨V,hV,d,o,a⟩ := bound x q Finset.univ
  let S := Algebra.adjoin ℂ (Set.range x)
  have le : S.toSubmodule ≤ V := by
    intro y hy
    change y ∈ Algebra.adjoin ℂ (Set.range x) at hy
    have keep : ∀ z ∈ V, y*z ∈ V := by
      induction hy using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨i,rfl⟩ := hy
        exact a i (Finset.mem_univ _)
      | algebraMap r =>
        intro z hz
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact V.smul_mem _ hz
      | add x y _ _ u v =>
        intro z hz
        rw [add_mul]
        exact V.add_mem (u z hz) (v z hz)
      | mul x y _ _ u v =>
        intro z hz
        rw [mul_assoc]
        exact u _ (v z hz)
    simpa only [mul_one] using keep 1 o
  let π := (AlgHom.fst ℂ (Mat n) A).comp S.val
  have mem (i) : x i ∈ S := Algebra.subset_adjoin (Set.mem_range_self i)
  have onto : Function.Surjective π :=
    gen_full n π.range (fun i b => ⟨⟨x (b,i),mem _⟩,rfl⟩)
  have bits (m : ℕ) : Fintype.card (Bits m) = 2^m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change Fintype.card (Bits m ⊕ Bits m) = _
      rw [Fintype.card_sum,ih,pow_succ,mul_two]
  have : Module.Finite ℂ S :=
    Module.Finite.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)
  have dim : finrank ℂ S = finrank ℂ (Mat n) := by
    refine le_antisymm ((Submodule.finrank_mono le).trans (d.trans ?_))
      (LinearMap.finrank_le_finrank_of_surjective (f := π.toLinearMap) onto)
    rw [finrank_matrix,bits,finrank_self,mul_one,Finset.card_univ,Fintype.card_prod,
      Fintype.card_bool,Fintype.card_fin,two_mul,pow_add]
  let e := AlgEquiv.ofBijective π
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim (f := π.toLinearMap)).mpr onto,onto⟩
  let φ := ((AlgHom.snd ℂ (Mat n) A).comp S.val).comp e.symm.toAlgHom
  have img (i b) : φ (mode n i b) = letter f (b,i) := by
    let z : S := ⟨x (b,i), mem _⟩
    change (e.symm (e z)).val.2 = _
    rw [e.symm_apply_apply]
  have : Nonempty (Bits n) := ⟨occupation n fun _ => true⟩
  let T : Subalgebra ℂ (Mat n) := {
    carrier := {M | φ (star M) = star (φ M)}
    add_mem' := by
      intro X Y hx hy
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [star_add,map_add,hx,hy,map_add,star_add]
    mul_mem' := by
      intro X Y hx hy
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [star_mul,map_mul,hx,hy,map_mul,star_mul]
    algebraMap_mem' := by
      intro r
      simp only [Set.mem_ofPred_eq,Algebra.algebraMap_eq_smul_one,star_smul,map_smul,map_one,star_one] }
  have adj : ∀ M, φ (star M) = star (φ M) := gen_full n T (by
    intro i b
    change φ ((mode n i b)ᴴ) = star (φ (mode n i b))
    rw [star_mode,img,img]
    cases b <;> simp [letter])
  refine ⟨φ,⟨φ.toRingHom.injective,img,adj,le_antisymm ?_ ?_⟩,?_⟩
  · rintro _ ⟨M,rfl⟩
    exact gen_full n ((Algebra.adjoin ℂ (Set.range (letter f))).comap φ) (by
      intro i b
      change φ (mode n i b) ∈ Algebra.adjoin ℂ (Set.range (letter f))
      rw [img]
      exact Algebra.subset_adjoin (Set.mem_range_self _)) M
  · apply Algebra.adjoin_le
    rintro _ ⟨⟨b,i⟩,rfl⟩
    exact ⟨_,img i b⟩
  · rintro ψ ⟨_,u,_⟩
    exact AlgHom.ext fun M =>
      gen_full n (ψ.equalizer φ) (fun i b => (u i b).trans (img i b).symm) M

end
end Physics.Closure

namespace Physics.Closure
noncomputable section
open FieldTheory.Vacuum.Finite Matrix
set_option maxHeartbeats 900000

/-- The normal-ordered occupation action on the first five slots. -/
def action (n : ℕ) (X : Gauge.Five) : Mat (5+n) :=
  ∑ i, ∑ j, X i j • (c (i.castAdd n,true) * c (j.castAdd n,false))

def emptyWord (n : ℕ) : Bits n → ℂ := Pi.single (occupation n fun _ => true) 1

private theorem lower_empty (n : ℕ) (i : Fin n) :
    c (i,false) *ᵥ emptyWord n = 0 := by
  have h (n : ℕ) (i : Fin n) (x : Bits n) :
      mode n i false x (occupation n fun _ => true) = 0 := by
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · cases x <;> simp [occupation,head]
      · cases x <;> simp [occupation,tail,ih]
  rw [emptyWord,mulVec_single_one]
  exact funext (h n i)

def GaugeLift (n : ℕ) : Prop := ∀ X : Gauge.Five,
  let A := action n X
  let B := form (5+n)
  Aᵀ * B + B * A = X.trace • B ∧
  (Aᵀ * B + B * A = 0 ↔ X.trace = 0) ∧
  A *ᵥ emptyWord (5+n) = 0 ∧
  ∀ z : ℂ, (A + z • 1) *ᵥ emptyWord (5+n) = 0 ↔ z = 0

private theorem gaugeLift {n : ℕ} (h : Facts (5+n)) : GaugeLift n := by
  intro X
  let B := form (5+n)
  have e (i j : Fin 5) :
      let a := c (i.castAdd n,true)
      let b := c (j.castAdd n,false)
      (a*b)ᵀ * B + B * (a*b) = if i=j then B else 0 := by
    dsimp only [B]
    rw [transpose_mul,mul_assoc,h.signed,mul_neg,← mul_assoc,h.signed,neg_mul,neg_neg,
      mul_assoc,← mul_add,c,c,exchange]
    have eq : j.castAdd n = i.castAdd n ↔ i=j := by simp [Fin.ext_iff,eq_comm]
    by_cases u : i=j <;> simp [eq,u]
  have t : (action n X)ᵀ * B + B * action n X = X.trace • B := by
    simp only [action,transpose_sum,transpose_smul,Finset.sum_mul,Finset.mul_sum,
      Matrix.smul_mul,Matrix.mul_smul,← Finset.sum_add_distrib,← smul_add,e]
    simp [smul_ite, Matrix.trace, Matrix.diag, Finset.sum_smul]
  have v : action n X *ᵥ emptyWord (5+n) = 0 := by
    simp only [action,sum_mulVec,smul_mulVec,← mulVec_mulVec,lower_empty,
      mulVec_zero,smul_zero,Finset.sum_const_zero]
  have u : B ≠ 0 := by
    intro z
    have k := h.perfect
    rw [show form (5+n) = 0 from z,zero_mul] at k
    have := congrArg (expectation (5+n) fun _ => true) k
    rw [expectation_one] at this
    exact zero_ne_one this
  refine ⟨t,?_,v,?_⟩
  · rw [t,smul_eq_zero,or_iff_left u]
  · intro z
    rw [add_mulVec,v,zero_add,smul_mulVec,one_mulVec,smul_eq_zero,or_iff_left]
    simp [emptyWord]

end
end Physics.Closure

namespace Physics.Connection
noncomputable section
open Matrix
open scoped ComplexOrder
local notation "M" => Matrix (Fin 5) (Fin 5) ℂ

/-- Squared Hilbert–Schmidt length. -/
def lengthSq (A : M) := (Aᴴ*A).trace.re

def Reversible : Prop := ∀ {P X : M}, P*P = P → P*X + X*P = X →
  let R := 1 - (P+P)
  let C := comm P X
  R*R = 1 ∧ R*P*R = P ∧ R*X*R = -X ∧
  (∀ A, (X + comm A P = 0 ∧ R*A*R = -A) ↔ A = C) ∧
  (∀ F : M → M → M, X + comm (F P X) P = 0 → F P (-X) = -F P X →
    F (R*P*R) (R*X*R) = R*F P X*R → F P X = C) ∧
  (Pᴴ = P → ∀ A, X + comm A P = 0 →
    lengthSq A = lengthSq C + lengthSq (A-C) ∧
    lengthSq C ≤ lengthSq A ∧ (lengthSq A = lengthSq C ↔ A = C))

private theorem reversible (g : Facts) : Reversible := by
  intro P X p x R C
  have sq : R*R = 1 := by simp [R,sub_mul,mul_sub,add_mul,mul_add,p]; abel
  have fixed : R*P*R = P := by simp [R,sub_mul,mul_sub,add_mul,mul_add,p]
  have l : R*X = -C := by
    simp only [R,C,comm,sub_mul,one_mul,add_mul,eq_sub_of_add_eq x]
    abel
  have r : X*R = C := by
    simp only [R,C,comm,mul_sub,mul_one,mul_add,eq_sub_of_add_eq x]
    abel
  have rev : R*X*R = -X := by rw [l,neg_mul,← r,mul_assoc,sq,mul_one]
  have odd : R*C*R = -C := by rw [← r,← mul_assoc,rev,neg_mul]
  have tc : X + comm C P = 0 := ((g.unique p x C).mpr rfl).1
  have diag (A : M) (a : X + comm A P = 0) : (A-C)*P = P*(A-C) := by
    have eq := add_left_cancel (a.trans tc.symm)
    unfold comm at eq
    rw [sub_mul,mul_sub]
    calc _ = A*P-P*A + (P*A-C*P) := by abel
         _ = _ := by rw [eq]; abel
  have unique (A) : (X + comm A P = 0 ∧ R*A*R = -A) ↔ A = C := by
    refine ⟨fun ⟨a,b⟩ => ?_,by rintro rfl; exact ⟨tc,odd⟩⟩
    have e : R*(A-C) = (A-C)*R := by
      rw [show R = 1-(P+P) from rfl,sub_mul,one_mul,add_mul,mul_sub (A-C) 1 (P+P),mul_one,mul_add,diag A a]
    have d : (A-C) + (A-C) = 0 := by
      have f := congrArg (· * R) e
      rw [mul_sub R A C,sub_mul (R*A) (R*C) R,b,odd,mul_assoc (A-C) R R,sq,mul_one] at f
      calc _ = (A-C) - (-A - -C) := by abel
           _ = _ := by rw [f,sub_self]
    rw [← two_smul ℂ,smul_eq_zero,or_iff_right (by norm_num : (2:ℂ) ≠ 0)] at d
    exact sub_eq_zero.mp d
  refine ⟨sq,fixed,rev,unique,?_,?_⟩
  · intro F t f e
    rw [fixed,rev,f] at e
    exact (unique _).mp ⟨t,e.symm⟩
  intro h A a
  let D := A-C
  have c : D*P = P*D := diag A a
  have ort : (Cᴴ*D).trace = 0 := by
    rw [show Cᴴ = Xᴴ*P-P*Xᴴ by simp [C,comm,h],sub_mul,trace_sub,
      mul_assoc,← c,← mul_assoc,trace_mul_comm _ P,mul_assoc,sub_self]
  have oth : (Dᴴ*C).trace = 0 := by
    have e := congrArg star ort
    rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,star_zero] at e
    exact e
  have py : lengthSq A = lengthSq C + lengthSq D := by
    calc lengthSq A = lengthSq (C+D) := by rw [show C+D=A by unfold D;abel]
         _ = _ := by simp [lengthSq,add_mul,mul_add,ort,oth]
  have n := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self D).trace_nonneg
  refine ⟨py,?_,?_⟩
  · rw [py]; exact le_add_of_nonneg_right n.1
  refine ⟨fun e => ?_,by rintro rfl; rfl⟩
  have d : lengthSq D = 0 := add_left_cancel (py.symm.trans (e.trans (add_zero _).symm))
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp
    (Complex.ext d n.2.symm))
end
end Physics.Connection

namespace Physics.VacuumScalar
noncomputable section

def blend {ι : Type*} [Fintype ι] (w s : ι → ℝ) (t : ℝ) :=
  ∑ i, w i / (t + s i)

/-- Three scalar levels distinguish the adjacent resolvent even among finite
positive mixtures. The first two alone admit a second response. -/
def Mixture : Prop :=
  (∀ {ι : Type*} [Fintype ι] (w s : ι → ℝ), (∀ i, 0 < w i) → (∀ i, 0 < s i) →
    let C := blend w s
    let gap := C 0 - 15*C 4 + 24*C 10
    let samples := C 0 = 1/2 ∧ C 4 = 1/6 ∧ C 10 = 1/12
    gap = 10 * ∑ i, w i * (s i-2)^2 / (s i * (s i+4) * (s i+10)) ∧
    0 ≤ gap ∧ (gap = 0 ↔ ∀ i, s i = 2) ∧
    (samples ↔ (∀ i, s i = 2) ∧ ∑ i, w i = 1) ∧
    (samples ↔ ∀ t : ℝ, 0 ≤ t → C t = 1/(t+2))) ∧
  ∃ w s : Fin 2 → ℝ, (∀ i, 0 < w i) ∧ (∀ i, 0 < s i) ∧
    blend w s 0 = 1/2 ∧ blend w s 4 = 1/6 ∧ 1/12 < blend w s 10

private theorem mixture : Mixture := by
  constructor
  · intro ι _ w s hw hs C gap samples
    let f i := w i * (s i-2)^2 / (s i * (s i+4) * (s i+10))
    have formula : gap = 10 * ∑ i, f i := by
      simp only [gap,C,blend,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hs i
      unfold f
      field_simp
      ring
    have pos (i) : 0 ≤ f i := by
      have := hs i
      have := hw i
      unfold f
      positivity
    have rigid : gap = 0 ↔ ∀ i, s i = 2 := by
      rw [formula,mul_eq_zero,or_iff_right (by norm_num : (10:ℝ) ≠ 0),
        Finset.sum_eq_zero_iff_of_nonneg (fun i _ => pos i)]
      simp only [Finset.mem_univ,true_implies]
      apply forall_congr'
      intro i
      have := hs i
      unfold f
      rw [div_eq_zero_iff,or_iff_left
        (by positivity : s i * (s i+4) * (s i+10) ≠ 0),mul_eq_zero,
        or_iff_right (hw i).ne',sq_eq_zero_iff,sub_eq_zero]
    have read (h : ∀ i, s i = 2) (t : ℝ) : C t = (∑ i, w i)/(t+2) := by
      simp only [C,blend,h,Finset.sum_div]
    have a : samples → (∀ i, s i = 2) ∧ ∑ i, w i = 1 := by
      rintro ⟨e,g,k⟩
      have h := rigid.mp (by unfold gap; rw [e,g,k]; norm_num)
      rw [read h] at e
      exact ⟨h,by linarith⟩
    have b : (∀ i, s i = 2) ∧ ∑ i, w i = 1 → ∀ t : ℝ, 0 ≤ t → C t = 1/(t+2) := by
      rintro ⟨h,m⟩ t _
      rw [read h,m]
    have c : (∀ t : ℝ, 0 ≤ t → C t = 1/(t+2)) → samples := by
      intro h
      unfold samples
      norm_num [h 0 (by norm_num),h 4 (by norm_num),h 10 (by norm_num)]
    exact ⟨formula,formula.symm ▸ mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => pos i),rigid,⟨a,c ∘ b⟩,⟨b ∘ a,c⟩⟩
  · refine ⟨![5/24,7/8],![1,3],?_,?_,?_⟩
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num
    · norm_num [blend,Fin.sum_univ_two]

end
end Physics.VacuumScalar

namespace Physics
noncomputable section
open Single hiding Report
open Dynamics.OneStructure Dynamics.SolutionLaw Equilibrium.Heat Foundation.Root
open Single.Dimension (Comparison reference)
open RealContinuation
universe u v

/-- The global uniqueness quantifier precedes the system types, the
system, the proposed law and the real parameter. -/
structure Result : Prop where
  direct : Determination allWords raw
  vacuum : VacuumScalar.Facts
  rotation : Rotation.Facts
  lift : Rotation.Lift
  matchings : Rotation.Matchings
  representation : Closure.Realizes Affine.lower
  gaugeLift : Closure.GaugeLift 3
  reversible : Connection.Reversible
  axes : Axes.Free
  mixture : VacuumScalar.Mixture.{0}
  exchange : Pairing.ExchangeFacts
  graph : Pairing.GraphFacts
  pulse : Response.PulseFacts resolved
  prediction : ∀ z, z ∈ models raw → ∀ H, Response.Prediction (z.2 H)
  transfer : Transfer.Law
  freeFall : FreeFall.Facts
  systems : ∀ {L : Type u} {G : Type v} (S : Consequence L G),
    (Determination (source S) (rows S) ↔ S.MU) ∧
    (∀ (D : Cal → ℕ → Comparison) (cov : ∀ h, Equilibrium.Wide.Coverage h (D h)),
      Equilibrium.Wide.comparison S D cov = fun h => rows S h.val) ∧
    ∀ d (p : M d × M d),
      InferenceOpening.matchesScores (Equilibrium.Context.patterns S (d+3)) p ↔ S.MU ∧ p = pair d
  opening : ∀ {L : Type u} {G : Type v} (S : Consequence L G) H d (p : M d × M d),
    InferenceOpening.matchesScores (Equilibrium.Context.patterns S (d+3)) p ∧ separates H p ↔
      S.MU ∧ 0 < H ∧ p = pair d
  scale : ∀ {L : Type u} {G : Type v} (S : Consequence L G) (H : ℝ),
    (∃ n p C g r a, geometric S H n p C g r a ∧ separates (d:=2) H p) ↔ S.MU ∧ 0 < H
  intrinsic : ∀ h, Intrinsic h
  density : ∀ H t w, preserves H t w ↔ 0 < H ∧ |w| = conformal H t ^ (-3/2 : ℝ)
  geometric_iff : ∀ {L : Type u} {G : Type v} (S : Consequence L G) H n p C g r a,
    geometric S H n p C g r a ↔ H ≠ 0 ∧ rows S H n p C g r a
  domain : ∀ {L : Type u} {G : Type v} (S : Consequence L G) (H : ℝ),
    (∃ n p C g r a, geometric S H n p C g r a) ↔ S.MU ∧ H ≠ 0
  threeReadings : ∀ {L : Type u} {G : Type v} (S : Consequence L G) (T x y : ℝ),
    (∃! u : ℝ × Cov, readings S T x y u) ↔ S.MU ∧ 7/3 < T ∧ 0 < x ∧ x < y
  oneLaw : ∃! law : Candidate, ∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : Candidate),
    z ∈ physicalModels S ↔ S.MU ∧ z = law
  continuedLaw : ∃! law : AllScales, ∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : AllScales),
    z ∈ models (rows S) ↔ S.MU ∧ z = law
  restriction : ∀ {L : Type u} {G : Type v} (S : Consequence L G) (h : Cal) n p C g r a,
    rows S h.val n p C g r a ↔ Equilibrium.Context.comparison S h n p C g r a
  continuation : ∀ {L : Type u} {G : Type v} (S : Consequence L G) h, Continuation S h

/-- One physical law with a unique positive scale for each nondegenerate report. -/
theorem determination : Result.{u,v} where
  direct := closed
  vacuum := VacuumScalar.facts
  rotation := Rotation.facts (TwoClocks.proved Clock.facts Grade.facts) Pairing.restriction Grade.facts
  lift := Rotation.lift
  matchings := Rotation.matchings (TwoClocks.proved Clock.facts Grade.facts) Pairing.restriction
    Rotation.lift (Rotation.facts (TwoClocks.proved Clock.facts Grade.facts) Pairing.restriction Grade.facts)
  representation := by
    have : Nontrivial FieldTheory.Vacuum.WeylOccupation.FieldAlgebra := ⟨0,1,fun e => zero_ne_one ((map_zero FieldTheory.Vacuum.WeylOccupation.completedWeylState).symm.trans
        ((congrArg FieldTheory.Vacuum.WeylOccupation.completedWeylState e).trans
          FieldTheory.Vacuum.GlobalOccupation.vacuumState_one))⟩
    exact Closure.realizes Affine.lower Affine.fermions
  gaugeLift := Closure.gaugeLift (Closure.facts rfl)
  reversible := Connection.reversible Connection.facts
  axes := Axes.free
  mixture := VacuumScalar.mixture
  exchange := Pairing.exchanges
  graph := Pairing.graphFacts (TwoClocks.proved Clock.facts Grade.facts)
  pulse := Response.pulseFacts Affine.facts Gauge.facts Connection.facts
  prediction := by
    intro z hz H
    obtain rfl := (closed.answer z).mp hz
    exact Response.prediction (physical.readout H)
      (Response.pulseFacts Affine.facts Gauge.facts Connection.facts)
  transfer := Transfer.proved
  freeFall := FreeFall.facts closed Zonal.facts
  systems := by
    intro L G S
    refine ⟨contextual S,?_,scored S⟩
    intro D cov
    funext h n p C g r a
    exact propext ((Equilibrium.Wide.cases_iff S D cov h n p C g r a).trans
      (original S h n p C g r a).symm)
  opening := by
    intro L G S H d p
    rw [scored S]
    exact ⟨fun ⟨⟨m,e⟩,k⟩ => ⟨m,separates_positive k,e⟩,
      by rintro ⟨m,h,rfl⟩; exact ⟨⟨m,rfl⟩,(pair_separates H d).mpr h⟩⟩
  scale := by
    intro L G S H
    constructor
    · rintro ⟨n,p,C,g,r,a,u,t⟩
      exact ⟨((admissible S H).mp ⟨n,p,C,g,r,a,u⟩).1,separates_positive t⟩
    rintro ⟨m,h⟩
    have z := (((contextual S).mpr m).answer _).mpr rfl
    obtain ⟨n,p,C,g,r,a,u⟩ := z.1 H
    have e : p = pair 2 := ((z.2 H n p C g r a).mp u).1.2.1
    exact ⟨n,p,C,g,r,a,(physical_iff S _ _ _ _ _ _ _).mpr ⟨h.ne',u⟩,
      e.symm ▸ (pair_separates H 2).mpr h⟩
  intrinsic := intrinsic
  density := oriented
  geometric_iff := fun S => physical_iff S
  domain := fun S => admissible S
  threeReadings := fun S => three_readings S
  oneLaw := by
    refine ⟨fixedLaw,fun _ _ S => exact_answer S,?_⟩
    intro law ok
    let S : Consequence PUnit.{u+1} PUnit.{v+1} :=
      ⟨fun _ => PUnit.unit, fun _ => True, fun _ _ => True⟩
    have m : S.MU := ⟨(PUnit.unit,PUnit.unit),trivial,trivial⟩
    exact ((exact_answer S law).mp ((ok _ _ S law).mpr ⟨m,rfl⟩)).2
  continuedLaw := by
    refine ⟨determinedLaw,?_,?_⟩
    · intro L G S z
      constructor
      · intro a
        have m := live S (a.1 0)
        exact ⟨m,(((contextual S).mpr m).answer z).mp a⟩
      · rintro ⟨m,rfl⟩
        exact (((contextual S).mpr m).answer _).mpr rfl
    · intro law ok
      let S : Consequence PUnit.{u+1} PUnit.{v+1} :=
        ⟨fun _ => PUnit.unit, fun _ => True, fun _ _ => True⟩
      have m : S.MU := ⟨(PUnit.unit,PUnit.unit),trivial,trivial⟩
      exact (((contextual S).mpr m).answer law).mp ((ok _ _ S law).mpr ⟨m,rfl⟩)
  restriction := fun S => original S
  continuation := fun S h => continuation S h

#print axioms determination
end
end Physics
