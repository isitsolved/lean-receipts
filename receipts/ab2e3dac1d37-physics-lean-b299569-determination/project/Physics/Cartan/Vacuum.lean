import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Physics.Cartan.Equivariance
import Physics.Cartan.Response
import Physics.Frame.Planes

section
/-! Explicit local warp functions for the Weyl-curved Einstein witness.
No global product construction is needed for the local vacuum comparison. -/

namespace FieldTheory.Cartan.ProductPatch

open scoped Topology
open Filter

noncomputable def lorentzWarp (s t : ℝ) := Real.cosh (s*t)
noncomputable def sphereWarp (s y : ℝ) := Real.cos (s*y)

theorem lorentz_first (s t : ℝ) :
    HasDerivAt (lorentzWarp s) (s * Real.sinh (s*t)) t := by
  have h := (Real.hasDerivAt_cosh (s*t)).comp t ((hasDerivAt_id t).const_mul s)
  unfold lorentzWarp
  convert h using 1
  · rfl
  · ring

theorem sphere_first (s y : ℝ) :
    HasDerivAt (sphereWarp s) (-s * Real.sin (s*y)) y := by
  have h := (Real.hasDerivAt_cos (s*y)).comp y ((hasDerivAt_id y).const_mul s)
  unfold sphereWarp
  convert h using 1
  · rfl
  · ring

theorem lorentz_second (s t : ℝ) :
    HasDerivAt (deriv (lorentzWarp s)) (s^2 * lorentzWarp s t) t := by
  have d : deriv (lorentzWarp s) = fun x => s * Real.sinh (s*x) :=
    funext fun x => (lorentz_first s x).deriv
  rw [d]
  have h := ((Real.hasDerivAt_sinh (s*t)).comp t
    ((hasDerivAt_id t).const_mul s)).const_mul s
  convert h using 1
  · rfl
  · unfold lorentzWarp
    ring

theorem sphere_second (s y : ℝ) :
    HasDerivAt (deriv (sphereWarp s)) (-(s^2 * sphereWarp s y)) y := by
  have d : deriv (sphereWarp s) = fun x => -s * Real.sin (s*x) :=
    funext fun x => (sphere_first s x).deriv
  rw [d]
  have h := ((Real.hasDerivAt_sin (s*y)).comp y
    ((hasDerivAt_id y).const_mul s)).const_mul (-s)
  unfold sphereWarp
  convert h using 1
  · rfl
  · ring

end FieldTheory.Cartan.ProductPatch
end

section
/-! Coordinate Cartan equations for the local product witness.
The coordinate components are taken relative to dt, dx, dy, dz. -/

namespace FieldTheory.Cartan.ProductGeometry

open FieldTheory.Cartan.ProductPatch
open scoped BigOperators ContDiff

abbrev Index := Fin 4
abbrev Point := Index → ℝ

/-- Diagonal entries of the product coframe dt, a dx, dy, b dz. -/
noncomputable def scale (s : ℝ) (p : Point) (a : Index) : ℝ :=
  if a = 1 then lorentzWarp s (p 0) else if a = 3 then sphereWarp s (p 2) else 1

/-- The two connection blocks: boosts in 01, rotations in 23. -/
noncomputable def connection (s : ℝ) (p : Point) (a b i : Index) : ℝ :=
  if (a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) ∧ i = 1 then
    deriv (lorentzWarp s) (p 0)
  else if a = 2 ∧ b = 3 ∧ i = 3 then -deriv (sphereWarp s) (p 2)
  else if a = 3 ∧ b = 2 ∧ i = 3 then deriv (sphereWarp s) (p 2)
  else 0

private theorem metricDiag (a : Index) : lorentzMetric a a = if a = 0 then -1 else 1 := by
  unfold lorentzMetric
  rw [ite_eq_left rfl]
  rfl

/-- The matrix connection is Lorentz-skew after lowering its first index. -/
theorem lorentz_connection (s : ℝ) (p : Point) (a b i : Index) :
    lorentzMetric a a * connection s p a b i =
      -(lorentzMetric b b * connection s p b a i) := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;>
    norm_num [connection, metricDiag]

theorem scale_ne_zero (s : ℝ) (p : Point)
    (ha : 0 < lorentzWarp s (p 0)) (hb : 0 < sphereWarp s (p 2)) (i : Index) :
    scale s p i ≠ 0 := by
  fin_cases i <;> norm_num [scale, ha.ne', hb.ne']

section SmoothPatch

open scoped Topology

/-- The cosine warp is restricted to its positive component near the origin;
the positive conditions themselves suffice for an open coordinate chart. -/
def positivePatch (s : ℝ) : Set Point :=
  {p | 0 < lorentzWarp s (p 0) ∧ 0 < sphereWarp s (p 2)}

theorem positivePatch_open (s : ℝ) : IsOpen (positivePatch s) := by
  have hl : Continuous (fun p : Point => lorentzWarp s (p 0)) := by
    unfold lorentzWarp
    fun_prop
  have hs : Continuous (fun p : Point => sphereWarp s (p 2)) := by
    unfold sphereWarp
    fun_prop
  exact (isOpen_lt continuous_const hl).inter (isOpen_lt continuous_const hs)

theorem origin_mem_positivePatch (s : ℝ) :
    (0 : Point) ∈ positivePatch s := by
  simp [positivePatch, lorentzWarp, sphereWarp]

end SmoothPatch

end FieldTheory.Cartan.ProductGeometry
end

section
/-! Put the verified two-warp chart into the actual moving-frame type of
the proper-response theorem. No curvature is supplied to the frame. -/

namespace FieldTheory.Cartan.ProductField

open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.ProductPatch
open scoped BigOperators ContDiff Topology

noncomputable section

abbrev Point := FieldVacuum.Point

private def safeScale (s : ℝ) (p : Point) (i : Idx) : ℝ :=
  if ProductGeometry.scale s p i = 0 then 1 else ProductGeometry.scale s p i

private theorem safe_ne (s : ℝ) (p : Point) (i : Idx) : safeScale s p i ≠ 0 := by
  unfold safeScale
  split_ifs <;> norm_num [*]

private theorem safe_eq (s : ℝ) (p : Point) (hp : p ∈ ProductGeometry.positivePatch s) (i : Idx) :
    safeScale s p i = ProductGeometry.scale s p i := by
  simp [safeScale, ProductGeometry.scale_ne_zero s p hp.1 hp.2 i]

private def scalarInverse (x : ℝ) (hx : x ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toLinearEquiv :=
    { toFun := fun a => x⁻¹ * a
      invFun := fun a => x * a
      left_inv := by intro a; change x * (x⁻¹ * a) = a; rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
      right_inv := by intro a; change x⁻¹ * (x * a) = a; rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
      map_add' := by intro a b; ring
      map_smul' := by intro a b; change x⁻¹ * (a*b) = a * (x⁻¹*b); ring }
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

/-- The actual reciprocal diagonal of the product coframe, globally
extended outside the positive patch only to fit the frame type. -/
def frame (s : ℝ) : FieldVacuum.Frame :=
  fun p => ContinuousLinearEquiv.piCongrRight (fun i => scalarInverse (safeScale s p i) (safe_ne s p i))

/-- The moving vector columns are genuinely those of the reciprocal
coframe, on the verified open patch. -/
theorem frame_apply (s : ℝ) (p : Point) (hp : p ∈ ProductGeometry.positivePatch s)
    (v : Point) (i : Idx) :
    frame s p v i = (ProductGeometry.scale s p i)⁻¹ * v i := by
  change (safeScale s p i)⁻¹ * v i = _
  rw [safe_eq s p hp]

theorem inverse_apply (s : ℝ) (p : Point) (hp : p ∈ ProductGeometry.positivePatch s)
    (v : Point) (i : Idx) :
    (frame s p).symm v i = ProductGeometry.scale s p i * v i := by
  change safeScale s p i * v i = _
  rw [safe_eq s p hp]

theorem axis_value (s : ℝ) (p : Point) (hp : p ∈ ProductGeometry.positivePatch s) (i a : Idx) :
    FieldVacuum.axis (frame s) i p a =
      if a = i then (ProductGeometry.scale s p i)⁻¹ else 0 := by
  unfold FieldVacuum.axis
  rw [frame_apply s p hp]
  by_cases h : a = i <;> simp [h]

def normalizedConnection (s : ℝ) : FieldVacuum.Connection :=
  fun p i b a => sign a * ProductGeometry.connection s p a b i / ProductGeometry.scale s p i

private theorem sign_metric (a : Idx) : sign a = lorentzMetric a a := by
  unfold lorentzMetric
  rw [ite_eq_left rfl]
  rfl

theorem normalized_lorentz (s : ℝ) :
    FieldVacuum.LorentzOn (ProductGeometry.positivePatch s) (normalizedConnection s) := by
  intro p hp i a b
  unfold normalizedConnection
  simp only [sign_metric, ← neg_div]
  rw [ProductGeometry.lorentz_connection s p b a i]

private theorem coord_fderiv (g : ℝ → ℝ) (i : Idx) (p v : Point) (hg : DifferentiableAt ℝ g (p i)) :
    fderiv ℝ (fun x : Point => g (x i)) p v = deriv g (p i) * v i := by
  have h := hg.hasDerivAt.comp_hasFDerivAt p
    ((ContinuousLinearMap.proj i : Point →L[ℝ] ℝ).hasFDerivAt (x := p))
  change fderiv ℝ (g ∘ ⇑(ContinuousLinearMap.proj i : Point →L[ℝ] ℝ)) p v = _
  rw [h.fderiv]
  rfl

private theorem scale_smooth (s : ℝ) (i : Idx) :
    ContDiff ℝ ∞ (fun p : Point => ProductGeometry.scale s p i) := by
  fin_cases i <;> simp [ProductGeometry.scale, lorentzWarp, sphereWarp] <;> fun_prop

private theorem axis_germ (s : ℝ) (p : Point) (hp : p ∈ ProductGeometry.positivePatch s) (i : Idx) :
    FieldVacuum.axis (frame s) i =ᶠ[𝓝 p]
      (fun q : Point => (ProductGeometry.scale s q i)⁻¹ • (Pi.single i 1 : Point)) := by
  filter_upwards [(ProductGeometry.positivePatch_open s).mem_nhds hp] with q hq
  funext a
  rw [axis_value s q hq]
  by_cases h : a = i <;> simp [h]

private theorem axis_fderiv (s : ℝ) (p : Point) (hp : p ∈ ProductGeometry.positivePatch s)
    (i : Idx) (v : Point) :
    fderiv ℝ (FieldVacuum.axis (frame s) i) p v =
      fderiv ℝ (fun q : Point => (ProductGeometry.scale s q i)⁻¹) p v • (Pi.single i 1 : Point) := by
  rw [(axis_germ s p hp i).fderiv_eq]
  have hd : DifferentiableAt ℝ (fun q : Point => (ProductGeometry.scale s q i)⁻¹) p :=
    (((scale_smooth s i).differentiable (by norm_num)).differentiableAt).inv
      (ProductGeometry.scale_ne_zero s p hp.1 hp.2 i)
  have hh := hd.hasFDerivAt.smul_const (Pi.single i 1 : Point)
  rw [hh.fderiv]
  rfl

def lorentzRate (s t : ℝ) : ℝ := deriv (lorentzWarp s) t / lorentzWarp s t
def sphereRate (s t : ℝ) : ℝ := deriv (sphereWarp s) t / sphereWarp s t

private theorem lorentzRate_deriv (s t : ℝ) (h : lorentzWarp s t ≠ 0) :
    HasDerivAt (lorentzRate s) (s^2 - lorentzRate s t ^ 2) t := by
  have hh := (lorentz_second s t).div (lorentz_first s t) h
  convert hh using 1
  · rfl
  · rw [← (lorentz_first s t).deriv]
    unfold lorentzRate
    field_simp

private theorem sphereRate_deriv (s t : ℝ) (h : sphereWarp s t ≠ 0) :
    HasDerivAt (sphereRate s) (-s^2 - sphereRate s t ^ 2) t := by
  have hh := (sphere_second s t).div (sphere_first s t) h
  convert hh using 1
  · rfl
  · rw [← (sphere_first s t).deriv]
    unfold sphereRate
    field_simp

private theorem normalized_components (s : ℝ) (p : Point) (i b a : Idx) :
    normalizedConnection s p i b a =
      if i = 1 ∧ b = 0 ∧ a = 1 then lorentzRate s (p 0)
      else if i = 1 ∧ b = 1 ∧ a = 0 then -lorentzRate s (p 0)
      else if i = 3 ∧ b = 2 ∧ a = 3 then sphereRate s (p 2)
      else if i = 3 ∧ b = 3 ∧ a = 2 then -sphereRate s (p 2) else 0 := by
  fin_cases i <;> fin_cases b <;> fin_cases a <;>
    norm_num [normalizedConnection, ProductGeometry.connection, ProductGeometry.scale, sign,
      lorentzRate, sphereRate, neg_div]

private theorem inverse_scale_deriv (s : ℝ) (p : Point) (hp : p ∈ ProductGeometry.positivePatch s)
    (i : Idx) (v : Point) :
    fderiv ℝ (fun q : Point => (ProductGeometry.scale s q i)⁻¹) p v =
      if i = 1 then (-(lorentzRate s (p 0)) / lorentzWarp s (p 0)) * v 0
      else if i = 3 then (-(sphereRate s (p 2)) / sphereWarp s (p 2)) * v 2 else 0 := by
  have hl := (lorentz_first s (p 0)).inv hp.1.ne'
  have hb := (sphere_first s (p 2)).inv hp.2.ne'
  fin_cases i <;> norm_num [ProductGeometry.scale]
  · rw [coord_fderiv (fun z => (lorentzWarp s z)⁻¹) 0 p v hl.differentiableAt]
    change deriv ((lorentzWarp s)⁻¹) (p 0) * v 0 = _
    rw [hl.deriv]
    rw [← (lorentz_first s (p 0)).deriv]
    unfold lorentzRate
    field_simp [hp.1.ne']
  · rw [coord_fderiv (fun z => (sphereWarp s z)⁻¹) 2 p v hb.differentiableAt]
    change deriv ((sphereWarp s)⁻¹) (p 2) * v 2 = _
    rw [hb.deriv]
    rw [← (sphere_first s (p 2)).deriv]
    unfold sphereRate
    field_simp [hp.2.ne']

set_option linter.unusedSimpArgs false in
/-- The actual commutator of the moving vectors is the solder
antisymmetrization of the converted connection coefficients. -/
theorem bracket_is_solder (s : ℝ) (p : Point) (hp : p ∈ ProductGeometry.positivePatch s)
    (i j a : Idx) :
    FieldVacuum.bracket (frame s) p i j a = FieldTheory.Projections.solder (normalizedConnection s p) i j a := by
  unfold FieldVacuum.bracket FieldTheory.Projections.solder
  rw [inverse_apply s p hp]
  simp only [Pi.sub_apply, axis_fderiv s p hp, inverse_scale_deriv s p hp,
    Pi.smul_apply, smul_eq_mul, axis_value s p hp, normalized_components]
  fin_cases i <;> fin_cases j <;> fin_cases a <;>
    norm_num [ProductGeometry.scale, sign]
  all_goals field_simp [hp.1.ne', hp.2.ne']

/-- The converted coordinate connection is the Levi–Civita connection
of the same actual moving frame, via the checked torsion inverse. -/
theorem normalized_eq_levi (s : ℝ) :
    Set.EqOn (normalizedConnection s) (FieldVacuum.levi (frame s)) (ProductGeometry.positivePatch s) := by
  intro p hp
  apply (FieldVacuum.torsion_zero_iff (frame s) (normalizedConnection s) p
    (normalized_lorentz s p hp)).mp
  funext a i j
  simp [FieldVacuum.torsion, bracket_is_solder s p hp]

private theorem along_lorentzRate (s : ℝ) (p : Point) (hp : p ∈ ProductGeometry.positivePatch s)
    (i : Idx) :
    FieldVacuum.along (frame s) i (fun q => lorentzRate s (q 0)) p =
      if i = 0 then s^2 - lorentzRate s (p 0)^2 else 0 := by
  have h := lorentzRate_deriv s (p 0) hp.1.ne'
  unfold FieldVacuum.along
  rw [coord_fderiv (lorentzRate s) 0 p _ h.differentiableAt, h.deriv, axis_value s p hp]
  by_cases hi : i = 0
  · subst i
    norm_num [ProductGeometry.scale]
  · simp [hi, Ne.symm hi]

private theorem along_sphereRate (s : ℝ) (p : Point) (hp : p ∈ ProductGeometry.positivePatch s)
    (i : Idx) :
    FieldVacuum.along (frame s) i (fun q => sphereRate s (q 2)) p =
      if i = 2 then -s^2 - sphereRate s (p 2)^2 else 0 := by
  have h := sphereRate_deriv s (p 2) hp.2.ne'
  unfold FieldVacuum.along
  rw [coord_fderiv (sphereRate s) 2 p _ h.differentiableAt, h.deriv, axis_value s p hp]
  by_cases hi : i = 2
  · subst i
    norm_num [ProductGeometry.scale]
  · simp [hi, Ne.symm hi]

private theorem along_neg (s : ℝ) (f : Point → ℝ) (i : Idx) (p : Point) :
    FieldVacuum.along (frame s) i (fun q => -f q) p =
      -FieldVacuum.along (frame s) i f p := by
  have h : (fun q => -f q) = -f := rfl
  rw [h]
  simp [FieldVacuum.along, fderiv_neg]

set_option linter.unusedSimpArgs false in
private theorem along_components (s : ℝ) (p : Point) (hp : p ∈ ProductGeometry.positivePatch s)
    (k i b a : Idx) :
    let DL := if k = 0 then s^2 - lorentzRate s (p 0)^2 else 0
    let DS := if k = 2 then -s^2 - sphereRate s (p 2)^2 else 0
    FieldVacuum.along (frame s) k (fun q => normalizedConnection s q i b a) p =
      if i = 1 ∧ b = 0 ∧ a = 1 then DL
      else if i = 1 ∧ b = 1 ∧ a = 0 then -DL
      else if i = 3 ∧ b = 2 ∧ a = 3 then DS
      else if i = 3 ∧ b = 3 ∧ a = 2 then -DS else 0 := by
  dsimp only
  simp_rw [normalized_components]
  fin_cases i <;> fin_cases b <;> fin_cases a <;> norm_num
  all_goals first
  | exact along_lorentzRate s p hp k
  | exact along_sphereRate s p hp k
  | rw [along_neg, along_lorentzRate s p hp k]
  | rw [along_neg, along_sphereRate s p hp k]
  | simp [FieldVacuum.along]

private theorem product_entry (s : ℝ) (a b i j : Idx) :
    productCurvature s a b i j =
      if decide (a.val < 2) = decide (b.val < 2) ∧
        decide (a.val < 2) = decide (i.val < 2) ∧
        decide (a.val < 2) = decide (j.val < 2) then
        s * (lorentzMetric a i * lorentzMetric b j - lorentzMetric a j * lorentzMetric b i)
      else 0 := rfl

private theorem metric_entry (a b : Idx) :
    lorentzMetric a b = if a = b then sign a else 0 := rfl

set_option maxHeartbeats 3500000 in
/-- The converted connection computes precisely the same curvature as
the independently verified explicit coordinate Cartan field. -/
theorem frame_curvature (s : ℝ) (p : Point) (hp : p ∈ ProductGeometry.positivePatch s) :
    FieldVacuum.curvature (frame s) (normalizedConnection s) p = productCurvature (s^2) := by
  funext a b i j
  unfold FieldVacuum.curvature
  rw [along_components s p hp i j b a, along_components s p hp j i b a]
  simp only [bracket_is_solder s p hp, FieldTheory.Projections.solder, normalized_components, product_entry,
    metric_entry]
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, sign]
  all_goals ring

theorem smooth_axis (s : ℝ) (p : Point) (hp : p ∈ ProductGeometry.positivePatch s) (i : Idx) :
    ContDiffAt ℝ 2 (FieldVacuum.axis (frame s) i) p := by
  have h : ContDiffAt ℝ 2 (fun q : Point => ProductGeometry.scale s q i) p :=
    ((scale_smooth s i).of_le (by simp)).contDiffAt
  have hh := (h.inv (ProductGeometry.scale_ne_zero s p hp.1 hp.2 i)).smul
    (contDiffAt_const (c := (Pi.single i 1 : Point)))
  exact hh.congr_of_eventuallyEq (axis_germ s p hp i)

private def diagonalSlot (i : Idx) : Point →L[ℝ] Point :=
  (ContinuousLinearMap.single ℝ (fun _ : Idx => ℝ) i).comp (ContinuousLinearMap.proj i)

theorem smooth_dual (s : ℝ) (p : Point) (hp : p ∈ ProductGeometry.positivePatch s) :
    DifferentiableAt ℝ (fun q => ((frame s q).symm).toContinuousLinearMap) p := by
  have eq : (fun q => (frame s q).symm.toContinuousLinearMap) =ᶠ[𝓝 p]
      (fun q => ∑ i, ProductGeometry.scale s q i • diagonalSlot i) := by
    filter_upwards [(ProductGeometry.positivePatch_open s).mem_nhds hp] with q hq
    apply ContinuousLinearMap.ext
    intro v
    funext a
    change (frame s q).symm v a = _
    rw [inverse_apply s q hq]
    simp [diagonalSlot, Pi.single_apply, mul_ite]
  apply DifferentiableAt.congr_of_eventuallyEq _ eq
  have h (i : Idx) (_ : i ∈ (Finset.univ : Finset Idx)) :
      DifferentiableAt ℝ (fun q => ProductGeometry.scale s q i • diagonalSlot i) p :=
    (((scale_smooth s i).differentiable (by norm_num)).differentiableAt).smul_const _
  convert DifferentiableAt.sum h using 1
  ext q v a
  simp

/-- The Weyl-curved product is in the same Einstein/Levi-Civita graph
as the proper raw response theorem, including its actual frame regularity.
No manifold realization or curvature tensor is assumed. -/
theorem product_in_einstein_graph (s H : ℝ) (hs : s^2 = 3 * H^2) (hH : H ≠ 0) :
    let U := ProductGeometry.positivePatch s
    IsOpen U ∧ (0 : Point) ∈ U ∧
    FieldVacuum.LorentzOn U (normalizedConnection s) ∧
    (∀ p ∈ U, ∀ i, ContDiffAt ℝ 2 (FieldVacuum.axis (frame s) i) p) ∧
    (∀ p ∈ U, DifferentiableAt ℝ (fun q => (frame s q).symm.toContinuousLinearMap) p) ∧
    (Set.EqOn (normalizedConnection s) (FieldVacuum.levi (frame s)) U ∧
      ∀ p ∈ U, ∀ a b, curvatureRicci (FieldVacuum.curvature (frame s) (FieldVacuum.levi (frame s)) p) a b =
        3 * H^2 * lorentzMetric a b) ∧
    ∀ p ∈ U, FieldVacuum.curvature (frame s) (FieldVacuum.levi (frame s)) p ≠ constantCurvature (H^2) := by
  let U := ProductGeometry.positivePatch s
  have ho := ProductGeometry.positivePatch_open s
  have he := normalized_eq_levi s
  refine ⟨ho, ProductGeometry.origin_mem_positivePatch s, normalized_lorentz s,
    smooth_axis s, smooth_dual s, ⟨he, ?_⟩, ?_⟩
  · intro p hp a b
    rw [← FieldVacuum.curvature_congr (frame s) ho he hp, frame_curvature s p hp, productRicci, hs]
  · intro p hp eq
    rw [← FieldVacuum.curvature_congr (frame s) ho he hp, frame_curvature s p hp] at eq
    have h := congrFun (congrFun (congrFun (congrFun eq 0) 2) 0) 2
    norm_num [product_entry, constantCurvature, metric_entry, sign] at h
    exact hH h

end
end FieldTheory.Cartan.ProductField
end

section
/-! A nonempty four-dimensional response class with one common Einstein
vacuum set and an actual Weyl-curved member. -/
namespace FieldTheory.Cartan.FourDimensions

open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.CoefficientExtraction
open FieldTheory.Cartan.RawRestrictions FieldTheory.Cartan.ProperEquivariance
open scoped ContDiff

structure Admissible (H : ℝ) (B : RawBiv) (V : RawVec) : Prop where
  bivector_natural : ∀ a b, NaturalAlt (B a b)
  vector_natural : ∀ a, NaturalAlt (V a)
  bivector_proper : ∀ M, Proper M → OutputEqAt 2 M (fun i => B (i 0) (i 1))
  vector_proper : ∀ M, Proper M → VectorEqAt M V
  detects : ∀ T : Torsion, (∀ a i j, T a i j = -T a j i) →
    (∀ s a b, RawVacuum.bivectorVolume (restrictBiv B) T s a b = 0) → T = 0
  nonzero : ∃ K : Curvature, SkewLeft K ∧ SkewRight K ∧
    (∀ a i j d, bianchiRow K a i j d = 0) ∧
    ∃ s a, VectorContraction.rawVolume (restrictVec V) K s a ≠ 0
  calibrated : CalibratedAxes V H

theorem canonical (H : ℝ) :
    Admissible H CanonicalResponse.bivector (CanonicalVector.vector H) :=
  ⟨CanonicalResponse.bivector_natural, CanonicalVector.vector_natural H,
    CanonicalResponse.bivector_proper, CanonicalVector.vector_proper H,
    CanonicalResponse.bivector_detects, CanonicalVector.vector_nonzero H,
    CanonicalVector.vector_calibrated H⟩

theorem common_einstein (H : ℝ) (B : RawBiv) (V : RawVec) (h : Admissible H B V)
    (E : FieldVacuum.Frame) (Γ : FieldVacuum.Connection) {U : Set FieldVacuum.Point}
    (hU : IsOpen U) (hg : FieldVacuum.LorentzOn U Γ)
    (hframe : ∀ x ∈ U, ∀ i, ContDiffAt ℝ 2 (FieldVacuum.axis E i) x)
    (hdual : ∀ x ∈ U, DifferentiableAt ℝ (fun y => (E y).symm.toContinuousLinearMap) x) :
    (∀ x ∈ U, originalVolumes B V (FieldVacuum.torsion E Γ x)
      (FieldVacuum.curvature E Γ x) = 0) ↔
      Set.EqOn Γ (FieldVacuum.levi E) U ∧ ∀ x ∈ U, ∀ a b,
        curvatureRicci (FieldVacuum.curvature E (FieldVacuum.levi E) x) a b =
          3 * H^2 * lorentzMetric a b :=
  ProperVacuum.proper_raw_iff_einstein B V h.bivector_natural h.vector_natural
    h.bivector_proper h.vector_proper h.detects h.nonzero E Γ hU hg hframe hdual H h.calibrated

end FieldTheory.Cartan.FourDimensions
end
