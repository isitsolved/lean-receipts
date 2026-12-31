import Physics.Scalar.Casimir
import Physics.Scalar.Rotations
import Physics.Spinor.Weyl

section
/-! A genuine Hilbert basis of the scalar L² sphere. We reuse the finite
orthogonal polynomial layers; no separate harmonic-space census. -/
namespace FieldTheory.Scalar.RoundBasis

open FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.PolynomialDensity FieldTheory.Vacuum.PolynomialSymmetry
open FieldTheory.Scalar.RotationEnergy FieldTheory.Scalar.PolynomialSpectrum MeasureTheory Module
open scoped lp ComplexConjugate

noncomputable section
variable {d : ℕ}
local notation "Ambient" => EuclideanSpace ℝ (Fin d)
local notation "ν" => roundMeasure (E := Ambient)
local notation "F" => roundCore ν
local notation "H" => Lp ℂ 2 ν

theorem roundRotation_preserves (i j : Fin d) (N : ℕ) (f : F)
    (hf : f ∈ roundCorePiece ν N) : roundRotation ν i j f ∈ roundCorePiece ν N :=
  roundGenerator_preserves_corePiece ν _ _ N f hf

theorem roundL_preserves (N : ℕ) (f : F) (hf : f ∈ roundCorePiece ν N) :
    roundL f ∈ roundCorePiece ν N := by
  simp only [roundL, LinearMap.smul_apply, orderedCasimir, LinearMap.sum_apply, Module.End.mul_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact roundRotation_preserves i j N _ (roundRotation_preserves i j N f hf)

theorem roundL_symmetric : LinearMap.IsSymmetric (𝕜 := ℂ) (E := F) (roundL (d := d)) := by
  have h (i j : Fin d) : LinearMap.IsSymmetric (𝕜 := ℂ) (E := F)
      (roundRotation ν i j * roundRotation ν i j) := by
    intro x y
    simp only [Module.End.mul_apply, rotation_skew (i := i) (j := j),neg_neg]
  have hC : LinearMap.IsSymmetric (𝕜 := ℂ) (E := F) (orderedCasimir ν) := by
    unfold orderedCasimir
    refine LinearMap.isSymmetric_sum _ fun i _ =>
      LinearMap.isSymmetric_sum _ fun j _ => h i j
  apply hC.smul
  convert Complex.conj_ofReal (-1/2 : ℝ) using 1 <;> norm_num

theorem scalar_piece_mono : Monotone (roundCorePiece (d := d) ν) := by
  intro m n h
  exact Submodule.comap_mono (degreePiece_mono ν (roundCoord ℂ d 1) h)

abbrev Mode (n : ℕ) := Labels (roundCorePiece (roundMeasure (E := EuclideanSpace ℝ (Fin n))))

def coreMode (k : Mode d) : F :=
  basisVector (roundCorePiece ν) roundL roundL_symmetric roundL_preserves k

def eigenvalue (k : Mode d) : ℝ :=
  frequency (roundCorePiece ν) roundL roundL_symmetric roundL_preserves k

theorem coreMode_eigen (k : Mode d) : roundL (coreMode k) = (eigenvalue k : ℂ) • coreMode k :=
  basisVector_eq (roundCorePiece ν) roundL roundL_symmetric roundL_preserves k

theorem orthonormal_coreMode : Orthonormal ℂ (coreMode (d := d)) :=
  basisVector_orthonormal (roundCorePiece ν) roundL roundL_symmetric
    roundL_preserves scalar_piece_mono

theorem coreMode_spans : Submodule.span ℂ (Set.range (coreMode (d := d))) = ⊤ := by
  apply top_unique
  rw [← roundCorePiece_exhaust ν]
  apply iSup_le
  intro n
  refine (piece_le_layer_sup (roundCorePiece ν) scalar_piece_mono n).trans (iSup_le fun j => ?_)
  exact layer_le_span (roundCorePiece ν) roundL roundL_symmetric roundL_preserves j

def fullMode (k : Mode d) : H := (coreMode k).val

theorem orthonormal_fullMode : Orthonormal ℂ (fullMode (d := d)) := orthonormal_coreMode

theorem scalar_embed_dense : DenseRange (fun f : F => f.val) := by
  apply denseRange_subtype_val.mpr
  change Dense (↑(LinearMap.range (evalL2 ν (roundCoord ℂ d 1))) : Set H)
  rw [← degreePiece_exhaust]
  exact spherical_degreePieces_dense 1 ν

theorem fullMode_dense : Dense (↑(Submodule.span ℂ (Set.range (fullMode (d := d)))) : Set H) := by
  apply scalar_embed_dense.mono
  rintro _ ⟨x,rfl⟩
  have hx : x ∈ Submodule.span ℂ (Set.range (coreMode (d := d))) := by rw [coreMode_spans]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k,rfl⟩ := hy
    exact Submodule.subset_span ⟨k,rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ _ hx

/-- The actual scalar L² sphere in its orthonormal eigen-coordinates. -/
def completedBasis (n : ℕ) : HilbertBasis (Mode n) ℂ
    (Lp ℂ 2 (roundMeasure (E := EuclideanSpace ℝ (Fin n)))) :=
  HilbertBasis.mk (orthonormal_fullMode (d := n))
    (by rw [Submodule.dense_iff_topologicalClosure_eq_top.mp fullMode_dense])

theorem completedBasis_apply (k : Mode d) : completedBasis d k = fullMode k :=
  congrFun (HilbertBasis.coe_mk _ _) k

set_option maxHeartbeats 1000000 in
theorem eigenvalue_nonneg (k : Mode d) : 0 ≤ eigenvalue k := by
  let u := coreMode k
  have h := polarTrace_rotation_energy u u
  have hu : ‖u‖ = 1 := orthonormal_coreMode.norm_eq_one k
  change inner ℂ u (roundL (coreMode k)) = _ at h
  rw [coreMode_eigen,inner_smul_right (𝕜 := ℂ) (E := F),
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E := F), hu] at h
  norm_num at h
  have hEig : eigenvalue k = 1/2 * ∑ i, ∑ j, ‖((roundRotation ν i j u).val : H)‖^2 := by
    have hh := congrArg Complex.re h
    norm_num [Complex.mul_re,Complex.div_re] at hh
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using hh
  rw [hEig]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _)

end
end FieldTheory.Scalar.RoundBasis
end

section
/-! The graph of the closure of the actual polar-trace operator is its
diagonal Fourier graph. Finite mode sums prove the nontrivial inclusion. -/
namespace FieldTheory.Scalar.RoundClosed

open MeasureTheory Filter FieldTheory.Vacuum.PolynomialDensity FieldTheory.Vacuum.PolynomialSymmetry
open FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RotationEnergy
open scoped lp BigOperators Topology ComplexConjugate

noncomputable section
variable {d : ℕ}
local notation "ν" => roundMeasure (E := EuclideanSpace ℝ (Fin d))
local notation "F" => roundCore ν
local notation "H" => Lp ℂ 2 ν

abbrev coeff (u : H) (k : Mode d) : ℂ := inner ℂ (fullMode k) u

/-- A pair is in the diagonal graph if all actual measured mode readings
agree with multiplication by the round eigenvalue. -/
def spectralGraph : Set (H × H) :=
  {z | ∀ k : Mode d, coeff z.2 k = (eigenvalue k : ℂ) * coeff z.1 k}

theorem spectralGraph_closed : IsClosed (spectralGraph (d := d)) := by
  have hs : spectralGraph (d := d) =
      ⋂ k : Mode d, {z : H × H | coeff z.2 k = (eigenvalue k : ℂ)*coeff z.1 k} := by
    ext z
    simp [spectralGraph]
  rw [hs]
  apply isClosed_iInter
  intro k
  apply isClosed_eq
  · exact continuous_const.inner continuous_snd
  · exact continuous_const.mul (continuous_const.inner continuous_fst)

theorem core_coeff (u : F) (k : Mode d) :
    coeff (roundL u).val k = (eigenvalue k : ℂ) * coeff u.val k := by
  change inner ℂ (coreMode k) (roundL u) =
    (eigenvalue k : ℂ) * inner ℂ (coreMode k) u
  rw [← roundL_symmetric,coreMode_eigen,inner_smul_left (𝕜 := ℂ) (E := F)]
  rw [Complex.conj_ofReal]

def coreGraph : Set (H × H) := Set.range (fun u : F => (u.val,(roundL u).val))

theorem coreGraph_sub_spectral : coreGraph (d := d) ⊆ spectralGraph := by
  rintro _ ⟨u,rfl⟩
  exact core_coeff u

/-- The same finite mode sum approximates both coordinates of a graph point. -/
def truncate (u : H) (A : Finset (Mode d)) : F :=
  ∑ k ∈ A, coeff u k • coreMode k

theorem trunc_inclusion (u : H) (A : Finset (Mode d)) :
    (truncate u A).val = ∑ k ∈ A, (completedBasis d).repr u k • completedBasis d k := by
  simp only [truncate, HilbertBasis.repr_apply_apply, completedBasis_apply]
  exact map_sum (roundCore ν).subtype _ _

theorem trunc_operator (u v : H) (h : (u,v) ∈ spectralGraph)
    (A : Finset (Mode d)) :
    (roundL (truncate u A)).val = ∑ k ∈ A, (completedBasis d).repr v k • completedBasis d k := by
  simp only [truncate, map_sum, map_smul,coreMode_eigen,
    HilbertBasis.repr_apply_apply,completedBasis_apply]
  change ((roundCore ν).subtype (∑ k ∈ A, coeff u k • (eigenvalue k : ℂ) • coreMode k)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_smul,smul_smul]
  rw [mul_comm, ← h k]
  rfl

theorem graph_closure_exact : closure (coreGraph (d := d)) = spectralGraph := by
  apply Set.Subset.antisymm
  · exact closure_minimal coreGraph_sub_spectral spectralGraph_closed
  · rintro ⟨u,v⟩ h
    have hu := (completedBasis d).hasSum_repr u
    have hv := (completedBasis d).hasSum_repr v
    have h₁ : Tendsto (fun A => (truncate u A).val) atTop (𝓝 u) := by
      simpa only [trunc_inclusion] using (show Tendsto (fun A : Finset (Mode d) => ∑ k ∈ A, (completedBasis d).repr u k • completedBasis d k) atTop (𝓝 u) from hu)
    have h₂ : Tendsto (fun A => (roundL (truncate u A)).val) atTop (𝓝 v) := by
      simpa only [trunc_operator u v h] using (show Tendsto (fun A : Finset (Mode d) => ∑ k ∈ A, (completedBasis d).repr v k • completedBasis d k) atTop (𝓝 v) from hv)
    apply mem_closure_of_tendsto (h₁.prodMk_nhds h₂)
    exact Eventually.of_forall fun A => ⟨truncate u A,rfl⟩

theorem spectralGraph_functional {u v w : H} (hv : (u,v) ∈ spectralGraph)
    (hw : (u,w) ∈ spectralGraph) : v = w := by
  apply (completedBasis d).repr.injective
  apply lp.ext
  funext k
  simp only [HilbertBasis.repr_apply_apply,completedBasis_apply]
  exact (hv k).trans (hw k).symm

private def diagonal {ι : Type*} (b : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ n, ‖b n‖ ≤ M) : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) := by
  let act : ℓ²(ι, ℂ) → ℓ²(ι, ℂ) := fun f =>
    ⟨fun i => (b i : ℂ)*f i, (lp.memℓp ((M:ℂ) • f)).mono' (by
      intro i
      change ‖(b i:ℂ)*f i‖ ≤ ‖(M:ℂ)*f i‖
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _))⟩
  let A : ℓ²(ι,ℂ) →ₗ[ℂ] ℓ²(ι,ℂ) :=
    { toFun := act
      map_add' := fun f g => lp.ext (funext fun _ => mul_add _ _ _)
      map_smul' := fun c f => lp.ext (funext fun _ => mul_left_comm _ _ _) }
  exact A.mkContinuous M (fun f => by
    calc
      ‖A f‖ ≤ ‖(M:ℂ) • f‖ := lp.norm_mono (by norm_num) (by
        intro i
        change ‖(b i:ℂ)*f i‖ ≤ ‖(M:ℂ)*f i‖
        rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _))
      _ = M*‖f‖ := by rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hM])

private theorem diagonal_apply {ι : Type*} (b : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ n, ‖b n‖ ≤ M) (f : ℓ²(ι, ℂ)) (i : ι) :
    diagonal b M hM hb f i = (b i : ℂ)*f i := rfl

def massiveDiagonal (s : ℝ) (hs : 0 < s) : ℓ²(Mode d,ℂ) →L[ℂ] ℓ²(Mode d,ℂ) :=
  diagonal (fun k => (eigenvalue k+s)⁻¹) s⁻¹ (inv_nonneg.mpr hs.le)
    (fun k => by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (add_nonneg (eigenvalue_nonneg k) hs.le))]
      exact inv_anti₀ hs (le_add_of_nonneg_left (eigenvalue_nonneg k)))

/-- The actual bounded resolvent on the unit-round L² sphere, not a
postulated solution in abstract spectral coordinates. -/
def massiveResolvent (s : ℝ) (hs : 0 < s) : H →L[ℂ] H :=
  let b := (completedBasis d).repr.toContinuousLinearEquiv
  b.symm.toContinuousLinearMap.comp ((massiveDiagonal s hs).comp b.toContinuousLinearMap)

theorem massiveResolvent_coeff (s : ℝ) (hs : 0 < s) (f : H) (k : Mode d) :
    coeff (massiveResolvent s hs f) k = ((eigenvalue k+s)⁻¹ : ℝ) * coeff f k := by
  have coeff_eq (u : H) : coeff u k = (completedBasis d).repr u k := by
    rw [HilbertBasis.repr_apply_apply,completedBasis_apply]
  rw [coeff_eq,coeff_eq]
  unfold massiveResolvent
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  change ((completedBasis d).repr ((completedBasis d).repr.symm
    ((massiveDiagonal s hs) ((completedBasis d).repr f)))) k = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact diagonal_apply ..

/-- The graph test characterizes the inverse of the closed operator L+s
at every L² source, not only for polynomial tests. -/
theorem massiveResolvent_iff (s : ℝ) (hs : 0 < s) (f u : H) :
    (u,f-(s:ℂ) • u) ∈ closure coreGraph ↔ u = massiveResolvent s hs f := by
  rw [graph_closure_exact]
  constructor
  · intro h
    apply (completedBasis d).repr.injective
    apply lp.ext
    funext k
    simp only [HilbertBasis.repr_apply_apply,completedBasis_apply]
    change coeff u k = coeff (massiveResolvent s hs f) k
    rw [massiveResolvent_coeff]
    have hk := h k
    change coeff (f-(s:ℂ) • u) k = (eigenvalue k:ℂ) * coeff u k at hk
    unfold coeff at hk
    rw [inner_sub_right, inner_smul_right] at hk
    change coeff f k - (s:ℂ) * coeff u k = _ at hk
    push_cast
    have hpos := add_pos_of_nonneg_of_pos (eigenvalue_nonneg k) hs
    have hn : ((eigenvalue k : ℂ) + (s : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp
    linear_combination -hk
  · rintro rfl k
    change coeff (f - (s:ℂ) • massiveResolvent s hs f) k =
      (eigenvalue k:ℂ) * coeff (massiveResolvent s hs f) k
    unfold coeff
    rw [inner_sub_right, inner_smul_right]
    change coeff f k - (s:ℂ) * coeff (massiveResolvent s hs f) k = (eigenvalue k:ℂ) * coeff (massiveResolvent s hs f) k
    rw [massiveResolvent_coeff]
    push_cast
    have hpos := add_pos_of_nonneg_of_pos (eigenvalue_nonneg k) hs
    have hn : ((eigenvalue k : ℂ) + (s : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp
    ring

end
end FieldTheory.Scalar.RoundClosed
end

section
/-! Marked reflection commutes with the scalar polynomial Casimir.
The signs on first derivatives disappear on squaring. -/
namespace FieldTheory.Scalar.RoundParity

open MvPolynomial FieldTheory.Scalar.PolynomialFold FieldTheory.Scalar.RotationCore
open FieldTheory.Scalar.FoldEnergy FieldTheory.Scalar.RotationEnergy FieldTheory.Scalar.PolynomialSpectrum
open FieldTheory.Vacuum.PolynomialSymmetry FieldTheory.Vacuum.PolynomialDensity
open MeasureTheory Filter
open scoped Topology

local notation "flipP" => FieldTheory.Scalar.PolynomialFold.flip

noncomputable section
variable {d : ℕ}
local notation "P" => Pol ℂ d
local notation "A" => EuclideanSpace ℝ (Fin d)
local notation "S" => Sphere A
local notation "ν" => roundMeasure (E := A)
local notation "H" => Lp ℂ 2 ν
local notation "e" => EuclideanSpace.equiv (Fin d) ℝ

def sign (a i : Fin d) : ℂ := if i = a then -1 else 1

theorem sign_sq (a i : Fin d) : sign a i * sign a i = 1 := by
  by_cases h : i = a <;> simp [sign,h]

theorem flip_X (a i : Fin d) : flipP a (X i) = C (sign a i) * X i := by
  by_cases h : i = a <;> simp [FieldTheory.Scalar.PolynomialFold.flip,sign,h]

theorem pderiv_flip (a i : Fin d) (p : P) :
    pderiv i (flipP a p) = C (sign a i) * flipP a (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [FieldTheory.Scalar.PolynomialFold.flip]
  | add p q hp hq => simp only [map_add,hp,hq,mul_add]
  | mul_X p j hp =>
    simp only [map_mul,flip_X,(pderiv i).leibniz,smul_eq_mul,pderiv_C,mul_zero,
      add_zero,hp,map_add]
    have hx : C (sign a j) * pderiv i (X j : P) =
        C (sign a i) * pderiv i (X j : P) := by
      by_cases h : j = i
      · rw [h]
      · simp [pderiv_X,h]
    calc
      _ = flipP a p * (C (sign a j) * pderiv i (X j : P)) +
          C (sign a j) * X j * (C (sign a i) * flipP a ((pderiv i) p)) := by ring
      _ = _ := by
        rw [hx]
        by_cases h : j = i
        · subst j
          simp
          ring
        · simp [pderiv_X,h]
          ring

theorem rotation_flip (a i j : Fin d) (p : P) :
    rotation i j (flipP a p) = C (sign a i) * C (sign a j) * flipP a (rotation i j p) := by
  have h (k : Fin d) : (C (sign a k) : P) * C (sign a k) = 1 := by
    rw [← map_mul, sign_sq,map_one]
  simp only [rotation_apply,pderiv_flip,map_sub,map_mul,flip_X]
  calc
    _ = (C (sign a i) * C (sign a i)) *
          (X i * (C (sign a j) * flipP a ((pderiv j) p))) -
        (C (sign a j) * C (sign a j)) *
          (X j * (C (sign a i) * flipP a ((pderiv i) p))) := by rw [h,h,one_mul,one_mul]
    _ = _ := by ring

theorem rotation_rotation_flip (a i j : Fin d) (p : P) :
    rotation i j (rotation i j (flipP a p)) = flipP a (rotation i j (rotation i j p)) := by
  have h (k : Fin d) : (C (sign a k) : P) * C (sign a k) = 1 := by
    rw [← map_mul, sign_sq,map_one]
  have hc (r : ℂ) : rotation i j (C r : P) = 0 := by simp [rotation_apply]
  conv_lhs => rw [rotation_flip]
  simp only [(rotation i j).leibniz,smul_eq_mul,hc,mul_zero,add_zero,rotation_flip]
  calc
    _ = (C (sign a i) * C (sign a i)) * (C (sign a j) * C (sign a j)) *
        flipP a ((rotation i j) ((rotation i j) p)) := by ring
    _ = _ := by rw [h,h,one_mul,one_mul]

def rawFlip (a : Fin d) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  if i=a then -x i else x i

def rawFlipLin (a : Fin d) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun := rawFlip a
  map_add' x y := by funext i; by_cases h : i=a <;> simp [rawFlip,h,add_comm]
  map_smul' s x := by
    funext i
    by_cases h : i=a <;> simp [rawFlip,h,Pi.smul_apply,smul_eq_mul]

def mirrorLin (a : Fin d) : A →ₗ[ℝ] A :=
  (e).symm.toLinearMap.comp ((rawFlipLin a).comp (e).toLinearMap)

theorem mirrorLin_coord (a : Fin d) (x : A) (i : Fin d) :
    e (mirrorLin a x) i = rawFlip a (e x) i := by simp [mirrorLin,rawFlipLin]

theorem mirrorLin_sq (a : Fin d) (x : A) : mirrorLin a (mirrorLin a x) = x := by
  apply (e).injective
  funext i
  rw [mirrorLin_coord]
  by_cases h : i=a
  · rw [rawFlip,ite_eq_left h,mirrorLin_coord,rawFlip,ite_eq_left h,neg_neg]
  · rw [rawFlip,ite_eq_right h,mirrorLin_coord,rawFlip,ite_eq_right h]

def mirror (a : Fin d) : A ≃ₗᵢ[ℝ] A where
  toLinearEquiv :=
    { mirrorLin a with
      invFun := mirrorLin a
      left_inv := mirrorLin_sq a
      right_inv := mirrorLin_sq a }
  norm_map' x := by
    have h : ‖mirrorLin a x‖^2 = ‖x‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      change (∑ i, (e (mirrorLin a x) i)^2) = ∑ i, (e x i)^2
      apply Finset.sum_congr rfl
      intro i _
      rw [mirrorLin_coord]
      by_cases h : i=a <;> simp [rawFlip,h]
    simpa using (sq_le_sq.mp h.le).antisymm (sq_le_sq.mp h.ge)

def pull (a : Fin d) : H →L[ℂ] H := by
  let f := sphereAction (mirror a)
  let hf := sphereAction_measurePreserving (mirror a)
  let l : H →ₗ[ℂ] H :=
    { Lp.compMeasurePreserving f hf with
      map_smul' c u := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving (c • u) hf,
          Lp.coeFn_smul c (Lp.compMeasurePreserving f hf u),
          Lp.coeFn_compMeasurePreserving u hf,
          hf.quasiMeasurePreserving.ae (Lp.coeFn_smul c u)] with x h₁ h₂ h₃ h₄
        change (Lp.compMeasurePreserving f hf (c • u)) x =
          (c • Lp.compMeasurePreserving f hf u) x
        rw [h₁,h₂]
        simp only [Pi.smul_apply, Function.comp_apply]
        rw [h₃]
        change (c • u) (f x) = c • u (f x)
        exact h₄ }
  exact l.mkContinuous 1 fun u => by simp [l,Lp.norm_compMeasurePreserving]

theorem pull_ae (a : Fin d) (u : H) :
    pull a u =ᵐ[ν] u ∘ sphereAction (mirror a) := Lp.coeFn_compMeasurePreserving _ _

theorem poly_flip_comp (a : Fin d) (p : P) (x : S) :
    poly (flipP a p) x = poly p (sphereAction (mirror a) x) := by
  simp only [poly_apply,FieldTheory.Scalar.FoldCasimir.ev]
  induction p using MvPolynomial.induction_on with
  | C c => simp [FieldTheory.Scalar.PolynomialFold.flip]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,hp,flip_X,eval_C,eval_X]
    congr 1
    change sign a i * (e x.val i : ℂ) = (e (mirrorLin a x.val) i : ℂ)
    rw [mirrorLin_coord]
    by_cases h : i=a <;> simp [sign,rawFlip,h]

theorem pull_core (a : Fin d) (p : P) : pull a (core p).val = (core (flipP a p)).val := by
  apply Lp.ext
  have hc (q : P) : ((core q).val : H) =ᵐ[ν] poly q :=
    ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) (poly q)
  filter_upwards [pull_ae a (core p).val, hc (flipP a p),
    (sphereAction_measurePreserving (mirror a)).quasiMeasurePreserving.ae (hc p)] with x h₁ h₂ h₃
  rw [h₁,h₂,Function.comp_apply,h₃,poly_flip_comp]

theorem pull_roundL_core (a : Fin d) (p : P) :
    pull a (roundL (core p)).val = (roundL (core (flipP a p))).val := by
  have hc (q : P) : orderedCasimir ν (core q) =
      core (∑ i, ∑ j, rotation i j (rotation i j q)) := orderedCasimir_on_polynomial ν q
  simp only [roundL,LinearMap.smul_apply, hc]
  change pull a (((-1/2:ℂ) • (core _).val) : H) = (-1/2:ℂ) • ((core _).val : H)
  rw [map_smul,pull_core]
  simp only [map_sum,rotation_rotation_flip]

open FieldTheory.Scalar.RoundClosed

theorem pull_preserves_graph (a : Fin d) {u v : H} (h : (u,v) ∈ closure coreGraph) :
    (pull a u,pull a v) ∈ closure coreGraph := by
  let T : H × H → H × H := fun x => (pull a x.1,pull a x.2)
  have hc : Continuous T := ((pull a).continuous.comp continuous_fst).prodMk
    ((pull a).continuous.comp continuous_snd)
  apply closure_minimal ?_ (isClosed_closure.preimage hc) h
  rintro _ ⟨x,rfl⟩
  obtain ⟨p,hp⟩ := x.property
  have he : x = core p := Subtype.ext hp.symm
  subst x
  apply subset_closure
  exact ⟨core (flipP a p),Prod.ext (pull_core a p).symm (pull_roundL_core a p).symm⟩

theorem pull_commutes_resolvent (s : ℝ) (hs : 0 < s) (a : Fin d) (f : H) :
    pull a (massiveResolvent s hs f) = massiveResolvent s hs (pull a f) := by
  apply (massiveResolvent_iff s hs _ _).mp
  have hh := pull_preserves_graph a ((massiveResolvent_iff s hs f _).mpr rfl)
  simpa only [map_sub,map_smul] using hh

end
end FieldTheory.Scalar.RoundParity
end

section
/-! Variational identities on the closed round operator graph. -/
namespace FieldTheory.Scalar.RoundPositivity

open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundParity
open FieldTheory.Scalar.RotationEnergy FieldTheory.Scalar.PolynomialSpectrum FieldTheory.Scalar.FoldEnergy
open FieldTheory.Vacuum.PolynomialSymmetry FieldTheory.Vacuum.PolynomialDensity
open MeasureTheory Filter MvPolynomial
open FieldTheory.Scalar.FoldCasimir FieldTheory.Scalar.PolynomialFold FieldTheory.Scalar.ReflectionFold
open scoped Topology

noncomputable section
variable {d : ℕ}
local notation "A" => EuclideanSpace ℝ (Fin d)
local notation "S" => Sphere A
local notation "ν" => roundMeasure (E := A)
local notation "C" => roundCore ν
local notation "H" => Lp ℂ 2 ν
local notation "G" => (closure (coreGraph (d := d)))

def energy (s : ℝ) (z : H × H) : ℝ :=
  (inner ℂ z.1 (z.2 + (s:ℂ) • z.1)).re

def pairing (f u : H) : ℝ := (inner ℂ f u).re

def objective (s : ℝ) (f : H) (z : H × H) : ℝ :=
  2 * pairing f z.1 - energy s z

theorem energy_continuous (s : ℝ) : Continuous (energy (d := d) s) :=
  Complex.continuous_re.comp (continuous_fst.inner
    (continuous_snd.add (continuous_fst.const_smul (s:ℂ))))

theorem objective_continuous (s : ℝ) (f : H) : Continuous (objective s f) :=
  (continuous_const.mul (Complex.continuous_re.comp (continuous_const.inner continuous_fst))).sub
    (energy_continuous s)

theorem core_energy (s : ℝ) (u : C) :
    energy s (u.val,(roundL u).val) =
    (inner ℂ u (roundL u)).re + s * ‖u‖^2 := by
  unfold energy
  rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [Complex.mul_re,← Complex.ofReal_pow]

theorem nonnegative_energy (s : ℝ) (hs : 0 ≤ s) {z : H × H} (hz : z ∈ G) :
    0 ≤ energy s z := by
  apply closure_minimal (t := {a | 0 ≤ energy s a}) ?_
    (isClosed_le continuous_const (energy_continuous s)) hz
  rintro _ ⟨u,rfl⟩
  rw [Set.mem_ofPred_eq,core_energy,polarTrace_rotation_energy]
  simp only [inner_self_eq_norm_sq_to_K]
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num]
  simp [Complex.mul_re,← Complex.ofReal_pow]
  exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _))) (mul_nonneg hs (sq_nonneg _))

theorem graph_re_symm {u v w z : H} (h₁ : (u,v) ∈ G) (h₂ : (w,z) ∈ G) :
    pairing u z = pairing v w := by
  have hc : IsClosed {p : (H × H) × (H × H) |
      pairing p.1.1 p.2.2 = pairing p.1.2 p.2.1} :=
    isClosed_eq
      (Complex.continuous_re.comp (continuous_fst.fst.inner continuous_snd.snd))
      (Complex.continuous_re.comp (continuous_fst.snd.inner continuous_snd.fst))
  have hh : ((u,v),(w,z)) ∈ closure (coreGraph (d := d) ×ˢ coreGraph) := by
    rw [closure_prod_eq]
    exact ⟨h₁,h₂⟩
  apply closure_minimal ?_ hc hh
  rintro ⟨_,_⟩ ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
  exact congrArg Complex.re (roundL_symmetric x y).symm

theorem graph_sub {u v w z : H} (h₁ : (u,v) ∈ G) (h₂ : (w,z) ∈ G) :
    (u-w,v-z) ∈ G := by
  rw [graph_closure_exact] at h₁ h₂ ⊢
  intro k
  change coeff (v-z) k = _ * coeff (u-w) k
  unfold coeff
  rw [inner_sub_right, inner_sub_right, mul_sub]
  exact congrArg₂ Sub.sub (h₁ k) (h₂ k)

/-- The actual massive round inverse maximizes the quadratic on its
closed graph, including all polynomial competitors. -/
theorem objective_le_resolvent (s : ℝ) (hs : 0 < s) (f : H) {z : H × H} (hz : z ∈ G) :
    objective s f z ≤ pairing f (massiveResolvent s hs f) := by
  rcases z with ⟨u,v⟩
  let w := massiveResolvent s hs f
  let zw := f - (s:ℂ) • w
  have hw : (w,zw) ∈ G := (massiveResolvent_iff s hs f w).mpr rfl
  have hn := nonnegative_energy s hs.le (graph_sub hw hz)
  have hh := graph_re_symm hw hz
  have hc : (inner ℂ w (v+(s:ℂ) • u)).re = pairing f u := by
    unfold pairing at hh ⊢
    change (inner ℂ w v).re = (inner ℂ (f-(s:ℂ) • w) u).re at hh
    rw [inner_sub_left,inner_smul_left,Complex.conj_ofReal] at hh
    rw [inner_add_right,inner_smul_right]
    simp only [Complex.add_re,Complex.sub_re] at hh ⊢
    linarith
  have hwf : zw+(s:ℂ) • w = f := sub_add_cancel _ _
  unfold energy at hn
  change 0 ≤ (inner ℂ (w-u) (zw-v+(s:ℂ) • (w-u))).re at hn
  rw [show zw - v + (s:ℂ) • (w-u) = f - (v + (s:ℂ) • u) by
    rw [← hwf]; module] at hn
  rw [inner_sub_left,inner_sub_right,inner_sub_right] at hn
  simp only [Complex.sub_re] at hn
  rw [hc] at hn
  unfold pairing at hn
  have hu := inner_re_symm (𝕜 := ℂ) u f
  have hww := inner_re_symm (𝕜 := ℂ) w f
  unfold objective energy pairing
  change _ ≤ (inner ℂ f w).re
  change (inner ℂ u f).re = (inner ℂ f u).re at hu
  change (inner ℂ w f).re = (inner ℂ f w).re at hww
  linarith

theorem resolvent_graph_objective (s : ℝ) (hs : 0 < s) (f : H) :
    objective s f (massiveResolvent s hs f,f-(s:ℂ) • massiveResolvent s hs f) =
      pairing f (massiveResolvent s hs f) := by
  unfold objective pairing energy
  simp only [sub_add_cancel]
  have h := inner_re_symm (𝕜 := ℂ) (massiveResolvent s hs f) f
  change (inner ℂ _ _).re = (inner ℂ _ _).re at h
  linarith

/-- A source and its reflected copy have the required opposite/equal
readings on each open hemisphere. Only the equator is discarded. -/
theorem fold_pairing_limit (a : Fin d) (f g : H)
    (hfg : ∀ᵐ x ∂ν, (smoothSign 0 (mark a x.val):ℂ) * f x = g x)
    (q : Pol ℂ d) :
    Tendsto (fun n => pairing f (core (folded a n q)).val) atTop
      (𝓝 (pairing g (core (X a*q)).val)) := by
  let φ := poly (X a*q)
  let Cn : ℕ → S → ℂ := fun n x => (signIter n (mark a x.val):ℂ) * (φ x * star (f x))
  have hi : Integrable (fun x : S => φ x * star (f x)) ν := by
    have h := L2.integrable_inner (𝕜 := ℂ) f (core (X a*q)).val
    apply h.congr
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) φ] with x hx
    change (core (X a*q)).val x = φ x at hx
    rw [RCLike.inner_apply,hx]
    rfl
  have hh : Continuous (fun x : S => mark a x.val) :=
    (mark a).continuous.comp continuous_subtype_val
  have hc : Tendsto (fun n => ∫ x, Cn n x ∂ν) atTop
      (𝓝 (∫ x : S, φ x * star (g x) ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖φ x * star (f x)‖)
    · intro n
      exact (Complex.continuous_ofReal.comp ((signIter_continuous n).comp hh)).aestronglyMeasurable.mul
        hi.aestronglyMeasurable
    · exact hi.norm
    · intro n
      exact Eventually.of_forall fun x => by
        unfold Cn
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_iter_bounds (mark_bound a x) n).1
    · filter_upwards [FieldTheory.Scalar.RoundFold.ae_mark_ne_zero (mark a) (mark_ne a),hfg] with x hx he
      have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (signIter_tendsto hx (mark_bound a x))).mul_const (φ x * star (f x))
      have hst : star (g x) = (smoothSign 0 (mark a x.val):ℂ) * star (f x) := by
        rw [← he,star_mul,Complex.star_def,Complex.conj_ofReal,mul_comm]
      rw [hst,← mul_assoc,mul_comm (φ x)]
      simpa only [Cn, Function.comp_apply, mul_assoc] using h
  have lhs (n : ℕ) : pairing f (core (folded a n q)).val = (∫ x, Cn n x ∂ν).re := by
    unfold pairing
    rw [L2.inner_def]
    apply congrArg Complex.re
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ)
      (poly (folded a n q))] with x hx
    change (core (folded a n q)).val x = poly (folded a n q) x at hx
    rw [RCLike.inner_apply,hx]
    simp [Cn, φ, poly_apply, folded,ev,polySign_eval,mark,mul_assoc]
  have rhs : pairing g (core (X a*q)).val = (∫ x : S, φ x * star (g x) ∂ν).re := by
    unfold pairing
    rw [L2.inner_def]
    apply congrArg Complex.re
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) φ] with x hx
    change (core (X a*q)).val x = φ x at hx
    rw [RCLike.inner_apply,hx]
    rfl
  simp only [lhs,rhs]
  exact Complex.continuous_re.continuousAt.tendsto.comp hc

local notation "flipP" => FieldTheory.Scalar.PolynomialFold.flip

/-- Fold every odd polynomial test and pass to the actual odd resolvent
by graph density. No change of the test class is required. -/
theorem parity_resolvent_comparison (s : ℝ) (hs : 0 < s) (a : Fin d) (f g : H)
    (hfg : ∀ᵐ x ∂ν, (smoothSign 0 (mark a x.val):ℂ) * f x = g x)
    (hg : pull a g = -g) :
    pairing g (massiveResolvent s hs g) ≤ pairing f (massiveResolvent s hs f) := by
  let T : H × H → H × H := fun z =>
    ((1/2:ℂ) • (z.1 - pull a z.1), (1/2:ℂ) • (z.2 - pull a z.2))
  have hT : Continuous T := ((continuous_fst.sub ((pull a).continuous.comp continuous_fst)).const_smul
    (1/2:ℂ)).prodMk ((continuous_snd.sub ((pull a).continuous.comp continuous_snd)).const_smul (1/2:ℂ))
  let w := massiveResolvent s hs g
  let z := g-(s:ℂ) • w
  have hw : pull a w = -w := by rw [pull_commutes_resolvent,hg,map_neg]
  have hz : pull a z = -z := by
    change pull a (g-(s:ℂ) • w) = -(g-(s:ℂ) • w)
    rw [map_sub,map_smul,hg,hw,smul_neg]; abel
  have Tfix : T (w,z) = (w,z) := by
    change ((1/2:ℂ) • (w-pull a w),(1/2:ℂ) • (z-pull a z)) = _
    rw [hw,hz]
    exact Prod.ext (by module) (by module)
  have hh : (w,z) ∈ G := (massiveResolvent_iff s hs g w).mpr rfl
  have hbound : ∀ r ∈ G, objective s g (T r) ≤ pairing f (massiveResolvent s hs f) := by
    apply closure_minimal (t := {r | objective s g (T r) ≤ pairing f (massiveResolvent s hs f)}) ?_
      (isClosed_le ((objective_continuous s g).comp hT) continuous_const)
    rintro _ ⟨u,rfl⟩
    obtain ⟨p,hp⟩ := u.property
    have he : u = core p := Subtype.ext hp.symm
    subst u
    obtain ⟨q,hq⟩ := odd_projection_factors a p
    have hr : T ((core p).val,(roundL (core p)).val) = ((core (X a*q)).val,
        (roundL (core (X a*q))).val) := by
      change ((1/2:ℂ) • ((core p).val - pull a (core p).val),
        (1/2:ℂ) • ((roundL (core p)).val - pull a (roundL (core p)).val)) = _
      rw [pull_core,pull_roundL_core]
      have he' : core (X a*q) = (1/2:ℂ) • (core p-core (flipP a p)) := by
        rw [← hq]
        exact ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict.map_smul _ _).trans
          (congrArg ((1/2:ℂ) • ·) ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict.map_sub _ _))
      rw [he',map_smul,map_sub]
      rfl
    change objective s g (T ((core p).val,(roundL (core p)).val)) ≤ _
    rw [hr]
    have hlim : Tendsto (fun n => objective s f ((core (folded a n q)).val,
      (roundL (core (folded a n q))).val)) atTop
        (𝓝 (objective s g ((core (X a*q)).val,(roundL (core (X a*q))).val))) := by
      simp only [objective,core_energy]
      exact ((fold_pairing_limit a f g hfg q).const_mul 2).sub (folded_round_energy_limit s a q)
    exact le_of_tendsto' hlim fun n => objective_le_resolvent s hs f
      (subset_closure ⟨core (folded a n q),rfl⟩)
  have hb := hbound (w,z) hh
  rw [Tfix,resolvent_graph_objective] at hb
  exact hb

theorem pull_twice (a : Fin d) (f : H) : pull a (pull a f) = f := by
  apply Lp.ext
  have hP := (sphereAction_measurePreserving (mirror a)).quasiMeasurePreserving
  filter_upwards [pull_ae a (pull a f),hP.ae (pull_ae a f)] with x h₁ h₂
  have he : sphereAction (mirror a) (sphereAction (mirror a) x) = x :=
    Subtype.ext (mirrorLin_sq a x.val)
  rw [h₁,Function.comp_apply,h₂,Function.comp_apply,he]

theorem pairing_pull (a : Fin d) (f g : H) :
    pairing (pull a f) (pull a g) = pairing f g := by
  let T : H →ₗᵢ[ℂ] H :=
    { (pull a).toLinearMap with
      norm_map' := fun u => Lp.norm_compMeasurePreserving u
        (sphereAction_measurePreserving (mirror a)) }
  exact congrArg Complex.re (T.inner_map_map f g)

private theorem marked_mirror (a : Fin d) (x : S) :
    mark a (sphereAction (mirror a) x).val = -mark a x.val := by
  change (EuclideanSpace.equiv (Fin d) ℝ) (mirrorLin a x.val) a =
    -(EuclideanSpace.equiv (Fin d) ℝ) x.val a
  rw [mirrorLin_coord]
  simp [rawFlip]

private theorem sign_zero_pos {t : ℝ} (ht : 0 < t) : smoothSign 0 t = 1 := by
  simp [smoothSign,Real.sqrt_sq_eq_abs,abs_of_pos ht,ht.ne']

private theorem sign_zero_neg {t : ℝ} (ht : t < 0) : smoothSign 0 t = -1 := by
  simp [smoothSign,Real.sqrt_sq_eq_abs,abs_of_neg ht,ht.ne]

/-- Every complex L² source supported in the marked open hemisphere
has nonnegative reflection reading for the actual massive resolvent. -/
theorem reflection_positive (s : ℝ) (hs : 0 < s) (a : Fin d) (u : H)
    (hu : ∀ᵐ x ∂ν, mark a x.val ≤ 0 → u x = 0) :
    0 ≤ pairing (pull a u) (massiveResolvent s hs u) := by
  let f := u+pull a u
  let g := u-pull a u
  have hg : pull a g = -g := by
    change pull a (u-pull a u) = -(u-pull a u)
    rw [map_sub,pull_twice,neg_sub]
  have hfg : ∀ᵐ x ∂ν, (smoothSign 0 (mark a x.val):ℂ) * f x = g x := by
    have hP := (sphereAction_measurePreserving (mirror a)).quasiMeasurePreserving
    filter_upwards [hu,hP.ae hu,pull_ae a u,Lp.coeFn_add u (pull a u),Lp.coeFn_sub u (pull a u),
      FieldTheory.Scalar.RoundFold.ae_mark_ne_zero (mark a) (mark_ne a)] with x h₁ h₂ h₃ h₄ h₅ hn
    change (smoothSign 0 (mark a x.val):ℂ) * (u+pull a u) x = (u-pull a u) x
    rw [h₄,h₅]
    simp only [Pi.add_apply,Pi.sub_apply]
    rcases lt_or_gt_of_ne hn with h | h
    · rw [sign_zero_neg h,h₁ h.le]
      simp
    · have hr : (pull a u) x = 0 := by
        rw [h₃,Function.comp_apply]
        exact h₂ (by rw [marked_mirror]; linarith)
      rw [sign_zero_pos h,hr]
      simp
  have hb := parity_resolvent_comparison s hs a f g hfg hg
  let v := massiveResolvent s hs u
  have hp : massiveResolvent s hs (pull a u) = pull a v :=
    (pull_commutes_resolvent s hs a u).symm
  change pairing (u-pull a u) (massiveResolvent s hs (u-pull a u)) ≤
    pairing (u+pull a u) (massiveResolvent s hs (u+pull a u)) at hb
  rw [map_sub,map_add,hp] at hb
  change pairing (u-pull a u) (v-pull a v) ≤ pairing (u+pull a u) (v+pull a v) at hb
  have he₁ := pairing_pull a u v
  have he₂ : pairing u (pull a v) = pairing (pull a u) v := by
    rw [← pairing_pull a u (pull a v),pull_twice]
  unfold pairing at hb he₁ he₂ ⊢
  change 0 ≤ (inner ℂ (pull a u) v).re
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    Complex.sub_re,Complex.add_re] at hb
  linarith

end
end FieldTheory.Scalar.RoundPositivity
end

section
/-! Euler's identity identifies the actual spectral layer, without
constructing or enumerating the full harmonic decomposition. -/
namespace FieldTheory.Scalar.RoundEigenvalues

open MvPolynomial MeasureTheory FieldTheory.Scalar.RotationEnergy FieldTheory.Scalar.RotationMetric
open FieldTheory.Scalar.PolynomialSpectrum FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.FoldEnergy
open FieldTheory.Vacuum.PolynomialDensity FieldTheory.Vacuum.PolynomialSymmetry FieldTheory.Vacuum.WeylBasis
open scoped BigOperators

noncomputable section
variable {d : ℕ}
local notation "P" => Pol ℂ d
local notation "A" => EuclideanSpace ℝ (Fin d)
local notation "ν" => roundMeasure (E := A)
local notation "F" => roundCore ν
local notation "C" => MvPolynomial.C
local notation "W" => roundCorePiece ν

def lambda (d n : ℕ) : ℝ := (n:ℝ) * ((n:ℝ) + d - 2)

def flatTrace (p : P) : P := ∑ i, pderiv i (pderiv i p)

def radiusSq : P := ∑ i, (X i : P)^2

theorem core_radiusSq_mul (p : P) : core (radiusSq * p) = core p := by
  have h : poly (radiusSq (d := d)) = 1 := by
    ext x
    simp only [poly_apply, radiusSq,FieldTheory.Scalar.FoldCasimir.ev,map_sum,map_pow,eval_X]
    change (∑ i, (((EuclideanSpace.equiv (Fin d) ℝ) x.val i : ℝ):ℂ)^2) = (1:ℂ)
    have hx := mem_sphere_zero_iff_norm.mp x.property
    have hn : ∑ i, ((EuclideanSpace.equiv (Fin d) ℝ) x.val i)^2 = 1 := by
      have hn := EuclideanSpace.real_norm_sq_eq x.val
      rw [hx,one_pow] at hn
      exact hn.symm
    exact_mod_cast hn
  apply Subtype.ext
  change ContinuousMap.toLp 2 ν ℂ (poly (radiusSq * p)) = _
  rw [show poly (radiusSq * p) = poly (radiusSq (d := d)) * poly p from map_mul
    (FieldTheory.Vacuum.PolynomialDensity.eval (roundCoord ℂ d 1)) _ _, h,one_mul]
  rfl

private theorem core_sub (p q : P) : core (p-q) = core p-core q :=
  ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict).map_sub p q

private theorem core_neg (p : P) : core (-p) = -core p :=
  ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict).map_neg p

private theorem core_smul (c : ℂ) (p : P) : core (c • p) = c • core p :=
  ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict).map_smul c p

theorem homogeneous_law {n : ℕ} {p : P} (hp : p.IsHomogeneous n) :
    roundL (core p) = (lambda d n : ℂ) • core p - core (flatTrace p) := by
  have hr : radial p = (n : ℂ) • p := by
    rw [radial_apply,hp.sum_X_mul_pderiv]
    exact (Nat.cast_smul_eq_nsmul ℂ n p).symm
  change roundL ((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict p) = _
  rw [roundL_is_polarTrace]
  change core (-(polarTrace p)) = _
  unfold polarTrace
  change core (-(radiusSq * flatTrace p - radial (radial p) -
    ((Fintype.card (Fin d) : P)-2)*radial p)) = _
  rw [show radial (radial p) = (n:ℂ) • radial p by
    conv_lhs => rw [hr]
    exact (radial (I := Fin d)).map_smul _ _]
  rw [hr]
  simp only [core_neg,core_sub,core_radiusSq_mul]
  have he : ((Fintype.card (Fin d) : P)-2)*((n:ℂ) • p) =
      ((d:ℂ)-2) • ((n:ℂ) • p) := by
    simp [Algebra.smul_def]
    rw [show C (2:ℂ) = (2:P) from map_ofNat C 2]
    simp
  rw [he]
  change -(core (flatTrace p) - core ((n:ℂ) • (n:ℂ) • p) -
    core (((d:ℂ)-2) • (n:ℂ) • p)) = _
  simp only [core_smul]
  unfold lambda
  push_cast
  module

theorem core_mem_of_totalDegree (p : P) (N : ℕ) (hp : p.totalDegree ≤ N) :
    core p ∈ W N := by
  exact ⟨p,(MvPolynomial.mem_restrictTotalDegree (Fin d) N p).mpr hp,rfl⟩

theorem flatTrace_lower {n : ℕ} {p : P} (hp : p.IsHomogeneous n) :
    (flatTrace p).totalDegree ≤ n-2 := by
  have hh : (flatTrace p).IsHomogeneous (n-2) := by
    have he : n - 1 - 1 = n - 2 := by omega
    rw [← he]
    apply (homogeneousSubmodule (Fin d) ℂ (n-1-1)).sum_mem
    intro i _
    exact ((hp.pderiv (i := i)).pderiv (i := i))
  by_cases hz : flatTrace p = 0
  · simp [hz]
  · exact (hh.totalDegree hz).le

/-- On the degree quotient the operator is scalar; coefficients at degree
at most n do not need to be solved to infer the degree-(n+1) eigenvalue. -/
theorem top_degree (n : ℕ) (u : F) (hu : u ∈ W (n+1)) :
    roundL u - (lambda d (n+1):ℂ) • u ∈ W n := by
  obtain ⟨p,hp,hpu⟩ := hu
  have he : u = core p := Subtype.ext hpu.symm
  subst u
  have hd : p.totalDegree ≤ n+1 := (mem_restrictTotalDegree (Fin d) (n+1) p).mp hp
  let B : F →ₗ[ℂ] F := roundL - (lambda d (n+1):ℂ) • LinearMap.id
  change B (core p) ∈ W n
  rw [← sum_homogeneousComponent (φ := p)]
  change B (((evalL2 ν (roundCoord ℂ d 1)).rangeRestrict)
    (∑ i ∈ Finset.range (p.totalDegree+1), homogeneousComponent i p)) ∈ W n
  rw [map_sum,map_sum]
  apply Submodule.sum_mem
  intro i hi
  change B (core (homogeneousComponent i p)) ∈ W n
  let q := homogeneousComponent i p
  have hq : q.IsHomogeneous i := homogeneousComponent_isHomogeneous i p
  have hqd : q.totalDegree ≤ i := by
    by_cases hz : q = 0
    · simp [hz]
    · exact (hq.totalDegree hz).le
  have hil : i ≤ n+1 := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hd
  rcases lt_or_eq_of_le hil with h | rfl
  · have hmem : core q ∈ W n := core_mem_of_totalDegree q n (hqd.trans (Nat.le_of_lt_succ h))
    exact Submodule.sub_mem _ (roundL_preserves n _ hmem) (Submodule.smul_mem _ _ hmem)
  · change roundL (core q) - (lambda d (n+1):ℂ) • core q ∈ W n
    rw [homogeneous_law hq,sub_sub_cancel_left]
    exact Submodule.neg_mem _ (core_mem_of_totalDegree _ n ((flatTrace_lower hq).trans (by omega)))

theorem layer_eigen (n : ℕ) (u : F) (hu : u ∈ layer W n) :
    roundL u = (lambda d n : ℂ) • u := by
  cases n with
  | zero =>
    obtain ⟨p,hp,hpu⟩ := hu
    have he : u = core p := Subtype.ext hpu.symm
    subst u
    have hd : p.totalDegree = 0 := Nat.eq_zero_of_le_zero ((mem_restrictTotalDegree (Fin d) 0 p).mp hp)
    rw [totalDegree_eq_zero_iff_eq_C.mp hd]
    have h : (C (p.coeff 0) : P).IsHomogeneous 0 := isHomogeneous_C ..
    rw [homogeneous_law h]
    simp [flatTrace,core]
  | succ n =>
    have hn := top_degree n u hu.1
    have ho : roundL u - (lambda d (n+1) : ℂ) • u ∈ (W n)ᗮ :=
      Submodule.sub_mem _ (layer_preserves W roundL roundL_symmetric roundL_preserves (n+1) u hu).2
        (Submodule.smul_mem _ _ hu.2)
    have hh := (W n).mem_orthogonal _ |>.mp ho _ hn
    have hz := inner_self_eq_zero.mp hh
    exact sub_eq_zero.mp hz

/-- The completed basis found by orthogonal polynomial layers has the
exact classical eigenvalue for every mode, including zero modes. -/
theorem eigenvalue_exact (k : Mode d) : eigenvalue k = lambda d k.1 := by
  have hu : coreMode k ∈ layer W k.1 :=
    (layerBasis W roundL roundL_symmetric roundL_preserves k.1 k.2).property
  have h := (coreMode_eigen k).symm.trans (layer_eigen k.1 _ hu)
  have hh := congrArg (inner ℂ (coreMode k)) h
  rw [inner_smul_right (𝕜 := ℂ) (E := F),inner_smul_right (𝕜 := ℂ) (E := F),inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E := F),
    (orthonormal_coreMode (d := d)).norm_eq_one k] at hh
  simp only [RCLike.ofReal_one,one_pow,mul_one] at hh
  exact Complex.ofReal_injective hh

end
end FieldTheory.Scalar.RoundEigenvalues
end

section
/-! For dimensions at least two, each formal degree is realized by a
nonzero concrete mode. This complements the exhaustion by polynomial layers. -/
namespace FieldTheory.Scalar.RoundSpectrum

open MeasureTheory FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundEigenvalues
open FieldTheory.Scalar.RotationEnergy FieldTheory.Scalar.PolynomialSpectrum FieldTheory.Vacuum.PolynomialSymmetry
open scoped lp
noncomputable section
variable {d : ℕ}
local notation "ν" => roundMeasure (E := EuclideanSpace ℝ (Fin d))
local notation "H" => Lp ℂ 2 ν

theorem realized (hd : 2 ≤ d) (n : ℕ) : ∃ k : Mode d, eigenvalue k = lambda d n := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have hij : i ≠ j := by intro he; have := congrArg Fin.val he; simp [i,j] at this
  let u := roundMode ν i j n
  have huv : (u.val : H) ≠ 0 := by
    intro h
    exact roundMode_ne_zero ν i j n (Subtype.ext h)
  have hL : roundL u = (lambda d n:ℂ) • u := by
    unfold roundL
    rw [LinearMap.smul_apply,show orderedCasimir ν u =
      (-2*(n:ℂ)*((n:ℂ)+(d:ℂ)-2)) • u from roundMode_eigen ν hij n,
      smul_smul]
    unfold lambda
    push_cast
    ring_nf
  have hw : ∃ k : Mode d, coeff u.val k ≠ 0 := by
    by_contra! hz
    apply huv
    apply (completedBasis d).repr.injective
    apply lp.ext
    funext k
    simp only [HilbertBasis.repr_apply_apply,completedBasis_apply]
    rw [inner_zero_right]
    exact hz k
  obtain ⟨k,hk⟩ := hw
  have he := core_coeff u k
  rw [hL] at he
  change inner ℂ (fullMode k) ((lambda d n:ℂ) • u.val) = _ at he
  rw [inner_smul_right] at he
  exact ⟨k, (Complex.ofReal_injective ((mul_right_cancel₀ hk) he)).symm⟩

end
end FieldTheory.Scalar.RoundSpectrum
end
