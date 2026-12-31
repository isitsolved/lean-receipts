import Physics.Frame.Planes
import Physics.Scalar.Action
import Physics.Scalar.Smooth

section
/-! A polynomial in the smooth round precision closes to the diagonal with
the same polynomial symbol. Partial sums approximate both coordinates. -/
namespace FieldTheory.Scalar.PolynomialGraph

open MeasureTheory Filter FieldTheory.Vacuum.PolynomialSymmetry FieldTheory.Vacuum.PolynomialDensity
open FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundCollar
open FieldTheory.Scalar.RotationEnergy
open scoped lp Topology
noncomputable section
variable {d : ℕ}
local notation "ν" => roundMeasure (E := EuclideanSpace ℝ (Fin d))
local notation "F" => roundCore ν
local notation "H" => Lp ℂ 2 ν

def diagGraph (w : Mode d → ℝ) : Set (H × H) :=
  { z | ∀ k, coeff z.2 k = (w k:ℂ) * coeff z.1 k }

theorem diag_closed (w : Mode d → ℝ) : IsClosed (diagGraph w) := by
  have hs : diagGraph w =
      ⋂ k : Mode d, {z : H × H | coeff z.2 k = (w k:ℂ) * coeff z.1 k} := by
    ext z
    simp [diagGraph]
  rw [hs]
  exact isClosed_iInter fun _ =>
    isClosed_eq (continuous_const.inner continuous_snd)
      (continuous_const.mul (continuous_const.inner continuous_fst))

def finitePolynomial {n : ℕ} (c : Fin n → ℝ) : F →ₗ[ℂ] F :=
  ∑ j : Fin n, (c j:ℂ) • roundL^j.val

def symbol {n : ℕ} (c : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin n, c j * x^j.val

private theorem power_coeff (j : ℕ) (u : F) (k : Mode d) :
    coeff (((roundL^j) u).val) k = (eigenvalue k:ℂ)^j * coeff u.val k := by
  induction j generalizing u with
  | zero => simp
  | succ j h => rw [pow_succ, Module.End.mul_apply, h, core_coeff, pow_succ, mul_assoc]

private theorem power_mode (j : ℕ) (k : Mode d) :
    (roundL^j) (coreMode k) = (eigenvalue k:ℂ)^j • coreMode k := by
  induction j with
  | zero => simp
  | succ j h => rw [pow_succ, Module.End.mul_apply, coreMode_eigen, map_smul, h, smul_smul, pow_succ, mul_comm]

theorem polynomial_coeff {n : ℕ} (c : Fin n → ℝ) (u : F) (k : Mode d) :
    coeff (finitePolynomial c u).val k = (symbol c (eigenvalue k):ℂ) * coeff u.val k := by
  let l : H →ₗ[ℂ] ℂ := innerₛₗ ℂ (fullMode k)
  change l ((roundCore ν).subtype (finitePolynomial c u)) = _
  simp only [finitePolynomial, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    smul_eq_mul, symbol, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (c i:ℂ) * coeff (((roundL^i.val) u).val) k = _
  rw [power_coeff, mul_assoc]

theorem polynomial_mode {n : ℕ} (c : Fin n → ℝ) (k : Mode d) :
    finitePolynomial c (coreMode k) = (symbol c (eigenvalue k):ℂ) • coreMode k := by
  simp only [finitePolynomial, LinearMap.sum_apply, LinearMap.smul_apply, power_mode,
    smul_smul, symbol, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Finset.sum_smul]

def polynomialCoreGraph {n : ℕ} (c : Fin n → ℝ) : Set (H × H) :=
  Set.range (fun u : F => (u.val,(finitePolynomial c u).val))

theorem closure_polynomialCoreGraph {n : ℕ} (c : Fin n → ℝ) :
    closure (polynomialCoreGraph (d:=d) c) = diagGraph (fun k => symbol c (eigenvalue k)) := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (diag_closed _)
    rintro _ ⟨u,rfl⟩ k
    exact polynomial_coeff c u k
  · rintro ⟨u,v⟩ h
    have ht (T : Finset (Mode d)) :
        (finitePolynomial c (truncate u T)).val =
          ∑ k ∈ T, (completedBasis d).repr v k • completedBasis d k := by
      simp only [truncate, map_sum, map_smul, polynomial_mode,
        HilbertBasis.repr_apply_apply, completedBasis_apply]
      change ((roundCore ν).subtype (∑ k ∈ T,
        coeff u k • (symbol c (eigenvalue k):ℂ) • coreMode k)) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [map_smul, smul_smul]
      rw [mul_comm, ← h k]
      rfl
    have hu : Tendsto (fun T => (truncate u T).val) atTop (𝓝 u) := by
      simpa only [trunc_inclusion] using (show Tendsto (fun T : Finset (Mode d) =>
        ∑ k ∈ T, (completedBasis d).repr u k • completedBasis d k) atTop (𝓝 u)
        from (completedBasis d).hasSum_repr u)
    have hv : Tendsto (fun T => (finitePolynomial c (truncate u T)).val) atTop (𝓝 v) := by
      simpa only [ht] using (show Tendsto (fun T : Finset (Mode d) =>
        ∑ k ∈ T, (completedBasis d).repr v k • completedBasis d k) atTop (𝓝 v)
        from (completedBasis d).hasSum_repr v)
    exact mem_closure_of_tendsto (hu.prodMk_nhds hv)
      (Eventually.of_forall fun T => ⟨truncate u T,rfl⟩)

theorem polynomial_inverse {n : ℕ} (c : Fin n → ℝ)
    (hnz : ∀ k : Mode d, symbol c (eigenvalue k) ≠ 0)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ k : Mode d, ‖(symbol c (eigenvalue k))⁻¹‖ ≤ M)
    (f u : H) :
    (u,f) ∈ closure (polynomialCoreGraph c) ↔
      u = multiplier (fun x => (symbol c x)⁻¹) M hM hb f := by
  rw [closure_polynomialCoreGraph]
  constructor
  · intro h
    apply (completedBasis d).repr.injective
    apply lp.ext
    funext k
    simp only [HilbertBasis.repr_apply_apply,completedBasis_apply]
    change coeff u k = coeff (multiplier _ _ _ _ f) k
    rw [multiplier_coeff, show coeff f k = _ from h k, ← mul_assoc]
    rw [Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hnz k)), one_mul]
  · intro h
    subst u
    intro k
    change coeff f k = _ * coeff (multiplier _ _ _ _ f) k
    rw [multiplier_coeff, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hnz k)), one_mul]

end
end FieldTheory.Scalar.PolynomialGraph
end

section
/-! The actual smooth round powers have the same graph closure as the
measured polynomial core. A bounded inverse is therefore not an extra premise. -/
namespace FieldTheory.Scalar.SmoothPolynomialGraph

open MeasureTheory Filter FieldTheory.Vacuum.PolynomialSymmetry FieldTheory.Vacuum.PolynomialDensity
open FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundSmoothFlow
open FieldTheory.Scalar.PolynomialGraph FieldTheory.Scalar.RotationEnergy FieldTheory.Scalar.FoldEnergy
open scoped lp Topology ContDiff
noncomputable section
variable {d : ℕ}
local notation "A" => EuclideanSpace ℝ (Fin d)
local notation "ν" => roundMeasure (E := A)
local notation "H" => Lp ℂ 2 ν

def iter (f : A → ℂ) : ℕ → A → ℂ
  | 0 => f
  | j+1 => smoothL (iter f j)

theorem iter_smooth (f : A → ℂ) (hf : ContDiff ℝ ∞ f) (j : ℕ) : ContDiff ℝ ∞ (iter f j) := by
  induction j with
  | zero => exact hf
  | succ j hj => exact smoothL_smooth hj

def iterLp (f : A → ℂ) (hf : ContDiff ℝ ∞ f) (j : ℕ) : H :=
  ContinuousMap.toLp 2 ν ℂ (restrictSmooth (iter f j) (iter_smooth f hf j))

theorem iterLp_coeff (f : A → ℂ) (hf : ContDiff ℝ ∞ f) (j : ℕ) (k : Mode d) :
    coeff (iterLp f hf j) k = (eigenvalue k:ℂ)^j * coeff (iterLp f hf 0) k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (iterLp f hf j, iterLp f hf (j+1)) ∈ closure coreGraph :=
      smooth_graph (iter_smooth f hf j)
    rw [graph_closure_exact] at h
    have hk := h k
    change coeff (iterLp f hf (j+1)) k = _ at hk
    rw [hk,ih,pow_succ',mul_assoc]

def smoothGraph {n : ℕ} (c : Fin n → ℝ) : Set (H × H) :=
  {q | ∃ (f : A → ℂ) (hf : ContDiff ℝ ∞ f),
    q = (iterLp f hf 0, ∑ j : Fin n, (c j:ℂ) • iterLp f hf j.val) }

theorem smooth_in_diag {n : ℕ} (c : Fin n → ℝ) :
    smoothGraph (d := d) c ⊆ diagGraph (fun k => symbol c (eigenvalue k)) := by
  rintro _ ⟨f,hf,rfl⟩ k
  let l : H →ₗ[ℂ] ℂ := innerₛₗ ℂ (fullMode k)
  change l (∑ j : Fin n, (c j:ℂ) • iterLp f hf j.val) =
    (symbol c (eigenvalue k):ℂ) * coeff (iterLp f hf 0) k
  simp only [map_sum, map_smul, smul_eq_mul, symbol, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  change (c j:ℂ) * coeff (iterLp f hf j.val) k = _
  rw [iterLp_coeff,mul_assoc]

theorem smooth_graph_sandwich {n : ℕ} (c : Fin n → ℝ)
    (coreS : polynomialCoreGraph (d := d) c ⊆ smoothGraph c) :
    closure (smoothGraph (d := d) c) = diagGraph (fun k => symbol c (eigenvalue k)) := by
  apply Set.Subset.antisymm
  · exact closure_minimal (smooth_in_diag c) (diag_closed _)
  · rw [← closure_polynomialCoreGraph]
    exact closure_mono coreS

/-- Successive powers match the polynomial core because the measured
graph is functional. No explicit ambient representative of later powers
is needed. -/
theorem polynomial_iter (p : Pol ℂ d) (j : ℕ) :
    iterLp (ambientPoly p) (ambientPoly_smooth p) j = ((roundL^j) (core p)).val := by
  induction j with
  | zero =>
    have hc : restrictSmooth (ambientPoly p) (ambientPoly_smooth p) = FieldTheory.Scalar.FoldEnergy.poly p := by
      ext x
      exact ambientPoly_round p x
    change ContinuousMap.toLp 2 ν ℂ (restrictSmooth (ambientPoly p) (ambientPoly_smooth p)) =
      ((roundL^0) (core p)).val
    rw [hc, pow_zero]
    rfl
  | succ j ih =>
    have h₁ : (iterLp (ambientPoly p) (ambientPoly_smooth p) j,
        iterLp (ambientPoly p) (ambientPoly_smooth p) (j+1)) ∈ closure coreGraph :=
      smooth_graph (iter_smooth (ambientPoly p) (ambientPoly_smooth p) j)
    rw [ih, graph_closure_exact] at h₁
    have h₂ : (((roundL^j) (core p)).val, (roundL ((roundL^j) (core p))).val) ∈ spectralGraph :=
      coreGraph_sub_spectral ⟨(roundL^j) (core p),rfl⟩
    simpa only [pow_succ', Module.End.mul_apply] using spectralGraph_functional h₁ h₂

theorem core_is_smooth {n : ℕ} (c : Fin n → ℝ) :
    polynomialCoreGraph (d:=d) c ⊆ smoothGraph c := by
  rintro _ ⟨u,rfl⟩
  obtain ⟨p, hp⟩ := u.property
  have h : u = core p := Subtype.ext hp.symm
  subst u
  refine ⟨ambientPoly p,ambientPoly_smooth p, ?_⟩
  apply Prod.ext
  · rw [polynomial_iter, pow_zero]; rfl
  · simp only [finitePolynomial, LinearMap.sum_apply, LinearMap.smul_apply, polynomial_iter]
    exact map_sum (roundCore ν).subtype _ _

theorem closure_smoothGraph {n : ℕ} (c : Fin n → ℝ) :
    closure (smoothGraph (d:=d) c) = diagGraph (fun k => symbol c (eigenvalue k)) :=
  smooth_graph_sandwich c (core_is_smooth c)

def asPolynomial {n : ℕ} (c : Fin n → ℝ) : Polynomial ℝ :=
  ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ j.val

theorem asPolynomial_eval {n : ℕ} (c : Fin n → ℝ) (x : ℝ) :
    (asPolynomial c).eval x = symbol c x := by
  simp [asPolynomial, symbol, Polynomial.eval_finsetSum]

theorem smooth_inverse {n : ℕ} (c : Fin n → ℝ)
    (hnz : ∀ k : Mode d, symbol c (eigenvalue k) ≠ 0)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ k : Mode d, ‖(symbol c (eigenvalue k))⁻¹‖ ≤ M)
    (f u : H) :
    (u,f) ∈ closure (smoothGraph c) ↔
      u = FieldTheory.Scalar.RoundCollar.multiplier (fun x => (symbol c x)⁻¹) M hM hb f := by
  rw [closure_smoothGraph, ← closure_polynomialCoreGraph]
  exact polynomial_inverse c hnz M hM hb f u

end
end FieldTheory.Scalar.SmoothPolynomialGraph
end

section
/-! The reflected massive family, read directly on the actual closed
smooth polynomial graph. -/
namespace FieldTheory.Scalar.SmoothSelection

open MeasureTheory Filter
open FieldTheory.Vacuum.PolynomialSymmetry
open FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundEigenvalues FieldTheory.Scalar.RoundClosed
open FieldTheory.Scalar.RoundParity FieldTheory.Scalar.RoundPositivity
open FieldTheory.Scalar.RoundCollar FieldTheory.Scalar.RoundCollarWitness FieldTheory.Scalar.RoundDetermination
open FieldTheory.Scalar.PolynomialGraph FieldTheory.Scalar.SmoothPolynomialGraph
open scoped lp Topology
noncomputable section
variable {d : ℕ}
local notation "ν" => roundMeasure (E := EuclideanSpace ℝ (Fin d))
local notation "H" => Lp ℂ 2 ν

def accepts (a : Fin d) (C : H →L[ℂ] H) : Prop :=
  (∀ u, supported a u → 0 ≤ pairing (pull a u) (C u)) ∧
    ∃ u, supported a u ∧ pairing (pull a u) (C u) ≠ 0

private theorem degree_iff {n : ℕ} (c : Fin n → ℝ) (hd : 2 ≤ d)
    (hpos : ∀ k : ℕ, 0 < symbol c (lambda d k)) :
    (asPolynomial c).natDegree = 1 ↔
      ∃ a s : ℝ, 0 < a ∧ 0 < s ∧ ∀ x : ℝ, symbol c x = a*(x+s) := by
  let P := asPolynomial c
  have hspec : lambda d = roundSpectrum 1 (d-2) := by
    funext n
    unfold lambda roundSpectrum
    rw [Nat.cast_sub hd]
    ring
  have hlim : Tendsto (lambda d) atTop atTop := by
    rw [hspec]
    exact (roundSpectrum_facts 1 (d-2) (by norm_num)).2.2
  have hu (x : ℝ) : ∃ n, x < lambda d n :=
    (hlim.eventually (eventually_gt_atTop x)).exists
  constructor
  · intro h
    obtain ⟨ha,hs,he⟩ := affine_coefficients_pos P (lambda d) (by simp [lambda]) hu
      (by simpa only [P,asPolynomial_eval] using hpos) h
    exact ⟨P.coeff 1,P.coeff 0/P.coeff 1,ha,hs,
      fun x => (asPolynomial_eval c x).symm.trans (he x)⟩
  · rintro ⟨a,s,ha,_,h⟩
    have hP : asPolynomial c = Polynomial.C a * (Polynomial.X + Polynomial.C s) := by
      apply Polynomial.funext
      intro x
      simpa only [asPolynomial_eval, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C] using h x
    rw [hP,Polynomial.natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr ha.ne'),
      Polynomial.natDegree_X_add_C]

/-- The closed smooth graph has an inverse. It passes the exact reflected
test precisely in the massive affine case, and then the inverse is the
normalized massive resolvent, not just a formal equality of symbols. -/
theorem smooth_closed_selection {n : ℕ} (c : Fin n → ℝ) (hd : 2 ≤ d) (a : Fin d)
    (hpos : ∀ k : ℕ, 0 < symbol c (lambda d k)) :
    ∃ C : H →L[ℂ] H,
      (∀ f u, (u,f) ∈ closure (smoothGraph c) ↔ u = C f) ∧
      (accepts a C ↔
        ∃ b s : ℝ, 0 < b ∧ 0 < s ∧ ∀ x : ℝ, symbol c x = b*(x+s)) ∧
      (∀ b s (hs : 0 < s), (∀ x : ℝ, symbol c x = b*(x+s)) →
        ∀ f, C f = ((b⁻¹:ℝ):ℂ) • massiveResolvent s hs f) := by
  let P := asPolynomial c
  have hp : ∀ k, 0 < P.eval (lambda d k) := by simpa only [P,asPolynomial_eval] using hpos
  obtain ⟨K,hK,hb,_,_,_,_,_⟩ := concrete_collar_test P hd hp a
  let C := multiplier (fun x => (P.eval x)⁻¹) K hK hb
  refine ⟨C,?_,?_,?_⟩
  · intro f u
    have hnz (k : Mode d) : symbol c (eigenvalue k) ≠ 0 := by
      rw [eigenvalue_exact]
      exact (hpos _).ne'
    simpa only [C,P,asPolynomial_eval] using
      smooth_inverse c hnz K hK (by simpa only [P,asPolynomial_eval] using hb) f u
  · exact (reflected_polynomial_iff P hd hp a K hK hb).trans (degree_iff c hd hpos)
  · intro b s hs h f
    exact affine_resolvent _ K hK hb b s hs (fun k => by
      change ((asPolynomial c).eval (eigenvalue k))⁻¹ = _
      rw [asPolynomial_eval,h]) f

end
end FieldTheory.Scalar.SmoothSelection
end

section
namespace Observables
universe u v w z

def compatible
    {A : Type u} {B : Type v} {C : Type w} {D : Type z}
    (r : A → Prop) (s : A → B → Prop)
    (g : A → B → C → Prop) (q : A → B → C → D → Prop) :
    Set (A × B × C × D) :=
  { x | let (a, b, c, d) := x
        r a ∧ s a b ∧ g a b c ∧ q a b c d }

theorem exactCascade
    {A : Type u} {B : Type v} {C : Type w} {D : Type z}
    {r r' : A → Prop} {s s' : A → B → Prop}
    {g g' : A → B → C → Prop} {q q' : A → B → C → D → Prop}
    (hr : ∀ a, r a ↔ r' a)
    (hs : ∀ a b, r' a → (s a b ↔ s' a b))
    (hg : ∀ a b c, r' a → s' a b → (g a b c ↔ g' a b c))
    (hq : ∀ a b c d, r' a → s' a b → g' a b c → (q a b c d ↔ q' a b c d)) :
    compatible r s g q = compatible r' s' g' q' := by
  ext ⟨a, b, c, d⟩
  change (r a ∧ s a b ∧ g a b c ∧ q a b c d) ↔
    (r' a ∧ s' a b ∧ g' a b c ∧ q' a b c d)
  constructor
  · rintro ⟨ra, sb, gc, qd⟩
    have ra' := (hr a).mp ra
    have sb' := (hs a b ra').mp sb
    have gc' := (hg a b c ra' sb').mp gc
    exact ⟨ra', sb', gc', (hq a b c d ra' sb' gc').mp qd⟩
  · rintro ⟨ra, sb, gc, qd⟩
    exact ⟨(hr a).mpr ra, (hs a b ra).mpr sb,
      (hg a b c ra sb).mpr gc, (hq a b c d ra sb gc).mpr qd⟩

open FieldTheory.Scalar.ReflectedCasimir FieldTheory.Scalar.ReflectedAdjoint
  FieldTheory.Scalar.ReflectedLieAction FieldTheory.Scalar.NorthDensity FieldTheory.Scalar.RoundParity
  FieldTheory.RealForm in
/-- The very chart exhibiting the signed real form also preserves its bracket.
The axis labels and the scalar parameter are the same on both sides. -/
theorem sameMarkedBracket (a : Fin 5) (s : ℝ) (hs : 0 < s) (Z : Alg 5) :
    (∀ f g : Test a, B s hs (action Z.val f) g = -B s hs f (action Z.val g)) ↔
    ∃! A : Matrix (Fin 5) (Fin 5) ℝ,
      Z.val = wickMatrix (fun i => decide (i = a)) A ∧
      (∀ i j, sign (decide (i = a)) * A i j + sign (decide (j = a)) * A j i = 0) ∧
      (∀ N : Matrix (Fin 5) (Fin 5) ℝ,
        wickMatrix (fun i => decide (i = a)) (A * N - N * A) =
        wickMatrix (fun i => decide (i = a)) A * wickMatrix (fun i => decide (i = a)) N -
        wickMatrix (fun i => decide (i = a)) N * wickMatrix (fun i => decide (i = a)) A) := by
  rw [FieldTheory.Scalar.ReflectedFixedPoints.skew_iff_signed a s hs Z]
  apply existsUnique_congr
  intro A
  constructor
  · rintro ⟨entries, skew⟩
    exact ⟨funext fun i => funext fun j => entries i j, skew,
      fun N => wick_matrix_bracket (fun i => decide (i = a)) A N⟩
  · rintro ⟨entries, skew, _⟩
    exact ⟨fun i j => congrFun (congrFun entries i) j, skew⟩

section ScalarFibre

open MeasureTheory
open FieldTheory.Vacuum.PolynomialSymmetry
open FieldTheory.Scalar.RoundEigenvalues FieldTheory.Scalar.RoundClosed
  FieldTheory.Scalar.PolynomialGraph FieldTheory.Scalar.SmoothPolynomialGraph
  FieldTheory.Scalar.SmoothSelection
open scoped lp Topology

variable {d : ℕ}
local notation "F[" d "]" => Lp ℂ 2 (roundMeasure (E := EuclideanSpace ℝ (Fin d)))

/-- Covariances obtained by closing a positive smooth polynomial precision
and passing the nontrivial reflection test. -/
def acceptedCovariances (a : Fin d) : Set (F[d] →L[ℂ] F[d]) :=
  { C | accepts a C ∧
        ∃ (n : ℕ) (c : Fin n → ℝ),
          (∀ k : ℕ, 0 < symbol c (lambda d k)) ∧
          ∀ f u, (u, f) ∈ closure (smoothGraph c) ↔ u = C f }

/-- The whole family, not a law at a preferred mass or amplitude.
Using inverse amplitude b avoids an arbitrary normalization. -/
def massiveCovariances (d : ℕ) : Set (F[d] →L[ℂ] F[d]) :=
  { C | ∃ (b s : ℝ) (_hb : 0 < b) (hs : 0 < s),
        ∀ f, C f = ((b⁻¹ : ℝ) : ℂ) • massiveResolvent s hs f }

/-- The actual closed-graph covariance set is exactly the whole positive
massive family. In particular, every positive parameter pair is realized. -/
theorem scalarCovarianceFibre (a : Fin d) (hd : 2 ≤ d) :
    acceptedCovariances a = massiveCovariances d := by
  ext C
  constructor
  · rintro ⟨accepted, n, c, positive, graph⟩
    obtain ⟨D, graphD, reflection, normal⟩ := smooth_closed_selection c hd a positive
    have same : C = D := ContinuousLinearMap.ext fun f =>
      (graphD f (C f)).mp ((graph f (C f)).mpr rfl)
    subst D
    obtain ⟨b, s, hb, hs, symbolEq⟩ := reflection.mp accepted
    exact ⟨b, s, hb, hs, normal b s hs symbolEq⟩
  · rintro ⟨b, s, hb, hs, normal⟩
    let c : Fin 2 → ℝ := ![b * s, b]
    have symbolEq (x : ℝ) : symbol c x = b * (x + s) := by
      simp [symbol, Fin.sum_univ_two, c]
      ring
    have positive (k : ℕ) : 0 < symbol c (lambda d k) := by
      rw [symbolEq, lambda]
      have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      exact mul_pos hb (add_pos_of_nonneg_of_pos
        (mul_nonneg (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) k])) hs)
    obtain ⟨D, graph, reflection, normalD⟩ := smooth_closed_selection c hd a positive
    have same : C = D := ContinuousLinearMap.ext fun f =>
      (normal f).trans (normalD b s hs symbolEq f).symm
    subst D
    exact ⟨reflection.mpr ⟨b, s, hb, hs, symbolEq⟩, 2, c, positive, graph⟩

end ScalarFibre

end Observables
end

section
namespace Single
noncomputable section
open FieldTheory.RealForm FieldTheory.Scalar.RoundParity FieldTheory.Scalar.RoundClosed FieldTheory.Vacuum.PolynomialSymmetry
open FieldTheory.Scalar.ReflectedCasimir FieldTheory.Scalar.ReflectedAdjoint FieldTheory.Scalar.ReflectedLieAction
open FieldTheory.Scalar.ReflectedFixedPoints MeasureTheory
open scoped InnerProductSpace Matrix
attribute [local instance] LieRing.ofAssociativeRing
abbrev Space := EuclideanSpace ℝ Ix
abbrev Field := Lp ℂ 2 (roundMeasure (E := Space))
abbrev Cov := Field →L[ℂ] Field
abbrev NorthTest := Test (0 : Ix)

theorem mirror (x : Vec) : U (T x) = rawFlip 0 (U x) := funext (intertwine x)

def ScalarTest (p : Mat × Mat) (C : Cov) : Prop :=
  (∀ x : Vec, U (p.2 *ᵥ x) = rawFlip 0 (U x)) ∧ C ∈ Observables.acceptedCovariances 0

/- H rescales the operator's spectral argument. No new sample measure
   or physical volume normalization is inferred from this identity. -/
def family (h : Cal) (C : Cov) : Prop :=
  ∃ b m2 : ℝ, 0 < b ∧ ∃ hm : 0 < m2, ∀ f,
    C f = (((b*h.val^2)⁻¹ : ℝ) : ℂ) •
      massiveResolvent (m2/h.val^2) (div_pos hm (sq_pos_of_pos h.property)) f

theorem family_iff (h : Cal) (C : Cov) : family h C ↔ C ∈ Observables.massiveCovariances 5 := by
  have hp := sq_pos_of_pos h.property
  constructor
  · rintro ⟨b,m,hb,hm,law⟩
    exact ⟨b*h.val^2,m/h.val^2,mul_pos hb hp,div_pos hm hp,law⟩
  · rintro ⟨b,t,hb,ht,law⟩
    refine ⟨b/h.val^2,t*h.val^2,div_pos hb hp,mul_pos ht hp,?_⟩
    simpa only [div_mul_cancel₀ _ hp.ne', mul_div_cancel_right₀ _ hp.ne'] using law

theorem scalar_iff (h : Cal) (C : Cov) : ScalarTest ground C ↔ family h C := by
  have mir (x : Vec) : U (ground.2 *ᵥ x) = rawFlip 0 (U x) := by
    change U (FieldTheory.Foundation.thetaMatrix (m:=2) *ᵥ x) = _
    rw [FieldTheory.Foundation.thetaMatrix_action]
    exact mirror x
  rw [ScalarTest, and_iff_right mir, family_iff, Observables.scalarCovarianceFibre _ (by decide)]

def Z (a : ℝ) (u v : Vec) : Alg 5 :=
  ⟨wickMatrix mark (L a u v), (LieAlgebra.Orthogonal.mem_so Ix ℂ _).mpr (by
    ext i j
    change wickEntry (mark j) (mark i) (L a u v j i) =
      -wickEntry (mark i) (mark j) (L a u v i j)
    exact eq_neg_of_add_eq_zero_left
      ((wick_skew_iff (mark j) (mark i) (L a u v j i) (L a u v i j)).mpr
        (signedL a u v j i)))⟩

theorem unwind {A D : Mat} (h : wickMatrix mark A = wickMatrix mark D) : A = D := by
  ext i j
  have e := congrArg (fun m : Matrix Ix Ix ℂ => unwound (mark i) (mark j) (m i j)) h
  simpa only [wickMatrix, unwound_wick] using e

theorem reflectedZ (t : ℝ) (ht : 0 < t) (a : ℝ) (u v : Vec) :
    ∀ f g : NorthTest, B t ht (action (Z a u v).val f) g = -B t ht f (action (Z a u v).val g) := by
  apply (Observables.sameMarkedBracket 0 t ht (Z a u v)).mpr
  refine ⟨L a u v, ⟨rfl, signedL a u v, wick_matrix_bracket mark (L a u v)⟩, ?_⟩
  intro A hA
  exact (unwind hA.1).symm

def measured (C : Cov) (f g : NorthTest) := inner ℂ (pull 0 (embed f)) (C (embed g))
def realizes (C : Cov) (A : Mat) (X : Alg 5) : Prop :=
  X.val = wickMatrix mark A ∧
    ∀ f g : NorthTest, measured C (action X.val f) g = -measured C f (action X.val g)

theorem measuredZ (C : Cov) (hC : C ∈ Observables.massiveCovariances 5) (a : ℝ) (u v : Vec) :
    realizes C (L a u v) (Z a u v) := by
  obtain ⟨b,t,_,ht,law⟩ := hC
  refine ⟨rfl, ?_⟩
  intro f g
  unfold measured
  rw [law, law, inner_smul_right, inner_smul_right]
  have h := reflectedZ t ht a u v f g
  unfold B at h
  rw [h,mul_neg]

theorem bracketZ (H : ℝ) (n u v : Vec) (hn : q n n = 1) (hu : q n u = 0) (hv : q n v = 0) :
    ⁅Z H u n, Z H v n⁆ = Z (-(H^2)) u v := by
  apply Subtype.ext
  change wickMatrix mark (L H u n) * wickMatrix mark (L H v n) -
    wickMatrix mark (L H v n) * wickMatrix mark (L H u n) = wickMatrix mark (L (-(H^2)) u v)
  rw [← wick_matrix_bracket, bracketL H n u v hn hu hv]

theorem readL (a : ℝ) (i j : Ix) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    (Z a (axis i) (axis j)).val i j = (a : ℂ) := by
  have h0 : axis j i = 0 := by simp [axis,hij]
  have h1 (t : Ix) : axis t t = 1 := by simp [axis]
  change wickEntry (mark i) (mark j) (L a (axis i) (axis j) i j) = (a : ℂ)
  simp [L, h0, h1, sg, mark, FieldTheory.RealForm.sign, wickEntry, hi, hj]

theorem coefficient_iff (t : ℝ) (ht : 0 < t) (H a : ℝ) :
    let ρ := representation 0 t ht (d:=5)
    ⁅ρ (Z H (axis 1) (axis 4)), ρ (Z H (axis 2) (axis 4))⁆ =
      ρ (Z a (axis 1) (axis 2)) ↔ a = -(H^2) := by
  let ρ := representation (0 : Ix) t ht
  have h := bracketZ H (axis 4) (axis 1) (axis 2)
    (by norm_num [q_axis,axis,sg,mark,FieldTheory.RealForm.sign])
    (by norm_num [q_axis,axis]) (by norm_num [q_axis,axis])
  have mapped (X Y : Alg 5) : ρ ⁅X,Y⁆ = ⁅ρ X,ρ Y⁆ := ρ.map_lie'
  have bridge : ⁅ρ (Z H (axis 1) (axis 4)), ρ (Z H (axis 2) (axis 4))⁆ =
      ρ (Z (-(H^2)) (axis 1) (axis 2)) :=
    (mapped (Z H (axis 1) (axis 4)) (Z H (axis 2) (axis 4))).symm.trans
      (congrArg (fun X : Alg 5 => ρ X) h)
  constructor
  · intro eq
    have hZ := faithful 0 t ht (bridge.symm.trans eq)
    have hm := congrArg (fun X : Alg 5 => X.val 1 2) hZ
    rw [readL _ 1 2 (by decide) (by decide) (by decide),
      readL _ 1 2 (by decide) (by decide) (by decide)] at hm
    exact_mod_cast hm.symm
  · rintro rfl
    exact bridge

end
end Single
end
