import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Probability.Distributions.Gaussian.Real
import Physics.Scalar.Spectrum

section
/-! The Gaussian exponential Gram identity and its generated Hilbert
space. All laws are allowed to be degenerate. -/
namespace FieldTheory.Scalar.GaussianHilbert

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

noncomputable section

section PSD

open Matrix
variable {ι : Type*}

def entryPower (K : Matrix ι ι ℝ) (n : ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => K i j ^ n

def exponentialKernel (K : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => Real.exp (K i j)

theorem entryPower_pos (K : Matrix ι ι ℝ) (hp : K.PosSemidef) (n : ℕ) :
    (entryPower K n).PosSemidef := by
  induction n with
  | zero =>
    refine ⟨Matrix.IsHermitian.ext (by simp [entryPower]), fun x => ?_⟩
    change 0 ≤ x.sum fun i a => x.sum fun j b => star a * (1 : ℝ) * b
    simp only [star_trivial, mul_one, ← Finsupp.mul_sum, ← Finsupp.sum_mul]
    exact mul_self_nonneg _
  | succ n ih =>
    have he : entryPower K (n+1) = entryPower K n ⊙ K := by
      ext i j
      simp [entryPower,pow_succ]
    rw [he]
    exact ih.hadamard hp

/-- Every finite Gram minor of the exponential kernel is positive. The
proof is the power series and the Schur product theorem, not a
nondegeneracy condition on the input form. -/
theorem exponentialKernel_pos (K : Matrix ι ι ℝ) (hp : K.PosSemidef) :
    (exponentialKernel K).PosSemidef := by
  let A : ℕ → Matrix ι ι ℝ := fun n => (1/(n.factorial : ℝ)) • entryPower K n
  have ha (n : ℕ) : (A n).PosSemidef :=
    (entryPower_pos K hp n).smul (a := (1/(n.factorial : ℝ))) (by positivity)
  have hs : Tendsto (fun n => ∑ k ∈ Finset.range n, A k) atTop (nhds (exponentialKernel K)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    change Tendsto (fun n => (∑ k ∈ Finset.range n, A k) i j) atTop (nhds (Real.exp (K i j)))
    rw [show Real.exp (K i j) = NormedSpace.exp (K i j) from congrFun Real.exp_eq_exp_ℝ _]
    simpa [Matrix.sum_apply,Matrix.smul_apply,A,entryPower,div_eq_mul_inv,mul_comm] using
      (NormedSpace.expSeries_div_hasSum_exp (K i j)).tendsto_sum_nat
  exact Matrix.posSemidef_is_closed.mem_of_tendsto hs
    (Eventually.of_forall fun n => Matrix.posSemidef_sum _ fun k _ => ha k)

/-- The Gram kernel of a symmetric positive bilinear form is
positive on every finite superposition. -/
theorem bilinKernel_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (symm : ∀ x y, B x y = B y x)
    (hpos : ∀ x, 0 ≤ B x x) :
    (Matrix.of fun x y => B x y).PosSemidef := by
  refine ⟨Matrix.IsHermitian.ext (fun i j => by simpa using symm j i), fun p => ?_⟩
  let u := p.sum (fun i c => c • i)
  have hh := hpos u
  unfold u at hh
  unfold Finsupp.sum at hh ⊢
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Finset.mul_sum] at hh
  rw [Finset.sum_comm] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [star_trivial,Matrix.of_apply]
  ring

open scoped ComplexOrder in
/-- Real positive kernels make positive kernels over the complex scalar
field too. The proof only diagonalizes each finite support submatrix. -/
theorem complexify_positive (K : Matrix ι ι ℝ) (hp : K.PosSemidef) :
    (Matrix.of fun i j => (K i j : ℂ)).PosSemidef := by
  let C : Matrix ι ι ℂ := Matrix.of fun i j => (K i j : ℂ)
  refine ⟨Matrix.IsHermitian.ext (fun i j => ?_), fun x => ?_⟩
  · change star (K j i : ℂ) = (K i j : ℂ)
    exact (Complex.conj_ofReal _).trans (congrArg Complex.ofReal (hp.isHermitian.apply i j))
  · classical
    have hS : (C.submatrix ((↑) : x.support → ι) ((↑) : x.support → ι)).PosSemidef := by
      obtain ⟨n,v,hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (hp.submatrix ((↑) : x.support → ι))
      have he : C.submatrix ((↑) : x.support → ι) ((↑) : x.support → ι) =
          ∑ k : Fin n, Matrix.vecMulVec (fun i => (v k i : ℂ)) (star (fun i => (v k i : ℂ))) := by
        ext i j
        have hh := congrArg (fun M : Matrix x.support x.support ℝ => (M i j : ℂ)) hv
        simpa [C,Matrix.sum_apply,Matrix.vecMulVec_apply,Complex.ofReal_sum,
          Complex.ofReal_mul] using hh
      rw [he]
      exact Matrix.posSemidef_sum _ (fun k _ => Matrix.posSemidef_vecMulVec_self_star _)
    simpa [Finsupp.sum, ← Finset.sum_attach x.support, ← Finset.subtype_mem_eq_attach,
      ← Finsupp.subtypeDomain_apply, ← Finsupp.support_subtypeDomain, C] using hS.2 _

end PSD

section Generated

open scoped ComplexOrder
open UniformSpace
variable {ι : Type*}

/-- A space of finite formal superpositions tagged by its Gram kernel.
The tag prevents a structural instance for a different kernel from
silently changing the null relation. -/
abbrev Raw (_K : Matrix ι ι ℂ) := ι →₀ ℂ

def rawSingle (K : Matrix ι ι ℂ) (i : ι) : Raw K := Finsupp.single i 1

private def rawInner (K : Matrix ι ι ℂ) (f g : Raw K) : ℂ :=
  (show ι →₀ ℂ from f).sum fun i a => (show ι →₀ ℂ from g).sum fun j b =>
    star a * K i j * b

variable (K : Matrix ι ι ℂ) [Fact K.PosSemidef]

instance rawCore : PreInnerProductSpace.Core ℂ (Raw K) where
  inner := rawInner K
  conj_inner_symm f g := by
    unfold rawInner
    change (starRingEnd ℂ) _ = _
    rw [Finsupp.sum_comm]
    simp only [map_finsuppSum]
    congr! 6
    rw [← (Fact.out : K.PosSemidef).isHermitian.apply]
    simp only [map_mul, starRingEnd_apply, star_star]
    ring
  add_left f g h := by
    unfold rawInner
    rw [Finsupp.sum_add_index']
    · intro i
      simp [Finsupp.sum]
    · intro i a b
      simp [Finsupp.sum, add_mul, Finset.sum_add_distrib]
  smul_left f g r := by
    unfold rawInner
    rw [Finsupp.sum_smul_index]
    · simp [Finsupp.sum, Finset.mul_sum, mul_assoc]
    · intro i
      simp [Finsupp.sum]
  re_inner_nonneg f := (RCLike.nonneg_iff.mp ((Fact.out : K.PosSemidef).2 f)).1

instance rawSeminorm : SeminormedAddCommGroup (Raw K) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

instance rawInnerSpace : InnerProductSpace ℂ (Raw K) := .ofCore _

/-- The completion collapses exactly the Gram-null combinations. -/
abbrev Generated := Completion (Raw K)

def coherent (i : ι) : Generated K := (rawSingle K i : Raw K)

@[simp] theorem coherent_inner (i j : ι) :
    inner ℂ (coherent K i) (coherent K j) = K i j := by
  rw [coherent, coherent, Completion.inner_coe]
  change rawInner K (rawSingle K i) (rawSingle K j) = _
  simp [rawInner, rawSingle, Finsupp.sum_single_index]

theorem coherent_dense : Dense (↑(Submodule.span ℂ (Set.range (coherent K))) : Set (Generated K)) := by
  apply Completion.denseRange_coe.mono
  rintro _ ⟨f,rfl⟩
  change ((f : Raw K) : Generated K) ∈ Submodule.span ℂ (Set.range (coherent K))
  induction (show ι →₀ ℂ from f) using Finsupp.induction_linear with
  | zero =>
    exact (Submodule.span ℂ (Set.range (coherent K))).zero_mem
  | add x y hx hy =>
    rw [Completion.coe_add]
    exact Submodule.add_mem _ hx hy
  | single i c =>
    have hs : (show Raw K from Finsupp.single i c) = c • rawSingle K i := by
      change Finsupp.single i c = c • Finsupp.single i (1:ℂ)
      simp
    change (((show Raw K from Finsupp.single i c) : Raw K) : Generated K) ∈ _
    rw [hs, Completion.coe_smul]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i,rfl⟩)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def linearOnLabels (v : ι → H) : Raw K →ₗ[ℂ] H :=
  Finsupp.lsum ℂ fun i => LinearMap.toSpanSingleton ℂ H (v i)

omit [Fact K.PosSemidef] [CompleteSpace H] in
private theorem linearOnLabels_single (v : ι → H) (i : ι) :
    linearOnLabels K v (rawSingle K i) = v i := by
  simp [linearOnLabels,rawSingle,Finsupp.lsum_single]

omit [CompleteSpace H] in
private theorem norm_linearOnLabels (v : ι → H)
    (hv : ∀ i j, inner ℂ (v i) (v j) = K i j) (f : Raw K) :
    ‖linearOnLabels K v f‖ = ‖((f : Raw K) : Generated K)‖ := by
  rw [Completion.norm_coe]
  have he : inner ℂ (linearOnLabels K v f) (linearOnLabels K v f) = inner ℂ f f := by
    change _ = rawInner K f f
    have hs : linearOnLabels K v f = f.sum (fun i c => c • v i) :=
      Finsupp.lsum_apply ℂ _ f
    rw [hs, Finsupp.sum_inner]
    unfold rawInner
    congr! 4
    rw [Finsupp.inner_sum]
    congr! 4
    rw [inner_smul_left, inner_smul_right, hv, starRingEnd_apply]
    ring
  have hr : RCLike.re (inner ℂ (linearOnLabels K v f) (linearOnLabels K v f)) =
      RCLike.re (inner ℂ f f) := congrArg Complex.re he
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hr
  nlinarith [norm_nonneg (linearOnLabels K v f), norm_nonneg f]

/-- A labelled family with this Gram matrix admits one isometric map
from the generated Hilbert space, extending the linear map on finite
superpositions. No nondegeneracy is needed. -/
def generatedIsometry (v : ι → H) (hv : ∀ i j, inner ℂ (v i) (v j) = K i j) :
    Generated K →ₗᵢ[ℂ] H :=
  (linearOnLabels K v).extendOfIsometry
    (e := (Completion.toComplₗᵢ : Raw K →ₗᵢ[ℂ] Generated K).toLinearMap)
    Completion.denseRange_coe (norm_linearOnLabels K v hv)

theorem generatedIsometry_coherent (v : ι → H) (hv : ∀ i j, inner ℂ (v i) (v j) = K i j)
    (i : ι) : generatedIsometry K v hv (coherent K i) = v i := by
  exact ((linearOnLabels K v).extendOfIsometry_eq Completion.denseRange_coe
    (norm_linearOnLabels K v hv) (rawSingle K i)).trans (linearOnLabels_single K v i)

/-- Complete realizations with exactly the given labelled inner products
are unitarily equivalent when their labels generate densely. -/
theorem generated_unique (v : ι → H) (hv : ∀ i j, inner ℂ (v i) (v j) = K i j)
    (hd : Dense (↑(Submodule.span ℂ (Set.range v)) : Set H)) :
    ∃! U : Generated K ≃ₗᵢ[ℂ] H, ∀ i, U (coherent K i) = v i := by
  let e := generatedIsometry K v hv
  have hc : IsClosed (Set.range e) := e.isometry.isClosedEmbedding.isClosed_range
  have hsub : Submodule.span ℂ (Set.range v) ≤ e.toLinearMap.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨coherent K i, generatedIsometry_coherent K v hv i⟩
  have hsurj : Function.Surjective e := fun x =>
    closure_minimal (show (↑(Submodule.span ℂ (Set.range v)) : Set H) ⊆ Set.range e from hsub)
      hc (hd x)
  refine ⟨LinearIsometryEquiv.ofSurjective e hsurj, generatedIsometry_coherent K v hv, ?_⟩
  intro U hU
  apply LinearIsometryEquiv.ext
  intro x
  have hd₀ := coherent_dense K
  refine closure_minimal (t := {x | U x = e x}) ?_ (isClosed_eq U.continuous e.continuous) (hd₀ x)
  intro y hy
  change U y = e y
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    exact (hU i).trans (generatedIsometry_coherent K v hv i).symm
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul a x _ hx => rw [map_smul,map_smul,hx]

end Generated

section Quotient

open scoped ComplexOrder
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

structure ReflectedForm (V : Type*) [AddCommGroup V] [Module ℝ V] where
  bilin : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  symm : ∀ f g, bilin f g = bilin g f
  pos : ∀ f, 0 ≤ bilin f f

variable (B : ReflectedForm V)

def oneKernel : Matrix V V ℂ := Matrix.of fun f g => (B.bilin f g : ℂ)
def expKernel : Matrix V V ℂ := Matrix.of fun f g => (Real.exp (B.bilin f g) : ℂ)

instance oneKernel_fact : Fact (oneKernel B).PosSemidef :=
  ⟨complexify_positive _ (bilinKernel_pos B.bilin B.symm B.pos)⟩

instance expKernel_fact : Fact (expKernel B).PosSemidef :=
  ⟨complexify_positive _ (exponentialKernel_pos _ (bilinKernel_pos B.bilin B.symm B.pos))⟩

abbrev OneParticle := Generated (oneKernel B)
abbrev CoherentSpace := Generated (expKernel B)

def testImage (f : V) : OneParticle B := coherent (oneKernel B) f
def expImage (f : V) : CoherentSpace B := coherent (expKernel B) f

@[simp] theorem testImage_inner (f g : V) :
    inner ℂ (testImage B f) (testImage B g) = (B.bilin f g : ℂ) :=
  coherent_inner (oneKernel B) f g

theorem exponential_realization_unique {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v : V → H)
    (hv : ∀ f g, inner ℂ (v f) (v g) = (Real.exp (B.bilin f g) : ℂ))
    (hd : Dense (↑(Submodule.span ℂ (Set.range v)) : Set H)) :
    ∃! U : CoherentSpace B ≃ₗᵢ[ℂ] H, ∀ f, U (expImage B f) = v f :=
  generated_unique (expKernel B) v hv hd

end Quotient

section Round

open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundPositivity FieldTheory.Scalar.RoundParity
open FieldTheory.Scalar.FoldEnergy FieldTheory.Vacuum.PolynomialSymmetry
variable {d : ℕ}
local notation "ν" => roundMeasure (E := EuclideanSpace ℝ (Fin d))
local notation "L²" => Lp ℂ 2 ν

/-- The actual one-sided L² test space used in the round positivity theorem.
It contains the smooth one-sided tests and does not identify functions merely
because they vanish at individual points. -/
def North (a : Fin d) : Submodule ℝ L² where
  carrier := {f | ∀ᵐ x ∂ν, mark a x.val ≤ 0 → f x = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 ν] with x hx
    exact fun _ => hx
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf,hg,Lp.coeFn_add f g] with x hfx hgx hx
    intro h
    rw [hx,Pi.add_apply,hfx h,hgx h,add_zero]
  smul_mem' := by
    intro r f hf
    filter_upwards [hf,Lp.coeFn_smul r f] with x hfx hx
    intro h
    rw [hx,Pi.smul_apply,hfx h,smul_zero]

private theorem pairing_symm (f g : L²) : pairing f g = pairing g f := by
  have h := congrArg Complex.re (inner_conj_symm g f)
  change ((starRingEnd ℂ) (inner ℂ f g)).re = (inner ℂ g f).re at h
  simpa only [Complex.conj_re,pairing] using h

private theorem pairing_smul_left (r : ℝ) (f g : L²) :
    pairing (r • f) g = r * pairing f g := by
  unfold pairing
  rw [← algebraMap_smul ℂ r f, inner_smul_left]
  change ((starRingEnd ℂ) (r:ℂ) * inner ℂ f g).re = _
  rw [Complex.conj_ofReal,Complex.re_ofReal_mul]

private theorem pairing_smul_right (r : ℝ) (f g : L²) :
    pairing f (r • g) = r * pairing f g := by
  rw [pairing_symm f, pairing_smul_left, pairing_symm f g]

private theorem inverse_symmetric (s : ℝ) (hs : 0 < s) (f g : L²) :
    pairing f (massiveResolvent s hs g) = pairing g (massiveResolvent s hs f) := by
  let u := massiveResolvent s hs f
  let v := massiveResolvent s hs g
  have hu := (massiveResolvent_iff s hs f u).mpr rfl
  have hv := (massiveResolvent_iff s hs g v).mpr rfl
  have h := graph_re_symm hu hv
  unfold pairing at h
  simp only [inner_sub_left,inner_sub_right] at h
  change (inner ℂ u g - inner ℂ u ((s:ℂ) • v)).re =
    (inner ℂ f v - inner ℂ ((s:ℂ) • u) v).re at h
  simp only [inner_smul_right,inner_smul_left,Complex.conj_ofReal] at h
  rw [Complex.sub_re, Complex.sub_re] at h
  have hz : pairing u g = pairing f v := by unfold pairing; linarith
  exact hz.symm.trans (pairing_symm u g)

set_option maxHeartbeats 1200000 in
/-- The exact Gaussian covariance from the checked round inverse and its
amplitude, as a real form on the underlying test module. -/
def roundCovariance (s : ℝ) (hs : 0 < s) (amplitude : ℝ) : L² →ₗ[ℝ] L² →ₗ[ℝ] ℝ where
  toFun := fun f =>
    { toFun := fun g => amplitude * pairing f (massiveResolvent s hs g)
      map_add' := by
        intro g h
        unfold pairing
        rw [map_add,inner_add_right,Complex.add_re]
        ring
      map_smul' := by
        intro r g
        rw [(massiveResolvent s hs).map_smul_of_tower, pairing_smul_right]
        change amplitude * (r * pairing f _) = r * (amplitude * pairing f _)
        ring }
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro h
    change amplitude * pairing (f+g) (massiveResolvent s hs h) =
      amplitude * pairing f (massiveResolvent s hs h) +
        amplitude * pairing g (massiveResolvent s hs h)
    unfold pairing
    rw [inner_add_left,Complex.add_re]
    ring
  map_smul' := by
    intro r f
    apply LinearMap.ext
    intro g
    change amplitude * pairing (r • f) (massiveResolvent s hs g) = _
    rw [pairing_smul_left]
    change amplitude * (r * pairing f _) = r * (amplitude * pairing f _)
    ring

set_option maxHeartbeats 1200000 in
/-- The one-particle covariance is the same actual massive inverse and
marked reflection used in the checked hemisphere positivity theorem. -/
def roundReflectedForm (s : ℝ) (hs : 0 < s) (hbar : ℝ) (hh : 0 ≤ hbar)
    (a : Fin d) : ReflectedForm (North a) where
  bilin :=
    { toFun := fun f => (roundCovariance s hs hbar (pull a f.val)).comp (North a).subtype
      map_add' := by intro f g; apply LinearMap.ext; intro t; simp
      map_smul' := by
        intro r f
        apply LinearMap.ext
        intro t
        change roundCovariance s hs hbar (pull a (r • f.val)) t.val =
          r • roundCovariance s hs hbar (pull a f.val) t.val
        rw [(pull a).map_smul_of_tower, map_smul, LinearMap.smul_apply] }
  symm f g := by
    change hbar * pairing (pull a f.val) (massiveResolvent s hs g.val) =
      hbar * pairing (pull a g.val) (massiveResolvent s hs f.val)
    congr 1
    rw [← pairing_pull a (pull a f.val) (massiveResolvent s hs g.val), pull_twice,
      pull_commutes_resolvent,inverse_symmetric]
  pos f := mul_nonneg hh (reflection_positive s hs a f.val f.property)

end Round

end
end FieldTheory.Scalar.GaussianHilbert
end
