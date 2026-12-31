import Physics.Cartan.Coefficients
import Physics.Cartan.Curvature
import Physics.Cartan.Invariant

section
namespace FieldTheory.Cartan.RealCoefficients

open FieldTheory.Cartan.Contractions
open FieldTheory.Cartan.Continue

private def phase (a : Idx) : ℂ := if a = 0 then Complex.I else 1

def wick (S : Curvature) : FieldTheory.Cartan.Invariant.Tensor :=
  fun a b i j => phase a * phase b * phase i * phase j * (S a b i j : ℂ)

private theorem phase_ne (a : Idx) : phase a ≠ 0 := by
  by_cases h : a = 0 <;> simp [phase, h, Complex.I_ne_zero]

private theorem wick_inj : Function.Injective wick := by
  intro S T h
  funext a b i j
  have he := congrFun (congrFun (congrFun (congrFun h a) b) i) j
  exact Complex.ofReal_injective (mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (phase_ne a) (phase_ne b)) (phase_ne i)) (phase_ne j)) he)

private theorem wick_skew (S : Curvature) (h : SkewLeft S) : FieldTheory.Cartan.Invariant.SkewFirst (wick S) := by
  intro a b i j
  simp only [wick]
  rw [h a b i j, Complex.ofReal_neg]
  ring

private def delta (a b : Idx) : ℤ := if a = b then 1 else 0
private def inv (a b : Idx) : ℕ := if b < a then 1 else 0
private def volZ (a b i j : Idx) : ℤ :=
  if a = b ∨ a = i ∨ a = j ∨ b = i ∨ b = j ∨ i = j then 0
  else (-1) ^ (inv a b + inv a i + inv a j + inv b i + inv b j + inv i j)

private theorem real_metric (a b : Idx) :
    FieldTheory.Cartan.lorentzMetric a b = (delta a b : ℝ) * sign a := by
  by_cases h : a = b
  · subst b
    simp only [FieldTheory.Cartan.lorentzMetric, delta, ite_true, Int.cast_one, one_mul]
    rfl
  · simp [FieldTheory.Cartan.lorentzMetric, delta, h]

private theorem complex_metric (a b i j : Idx) :
    FieldTheory.Cartan.Invariant.metricWedge a b i j =
      ((delta a i * delta b j - delta a j * delta b i : ℤ) : ℂ) := rfl

private theorem complex_epsilon (a b i j : Idx) :
    FieldTheory.Cartan.Invariant.epsilon a b i j = (volZ a b i j : ℂ) := rfl

private theorem epsilon_real (a b i j : Idx) :
    epsilon a b i j = (volZ a b i j : ℝ) := by
  unfold epsilon volZ
  split_ifs
  · simp
  · rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
    rfl

set_option maxHeartbeats 2000000 in
private theorem wick_basis (u v : ℝ) :
    wick (fun a b i j => u * constantCurvature 1 a b i j + v * epsilon a b i j) =
      fun a b i j => (u : ℂ) * FieldTheory.Cartan.Invariant.metricWedge a b i j +
        (Complex.I * (v : ℂ)) * FieldTheory.Cartan.Invariant.epsilon a b i j := by
  funext a b i j
  simp only [wick, constantCurvature, real_metric, complex_metric, complex_epsilon, epsilon_real,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_intCast,
    one_mul, Int.cast_mul, Int.cast_sub]
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [phase, delta, sign, volZ, inv, Complex.I_mul_I]

/-- Integer boosts and spatial quarter-turns leave precisely the real
Lorentz metric wedge and alternating volume coefficients. -/
theorem invariant_real_tensor (S : Curvature) (skew : SkewLeft S)
    (boosts : ∀ b, b ≠ 0 → ∀ n a c i j,
      transform (fun p q => evaluate (posUnit n) (boost 0 b p q)) (wick S) a c i j =
        wick S a c i j)
    (spatial : ∀ a b : Idx, a ≠ b → a ≠ 0 → b ≠ 0 → ∀ i j k l,
      wick S i j k l =
      FieldTheory.Cartan.Invariant.turnSign b i * FieldTheory.Cartan.Invariant.turnSign b j *
      FieldTheory.Cartan.Invariant.turnSign b k * FieldTheory.Cartan.Invariant.turnSign b l *
        wick S (FieldTheory.Cartan.Invariant.turn a b i) (FieldTheory.Cartan.Invariant.turn a b j)
          (FieldTheory.Cartan.Invariant.turn a b k) (FieldTheory.Cartan.Invariant.turn a b l)) :
    S = fun a b i j => (-S 0 1 0 1) * constantCurvature 1 a b i j + S 0 1 2 3 * epsilon a b i j := by
  apply wick_inj
  rw [wick_basis]
  have hm : wick S 0 1 0 1 = (-(S 0 1 0 1) : ℝ) := by
    simp [wick, phase, Complex.I_mul_I]
  have hv : wick S 0 1 2 3 = Complex.I * (S 0 1 2 3 : ℂ) := by
    simp [wick, phase]
  simpa only [hm, hv] using invariant_from_boosts_and_spatial (wick S) (wick_skew S skew) boosts spatial

end FieldTheory.Cartan.RealCoefficients
end

section
/-! In the vector row a single coefficient test fixes the whole response.
Its metric-wedge part is the cyclic curvature row, and its volume part
is precisely the checked curvature contraction. -/

namespace FieldTheory.Cartan.VectorContraction

open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.CoefficientExtraction
open scoped BigOperators
noncomputable section

abbrev Internal := Idx → ℝ
abbrev InternalTwo := Idx × Idx → ℝ

def axis (i : Idx) : Internal := Pi.single i 1

/-- Ordered real bivector generators; switching their entries negates them. -/
def wedgeAxis (b c : Idx) : InternalTwo :=
  Pi.single (b, c) 1 - Pi.single (c, b) 1

abbrev VectorResponse := Idx → Data (U := Internal) (V := InternalTwo) → ℝ

def tensor (F : VectorResponse) : Curvature :=
  fun b c a d => coefficient (F a) (axis d) (wedgeAxis b c)

theorem tensor_skew (F : VectorResponse) (nF : ∀ a, NaturalAlt (F a)) :
    SkewLeft (tensor F) := by
  intro b c a d
  have h : wedgeAxis b c = -wedgeAxis c b := by
    unfold wedgeAxis
    abel
  change coefficient (F a) (axis d) (wedgeAxis b c) =
    -coefficient (F a) (axis d) (wedgeAxis c b)
  change coefficientBilinear (F a) (nF a) (axis d) (wedgeAxis b c) =
    -coefficientBilinear (F a) (nF a) (axis d) (wedgeAxis c b)
  rw [h, map_neg]

private theorem sum_wedgeAxis (v : InternalTwo) (hs : ∀ i j : Idx, v (i, j) = -v (j, i)) :
    (1 / 2 : ℝ) • (∑ b : Idx, ∑ c : Idx, v (b, c) • wedgeAxis b c) = v := by
  funext ⟨i,j⟩
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, wedgeAxis, Pi.sub_apply,
    Pi.single_apply, Prod.mk.injEq, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
  have A (p q : Idx) :
      (∑ b : Idx, ∑ c : Idx, if p = b ∧ q = c then v (b, c) else 0) = v (p, q) := by
    simp only [ite_and]
    simp
  rw [A]
  have B :
      (∑ b : Idx, ∑ c : Idx, if i = c ∧ j = b then v (b, c) else 0) = v (j, i) := by
    rw [Finset.sum_comm]
    simp only [ite_and]
    simp
  rw [B, hs j i]
  ring

theorem sparse_axis_eq_sum (F : VectorResponse) (nF : ∀ a, NaturalAlt (F a))
    (a d : Idx) (v : InternalTwo) (hs : ∀ i j : Idx, v (i, j) = -v (j, i)) :
    coefficient (F a) (axis d) v =
      (1 / 2) * ∑ b, ∑ c, v (b, c) * tensor F b c a d := by
  conv_lhs => rw [← sum_wedgeAxis v hs]
  change coefficientBilinear (F a) (nF a) (axis d) _ = _
  simp only [map_smul, map_sum, smul_eq_mul]
  rfl

/-- Curvature components with both internal indices raised; carrier
indices remain the ordered arguments of the two-form. -/
def raised (K : Curvature) (i j : Idx) : InternalTwo :=
  fun p => sign p.1 * sign p.2 * K p.1 p.2 i j

private theorem raise_skew (K : Curvature) (hl : SkewLeft K) (i j b c : Idx) :
    raised K i j (b,c) = -raised K i j (c,b) := by
  unfold raised
  rw [hl b c i j]
  ring

def volume (S K : Curvature) (s a : Idx) : ℝ :=
  (1 / 2) * ∑ i, ∑ j, ∑ d, ∑ b, ∑ c,
    epsilon i j d s * (raised K i j (b,c) * S b c a d)

/-- The actual oriented 3-form coefficient is the contraction of the
invariant coefficient tensor; the cyclic sum on triples and oriented
volume both use this same coefficient. -/
theorem volume_extract (F : VectorResponse) (nF : ∀ a, NaturalAlt (F a))
    (K : Curvature) (hl : SkewLeft K) (s a : Idx) :
    volume (tensor F) K s a =
      ∑ i, ∑ j, ∑ d, epsilon i j d s * coefficient (F a) (axis d) (raised K i j) := by
  unfold volume
  simp_rw [sparse_axis_eq_sum F nF _ _ _ (raise_skew K hl _ _)]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  congr
  funext i
  congr
  funext j
  congr
  funext d
  congr
  funext b
  congr
  funext c
  ring

private def inv (a b : Idx) : ℕ := if b < a then 1 else 0
private def ep (a b c d : Idx) : ℝ :=
  if a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d then 0
  else (-1) ^ (inv a b + inv a c + inv a d + inv b c + inv b d + inv c d)

private theorem epsilon_cyclic (a b c d : Idx) : epsilon a b c d = epsilon b c a d := by
  change ep a b c d = ep b c a d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num [ep, inv]

private theorem sum_rotate_three (f : Idx → Idx → Idx → ℝ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ i, ∑ j, ∑ k, f j k i := by
  calc
    _ = ∑ i, ∑ k, ∑ j, f i j k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

private theorem sign_square (a : Idx) : sign a * sign a = 1 := by
  by_cases h : a = 0 <;> simp [sign, h]

private theorem metric_as_delta (a b : Idx) :
    lorentzMetric a b = if a = b then sign a else 0 := rfl

private theorem paired_metric (K : Curvature) (hl : SkewLeft K) (a d i j : Idx) :
    (∑ b, ∑ c, raised K i j (b,c) * constantCurvature 1 b c a d) = 2 * K a d i j := by
  have on (p q : Idx) :
      (∑ b, ∑ c, raised K i j (b,c) * (lorentzMetric b p * lorentzMetric c q)) =
        K p q i j := by
    simp only [metric_as_delta, ite_mul, mul_ite, mul_zero, zero_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, raised]
    calc
      _ = (sign p * sign p) * (sign q * sign q) * K p q i j := by ring
      _ = _ := by rw [sign_square, sign_square, one_mul, one_mul]
  simp only [constantCurvature, one_mul, mul_sub, Finset.sum_sub_distrib]
  rw [on a d, on d a, hl d a i j]
  ring

/-- The metric-wedge vector coefficient is twice the oriented Bianchi
contraction; wedge factor normalization accounts for the two. -/
theorem metric_volume (K : Curvature) (hl : SkewLeft K) (s a : Idx) :
    volume (constantCurvature 1) K s a = 2 * FieldVacuum.bVolume K s a := by
  have rot₁ :
      (∑ i, ∑ j, ∑ d, epsilon i j d s * K a i j d) =
        ∑ i, ∑ j, ∑ d, epsilon j d i s * K a j d i :=
    sum_rotate_three (fun i j d => epsilon i j d s * K a i j d)
  have rot₂ :
      (∑ i, ∑ j, ∑ d, epsilon j d i s * K a j d i) =
        ∑ i, ∑ j, ∑ d, epsilon d i j s * K a d i j :=
    sum_rotate_three (fun i j d => epsilon j d i s * K a j d i)
  have rot₁' :
      (∑ i, ∑ j, ∑ d, epsilon i j d s * K a i j d) =
        ∑ i, ∑ j, ∑ d, epsilon i j d s * K a d i j := by
    calc
      _ = ∑ i, ∑ j, ∑ d, epsilon d i j s * K a d i j := rot₁.trans rot₂
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro d _
        rw [epsilon_cyclic d i j s]
  have rot₂' :
      (∑ i, ∑ j, ∑ d, epsilon i j d s * K a j d i) =
        ∑ i, ∑ j, ∑ d, epsilon i j d s * K a d i j := by
    calc
      _ = ∑ i, ∑ j, ∑ d, epsilon j d i s * K a j d i := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro d _
        rw [epsilon_cyclic i j d s]
      _ = _ := by
        rw [rot₂]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro d _
        rw [epsilon_cyclic d i j s]
  unfold volume FieldVacuum.bVolume bianchiRow
  simp only [mul_add, Finset.sum_add_distrib]
  rw [rot₁', rot₂']
  have inner (i j d : Idx) :
      (∑ b, ∑ c, epsilon i j d s * (raised K i j (b,c) *
        constantCurvature 1 b c a d)) = 2 * (epsilon i j d s * K a d i j) := by
    simp_rw [← Finset.mul_sum]
    rw [paired_metric K hl]
    ring
  simp_rw [inner, ← Finset.mul_sum]
  ring

private theorem sum_reorder {I : Type*} [Fintype I] (f : I → I → I → I → I → ℝ) :
    (∑ i, ∑ j, ∑ d, ∑ b, ∑ c, f i j d b c) =
      ∑ b, ∑ c, ∑ d, ∑ i, ∑ j, f i j d b c := by
  calc
    _ = ∑ i, ∑ j, ∑ b, ∑ c, ∑ d, f i j d b c := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.sum_comm]
    _ = ∑ b, ∑ i, ∑ j, ∑ c, ∑ d, f i j d b c := by
      conv_lhs =>
        arg 2
        intro i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = ∑ b, ∑ c, ∑ i, ∑ j, ∑ d, f i j d b c := by
      apply Finset.sum_congr rfl
      intro b hb
      conv_lhs =>
        arg 2
        intro i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro c hc
      conv_lhs =>
        arg 2
        intro i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]

/-- The epsilon coefficient gives exactly the checked Einstein
trace-reversal channel. -/
theorem epsilon_volume (K : Curvature) (s a : Idx) :
    volume epsilon K s a = qVolume K s a := by
  unfold volume qVolume
  rw [sum_reorder]
  apply congrArg (fun x : ℝ => (1 / 2) * x)
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [← epsilon_cyclic a b c d]
  unfold raised
  ring

/-- Every realized invariant coefficient produces the actual B,Q pencil.
The coefficients are read from two entries of the sparse test tensor. -/
theorem volume_normal_form (S K : Curvature) (hl : SkewLeft K)
    (α β : ℝ)
    (fit : S = fun a b i j => α * constantCurvature 1 a b i j + β * epsilon a b i j)
    (s a : Idx) :
    volume S K s a = (2 * α) * FieldVacuum.bVolume K s a + β * qVolume K s a := by
  rw [show (2 * α) * FieldVacuum.bVolume K s a =
    α * (2 * FieldVacuum.bVolume K s a) by ring, ← epsilon_volume, ← metric_volume K hl, fit]
  simp only [volume]
  have inner (i j d b c : Idx) :
      epsilon i j d s * (raised K i j (b,c) *
        (α * constantCurvature 1 b c a d + β * epsilon b c a d)) =
        α * (epsilon i j d s * (raised K i j (b,c) * constantCurvature 1 b c a d)) +
        β * (epsilon i j d s * (raised K i j (b,c) * epsilon b c a d)) := by ring
  simp only [inner, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

def evaluateAt (F : VectorResponse) (K : Curvature) (a i j d : Idx) : ℝ :=
  let e : Fin 3 → Idx := ![i,j,d]
  centered (F a) (axis ∘ e) (fun p q => raised K (e p) (e q))

def rawVolume (F : VectorResponse) (K : Curvature) (s a : Idx) : ℝ :=
  (1 / 6) * ∑ i, ∑ j, ∑ d, epsilon i j d s * evaluateAt F K a i j d

theorem rawVolume_eq (F : VectorResponse) (nF : ∀ a, NaturalAlt (F a))
    (K : Curvature) (hl : SkewLeft K) (hr : SkewRight K) (s a : Idx) :
    2 * rawVolume F K s a = volume (tensor F) K s a := by
  have rd (i : Idx) : raised K i i = 0 := by
    funext ⟨b,c⟩
    have h := hr b c i i
    have hz : K b c i i = 0 := by linarith
    simp [raised, hz]
  have rs (i j : Idx) : raised K i j = -raised K j i := by
    funext ⟨b,c⟩
    simp only [raised, Pi.neg_apply]
    rw [hr b c i j]
    ring
  have hc (i j d : Idx) : evaluateAt F K a i j d =
      coefficient (F a) (axis i) (raised K j d) +
      coefficient (F a) (axis j) (raised K d i) +
      coefficient (F a) (axis d) (raised K i j) := by
    unfold evaluateAt
    exact centered_eq_cyclic (F a) (nF a) _ _ (fun p => rd _) (fun p q => rs _ _)
  let f₀ (i j d : Idx) := epsilon i j d s *
      coefficient (F a) (axis d) (raised K i j)
  have h₁ (i j d : Idx) : epsilon i j d s * coefficient (F a) (axis i) (raised K j d) =
      f₀ j d i := by
    unfold f₀
    rw [epsilon_cyclic i j d s]
  have h₂ (i j d : Idx) : epsilon i j d s * coefficient (F a) (axis j) (raised K d i) =
      f₀ d i j := by
    unfold f₀
    rw [← epsilon_cyclic d i j s]
  unfold rawVolume
  rw [volume_extract F nF K hl]
  change _ = ∑ i, ∑ j, ∑ d, f₀ i j d
  simp only [hc, mul_add, Finset.sum_add_distrib, h₁, h₂]
  change 2 * ((1 / 6 : ℝ) * (∑ i, ∑ j, ∑ d, f₀ j d i)) +
    2 * ((1 / 6 : ℝ) * (∑ i, ∑ j, ∑ d, f₀ d i j)) +
    2 * ((1 / 6 : ℝ) * (∑ i, ∑ j, ∑ d, f₀ i j d)) = _
  rw [← sum_rotate_three f₀, ← sum_rotate_three (fun i j d => f₀ j d i),
    ← sum_rotate_three f₀]
  ring

end
end FieldTheory.Cartan.VectorContraction
end

section
/-! The separated raw response on an actual open coframe patch. The
vector coefficients are recovered by evaluating the raw response, not
added as new response parameters. -/

namespace FieldTheory.Cartan.RawVacuum

open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.CoefficientExtraction
open scoped ContDiff BigOperators
noncomputable section

abbrev VectorResponse := VectorContraction.VectorResponse
abbrev BivectorResponse := Idx → Idx → Data (U := VectorContraction.Internal)
  (V := VectorContraction.Internal) → ℝ

/-- Volume representation of the separated bivector row after its
zero-torsion value has been removed by central sign. -/
def bivectorVolume (F : BivectorResponse) (T : Torsion) (s a b : Idx) : ℝ :=
  (1 / 6) * ∑ i, ∑ j, ∑ d, epsilon i j d s *
    (let e : Fin 3 → Idx := ![i,j,d]
     centered (F a b) (VectorContraction.axis ∘ e) (fun p q c => T c (e p) (e q)))

private theorem bivector_zero (F : BivectorResponse) (s a b : Idx) :
    bivectorVolume F 0 s a b = 0 := by
  have hz : (fun (_ _ : Fin 3) (_ : Idx) => (0 : ℝ)) =
      (0 : Fin 3 → Fin 3 → VectorContraction.Internal) := rfl
  simp [bivectorVolume, centered, hz]

abbrev BoostTest (S : Curvature) : Prop :=
  ∀ b, b ≠ 0 → ∀ n a c i j,
    FieldTheory.Cartan.Continue.transform
      (fun p q => FieldTheory.Cartan.Continue.evaluate (FieldTheory.Cartan.Continue.posUnit n)
        (FieldTheory.Cartan.Continue.boost 0 b p q)) (FieldTheory.Cartan.RealCoefficients.wick S) a c i j =
      FieldTheory.Cartan.RealCoefficients.wick S a c i j

abbrev SpatialTest (S : Curvature) : Prop :=
  ∀ a b : Idx, a ≠ b → a ≠ 0 → b ≠ 0 → ∀ i j k l,
    FieldTheory.Cartan.RealCoefficients.wick S i j k l =
      FieldTheory.Cartan.Invariant.turnSign b i * FieldTheory.Cartan.Invariant.turnSign b j *
      FieldTheory.Cartan.Invariant.turnSign b k * FieldTheory.Cartan.Invariant.turnSign b l *
        FieldTheory.Cartan.RealCoefficients.wick S (FieldTheory.Cartan.Invariant.turn a b i)
          (FieldTheory.Cartan.Invariant.turn a b j) (FieldTheory.Cartan.Invariant.turn a b k)
          (FieldTheory.Cartan.Invariant.turn a b l)

private theorem torsion_skew (E : FieldVacuum.Frame) (Γ : FieldVacuum.Connection)
    (x : FieldVacuum.Point) (a i j : Idx) :
    FieldVacuum.torsion E Γ x a i j = -FieldVacuum.torsion E Γ x a j i := by
  simp only [FieldVacuum.torsion, FieldTheory.Projections.solder, FieldVacuum.bracket, map_sub, Pi.sub_apply]
  ring

private theorem shifted_skew_left (E : FieldVacuum.Frame) (Γ : FieldVacuum.Connection)
    {U : Set FieldVacuum.Point} (hU : IsOpen U) (hg : FieldVacuum.LorentzOn U Γ)
    {x : FieldVacuum.Point} (hx : x ∈ U) (H : ℝ) :
    SkewLeft (FieldVacuum.shifted E Γ x H) := by
  intro a b i j
  have hc := FieldVacuum.curvature_left E Γ hU hg hx a b i j
  simp only [FieldVacuum.shifted, constantCurvature]
  rw [hc]
  ring

private theorem shifted_skew_right (E : FieldVacuum.Frame) (Γ : FieldVacuum.Connection)
    (x : FieldVacuum.Point) (H : ℝ) : SkewRight (FieldVacuum.shifted E Γ x H) := by
  intro a b i j
  have hc := FieldVacuum.curvature_right E Γ x a b i j
  simp only [FieldVacuum.shifted, constantCurvature]
  rw [hc]
  ring

private theorem bianchi_zero (K : Curvature) (h : ∀ a i j d, bianchiRow K a i j d = 0)
    (s a : Idx) : FieldVacuum.bVolume K s a = 0 := by
  simp [FieldVacuum.bVolume, h]

/-- The vector coefficient of Q cannot vanish if the response is nonzero
on any algebraic torsion-free curvature. Every smooth torsion-free
counterexample in the response class supplies such a witness. -/
theorem volume_coefficient_ne_zero (V : VectorResponse)
    (nV : ∀ a, NaturalAlt (V a))
    (boosts : BoostTest (VectorContraction.tensor V))
    (spatial : SpatialTest (VectorContraction.tensor V))
    (nonzero : ∃ K : Curvature, SkewLeft K ∧ SkewRight K ∧
      (∀ a i j d, bianchiRow K a i j d = 0) ∧
      ∃ s a, VectorContraction.rawVolume V K s a ≠ 0) :
    VectorContraction.tensor V 0 1 2 3 ≠ 0 := by
  obtain ⟨K, hl, hr, hB, s, a, hn⟩ := nonzero
  have he := FieldTheory.Cartan.RealCoefficients.invariant_real_tensor (VectorContraction.tensor V)
    (VectorContraction.tensor_skew V nV) boosts spatial
  have hv := (VectorContraction.rawVolume_eq V nV K hl hr s a).trans
    (VectorContraction.volume_normal_form _ K hl _ _ he s a)
  intro hz
  rw [bianchi_zero K hB s a, hz, mul_zero, zero_mul, add_zero] at hv
  exact hn ((mul_eq_zero.mp hv).resolve_left (by norm_num))

/-- On the same open coframe patch, every separated calibrated response
with a torsion-detecting bivector row and a nonzero torsion-free vector
row fixes exactly the Levi-Civita and Einstein graph. -/
theorem separated_raw_iff_einstein
    (B : BivectorResponse) (V : VectorResponse)
    (nV : ∀ a, NaturalAlt (V a))
    (detect : ∀ T : Torsion, (∀ a i j, T a i j = -T a j i) →
      (∀ s a b, bivectorVolume B T s a b = 0) → T = 0)
    (boosts : BoostTest (VectorContraction.tensor V))
    (spatial : SpatialTest (VectorContraction.tensor V))
    (nonzero : ∃ K : Curvature, SkewLeft K ∧ SkewRight K ∧
      (∀ a i j d, bianchiRow K a i j d = 0) ∧
      ∃ s a, VectorContraction.rawVolume V K s a ≠ 0)
    (E : FieldVacuum.Frame) (Γ : FieldVacuum.Connection) {U : Set FieldVacuum.Point}
    (hU : IsOpen U) (hg : FieldVacuum.LorentzOn U Γ)
    (hframe : ∀ x ∈ U, ∀ i, ContDiffAt ℝ 2 (FieldVacuum.axis E i) x)
    (hdual : ∀ x ∈ U, DifferentiableAt ℝ (fun y => (E y).symm.toContinuousLinearMap) x)
    (H : ℝ) :
    ((∀ x ∈ U, ∀ s a b, bivectorVolume B (FieldVacuum.torsion E Γ x) s a b = 0) ∧
      (∀ x ∈ U, ∀ s a, VectorContraction.rawVolume V (FieldVacuum.shifted E Γ x H) s a = 0)) ↔
      Set.EqOn Γ (FieldVacuum.levi E) U ∧ ∀ x ∈ U, ∀ a b,
        curvatureRicci (FieldVacuum.curvature E (FieldVacuum.levi E) x) a b =
          3 * H^2 * lorentzMetric a b := by
  have hn := volume_coefficient_ne_zero V nV boosts spatial nonzero
  have he := FieldTheory.Cartan.RealCoefficients.invariant_real_tensor (VectorContraction.tensor V)
    (VectorContraction.tensor_skew V nV) boosts spatial
  have hV (x : FieldVacuum.Point) (hx : x ∈ U) (s a : Idx) :=
    (VectorContraction.rawVolume_eq V nV _ (shifted_skew_left E Γ hU hg hx H)
      (shifted_skew_right E Γ x H) s a).trans
      (VectorContraction.volume_normal_form _ _ (shifted_skew_left E Γ hU hg hx H) _ _ he s a)
  have hcyclic (hEq : Set.EqOn Γ (FieldVacuum.levi E) U)
      (x : FieldVacuum.Point) (hx : x ∈ U) (s a : Idx) :
      FieldVacuum.bVolume (FieldVacuum.shifted E Γ x H) s a = 0 :=
    bianchi_zero _ (FieldVacuum.shifted_bianchi E Γ hU hEq hx (hframe x hx) (hdual x hx) (H^2)) s a
  have hQ (x : FieldVacuum.Point) (hx : x ∈ U) :
      qVolume (FieldVacuum.shifted E Γ x H) = 0 ↔
        ∀ a b, curvatureRicci (FieldVacuum.curvature E Γ x) a b = 3 * H^2 * lorentzMetric a b :=
    q_of_shift_zero_iff _ (FieldVacuum.curvature_left E Γ hU hg hx)
      (FieldVacuum.curvature_right E Γ x) (H^2)
  constructor
  · rintro ⟨hB, hVraw⟩
    have hEq : Set.EqOn Γ (FieldVacuum.levi E) U := fun x hx =>
      (FieldVacuum.torsion_zero_iff E Γ x (hg x hx)).mp (detect _ (torsion_skew E Γ x) (hB x hx))
    refine ⟨hEq, fun x hx => ?_⟩
    rw [← FieldVacuum.curvature_congr E hU hEq hx]
    apply (hQ x hx).mp
    funext s a
    change qVolume _ s a = 0
    have hv := hV x hx s a
    rw [hVraw x hx s a, mul_zero] at hv
    symm at hv
    rw [hcyclic hEq x hx s a, mul_zero, zero_add] at hv
    exact (mul_eq_zero.mp hv).resolve_left hn
  · rintro ⟨hEq, hR⟩
    refine ⟨fun x hx s a b => ?_, fun x hx s a => ?_⟩
    · rw [(FieldVacuum.torsion_zero_iff E Γ x (hg x hx)).mpr (hEq hx)]
      exact bivector_zero B s a b
    · have hq := (hQ x hx).mpr (by rw [FieldVacuum.curvature_congr E hU hEq hx]; exact hR x hx)
      have hv := hV x hx s a
      rw [hcyclic hEq x hx s a, hq] at hv
      have hv' : 2 * VectorContraction.rawVolume V (FieldVacuum.shifted E Γ x H) s a = 0 := by
        simpa using hv
      exact (mul_eq_zero.mp hv').resolve_left (by norm_num)

end
end FieldTheory.Cartan.RawVacuum
end

section
/-! Recover the separated channels from the same unseparated raw response.
This is a change of input coordinates, not a different response class. -/

namespace FieldTheory.Cartan.RawRestrictions

open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.Naturality FieldTheory.Cartan.CoefficientExtraction
open FieldTheory.Cartan.ResponseCollapse FieldTheory.Cartan.VectorContraction FieldTheory.Cartan.RawVacuum
open scoped BigOperators ContDiff
noncomputable section

abbrev RawData := Data (U := Internal) (V := Idx ⊕ (Idx × Idx) → ℝ)
abbrev RawBiv := Idx → Idx → RawData → ℝ
abbrev RawVec := Idx → RawData → ℝ

def combined (h : Fin 3 → Internal) (t : Fin 3 → Fin 3 → Internal)
    (r : Fin 3 → Fin 3 → InternalTwo) : RawData :=
  ⟨h, fun i j => Sum.elim (t i j) (r i j)⟩

private def injectLeft : Internal →ₗ[ℝ] (Idx ⊕ (Idx × Idx) → ℝ) where
  toFun t := Sum.elim t 0
  map_add' t u := by funext v; cases v <;> simp
  map_smul' s t := by funext v; cases v <;> simp

private def injectRight : InternalTwo →ₗ[ℝ] (Idx ⊕ (Idx × Idx) → ℝ) where
  toFun r := Sum.elim 0 r
  map_add' r u := by funext v; cases v <;> simp
  map_smul' s r := by funext v; cases v <;> simp

def restrictBiv (B : RawBiv) : BivectorResponse :=
  fun a b => B a b ∘ mapData LinearMap.id injectLeft

def restrictVec (V : RawVec) : VectorContraction.VectorResponse :=
  fun a => V a ∘ mapData LinearMap.id injectRight

theorem natural_restrictVec (V : RawVec) (nV : ∀ a, NaturalAlt (V a)) :
    ∀ a, NaturalAlt (restrictVec V a) := fun a => naturalAlt_map _ _ _ (nV a)

private def readTwo {J : Type*} (z : Fin 3 → Fin 3 → J → ℝ) : Right J → ℝ :=
  fun p => z p.1.val.1 p.1.val.2 p.2

private def readOne (h : Fin 3 → Internal) : Fin 3 × Idx → ℝ := fun p => h p.1 p.2

abbrev AlternatingTwo {J : Type*} (z : Fin 3 → Fin 3 → J → ℝ) : Prop :=
  (∀ i, z i i = 0) ∧ (∀ i j, z i j = -z j i)

private theorem alt_zero {J : Type*} : AlternatingTwo (0 : Fin 3 → Fin 3 → J → ℝ) :=
  ⟨fun _ => rfl, fun _ _ => by simp⟩

private theorem alt_add {J : Type*} {z w : Fin 3 → Fin 3 → J → ℝ}
    (hz : AlternatingTwo z) (hw : AlternatingTwo w) : AlternatingTwo (z + w) := by
  refine ⟨fun i => by simp [hz.1, hw.1], fun i j => ?_⟩
  simp only [Pi.add_apply]
  rw [hz.2 i j, hw.2 i j, neg_add]

private theorem alt_neg {J : Type*} {z : Fin 3 → Fin 3 → J → ℝ}
    (hz : AlternatingTwo z) : AlternatingTwo (-z) := by
  refine ⟨fun i => by simp [hz.1], fun i j => ?_⟩
  simp only [Pi.neg_apply]
  rw [hz.2 i j]

private theorem eval_combined (F : RawData → ℝ)
    (h : Fin 3 → Internal) (t : Fin 3 → Fin 3 → Internal) (r : Fin 3 → Fin 3 → InternalTwo)
    (ht : AlternatingTwo t) (hr : AlternatingTwo r) :
    evalPair F (readOne h) (readTwo t) (readTwo r) = F (combined h t r) := by
  have hd (i : Fin 3) : (combined h t r).two i i = 0 := by
    funext z
    cases z <;> simp [combined, ht.1, hr.1]
  have hs (i j : Fin 3) : (combined h t r).two i j = - (combined h t r).two j i := by
    funext z
    cases z <;> simp [combined, ht.2 i j, hr.2 i j]
  unfold evalPair
  rw [← FieldTheory.Cartan.WedgeExpansion.decode_encode (combined h t r) hd hs]
  congr 2
  funext z
  rcases z with (⟨i,a⟩ | ⟨p,a | b⟩) <;> rfl

/-- The exact central-sign equivariance of the raw components; the sign
is + for the bivector output and - for the vector output. -/
abbrev Parity (σ : ℝ) (F : RawData → ℝ) : Prop :=
  ∀ h t r, AlternatingTwo t → AlternatingTwo r →
    F (combined (-h) (-t) r) = σ * F (combined h t r)

private theorem natural_of_alt (F : RawData → ℝ) (hf : NaturalAlt F) : Natural F := by
  intro d hd hs
  obtain ⟨A,hA⟩ := hf d hd hs
  exact ⟨A.toMultilinearMap, hA⟩

/-- For alternating inputs, the difference between the original vector
row and the separated curvature row is exactly zero by calibration. The
original bivector row is already equal to the centered torsion row. -/
theorem original_eq_separated (B : RawBiv) (V : RawVec)
    (nB : ∀ a b, NaturalAlt (B a b)) (nV : ∀ a, NaturalAlt (V a))
    (pB : ∀ a b, Parity 1 (B a b)) (pV : ∀ a, Parity (-1) (V a))
    (h : Fin 3 → Internal) (t : Fin 3 → Fin 3 → Internal)
    (r₀ k : Fin 3 → Fin 3 → InternalTwo)
    (ht : AlternatingTwo t) (hr₀ : AlternatingTwo r₀) (hk : AlternatingTwo k)
    (cal : ∀ a, V a (combined h 0 r₀) = 0) (a b : Idx) :
    B a b (combined h t (r₀ + k)) = centered (restrictBiv B a b) h t ∧
      V a (combined h t (r₀ + k)) = centered (restrictVec V a) h k := by
  -- Every encoded test decodes to alternating arrays, so the parity
  -- equations hold for the whole affine response, not only sparse tests.
  let x := readOne h
  have parity (F : RawData → ℝ) (σ : ℝ) (pF : Parity σ F)
      (u : Right Idx → ℝ) (w : Right (Idx × Idx) → ℝ) :
      evalPair F (-x) (-u) w = σ * evalPair F x u w := by
    let tu := (FieldTheory.Cartan.Coordinates.decode (readings x u)).two
    let rw' := (FieldTheory.Cartan.Coordinates.decode (readings x w)).two
    have hd : AlternatingTwo tu :=
      ⟨FieldTheory.Cartan.Coordinates.decode_diag _, FieldTheory.Cartan.Coordinates.decode_skew _⟩
    have hr : AlternatingTwo rw' :=
      ⟨FieldTheory.Cartan.Coordinates.decode_diag _, FieldTheory.Cartan.Coordinates.decode_skew _⟩
    have hu : readTwo tu = u := by
      funext q
      exact dite_eq_left q.1.property
    have hw : readTwo rw' = w := by
      funext q
      exact dite_eq_left q.1.property
    rw [← hu, ← hw]
    change evalPair F (readOne (-h)) (readTwo (-tu)) (readTwo rw') =
      σ * evalPair F (readOne h) (readTwo tu) (readTwo rw')
    rw [eval_combined F (-h) (-tu) rw' (alt_neg hd) hr, eval_combined F h tu rw' hd hr]
    exact pF h tu rw' hd hr
  have cz : evalPair (V a) x 0 (readTwo r₀) = 0 := by
    change evalPair (V a) (readOne h) (readTwo 0) (readTwo r₀) = 0
    rw [eval_combined (V a) h 0 r₀ alt_zero hr₀]
    exact cal a
  obtain ⟨hb, hv⟩ := separate_calibrated_channels (B a b) (V a)
    (natural_of_alt _ (nB a b)) (natural_of_alt _ (nV a)) x (readTwo r₀)
    (fun u w => by simpa using parity _ 1 (pB a b) u w)
    (fun u w => by simpa using parity _ (-1) (pV a) u w) cz
  have hb' := hb (readTwo t) (readTwo (r₀ + k))
  change evalPair (B a b) (readOne h) (readTwo t) (readTwo (r₀ + k)) =
    evalPair (B a b) (readOne h) (readTwo t) (readTwo 0) at hb'
  rw [eval_combined _ _ _ _ ht (alt_add hr₀ hk), eval_combined _ _ _ _ ht alt_zero] at hb'
  have hz := pB a b h 0 0 alt_zero alt_zero
  have hodd := odd_coframe (B a b) (natural_of_alt _ (nB a b)) x
    (0 : Right (Idx ⊕ (Idx × Idx)) → ℝ)
  have hz' : B a b (combined h 0 0) = 0 := by
    have base (y : Fin 3 → Internal) :
        FieldTheory.Cartan.Coordinates.decode (readings (readOne y)
          (0 : Right (Idx ⊕ (Idx × Idx)) → ℝ)) = combined y 0 0 := by
      unfold FieldTheory.Cartan.Coordinates.decode combined
      congr 1
      funext i j
      by_cases hi : i < j <;> by_cases hj : j < i <;> simp [hi, hj, readings] <;> rfl
    change B a b (FieldTheory.Cartan.Coordinates.decode (readings (readOne (-h))
      (0 : Right (Idx ⊕ (Idx × Idx)) → ℝ))) =
      -B a b (FieldTheory.Cartan.Coordinates.decode (readings (readOne h)
        (0 : Right (Idx ⊕ (Idx × Idx)) → ℝ))) at hodd
    rw [base, base] at hodd
    simp only [neg_zero, one_mul] at hz
    linarith
  have hv' := hv (readTwo t) (readTwo k)
  change evalPair (V a) (readOne h) (readTwo t) (readTwo (r₀ + k)) =
    evalPair (V a) (readOne h) (readTwo 0) (readTwo k) -
      evalPair (V a) (readOne h) (readTwo 0) (readTwo 0) at hv'
  rw [eval_combined _ _ _ _ ht (alt_add hr₀ hk), eval_combined _ _ _ _ alt_zero hk,
    eval_combined _ _ _ _ alt_zero alt_zero] at hv'
  constructor
  · change _ = B a b (combined h t 0) - B a b (combined h 0 0)
    rw [hz', sub_zero]
    exact hb'
  · exact hv'

/-- From the original two response rows, retain all oriented components
by evaluating on each triple of coframe-dual axes. -/
def originalVolumes (B : RawBiv) (V : RawVec) (T : Torsion) (R : Curvature) :
    (Idx → Idx → Idx → ℝ) × (Idx → Idx → ℝ) :=
  let d (i j d : Idx) : RawData :=
    let e : Fin 3 → Idx := ![i,j,d]
    combined (VectorContraction.axis ∘ e) (fun p q c => T c (e p) (e q))
      (fun p q => raised R (e p) (e q))
  (fun s a b => (1 / 6) * ∑ i, ∑ j, ∑ k, epsilon i j k s * B a b (d i j k),
   fun s a => (1 / 6) * ∑ i, ∑ j, ∑ k, epsilon i j k s * V a (d i j k))

/-- Calibration on the normalized background axis data, which suffices
for the field equations after carrier naturality and internal parity. -/
abbrev CalibratedAxes (V : RawVec) (H : ℝ) : Prop :=
  ∀ (a : Idx) (e : Fin 3 → Idx),
    V a (combined (VectorContraction.axis ∘ e) 0
      (fun p q => raised (constantCurvature (H^2)) (e p) (e q))) = 0

private theorem separatedVolumes (B : RawBiv) (V : RawVec)
    (nB : ∀ a b, NaturalAlt (B a b)) (nV : ∀ a, NaturalAlt (V a))
    (pB : ∀ a b, Parity 1 (B a b)) (pV : ∀ a, Parity (-1) (V a))
    (T : Torsion) (tS : ∀ a i j, T a i j = -T a j i)
    (R : Curvature) (rS : SkewRight R) (H : ℝ) (cal : CalibratedAxes V H) :
    originalVolumes B V T R =
      (bivectorVolume (restrictBiv B) T,
       rawVolume (restrictVec V) (fun a b i j => R a b i j - constantCurvature (H^2) a b i j)) := by
  let R₀ := constantCurvature (H^2)
  let K : Curvature := fun a b i j => R a b i j - R₀ a b i j
  have step (e : Fin 3 → Idx) (a b : Idx) :
      let h := VectorContraction.axis ∘ e
      let t (p q : Fin 3) (c : Idx) := T c (e p) (e q)
      let r (p q : Fin 3) := raised R (e p) (e q)
      let r₀ (p q : Fin 3) := raised R₀ (e p) (e q)
      let k (p q : Fin 3) := raised K (e p) (e q)
      B a b (combined h t r) = centered (restrictBiv B a b) h t ∧
        V a (combined h t r) = centered (restrictVec V a) h k := by
    dsimp only
    have ht : AlternatingTwo (fun p q c => T c (e p) (e q)) := by
      refine ⟨?_, ?_⟩
      · intro i
        funext c
        change T c (e i) (e i) = 0
        linarith [tS c (e i) (e i)]
      · intro i j
        funext c
        exact tS c (e i) (e j)
    have r₀S : SkewRight R₀ := by
      intro a b i j
      unfold R₀ constantCurvature
      ring
    have kS : SkewRight K := by
      intro a b i j
      dsimp only [K]
      rw [rS a b i j, r₀S a b i j]
      ring
    have rs (Z : Curvature) (sZ : SkewRight Z) :
        AlternatingTwo (fun p q => raised Z (e p) (e q)) := by
      refine ⟨?_, ?_⟩
      · intro i
        funext ⟨b,c⟩
        have hz : Z b c (e i) (e i) = 0 := by linarith [sZ b c (e i) (e i)]
        simp [raised, hz]
      · intro i j
        funext ⟨b,c⟩
        simp only [raised, Pi.neg_apply]
        rw [sZ b c (e i) (e j)]
        ring
    have hr : (fun p q => raised R₀ (e p) (e q)) + (fun p q => raised K (e p) (e q)) =
        (fun p q => raised R (e p) (e q)) := by
      funext p q ⟨b,c⟩
      simp [raised, K]
      ring
    simpa only [hr] using original_eq_separated B V nB nV pB pV
      (VectorContraction.axis ∘ e) _ _ _ ht (rs R₀ r₀S) (rs K kS) (fun a => cal a e) a b
  apply Prod.ext
  · funext s a b
    unfold originalVolumes bivectorVolume
    simp_rw [(step ![_,_,_] a b).1]
  · funext s a
    unfold originalVolumes rawVolume evaluateAt
    simp_rw [(step ![_,_,_] a 0).2]
    rfl

/-- With the raw joint response, not a supplied pencil, the open-patch
vacua are exactly Levi-Civita and Einstein. The internal sign and
invariance tests are on that response and its sparse coefficient. -/
theorem original_raw_iff_einstein
    (B : RawBiv) (V : RawVec)
    (nB : ∀ a b, NaturalAlt (B a b)) (nV : ∀ a, NaturalAlt (V a))
    (pB : ∀ a b, Parity 1 (B a b)) (pV : ∀ a, Parity (-1) (V a))
    (detect : ∀ T : Torsion, (∀ a i j, T a i j = -T a j i) →
      (∀ s a b, bivectorVolume (restrictBiv B) T s a b = 0) → T = 0)
    (boosts : BoostTest (tensor (restrictVec V)))
    (spatial : SpatialTest (tensor (restrictVec V)))
    (nonzero : ∃ K : Curvature, SkewLeft K ∧ SkewRight K ∧
      (∀ a i j d, bianchiRow K a i j d = 0) ∧
      ∃ s a, rawVolume (restrictVec V) K s a ≠ 0)
    (E : FieldVacuum.Frame) (Γ : FieldVacuum.Connection) {U : Set FieldVacuum.Point}
    (hU : IsOpen U) (hg : FieldVacuum.LorentzOn U Γ)
    (hframe : ∀ x ∈ U, ∀ i, ContDiffAt ℝ 2 (FieldVacuum.axis E i) x)
    (hdual : ∀ x ∈ U, DifferentiableAt ℝ (fun y => (E y).symm.toContinuousLinearMap) x)
    (H : ℝ) (cal : CalibratedAxes V H) :
    (∀ x ∈ U, originalVolumes B V (FieldVacuum.torsion E Γ x)
      (FieldVacuum.curvature E Γ x) = 0) ↔
      Set.EqOn Γ (FieldVacuum.levi E) U ∧ ∀ x ∈ U, ∀ a b,
        curvatureRicci (FieldVacuum.curvature E (FieldVacuum.levi E) x) a b =
          3 * H^2 * lorentzMetric a b := by
  rw [← separated_raw_iff_einstein (restrictBiv B) (restrictVec V) (natural_restrictVec V nV)
    detect boosts spatial nonzero E Γ hU hg hframe hdual H]
  have htS (x : FieldVacuum.Point) (a i j : Idx) :
      FieldVacuum.torsion E Γ x a i j = -FieldVacuum.torsion E Γ x a j i := by
    simp only [FieldVacuum.torsion, FieldTheory.Projections.solder, FieldVacuum.bracket, map_sub, Pi.sub_apply]
    ring
  have eqv (x : FieldVacuum.Point) :=
    separatedVolumes B V nB nV pB pV (FieldVacuum.torsion E Γ x) (htS x)
      (FieldVacuum.curvature E Γ x) (FieldVacuum.curvature_right E Γ x) H cal
  constructor
  · intro h
    refine ⟨fun x hx s a b => ?_, fun x hx s a => ?_⟩
    · have hx' := h x hx
      rw [eqv] at hx'
      exact congrFun (congrFun (congrFun (congrArg Prod.fst hx') s) a) b
    · have hx' := h x hx
      rw [eqv] at hx'
      exact congrFun (congrFun (congrArg Prod.snd hx') s) a
  · rintro ⟨hB,hV⟩ x hx
    rw [eqv]
    apply Prod.ext
    · funext s a b
      exact hB x hx s a b
    · funext s a
      exact hV x hx s a

end
end FieldTheory.Cartan.RawRestrictions
end
