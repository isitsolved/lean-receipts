import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.GroupTheory.Perm.Option
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Physics.Cartan.Coefficients
import Physics.Frame.Planes

section
/-! A trace-free curvature with the Riemann symmetries vanishes in
Lorentzian dimension three. The proof uses the Ricci traces, not a count
of components or a supplied Weyl formula. -/

namespace FieldTheory.Cartan.LowDimension

theorem traceFree_three_zero (W : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (s₁ : ∀ a b c d, W a b c d = -W b a c d)
    (s₂ : ∀ a b c d, W a b c d = -W a b d c)
    (pair : ∀ a b c d, W a b c d = W c d a b)
    (tr : ∀ b d, -W 0 b 0 d + W 1 b 1 d + W 2 b 2 d = 0) :
    ∀ a b c d, W a b c d = 0 := by
  have diag₁ (a b c : Fin 3) : W a a b c = 0 := by linarith [s₁ a a b c]
  have diag₂ (a b c : Fin 3) : W a b c c = 0 := by linarith [s₂ a b c c]
  have x01 := tr 0 0
  rw [diag₁, s₁ 1 0 1 0, s₂ 0 1 1 0, s₁ 2 0 2 0, s₂ 0 2 2 0] at x01
  have x02 := tr 1 1
  rw [diag₁ 1 1 1, s₁ 2 1 2 1, s₂ 1 2 2 1] at x02
  have x12 := tr 2 2
  rw [diag₁ 2 2 2] at x12
  have w0101 : W 0 1 0 1 = 0 := by linarith
  have w0202 : W 0 2 0 2 = 0 := by linarith
  have w1212 : W 1 2 1 2 = 0 := by linarith
  have h12 := tr 1 2
  rw [diag₁ 1 1 2, diag₂ 2 1 2] at h12
  have w0102 : W 0 1 0 2 = 0 := by linarith
  have h02 := tr 0 2
  rw [diag₁ 0 0 2, diag₂ 2 0 2, s₁ 1 0 1 2] at h02
  have w0112 : W 0 1 1 2 = 0 := by linarith
  have h01 := tr 0 1
  rw [diag₁ 0 0 1, diag₂ 1 0 1, s₁ 2 0 2 1, s₂ 0 2 2 1] at h01
  have w0212 : W 0 2 1 2 = 0 := by linarith
  have w0201 : W 0 2 0 1 = 0 := (pair 0 2 0 1).trans w0102
  have w1201 : W 1 2 0 1 = 0 := (pair 1 2 0 1).trans w0112
  have w1202 : W 1 2 0 2 = 0 := (pair 1 2 0 2).trans w0212
  have sorted (a b c d : Fin 3) (hab : a < b) (hcd : c < d) : W a b c d = 0 := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first | contradiction | exact w0101 | exact w0202 | exact w1212 |
        exact w0102 | exact w0112 | exact w0212 | exact w0201 | exact w1201 | exact w1202
  intro a b c d
  have sorted₂ (a b : Fin 3) (hab : a < b) : W a b c d = 0 := by
    rcases lt_trichotomy c d with h | rfl | h
    · exact sorted a b c d hab h
    · exact diag₂ a b c
    · rw [s₂, sorted a b d c hab h, neg_zero]
  rcases lt_trichotomy a b with h | rfl | h
  · exact sorted₂ a b h
  · exact diag₁ a c d
  · rw [s₁, sorted₂ b a h, neg_zero]

end FieldTheory.Cartan.LowDimension
end

section
/-! The lower-dimensional exclusions require only one-dimensional
restriction and the actual curvature trace, respectively. -/

namespace FieldTheory.Cartan.DimensionBridge

/-- In dimension two the output is a one-form. Its pullback samples the
two-forms twice on the same vector, so every evaluation is already equal to
a calibrated evaluation. No polynomial classification is needed. -/
theorem dim2_calibration_kills_response {U W : Type*} [AddCommGroup W] [Module ℝ W]
    {F : FieldTheory.Cartan.Naturality.Input (Fin 1) U W → ℝ}
    (cal : ∀ h, F ⟨h, 0⟩ = 0)
    (d : FieldTheory.Cartan.Naturality.Input (Fin 1) U W)
    (alt : ∀ i, d.two i i = 0) :
    F d = 0 := by
  have he : d.two = 0 := by
    funext i j
    have hij : j = i := Subsingleton.elim _ _
    rw [hij]
    exact alt i
  have hd : d = ⟨d.one, 0⟩ := by cases d; cases he; rfl
  exact hd ▸ cal d.one

end FieldTheory.Cartan.DimensionBridge
end

section
/-! The competing linear and quadratic curvature channels as actual
determinant contractions. Each pair of curvature slots consumes two
coframe positions, so the second channel needs four available positions. -/

namespace FieldTheory.Cartan.HigherDimensionWitness

open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Rows (I : Type*) := Matrix I I ℝ
abbrev Vector (I : Type*) := I → ℝ

def wedge (u v : Vector I) : Rows I :=
  Matrix.of fun a b => u a * v b - v a * u b

def unitRow (a : I) : Vector I := Pi.single a 1

private theorem sum_unit (u : Vector I) : ∑ i, u i • unitRow i = u := by
  funext i
  simp [unitRow, Pi.single_apply, mul_ite]

private theorem det_two_rows (X : Rows I) (i j : I) (hij : i ≠ j) (u v : Vector I) :
    ((X.updateRow i u).updateRow j v).det =
      ∑ a, ∑ b, u a * v b * ((X.updateRow i (unitRow a)).updateRow j (unitRow b)).det := by
  let A := (Matrix.detRowAlternating (n := I) (R := ℝ)).toMultilinearMap
  let f (k : I) := X k
  change A (Function.update (Function.update f i u) j v) = _
  conv_lhs =>
    rw [← sum_unit v, ← sum_unit u, A.map_update_sum]
  simp_rw [A.map_update_smul]
  have commute (b : I) :
      Function.update (Function.update f i (∑ a, u a • unitRow a)) j (unitRow b) =
        Function.update (Function.update f j (unitRow b)) i (∑ a, u a • unitRow a) :=
    Function.update_comm hij _ _ _
  simp_rw [commute, A.map_update_sum, A.map_update_smul, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [← Function.update_comm hij]
  change v b * (u a * ((X.updateRow i (unitRow a)).updateRow j (unitRow b)).det) = _
  ring

private theorem det_flip_rows (X : Rows I) (i j : I) (hij : i ≠ j) (u v : Vector I) :
    ((X.updateRow i v).updateRow j u).det = -((X.updateRow i u).updateRow j v).det := by
  let A := Matrix.detRowAlternating (n := I) (R := ℝ)
  let F := (X.updateRow i u).updateRow j v
  have h : F ∘ Equiv.swap i j = (X.updateRow i v).updateRow j u := by
    funext k
    by_cases hi : k = i
    · subst k
      change F (Equiv.swap i j i) = _
      rw [Equiv.swap_apply_left]
      simp [F, Matrix.updateRow_ne hij]
    by_cases hj : k = j
    · subst k
      change F (Equiv.swap i j j) = _
      rw [Equiv.swap_apply_right]
      simp [F, Matrix.updateRow_ne hij]
    change F (Equiv.swap i j k) = _
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    simp [F, Matrix.updateRow_ne hi, Matrix.updateRow_ne hj]
  change A ((X.updateRow i v).updateRow j u) = -A F
  rw [← h]
  exact A.map_swap F hij

/-- Replace two coframe positions by a bivector in the internal
determinant. The normalization counts unordered pairs once. -/
def contractPair (K X : Rows I) (i j : I) : ℝ :=
  (1/2) * ∑ a, ∑ b, K a b * ((X.updateRow i (unitRow a)).updateRow j (unitRow b)).det

/-- A decomposable bivector simply fills its two determinant positions. -/
theorem contract_wedge (X : Rows I) (i j : I) (hij : i ≠ j) (u v : Vector I) :
    contractPair (wedge u v) X i j = ((X.updateRow i u).updateRow j v).det := by
  unfold contractPair wedge
  simp only [Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
  rw [← det_two_rows X i j hij u v, ← det_two_rows X i j hij v u,
    det_flip_rows X i j hij]
  ring

theorem contract_smul (x : ℝ) (K X : Rows I) (i j : I) :
    contractPair (x • K) X i j = x * contractPair K X i j := by
  unfold contractPair
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- Place curvature in a second disjoint pair of positions. -/
def contractTwo (K L X : Rows I) (i j k l : I) : ℝ :=
  (1/2) * ∑ a, ∑ b, L a b * contractPair K ((X.updateRow k (unitRow a)).updateRow l (unitRow b)) i j

/-- One shifted-curvature insertion evaluates to x times the oriented
coframe volume on a space form. -/
theorem first_channel_space_form (X : Rows I) (i j : I) (hij : i ≠ j) (x : ℝ) :
    contractPair (x • wedge (X i) (X j)) X i j = x * X.det := by
  rw [contract_smul, contract_wedge X i j hij, Matrix.updateRow_eq_self, Matrix.updateRow_eq_self]

/-- Two disjoint insertions evaluate to x² times the SAME oriented
coframe volume, with no geometry or second example needed. -/
theorem second_channel_space_form (X : Rows I) (i j k l : I)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (x : ℝ) :
    contractTwo (x • wedge (X i) (X j)) (x • wedge (X k) (X l)) X i j k l =
      x^2 * X.det := by
  have ins (a b : I) :
      contractPair (x • wedge (X i) (X j)) ((X.updateRow k (unitRow a)).updateRow l (unitRow b)) i j =
        x * ((X.updateRow k (unitRow a)).updateRow l (unitRow b)).det := by
    let Y := (X.updateRow k (unitRow a)).updateRow l (unitRow b)
    have iY : Y i = X i := by simp [Y, Matrix.updateRow_ne hik, Matrix.updateRow_ne hil]
    have jY : Y j = X j := by simp [Y, Matrix.updateRow_ne hjk, Matrix.updateRow_ne hjl]
    simpa only [iY, jY] using first_channel_space_form Y i j hij x
  unfold contractTwo
  simp only [ins]
  calc
    _ = x * contractPair (x • wedge (X k) (X l)) X k l := by
      unfold contractPair
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by rw [first_channel_space_form X k l hkl]; ring

section AlternatingChannels

private def relabel (X : Rows (Option I)) (σ : Equiv.Perm I) : Rows (Option I) :=
  Matrix.of (fun p => X (σ.optionCongr p))

private theorem relabel_det (X : Rows (Option I)) (σ : Equiv.Perm I) :
    (relabel X σ).det = Equiv.Perm.sign σ • X.det := by
  let f (p : Option I) := X p
  let A := Matrix.detRowAlternating (n := Option I) (R := ℝ)
  change A (f ∘ σ.optionCongr) = Equiv.Perm.sign σ • A f
  rw [A.map_perm, Equiv.optionCongr_sign]

/-- Fix the output vector test in the row indexed by none. Alternating
the other slots gives the complete determinant wedge readout. -/
def firstChannel (X : Rows (Option I)) (K : I → I → Rows (Option I)) (i j : I) : ℝ :=
  (∑ σ : Equiv.Perm I, Equiv.Perm.sign σ •
    contractPair (K (σ i) (σ j)) (relabel X σ) (some i) (some j)) /
    (Fintype.card (Equiv.Perm I) : ℝ)

def secondChannel (X : Rows (Option I)) (K : I → I → Rows (Option I)) (i j k l : I) : ℝ :=
  (∑ σ : Equiv.Perm I, Equiv.Perm.sign σ •
    contractTwo (K (σ i) (σ j)) (K (σ k) (σ l))
      (relabel X σ) (some i) (some j) (some k) (some l)) /
    (Fintype.card (Equiv.Perm I) : ℝ)

def shiftedForm (X : Rows (Option I)) (x : ℝ) (i j : I) : Rows (Option I) :=
  x • wedge (X (some i)) (X (some j))

private theorem cancellation (σ : Equiv.Perm I) (a b : ℝ) :
    Equiv.Perm.sign σ • (a * (Equiv.Perm.sign σ • b)) = a * b := by
  rw [← mul_smul_comm, smul_smul]
  simp

private theorem normalized_constant_sum (a : ℝ) :
    (∑ _σ : Equiv.Perm I, a) / (Fintype.card (Equiv.Perm I) : ℝ) = a := by
  have hn : (Fintype.card (Equiv.Perm I) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ hn]

theorem firstChannel_space_form (X : Rows (Option I)) (x : ℝ)
    (i j : I) (hij : i ≠ j) :
    firstChannel X (shiftedForm X x) i j = x * X.det := by
  have h (σ : Equiv.Perm I) :
      contractPair (shiftedForm X x (σ i) (σ j)) (relabel X σ) (some i) (some j) =
        x * (relabel X σ).det :=
    first_channel_space_form (relabel X σ) (some i) (some j)
      (fun h => hij (Option.some.inj h)) x
  simp only [firstChannel, h, relabel_det, cancellation]
  exact normalized_constant_sum _

theorem secondChannel_space_form (X : Rows (Option I)) (x : ℝ)
    (i j k l : I) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    secondChannel X (shiftedForm X x) i j k l = x^2 * X.det := by
  have h (σ : Equiv.Perm I) :
      contractTwo (shiftedForm X x (σ i) (σ j)) (shiftedForm X x (σ k) (σ l))
        (relabel X σ) (some i) (some j) (some k) (some l) =
        x^2 * (relabel X σ).det :=
    second_channel_space_form (relabel X σ) (some i) (some j) (some k) (some l)
      (fun h => hij (Option.some.inj h)) (fun h => hik (Option.some.inj h))
      (fun h => hil (Option.some.inj h)) (fun h => hjk (Option.some.inj h))
      (fun h => hjl (Option.some.inj h)) (fun h => hkl (Option.some.inj h)) x
  simp only [secondChannel, h, relabel_det, cancellation]
  exact normalized_constant_sum _

/-- The coframe wedge itself as a bilinear map, so the deformation
calculation acts on the actual determinant channels. -/
def coframeWedge : Rows (Option I) →ₗ[ℝ] Rows (Option I) →ₗ[ℝ]
    (I → I → Rows (Option I)) where
  toFun X :=
    { toFun := fun Y i j => wedge (X (some i)) (Y (some j))
      map_add' := by
        intro Y Z
        ext i j a b
        simp [wedge, mul_add, add_mul]
        ring
      map_smul' := by
        intro c Y
        ext i j a b
        simp [wedge]
        ring }
  map_add' := by
    intro X Z
    ext Y i j a b
    simp [wedge, mul_add, add_mul]
    ring
  map_smul' := by
    intro c X
    ext Y i j a b
    simp [wedge]
    ring

end AlternatingChannels

end
end FieldTheory.Cartan.HigherDimensionWitness
end

section
/-! The calibrated flat slicing in arbitrary dimension, checked in
coordinate components before making either constant coframe rescaling. -/

namespace FieldTheory.Cartan.HigherDeSitter

open FieldTheory.Cartan.HigherDimensionWitness
open scoped BigOperators ContDiff

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Index (I : Type*) := Option I
abbrev Point (I : Type*) := Index I → ℝ

def coordDeriv (f : Point I → ℝ) (i : Index I) (p : Point I) : ℝ :=
  deriv (fun u : ℝ => f (Function.update p i u)) (p i)

omit [Fintype I] in
private theorem coord_deriv (g : ℝ → ℝ) (i j : Index I) (p : Point I) :
    coordDeriv (fun q => g (q j)) i p = if i = j then deriv g (p j) else 0 := by
  by_cases h : i = j
  · subst j
    simp [coordDeriv]
  · simp [coordDeriv, h, Ne.symm h]

omit [Fintype I] in
private theorem coord_const (x : ℝ) (i : Index I) (p : Point I) :
    coordDeriv (fun _ => x) i p = 0 := by simp [coordDeriv]

def warp (H t : ℝ) : ℝ := Real.exp (H * t)
def speed (H t : ℝ) : ℝ := H * warp H t

private theorem warp_deriv (H t : ℝ) : deriv (warp H) t = speed H t := by
  have h : HasDerivAt (fun u : ℝ => H * u) H t := by
    simpa using (hasDerivAt_id t).const_mul H
  change deriv (fun u : ℝ => Real.exp (H * u)) t = H * Real.exp (H * t)
  rw [h.exp.deriv]
  ring

private theorem speed_deriv (H t : ℝ) : deriv (speed H) t = H * speed H t := by
  have h : HasDerivAt (fun u : ℝ => H * u) H t := by
    simpa using (hasDerivAt_id t).const_mul H
  change deriv (fun u : ℝ => H * Real.exp (H * u)) t = H * (H * Real.exp (H * t))
  rw [(h.exp.const_mul H).deriv]
  ring

def scale (H : ℝ) (p : Point I) : Index I → ℝ
  | none => 1
  | some _ => warp H (p none)

def e (H : ℝ) (p : Point I) (a i : Index I) : ℝ :=
  if a = i then scale H p i else 0

/-- The nonzero mixed-index connection entries are the 0i boosts. -/
def omega (H : ℝ) (p : Point I) (a b i : Index I) : ℝ :=
  match a, b, i with
  | some a, none, some i => if a = i then speed H (p none) else 0
  | none, some b, some i => if b = i then speed H (p none) else 0
  | _, _, _ => 0

def eta : Index I → ℝ
  | none => -1
  | some _ => 1

def torsion (H : ℝ) (p : Point I) (a i j : Index I) : ℝ :=
  coordDeriv (fun q => e H q a j) i p - coordDeriv (fun q => e H q a i) j p +
    ∑ b, (omega H p a b i * e H p b j - omega H p a b j * e H p b i)

def curvature (H : ℝ) (p : Point I) (a b i j : Index I) : ℝ :=
  coordDeriv (fun q => omega H q a b j) i p -
    coordDeriv (fun q => omega H q a b i) j p +
    ∑ c, (omega H p a c i * omega H p c b j - omega H p a c j * omega H p c b i)

set_option linter.unusedSimpArgs false in
/-- The coordinate Cartan torsion equation of the actual field. -/
theorem torsion_free (H : ℝ) (p : Point I) (a i j : Index I) :
    torsion H p a i j = 0 := by
  classical
  cases a <;> cases i <;> cases j <;>
    simp [torsion, omega, e, scale, coord_deriv, coord_const, warp_deriv,
      Fintype.sum_option, ite_mul, mul_ite, Finset.sum_sub_distrib]
  all_goals (try split_ifs) <;> (try simp_all [coord_deriv, coord_const, warp_deriv])

omit [Fintype I] in
private theorem coord_speed (H : ℝ) (i : Index I) (p : Point I) :
    coordDeriv (fun q => H * warp H (q none)) i p =
      if i = none then H * (H * warp H (p none)) else 0 := by
  change coordDeriv (fun q => speed H (q none)) i p =
    if i = none then H * speed H (p none) else 0
  rw [coord_deriv, speed_deriv]

set_option linter.unusedSimpArgs false in
/-- The actual curvature, with its second internal index raised, is the
wedge of the calibrated coframe. This is a coordinate calculation in
arbitrary dimension, rather than an assumed constant-curvature tensor. -/
theorem raised_curvature (H : ℝ) (p : Point I) (a b i j : Index I) :
    curvature H p a b i j * eta b =
      H^2 * (e H p a i * e H p b j - e H p a j * e H p b i) := by
  classical
  cases a <;> cases b <;> cases i <;> cases j <;>
    simp [curvature, omega, e, scale, eta, coord_deriv, coord_const, speed_deriv,
      Fintype.sum_option, ite_mul, mul_ite, Finset.sum_sub_distrib, speed]
  all_goals (try split_ifs) <;> (try simp_all [coord_speed, coord_deriv, coord_const, speed_deriv, speed, mul_comm]) <;> ring

/-- Coefficient of the rescaled calibrated coframe: h=cHe. -/
def solder (H c : ℝ) (p : Point I) (a i : Index I) : ℝ := (c * H) * e H p a i

def solderTorsion (H c : ℝ) (p : Point I) (a i j : Index I) : ℝ :=
  coordDeriv (fun q => solder H c q a j) i p -
    coordDeriv (fun q => solder H c q a i) j p +
    ∑ b, (omega H p a b i * solder H c p b j -
      omega H p a b j * solder H c p b i)

/-- The exterior derivative is actually taken after rescaling: the
same smooth connection still has zero torsion for any constant c. -/
theorem rescaled_torsion_free (H c : ℝ) (p : Point I) (a i j : Index I) :
    solderTorsion H c p a i j = 0 := by
  have der (b k l : Index I) :
      coordDeriv (fun q => (c*H) * e H q b k) l p =
        (c * H) * coordDeriv (fun q => e H q b k) l p := by
    unfold coordDeriv
    rw [deriv_const_mul_field]
  unfold solderTorsion
  simp only [solder, der]
  have h (b : Index I) :
      omega H p a b i * (c * H * e H p b j) - omega H p a b j * (c * H * e H p b i) =
        (c * H) * (omega H p a b i * e H p b j - omega H p a b j * e H p b i) := by ring
  simp only [h, ← Finset.mul_sum]
  calc
    _ = (c * H) * torsion H p a i j := by unfold torsion; ring
    _ = _ := by rw [torsion_free, mul_zero]

def coframeEval (H c : ℝ) (p : Point I) (v : Point I) : Point I :=
  fun a => ∑ i, v i * solder H c p a i

def curvatureEval (H : ℝ) (p : Point I) (v w : Point I) : Rows (Index I) :=
  Matrix.of (fun a b => ∑ i, ∑ j, (v i * w j) * (curvature H p a b i j * eta b))

def testRows (H c : ℝ) (p : Point I) (probe : Point I) (axes : I → Point I) :
    Rows (Index I) :=
  Matrix.of (fun i => i.elim probe (fun k => coframeEval H c p (axes k)))

def shiftedTest (H c : ℝ) (p : Point I) (probe : Point I) (axes : I → Point I) :
    I → I → Rows (Index I) :=
  (fun i j => curvatureEval H p (axes i) (axes j)) -
    coframeWedge (testRows H c p probe axes) (testRows H c p probe axes)

omit [DecidableEq I] in
private theorem factor_sum (f g : Index I → ℝ) :
    (∑ i, ∑ j, f i * g j) = (∑ i, f i) * ∑ j, g j := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem curvature_eval_formula (H : ℝ) (p : Point I) (v w : Point I) :
    curvatureEval H p v w = wedge (coframeEval H 1 p v) (coframeEval H 1 p w) := by
  ext a b
  unfold curvatureEval wedge coframeEval solder
  simp only [Matrix.of_apply, one_mul, raised_curvature]
  have step (i j : Index I) :
      v i * w j * (H ^ 2 * (e H p a i * e H p b j - e H p a j * e H p b i)) =
        (v i * (H * e H p a i)) * (w j * (H * e H p b j)) -
        (v i * (H * e H p b i)) * (w j * (H * e H p a j)) := by ring
  simp_rw [step, Finset.sum_sub_distrib]
  rw [factor_sum, factor_sum]
  ring

private theorem scale_eval (H c : ℝ) (p : Point I) (v : Point I) (a : Index I) :
    coframeEval H c p v a = c * coframeEval H 1 p v a := by
  simp only [coframeEval, solder, one_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The actual shifted curvature on every vector list has the rescaled
space-form ratio. The output probe remains arbitrary. -/
theorem shifted_test_ratio (H c x : ℝ) (hc : c^2 * (1+x) = 1)
    (p : Point I) (probe : Point I) (axes : I → Point I) :
    shiftedTest H c p probe axes = shiftedForm (testRows H c p probe axes) x := by
  funext i j
  ext a b
  change curvatureEval H p (axes i) (axes j) a b -
    wedge (coframeEval H c p (axes i)) (coframeEval H c p (axes j)) a b =
    x * wedge (coframeEval H c p (axes i)) (coframeEval H c p (axes j)) a b
  rw [curvature_eval_formula]
  simp only [wedge, Matrix.of_apply, scale_eval H c]
  linear_combination (-((coframeEval H 1 p (axes i) a) * (coframeEval H 1 p (axes j) b) -
    (coframeEval H 1 p (axes j) a) * (coframeEval H 1 p (axes i) b))) * hc

def coordinateAxes (i : I) : Point I := Pi.single (some i) 1

def timeProbe (H c : ℝ) : Point I := Pi.single none (c * H)

private theorem coordinate_rows (H c : ℝ) (p : Point I) :
    testRows H c p (timeProbe H c) coordinateAxes =
      Matrix.diagonal (fun i => (c * H) * scale H p i) := by
  ext i a
  cases i with
  | none =>
    change (Pi.single (none : Index I) (c * H) : Point I) a = Matrix.diagonal (fun k => c * H * scale H p k) none a
    rw [Matrix.diagonal_apply, Pi.single_apply]
    by_cases h : a = none
    · subst a
      simp [scale]
    · simp [h, Ne.symm h]
  | some i =>
    change coframeEval H c p (coordinateAxes i) a =
      Matrix.diagonal (fun k => (c * H) * scale H p k) (some i) a
    rw [Matrix.diagonal_apply]
    simp only [coframeEval, coordinateAxes, solder, Pi.single_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, e]
    by_cases h : a = some i
    · subst a
      simp
    · simp [h, Ne.symm h]

/-- The actual coframe has nonzero determinant at every point of the
flat chart, including after either rescaling. -/
theorem coordinate_rows_invertible (H c : ℝ) (hH : H ≠ 0) (hc : c ≠ 0) (p : Point I) :
    (testRows H c p (timeProbe H c) coordinateAxes).det ≠ 0 := by
  rw [coordinate_rows, Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply mul_ne_zero (mul_ne_zero hc hH)
  cases i <;> simp [scale, warp, Real.exp_ne_zero]

/-- Both genuine alternating contractions evaluated on the actual
constant-curvature chart and arbitrary test vectors. -/
theorem actual_channel_values (m : ℕ) (H c x : ℝ) (hc : c^2 * (1+x) = 1)
    (p : Point (Fin (m+4))) (probe : Point (Fin (m+4))) (axes : Fin (m+4) → Point (Fin (m+4))) :
    let X := testRows H c p probe axes
    let K := shiftedTest H c p probe axes
    firstChannel X K 0 1 = x * X.det ∧ secondChannel X K 0 1 2 3 = x^2 * X.det := by
  dsimp only
  rw [shifted_test_ratio H c x hc]
  have mod₂ : 2 % (m+4) = 2 := Nat.mod_eq_of_lt (by omega)
  have mod₃ : 3 % (m+4) = 3 := Nat.mod_eq_of_lt (by omega)
  constructor
  · apply firstChannel_space_form
    intro h
    have h' := congrArg Fin.val h
    norm_num at h'
  · apply secondChannel_space_form <;> intro h <;> have h' := congrArg Fin.val h <;>
      norm_num [mod₂, mod₃] at h'

/-- A single smooth de Sitter field yields two genuinely different
higher-dimensional candidate zero sets. At the half-curvature scaling
the difference channel vanishes on ALL probes and carrier lists, while
the linear channel is nonzero already on basis tests at every point. -/
theorem smooth_disagreement (m : ℕ) (H : ℝ) (hH : H ≠ 0) :
    let c := (Real.sqrt 2)⁻¹
    (∀ p : Point (Fin (m+4)), ∀ a i j, solderTorsion H c p a i j = 0) ∧
    (∀ p probe : Point (Fin (m+4)), ∀ axes : Fin (m+4) → Point (Fin (m+4)),
      let X := testRows H c p probe axes
      let K := shiftedTest H c p probe axes
      firstChannel X K 0 1 - secondChannel X K 0 1 2 3 = 0) ∧
    (∀ p : Point (Fin (m+4)),
      let X := testRows H c p (timeProbe H c) coordinateAxes
      let K := shiftedTest H c p (timeProbe H c) coordinateAxes
      firstChannel X K 0 1 ≠ 0) := by
  let c := (Real.sqrt 2)⁻¹
  have hc : c^2 * (1+1) = 1 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  have cnz : c ≠ 0 := inv_ne_zero (by positivity)
  refine ⟨rescaled_torsion_free H c, ?_, ?_⟩
  · intro p probe axes
    obtain ⟨h₁,h₂⟩ := actual_channel_values m H c 1 hc p probe axes
    dsimp only
    rw [h₁,h₂]
    ring
  · intro p
    obtain ⟨h₁,_⟩ := actual_channel_values m H c 1 hc p (timeProbe H c) coordinateAxes
    dsimp only
    rw [h₁, one_mul]
    exact coordinate_rows_invertible H c hH cnz p

/-- The original coframe calibrates both channels, and a second
constant rescaling makes the difference nonzero on a torsion-free test. -/
theorem calibrated_and_difference_nontrivial (m : ℕ) (H : ℝ) (hH : H ≠ 0) :
    (∀ p probe : Point (Fin (m+4)), ∀ axes : Fin (m+4) → Point (Fin (m+4)),
      let X := testRows H 1 p probe axes
      let K := shiftedTest H 1 p probe axes
      firstChannel X K 0 1 = 0 ∧ secondChannel X K 0 1 2 3 = 0) ∧
    (∀ p : Point (Fin (m+4)),
      let c : ℝ := 1/2
      let X := testRows H c p (timeProbe H c) coordinateAxes
      let K := shiftedTest H c p (timeProbe H c) coordinateAxes
      (∀ a i j, solderTorsion H c p a i j = 0) ∧
      firstChannel X K 0 1 - secondChannel X K 0 1 2 3 ≠ 0) := by
  constructor
  · intro p probe axes
    simpa using actual_channel_values m H 1 0 (by norm_num) p probe axes
  · intro p
    let c : ℝ := 1/2
    obtain ⟨h₁,h₂⟩ := actual_channel_values m H c 3 (by norm_num [c]) p (timeProbe H c) coordinateAxes
    refine ⟨rescaled_torsion_free H c p, ?_⟩
    rw [h₁,h₂]
    have hn := coordinate_rows_invertible H c hH (by norm_num [c]) p
    intro he
    apply hn
    linarith

end
end FieldTheory.Cartan.HigherDeSitter
end
