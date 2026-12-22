/- Mathlib-only statement of the prescribed-time annulus theorem.
The operator definitions are adapted from the migrated OpenAI Anderson
Certificates (adc7f1241b42e322a6451854ab7e4b4c146bf78a).
The formula is from the prior fixed IVAnnulus, IVClock and IVLattice sources.
The same definitions are elaborated together on both sides of the comparison. -/
module
public import IVTheorem_v001
public import IVLinkProof_v001
@[expose] public section


namespace IV.Spec.OAI

/-! Uniform-site Anderson operators and measurable finite-volume certificate events. -/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal lp ComplexConjugate

namespace Anderson

abbrev Site (d : ℕ) := Fin d → ℤ

abbrev SingleSite := Set.Icc (-1 : ℝ) 1

instance singleSiteMeasureSpace : MeasureSpace SingleSite := Measure.Subtype.measureSpace

def uniformSite : Measure SingleSite := (2 : ℝ≥0∞)⁻¹ • volume

abbrev Configuration (d : ℕ) := Site d → SingleSite

def disorderLaw (d : ℕ) : Measure (Configuration d) :=
  Measure.infinitePi (fun _ : Site d => uniformSite)

def potential {d : ℕ} (ω : Configuration d) (x : Site d) : ℝ := ω x

lemma potential_mem_Icc {d : ℕ} (ω : Configuration d) (x : Site d) :
    potential ω x ∈ Set.Icc (-1 : ℝ) 1 := (ω x).property

lemma abs_potential_le_one {d : ℕ} (ω : Configuration d) (x : Site d) :
    |potential ω x| ≤ 1 := abs_le.mpr (potential_mem_Icc ω x)
abbrev StateSpace (d : ℕ) := ℓ²(Site d, ℂ)

def reindexL2 {ι : Type*} (e : ι ≃ ι) : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(ι, ℂ) where
  toFun f := ⟨fun i => f (e i), memℓp_gen (e.summable_iff.mpr
    ((lp.memℓp f).summable (by norm_num)))⟩
  invFun f := ⟨fun i => f (e.symm i), memℓp_gen (e.symm.summable_iff.mpr
    ((lp.memℓp f).summable (by norm_num)))⟩
  left_inv f := by ext i; simp
  right_inv f := by ext i; simp
  map_add' f g := by ext i; rfl
  map_smul' a f := by ext i; rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    change (∑' i, ‖f (e i)‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) =
      (∑' i, ‖f i‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal)
    exact congrArg (fun t : ℝ => t ^ (1 / (2 : ℝ≥0∞).toReal))
      (e.tsum_eq (fun i => ‖f i‖ ^ (2 : ℝ≥0∞).toReal))

def shift {d : ℕ} (a : Site d) : StateSpace d →L[ℂ] StateSpace d :=
  (reindexL2 (Equiv.addRight a)).toLinearIsometry.toContinuousLinearMap

def basisVector {d : ℕ} (j : Fin d) : Site d := Pi.single j 1

def hopping (d : ℕ) : StateSpace d →L[ℂ] StateSpace d :=
  -∑ j : Fin d, (shift (basisVector j) + shift (-basisVector j))

def potentialLinear {d : ℕ} (ω : Configuration d) : StateSpace d →ₗ[ℂ] StateSpace d where
  toFun f := ⟨fun x => (potential ω x : ℂ) * f x,
    (lp.memℓp f).mono' (fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_potential_le_one ω x))⟩
  map_add' f g := by ext x; exact mul_add _ _ _
  map_smul' a f := by
    ext x
    change (potential ω x : ℂ) * (a * f x) = a * ((potential ω x : ℂ) * f x)
    ring

lemma potentialLinear_norm_le {d : ℕ} (ω : Configuration d) (f : StateSpace d) :
    ‖potentialLinear ω f‖ ≤ ‖f‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro x
  change ‖(potential ω x : ℂ) * f x‖ ≤ ‖f x‖
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_potential_le_one ω x)

def potentialOperator {d : ℕ} (ω : Configuration d) :
    StateSpace d →L[ℂ] StateSpace d :=
  (potentialLinear ω).mkContinuous 1 (fun f => by
    simpa only [one_mul] using potentialLinear_norm_le ω f)

def hamiltonian {d : ℕ} (coupling : ℝ) (ω : Configuration d) :
    StateSpace d →L[ℂ] StateSpace d :=
  hopping d + (coupling : ℂ) • potentialOperator ω
end Anderson
end
end IV.Spec.OAI
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Spec.Time
open IV.Spec.OAI.Anderson
variable {d : ℕ}

def coord (i : Fin d) (x : Site d) := (x i : ℝ)
def scale (l t : ℝ) := Real.sqrt t / l
def psi (l t : ℝ) (ω : Configuration d) : StateSpace d :=
  NormedSpace.exp ((((-t:ℝ):ℂ)*Complex.I) • hamiltonian l ω) (lp.single 2 0 (1:ℂ))

def physical (l t : ℝ) (S : Set (Site d)) :=
  ∫ ω, (∑' x, S.indicator (fun y => ‖psi l t ω y‖^2) x) ∂disorderLaw d

def radius (x : Site d) := Real.sqrt (∑ i : Fin d, (coord i x)^2)
def annulus (d : ℕ) (r R : ℝ) := {x : Site d | r < radius x ∧ radius x ≤ R}

/-- The unfiltered, prescribed-time, Euclidean shell. -/
def TheoremIV (d : ℕ) : Prop :=
  ∃ a b p δ : ℝ, 0 < a ∧ a < b ∧ 0 < p ∧ 0 < δ ∧
    ∀ l : ℝ, 0 < l → l < δ → ∀ t : ℝ, 41/l^8 ≤ t →
      p ≤ physical l t (annulus d (a * scale l t) (b * scale l t))

/-- The actual theorem implies this self-contained statement by definitional equality. -/
theorem Limit.exact_theorem_IV (d : ℕ) (hd : 3 ≤ d) : TheoremIV d := by
  exact IV.Time.Limit.exact_theorem_IV d hd
end IV.Spec.Time

#print IV.Spec.Time.TheoremIV
#print IV.Spec.Time.psi
#print axioms IV.Spec.Time.Limit.exact_theorem_IV
