import Mathlib.RingTheory.Norm.Transitivity
import CapScaleVal101
import CapDivisor101
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Field.Basic

namespace CapScaleVal101
open CapVal101 WithZero Valuation.HasExtension
noncomputable section
variable {F K Ω Γ : Type} [Field F] [Field K] [Field Ω] [Algebra F K] [Algebra F Ω]
    [LinearOrderedCommGroupWithZero Γ]
def place (w : Valuation F ℤᵐ⁰) : Place F where
  ord x := -(w x).log
  one := by rw [w.map_one,log_one, neg_zero]
  prod x y hx hy := by
    rw [w.map_mul, log_mul (w.ne_zero_iff.mpr hx) (w.ne_zero_iff.mpr hy)]
    omega
  diff x y t hx hy := by
    have aux : ∀ a, a = 0 ∨ t ≤ -(w a).log → w a ≤ exp (-t) := by
      rintro a (rfl|ha)
      · rw [w.map_zero]
        exact zero_le
      · exact le_exp_of_log_le (by omega)
    by_cases h : x-y = 0
    · exact .inl h
    have le := (w.map_sub x y).trans (max_le (aux x hx) (aux y hy))
    have := (log_le_iff_le_exp (w.ne_zero_iff.mpr h)).mpr le
    exact .inr (by omega)

@[simp] theorem ord_place (w : Valuation F ℤᵐ⁰) (x : F) :
    (place w).ord x = -(w x).log := rfl

theorem ord_zero_iff (w : Valuation F ℤᵐ⁰) {x : F} (hx : x ≠ 0) :
    (place w).ord x = 0 ↔ w x = 1 := by
  rw [ord_place, neg_eq_zero]
  constructor
  · intro h
    rw [←exp_log (w.ne_zero_iff.mpr hx),h, exp_zero]
  · intro h; rw [h, log_one]

variable [FiniteDimensional F K]
theorem base_rep (v : Valuation Ω Γ) (σ : K →ₐ[F] Ω) (x : K) :
    ∃ r : F, v (σ x) ^ (Module.finrank F K).factorial = v (algebraMap F Ω r) := by
  by_cases hx : x=0
  · exact ⟨0,by rw [hx,map_zero,v.map_zero,zero_pow (Nat.factorial_pos _).ne',
      map_zero,v.map_zero]⟩
  obtain ⟨i,_,j,_,l,h⟩ := scaled v σ hx
  exact ⟨_,h⟩

def rep (v : Valuation Ω Γ) (σ : K →ₐ[F] Ω) (x : K) : F :=
  (base_rep v σ x).choose

theorem rep_spec (v : Valuation Ω Γ) (σ : K →ₐ[F] Ω) (x : K) :
    v (algebraMap F Ω (rep v σ x)) = v (σ x) ^ (Module.finrank F K).factorial :=
  (base_rep v σ x).choose_spec.symm
variable (w : Valuation F ℤᵐ⁰) (v : Valuation Ω Γ) [w.HasExtension v] (σ : K →ₐ[F] Ω)

/-- The valuation on K represented with the same scale at every embedding. -/
def pull : Valuation K ℤᵐ⁰ where
  toFun x := w (rep v σ x)
  map_zero' := by
    rw [← w.map_zero]
    apply (val_map_eq_iff w v _ _).mp
    rw [rep_spec,map_zero,v.map_zero,zero_pow (Nat.factorial_pos _).ne',map_zero,v.map_zero]
  map_one' := by
    rw [← w.map_one]
    apply (val_map_eq_iff w v _ _).mp
    rw [rep_spec,map_one,v.map_one,one_pow,map_one,v.map_one]
  map_mul' x y := by
    rw [← w.map_mul]
    apply (val_map_eq_iff w v _ _).mp
    rw [rep_spec,map_mul,v.map_mul,mul_pow,map_mul,v.map_mul,rep_spec,rep_spec]
  map_add_le_max' x y := by
    apply le_max_iff.mpr
    rw [←val_map_le_iff w v,←val_map_le_iff w v,rep_spec,rep_spec,rep_spec,map_add]
    rcases le_max_iff.mp (v.map_add (σ x) (σ y)) with h|h
    · exact .inl (pow_le_pow_left₀ zero_le h _)
    · exact .inr (pow_le_pow_left₀ zero_le h _)

theorem pull_apply (x : K) : pull w v σ x = w (rep v σ x) := rfl

theorem pull_base (x : F) :
    pull w v σ (algebraMap F K x) = w x ^ (Module.finrank F K).factorial := by
  rw [pull_apply,← w.map_pow,← val_map_eq_iff w v,rep_spec,σ.commutes,map_pow,v.map_pow]

theorem pull_away {x : K} (hx : x ≠ 0)
    (hu : ∀ i ∈ (minpoly F x).support, w ((minpoly F x).coeff i) = 1) :
    pull w v σ x = 1 := by
  obtain ⟨i,hi,j,hj,l,h⟩ := scaled v σ hx
  rw [pull_apply,← val_map_eq_one_iff w v,rep_spec,h,val_map_eq_one_iff w v,
    w.map_pow,w.map_div,hu i hi,hu j hj,div_one,one_pow]
theorem log_prod {ι : Type} (s : Finset ι) (f : ι → ℤᵐ⁰)
    (hn : ∀ i, f i ≠ 0) : (∏ i ∈ s, f i).log = ∑ i ∈ s, (f i).log := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      log_mul (hn a) (Finset.prod_ne_zero_iff.mpr fun i _ => hn i), ih]

variable [Algebra.IsSeparable F K] [IsAlgClosed Ω]

theorem pull_product (x : K) :
    (∏ τ : K →ₐ[F] Ω, pull w v τ x) =
      w (Algebra.norm F x) ^ (Module.finrank F K).factorial := by
  simp only [pull_apply,← map_prod,← w.map_pow]
  apply (val_map_eq_iff w v _ _).mp
  rw [map_prod,map_prod,map_pow,Algebra.norm_eq_prod_embeddings F Ω,
    v.map_pow,map_prod,← Finset.prod_pow]
  exact Finset.prod_congr rfl fun τ _ => rep_spec v τ x

/-- All places above one base place, counted by embeddings (thus
with multiplicities). This uniform formula already includes ramification. -/
theorem pull_sum {x : K} (hx : x ≠ 0) :
    (∑ τ : K →ₐ[F] Ω, (place (pull w v τ)).ord x) =
      (Module.finrank F K).factorial * (place w).ord (Algebra.norm F x) := by
  simp only [ord_place, Finset.sum_neg_distrib]
  rw [← log_prod _ (fun τ : K →ₐ[F] Ω => pull w v τ x)
    (fun τ => (pull w v τ).ne_zero_iff.mpr hx),pull_product,log_pow,nsmul_eq_mul,mul_neg]
end
end CapScaleVal101
#print axioms CapScaleVal101.place
#print axioms CapScaleVal101.pull
#print axioms CapScaleVal101.pull_base
#print axioms CapScaleVal101.pull_away
#print axioms CapScaleVal101.pull_product
#print axioms CapScaleVal101.pull_sum
