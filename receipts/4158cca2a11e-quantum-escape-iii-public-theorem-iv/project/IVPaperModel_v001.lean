/- Euclidean nearest neighbours and the unfiltered observable in the paper.
   This file imports no transport theorem. -/
module
public import IVHopping_v001
@[expose] public section
noncomputable section
open MeasureTheory OAI.Anderson
open scoped ENNReal lp
set_option autoImplicit false
namespace IV.Paper
variable {d : ℕ}

def length₂ (x : Site d) : ℝ := Real.sqrt (∑ j, (x j : ℝ)^2)

theorem unit_iff (z : Site d) : length₂ z = 1 ↔ ∑ j, (z j)^2 = (1 : ℤ) := by
  rw [length₂, Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num), one_pow]
  exact_mod_cast Iff.rfl

def vector : (Fin d ⊕ Fin d) → Site d
  | .inl j => basisVector j
  | .inr j => -basisVector j

theorem vector_inj : Function.Injective (vector (d := d)) := by
  intro u v h
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      by_cases e : i = j
      · rw [e]
      · have eq := congrFun h i
        simp [vector, basisVector, e] at eq
    | inr j =>
      have eq := congrFun h i
      by_cases e : i = j <;> norm_num [vector, basisVector, Pi.single_apply, e] at eq
  | inr i =>
    cases v with
    | inl j =>
      have eq := congrFun h i
      by_cases e : i = j <;> norm_num [vector, basisVector, Pi.single_apply, e] at eq
    | inr j =>
      by_cases e : i = j
      · rw [e]
      · have eq := congrFun h i
        simp [vector, basisVector, e] at eq

theorem vector_unit (u : Fin d ⊕ Fin d) : length₂ (vector u) = 1 := by
  rw [unit_iff]
  cases u <;> simp [vector, basisVector, Pi.single_apply, ite_pow]

theorem unit_vector {z : Site d} (hz : length₂ z = 1) : z ∈ Set.range vector := by
  have h := (unit_iff z).mp hz
  obtain ⟨i, hi, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  have hle : (z i)^2 ≤ 1 :=
    (Finset.single_le_sum (f := fun j => (z j)^2) (fun _ _ => sq_nonneg _) hi).trans_eq h
  have hsq : (z i)^2 = 1 := by
    have := sq_nonneg (z i)
    omega
  have rem : ∑ j ∈ Finset.univ.erase i, (z j)^2 = 0 := by
    have H := Finset.sum_erase_add Finset.univ (fun j => (z j)^2) hi
    omega
  have off (j : Fin d) (hne : j ≠ i) : z j = 0 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp rem
      j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
    exact sq_eq_zero_iff.mp h0
  rcases sq_eq_one_iff.mp hsq with hp|hm
  · refine ⟨Sum.inl i, ?_⟩
    ext j
    by_cases e : j = i
    · subst j; simp [vector, basisVector, hp]
    · simp [vector, basisVector, e, off j e]
  · refine ⟨Sum.inr i, ?_⟩
    ext j
    by_cases e : j = i
    · subst j; simp [vector, basisVector, hm]
    · simp [vector, basisVector, e, off j e]

/-- In particular no neighbour is omitted or counted twice. -/
theorem nearest (l : ℝ) (ω : Configuration d) (f : StateSpace d) (x : Site d) :
    plusH l ω f x =
      (∑' y : Site d, {z | length₂ (z - x) = 1}.indicator f y) +
        (l * potential ω x : ℂ) * f x := by
  let S : Set (Site d) := {z | length₂ (z - x) = 1}
  let g : Fin d ⊕ Fin d → Site d := fun i => x + vector i
  have hi : Function.Injective g := fun _ _ he => vector_inj (add_left_cancel he)
  have hr : Function.support (S.indicator f) ⊆ Set.range g := by
    intro y hy
    have h : y ∈ S := by
      by_contra hn
      exact hy (Set.indicator_of_notMem hn _)
    obtain ⟨u, hu⟩ := unit_vector (z := y - x) h
    exact ⟨u, by unfold g; rw [hu, add_sub_cancel]⟩
  have hin (u : Fin d ⊕ Fin d) : g u ∈ S := by
    change length₂ (x + vector u - x) = 1
    rw [add_sub_cancel_left, vector_unit]
  rw [plusH_apply, ← hi.tsum_eq hr, tsum_fintype, Fintype.sum_sum_type, Finset.sum_add_distrib]
  simp only [Set.indicator_of_mem (hin _)]
  rfl

theorem total_probability (l t : ℝ) (ω : Configuration d) :
    ∑' x, ‖wave l t ω x‖^2 = 1 := by
  let +nondep : NormedAlgebra ℚ (StateSpace d →L[ℂ] StateSpace d) :=
    .restrictScalars ℚ ℂ _
  have hs : star (((-t:ℝ):ℂ)*Complex.I) = -(((-t:ℝ):ℂ)*Complex.I) := by simp
  have hu := NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    ((hamiltonian_isSelfAdjoint l ω).smul_mem_skewAdjoint hs)
  have hn := ContinuousLinearMap.norm_map_of_mem_unitary hu (lp.single 2 0 (1:ℂ))
  rw [lp.norm_single (by norm_num), norm_one] at hn
  have e := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal)
    (NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • hamiltonian l ω)
      (lp.single 2 0 (1 : ℂ)))
  rw [hn] at e
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_ofNat, one_pow] at e
  simp_rw [same_site_mass]
  exact e.symm

def mass (l t : ℝ) (S : Set (Site d)) (ω : Configuration d) : ℝ :=
  ∑' x, S.indicator (fun y => ‖wave l t ω y‖^2) x

/-- Main-text convention, with one pair of radii and one positive probability
    lower bound for every disorder parameter and every prescribed late time. -/
def TheoremIV (d : ℕ) : Prop :=
  ∃ a b p δ : ℝ, 0 < a ∧ a < b ∧ 0 < p ∧ 0 < δ ∧
    ∀ l : ℝ, 0 < l → l < δ → ∀ t : ℝ, 41 / l^8 ≤ t →
      p ≤ ∫ ω, mass l t {x : Site d | a * (Real.sqrt t / l) < length₂ x ∧
        length₂ x ≤ b * (Real.sqrt t / l)} ω ∂disorderLaw d

#print TheoremIV
#print axioms nearest
#print axioms total_probability
end IV.Paper
