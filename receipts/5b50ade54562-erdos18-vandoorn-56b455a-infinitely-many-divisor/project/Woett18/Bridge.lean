import Woett18.Main

/-!
Audit bridge: derive the formal-conjectures statement `Erdos18.erdos_18a`
(google-deepmind/formal-conjectures @ f606af1, FormalConjectures/ErdosProblems/18.lean)
from van Doorn's `SDS.infinitely_many_divisor_representable`.

The three definitions below are copied verbatim (modulo namespace) from
formal-conjectures (`subsetSums`, `Nat.IsPractical`, `Erdos18.practicalH`), because
formal-conjectures pins a different Lean/Mathlib version (v4.33.1) than this file (v4.28.0).
-/

open Filter Real

namespace FCcopy

variable {M : Type*} [AddCommMonoid M]

/-- formal-conjectures `subsetSums`. -/
def subsetSums (A : Set M) : Set M :=
  {n | ∃ B : Finset M, ↑B ⊆ A ∧ n = ∑ i ∈ B, i}

/-- formal-conjectures `Nat.IsPractical`. -/
def IsPractical (n : ℕ) : Prop :=
  ∀ m, m ≤ n → m ∈ subsetSums (n.divisors : Set ℕ)

/-- formal-conjectures `Erdos18.practicalH`. -/
noncomputable def practicalH (n : ℕ) : ℕ :=
  Finset.sup (Finset.Icc 1 n) fun m =>
    sInf {k | ∃ D : Finset ℕ, D ⊆ n.divisors ∧ D.card = k ∧ m ∈ subsetSums (D : Set ℕ)}

/-- The formal-conjectures statement `Erdos18.erdos_18a`, proved from van Doorn's theorem. -/
theorem erdos_18a :
    ∃ C : ℝ, 0 < C ∧ ∃ᶠ m in atTop, IsPractical m ∧
      (practicalH m : ℝ) < (log (log m)) ^ C := by
  refine ⟨3, by norm_num, ?_⟩
  rw [Filter.frequently_atTop]
  intro a
  have hc0 : 0 < SDS.c0 := SDS.c0_pos
  obtain ⟨n, hNn, hrep⟩ :=
    SDS.infinitely_many_divisor_representable (max a ⌈exp (exp (SDS.c0 + 1))⌉₊)
  have hna : a ≤ n := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hNn)
  have hbig : exp (exp (SDS.c0 + 1)) < (n : ℝ) :=
    Nat.lt_of_ceil_lt (lt_of_le_of_lt (le_max_right _ _) hNn)
  have hlogn : exp (SDS.c0 + 1) < log n := by
    have := Real.log_lt_log (exp_pos _) hbig
    rwa [Real.log_exp] at this
  have hL : SDS.c0 + 1 < log (log n) := by
    have := Real.log_lt_log (exp_pos _) hlogn
    rwa [Real.log_exp] at this
  set L := log (log (n : ℝ)) with hLdef
  have hLpos : 0 < L := by linarith
  refine ⟨n, hna, ?_, ?_⟩
  · -- practicality
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact ⟨∅, by simp, by simp⟩
    · obtain ⟨F, hF, -, hsum⟩ := hrep m hm0 hm
      exact ⟨F, Finset.coe_subset.mpr hF, hsum.symm⟩
  · -- the bound on h(n)
    have hK : practicalH n ≤ ⌊SDS.c0 * L ^ 2⌋₊ := by
      apply Finset.sup_le
      intro m hm
      rw [Finset.mem_Icc] at hm
      obtain ⟨F, hF, hcard, hsum⟩ := hrep m hm.1 hm.2
      refine le_trans (Nat.sInf_le ⟨F, hF, rfl, F, Set.Subset.rfl, hsum.symm⟩) ?_
      exact Nat.le_floor hcard
    have h1 : (practicalH n : ℝ) ≤ SDS.c0 * L ^ 2 := by
      calc (practicalH n : ℝ) ≤ (⌊SDS.c0 * L ^ 2⌋₊ : ℝ) := by exact_mod_cast hK
        _ ≤ SDS.c0 * L ^ 2 := Nat.floor_le (by positivity)
    have h3 : L ^ (3 : ℝ) = L ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h3]
    have hL2 : 0 < L ^ 2 := by positivity
    have : SDS.c0 * L ^ 2 < L ^ 3 := by
      have : L ^ 3 = L * L ^ 2 := by ring
      rw [this]
      exact mul_lt_mul_of_pos_right (by linarith) hL2
    linarith

end FCcopy

#print axioms SDS.infinitely_many_divisor_representable
#print axioms FCcopy.erdos_18a
