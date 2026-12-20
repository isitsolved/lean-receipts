import A49.Pair
import OqpA49.WeightEnumerators

/-!
# Necessary conditions at the two ranks above the known construction
-/

noncomputable section
namespace A49
open OqpA49 Matrix
open scoped BigOperators ComplexOrder

variable {K : ℕ} {P : Op 7}

/-- The seven summands of the one-body enumerator are equal. -/
theorem weight_one_uniform (hp : IsQuantumCode 7 K P) (hK : 25 ≤ K) (i : Fin 7) :
    weightA P 1 = (K : ℝ) ^ 2 * (7 * blochNormSq P K i) := by
  rw [weightA_one_eq_sum_bloch P (by omega : K ≠ 0)]
  have hsum : ∑ j : Fin 7, blochNormSq P K j =
      ∑ _j : Fin 7, blochNormSq P K i :=
    Finset.sum_congr rfl fun j _ => uniform_seven hp hK j i
  rw [hsum]
  simp

/-- The bound is for every individual site. -/
theorem bloch_25 (hp : IsQuantumCode 7 25 P) (i : Fin 7) :
    blochNormSq P 25 i ≤ 5 / 413 := by
  have h := rains_identity_7 hp
  rw [weight_one_uniform hp le_rfl i] at h
  norm_num at h
  linarith

theorem bloch_26 (hp : IsQuantumCode 7 26 P) (i : Fin 7) :
    blochNormSq P 26 i ≤ 1 / 217 := by
  have h := rains_identity_7 hp
  rw [weight_one_uniform hp (by decide) i] at h
  norm_num at h
  linarith

/-- At rank 25 the common nullspace has dimension at least 16
on the full physical space, including both identity factors. -/
theorem pair_space_25 (hp : IsQuantumCode 7 25 P) {i j : Fin 7} (hij : i ≠ j) :
    ∃ S : Submodule ℂ (QubitIdx 7 → ℂ), 16 ≤ Module.finrank ℂ S ∧
      ∀ x ∈ S, ∀ p : Fin 4,
        missing i P (response P 25 i) *ᵥ (gate j p *ᵥ x) = 0 ∧
        missing j P (response P 25 j) *ᵥ (gate i p *ᵥ x) = 0 := by
  have hi := code_detects (n := 6) hp (by decide) i
  have hj := code_detects (n := 6) hp (by decide) j
  have hg : 0 < gap (response P 25 i) := by
    rw [gap_response]
    linarith [bloch_25 hp i]
  have he : gap (response P 25 i) = gap (response P 25 j) := by
    rw [gap_response, gap_response, uniform_twenty_five hp i j]
  obtain ⟨S, hd, hs⟩ := common_pair_space (n := 6) hij hi hj hg he hp.trace_eq
  refine ⟨S, ?_, hs⟩
  have hc : Fintype.card (QubitIdx (6+1)) = 128 := by simp [QubitIdx]
  rw [hc] at hd
  exact Nat.le_of_add_le_add_left (show 384 + 16 ≤ 384 + Module.finrank ℂ S from hd)

end A49
end
