import PermSets

/-! Passing from the combinatorial count to an explicit O(n⁻⁴)
error in the probability. -/

open Filter
noncomputable section
namespace Blockwise

private theorem scaled_remainder {k n a x : ℕ} (hkn : k+3 ≤ n) (hn : n ≤ 2*k)
    (ha : a ≤ 8*k) (hx : k^2*x ≤ 5376*k.factorial) :
    n^4*(a*x) ≤ 688128*n.factorial := by
  have hf : k^3*k.factorial ≤ n.factorial := by
    calc
      _ = k * (k * (k * k.factorial)) := by ring
      _ ≤ (k+3) * ((k+2) * ((k+1) * k.factorial)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega)))
      _ = (k+3).factorial := by rw [Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ]
      _ ≤ _ := Nat.factorial_le hkn
  calc
    _ ≤ (2*k)^4 * (8*k*x) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hn 4) (Nat.mul_le_mul_right x ha)
    _ = 128 * k^3 * (k^2*x) := by ring
    _ ≤ 128 * k^3 * (5376*k.factorial) := Nat.mul_le_mul_left _ hx
    _ = 688128 * (k^3*k.factorial) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hf

theorem main_reduction
    (count : ∀ n : ℕ, 14 ≤ n →
      let main := 2*(n+1)*(simples (n-3)).card + 6*(n-4)*(simples (n-4)).card
      main ≤ (event n).card ∧ (event n).card ≤ main + (tailSet n).card +
        2*(n-3)*(broad (n-3)).card + 6*(n-4)*(broad (n-4)).card + 8*(event (n-3)).card) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |probability n - (2*((n:ℝ)+1)*((simples (n-3)).card:ℝ) +
        6*((n:ℝ)-4)*((simples (n-4)).card:ℝ))/(n.factorial:ℝ)| ≤ C/(n:ℝ)^4 := by
  refine ⟨3000000,?_⟩
  filter_upwards [eventually_ge_atTop 14] with n hn
  let main := 2*(n+1)*(simples (n-3)).card + 6*(n-4)*(simples (n-4)).card
  have hlo : main ≤ (event n).card := (count n hn).1
  have hhi : n^4*((event n).card-main) ≤ 3000000*n.factorial := by
    have h₀ := (count n hn).2
    have ht := tail_bound n hn
    have hb := scaled_remainder (k:=n-3) (n:=n) (a:=2*(n-3)) (by omega) (by omega)
      (by omega) (broad_bound _ (by omega))
    have hc := scaled_remainder (k:=n-4) (n:=n) (a:=6*(n-4)) (by omega) (by omega)
      (by omega) (broad_bound _ (by omega))
    have he := scaled_remainder (k:=n-3) (n:=n) (a:=8) (by omega) (by omega)
      (by omega) (event_bound (by omega))
    have h := Nat.mul_le_mul_left (n^4) h₀
    simp only [Nat.mul_add] at h
    rw [Nat.mul_sub]
    unfold main
    simp only [Nat.mul_add]
    omega
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hmain : (main:ℝ) =
      2*((n:ℝ)+1)*((simples (n-3)).card:ℝ) + 6*((n:ℝ)-4)*((simples (n-4)).card:ℝ) := by
    unfold main
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 4 ≤ n by omega),
      Nat.cast_ofNat,Nat.cast_one]
  rw [probability,← hmain,← sub_div,← Nat.cast_sub hlo,abs_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ hf (by positivity),mul_comm _ ((n:ℝ)^4)]
  exact_mod_cast hhi

end Blockwise
end

#print axioms Blockwise.main_reduction

