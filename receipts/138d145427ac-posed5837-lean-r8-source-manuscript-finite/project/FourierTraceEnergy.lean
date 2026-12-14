import FourierTraceBound
import EnergyTrace

/-! §5. Recover (9) in the normalization K = sqrt(s log(2N)).
The sole analytic input is the estimate for inverse traces in §2. -/
noncomputable section
open Polynomial Trinomial.FiniteApplication Trinomial.Residues
namespace Trinomial.FourierTrace

variable {p N k n : ℕ} {s : ℤ} {A : ℤ[X]}

lemma real_trace (Z : Multiset ℂ) {j : ℕ} (hj : 0 < j) :
    reciprocalTrace Z j = (inverseTrace Z j).re := by
  rw [reciprocalTrace,if_neg (by exact_mod_cast hj.ne'),Int.natAbs_natCast]
  change _ = Complex.reAddGroupHom _
  rw [inverseTrace,map_multiset_sum, Multiset.map_map]
  rfl

private lemma large_log {m : ℕ} (hm : 0 < m) : (1:ℝ)/2 ≤ Real.log (2*m) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ : (2:ℝ) ≤ 2*m := by linarith
  exact le_trans (by linarith : (1:ℝ)/2 ≤ Real.log 2)
    (Real.log_le_log (by norm_num) h₂)

private lemma log_growth {m : ℕ} (hm : 0 < m) :
    (12:ℝ) + 8*Real.log (3*m) ≤ 48*Real.log (2*m) := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  have h' := Real.log_le_log (show (0:ℝ) < 3*m by positivity)
    (show (3:ℝ)*m ≤ 2*(2*m) by linarith)
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (2:ℝ)*m ≠ 0)] at h'
  linarith [large_log hm,Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

def scale (A : ℤ[X]) (N : ℕ) : ℝ :=
  Real.sqrt (Real.exp 6 * 7) * Real.sqrt (A.natDegree * Real.log (2*N))

theorem T_energy (ha : Side p s N k A)
    (h1 : ∀ j : ℕ, 0 < j → ‖inverseTrace (cpoly A).roots j‖^2 ≤
      Real.exp 6*j*A.natDegree*(3+Real.log (2*A.natDegree))) (j : ℕ) :
    |reciprocalTrace (cpoly A).roots j| ≤ scale A N * Real.sqrt j := by
  rcases j.eq_zero_or_pos with rfl | hj
  · simp [reciprocalTrace]
  rw [real_trace _ hj]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hs : (0:ℝ) < A.natDegree := by exact_mod_cast ha.pos
  have hN := large_log (ha.pos.trans_le ha.small)
  have hL : Real.log (2*A.natDegree) ≤ Real.log (2*N) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.mul_le_mul_left 2 ha.small
  have h : 3+Real.log (2*A.natDegree) ≤ 7*Real.log (2*N) := by linarith
  have h' := (h1 j hj).trans (mul_le_mul_of_nonneg_left h (by positivity))
  have hz := Real.sqrt_le_sqrt h'
  rw [Real.sqrt_sq (norm_nonneg _)] at hz
  unfold scale
  have h0 : 0 ≤ Real.log (2*N) := by linarith
  rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
  rw [show Real.exp 6 * 7 * (A.natDegree * Real.log (2*N)) * j =
    Real.exp 6*j*A.natDegree*(7*Real.log (2*N)) by ring]
  exact hz

theorem estimate9 (hr : (p,s,N,k) ∈ remaining)
    (ha : Side p s N k A) (hn : 0 < n) :
    |convolution (reciprocalTrace (cpoly A).roots) n + offset A| ≤
      48 * scale A N * Real.sqrt n * Real.log (2*n) := by
  have hk : 0 ≤ scale A N := by unfold scale; positivity
  refine (formula9 hr ha hn hk (T_energy ha (fun _ hj => energy_trace hr ha hj))).trans ?_
  convert mul_le_mul_of_nonneg_left (log_growth hn)
    (by positivity : 0 ≤ scale A N * Real.sqrt n) using 1
  ring

#print axioms estimate9
end Trinomial.FourierTrace
