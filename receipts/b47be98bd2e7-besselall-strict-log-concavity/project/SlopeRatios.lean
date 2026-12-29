import SlopeSmall
import BesselResult

/-! Weighted monotonicity of the normalized gamma coefficient ratios. -/
namespace BesselSlope
open Bessel BesselGeneral
noncomputable section
set_option maxHeartbeats 3000000

def scalar (t k : ℝ) := 4*(t+k-1/2)/((2*t+k-1)*(t+k))
def T (p : Param) (N k : ℕ) := ratio p.val k (N-k)
def V (p : Param) (N k : ℕ) := gg p N k / (((2*N).choose k):ℝ)

lemma scalar_pos {t k : ℝ} (ht : 0 < t) (hk : 1 ≤ k) : 0 < scalar t k := by
  have h1 : 0 < 2*t+k-1 := by linarith
  have h2 : 0 < t+k-1/2 := by linarith
  have h3 : 0 < t+k := by linarith
  unfold scalar
  positivity

lemma scalar_step {t k : ℝ} (ht : 0 < t) (hk : 1 ≤ k) : scalar t (k+1) ≤ scalar t k := by
  have h1 : 0 < 2*t+k-1 := by linarith
  have h2 : 0 < 2*t+(k+1)-1 := by linarith
  have h3 : 0 < t+k := by linarith
  have h4 : 0 < t+(k+1) := by linarith
  unfold scalar
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hk
  ring_nf
  positivity

lemma ratio_identity {t : ℝ} {k m : ℕ} (ht : 0 < t) (hk : 1 ≤ k) :
    ((k:ℝ)+2*m)*ratio t k m = scalar t k * (r t (m-1) (k+1)/r t m k) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 < t+k-1 := by linarith
  have h2 : 0 < (k:ℝ)+2*m := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have h3 := r_positive ht m k (by omega)
  have h4 := r_positive ht (m-1) (k+1) (by omega)
  have h5 : 0 < 2*t+k-1 := by linarith
  unfold ratio B G scalar
  field_simp


variable (p : Param)
local notation "A" => p.val

lemma T_identity {N k : ℕ} (hk : 1 ≤ k) (hN : k < N) :
    ((2:ℝ)*N-k)*T p N k = scalar A k * (r A (N-(k+1)) (k+1) / r A (N-k) k) := by
  have h := ratio_identity (positive p) (m:=N-k) hk
  rw [Nat.cast_sub hN.le, show (k:ℝ)+2*((N:ℝ)-k)=2*N-k by ring,
    show N-k-1=N-(k+1) by omega] at h
  exact h

lemma T_mono_step {N k : ℕ} (hk : 1 ≤ k) (hN : k+1 < N) :
    ((2:ℝ)*N-((k+1:ℕ):ℝ))*T p N (k+1) ≤ ((2:ℝ)*N-k)*T p N k := by
  rw [T_identity p (by omega) hN, T_identity p hk (by omega)]
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h1 := r_positive (positive p) (N-k) k (by omega)
  have h2 := r_positive (positive p) (N-(k+1)) (k+1) (by omega)
  have h3 := r_positive (positive p) (N-(k+1+1)) (k+1+1) (by omega)
  rw [Nat.cast_add,Nat.cast_one]
  refine mul_le_mul (scalar_step (positive p) hk') ?_ (by positivity)
    (scalar_pos (positive p) hk').le
  rw [div_le_div_iff₀ h2 h1, mul_comm, ← sq]
  have h := antidiagonal p (k-1) (N-(k+1+1))
  rw [show N-(k+1+1)+2=N-k by omega, show k-1+3=k+1+1 by omega,
    show k-1+2=k+1 by omega, show N-(k+1+1)+1=N-(k+1) by omega,
    Nat.sub_add_cancel hk] at h
  exact h

lemma T_mono {N i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j < N) :
    ((2:ℝ)*N-j)*T p N j ≤ ((2:ℝ)*N-i)*T p N i := by
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj' ih =>
    exact (T_mono_step p (by omega) hj).trans (ih (by omega))

lemma V_nonneg (N k : ℕ) : 0 ≤ V p N k := by
  exact div_nonneg (gg_nonneg p N k) (by positivity)

lemma V_succ {N k : ℕ} (hk : 1 ≤ k) (hN : k < N) :
    V p N (k+1) = V p N k * T p N k := by
  have hN' : (k:ℝ) < N := by exact_mod_cast hN
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 < (2:ℝ)*N-k := by linarith
  have hp := positive p
  have h2 : 0 < 2*A+k-1 := by linarith
  have h3 : 0 < (k:ℝ)+2*A-1 := by linarith
  have h4 := r_positive hp (N-k) k (by omega)
  have h5 : (0:ℝ) < (2*N).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have h6 : ((2*N).choose (k+1) : ℝ)
      = (2*N).choose k * ((2:ℝ)*N-k) / (k+1) := by
    rw [eq_div_iff (by positivity)]
    simpa using choose_step (2*N) k
  apply mul_left_cancel₀ h1.ne'
  rw [mul_left_comm _ (V p N k), T_identity p hk hN]
  unfold V gg scalar
  rw [if_pos (by omega : k+1 ≤ N), if_pos hN.le, fr_eq_r p, fr_eq_r p, h6, bb]
  field_simp
  ring

end
end BesselSlope
