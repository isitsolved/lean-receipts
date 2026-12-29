import Bessel

/-! The ratios of the coefficient array, in their antidiagonal order. -/
namespace BesselSlope
open Bessel
noncomputable section
set_option maxHeartbeats 2400000

/-- Here t = ν+1 and r t m k denotes r_k(m). -/
def G (t : ℝ) (k m : ℕ) : ℝ :=
  (t+k-1)*(t+k)*r t m k / r t (m-1) (k+1)

def E (t k : ℝ) := (t+k)/(t+k-2)
def C (k m : ℝ) := k*(k+2*m-1)/(m*(k+1))
def B (t k m : ℝ) :=
  4*(t+k-1/2)*(t+k-1)/((2*t+k-1)*(k+2*m))
def R (t k m : ℝ) :=
  (k+1)^2/(k*(k+2))*((k+2*m)/(k+2*m-1))*(1-2/(5*t))

variable {t : ℝ}

lemma G_pos (ht : 0 < t) {k m : ℕ} (hk : 1 ≤ k) :
    0 < G t k m := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 < t+k-1 := by linarith
  have h2 := r_positive ht m k (by omega)
  have h3 := r_positive ht (m-1) (k+1) (by omega)
  unfold G
  positivity

lemma G_one_left (ht : 0 < t) {m : ℕ} (hm : 1 ≤ m) : G t 1 m = 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  unfold G
  have h := r_positive ht i 2 (by omega)
  rw [step t i 0, show r t (i+1) 0 = 0 from by simp [r]]
  simp only [Nat.succ_sub_one, Nat.cast_one, Nat.cast_zero, add_zero, add_sub_cancel_right,
    zero_add, show 1 + 1 = (2:ℕ) from rfl]
  field_simp

lemma G_one_right (ht : 0 < t) (k : ℕ) :
    G t k 1 = k * (t+k-1) / t := by
  unfold G
  rw [r1 ht, show 1-1=(0:ℕ) from rfl, r]
  field_simp

lemma E_ge_one (ht : 0 < t) {k : ℝ} (hk : 2 ≤ k) : 1 ≤ E t k := by
  unfold E
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma G_step₁ (ht : 0 < t) {k : ℕ} (hk : 1 ≤ k) :
    G t (k+1) 1 = 1 + E t (k+1) * G t k 1 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h : 0 < t+k-1 := by linarith
  rw [G_one_right ht, G_one_right ht]
  unfold E
  push_cast
  rw [show t+((k:ℝ)+1)-2 = t+k-1 by ring]
  field_simp
  ring

lemma G_step (ht : 0 < t) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    G t (k+1) (m+1) = 1 + E t (k+1) * G t k (m+1) * (1 - 1 / G t (k+2) m) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h : 0 < t+k-1 := by linarith
  have rA := r_positive ht m (k+1) (by omega)
  have rB := r_positive ht m (k+2) (by omega)
  have rC := r_positive ht (m-1) (k+3) (by omega)
  have hrec : r t m (k+2) = r t m (k+1) +
      r t (m-1) (k+3) / ((t+k+1)*(t+k+2)) := by
    have hrec := step t (m-1) (k+1)
    rw [Nat.sub_add_cancel hm] at hrec
    push_cast at hrec
    rw [show t+k+1=t+((k:ℝ)+1) by ring, show t+k+2=t+((k:ℝ)+1)+1 by ring]
    exact hrec
  have hh : 1 - 1/G t (k+2) m = r t m (k+1)/r t m (k+2) := by
    unfold G
    push_cast
    rw [show t+((k:ℝ)+2)-1 = t+k+1 by ring, show t+((k:ℝ)+2) = t+k+2 by ring]
    field_simp
    field_simp at hrec
    linarith only [hrec]
  rw [hh]
  unfold E G
  rw [step t m k, Nat.add_sub_cancel]
  push_cast
  rw [show t+((k:ℝ)+1)-2 = t+k-1 by ring, show t+((k:ℝ)+1)-1=t+k by ring,
      show t+((k:ℝ)+1)=t+k+1 by ring]
  field_simp
  ring

end
end BesselSlope
