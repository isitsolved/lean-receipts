import RationalTail8Bridge

/-!
§§11–12. The amplification in the interpolation, the differenced local
errors and the polynomial growth constants are each at most exponential
in h. Keep the geometric factor (24h/T)^h separate.
-/
noncomputable section
open Trinomial.ResidueRecovery Trinomial.CommutatorError
namespace Trinomial.RationalTail

def interpolationBase : ℝ := 38 * 678 * ((2*Real.exp 1*29)^18)^2
def growthBase : ℝ := 512 * Real.exp 1
def tailBase : ℝ := growthBase * 4 * 120
def residueBase : ℝ := interpolationBase * tailBase

lemma cost_le {h A : ℕ} (hh : 0 < h) (ha : A ≤ h) {e : ℝ} (he : 0 ≤ e) :
    cost h A e ≤ interpolationBase^h * e := by
  have h2 : (h:ℝ) ≤ 2^h := by exact_mod_cast (Nat.lt_two_pow_self (n:=h)).le
  have h38 : (↑(12*h+6*A:ℕ):ℝ)+1 ≤ 38^h := by
    calc
      _ ≤ 19*(h:ℝ) := by exact_mod_cast (show 12*h+6*A+1 ≤ 19*h by omega)
      _ ≤ 19^h * (2:ℝ)^h :=
        mul_le_mul (le_self_pow₀ (by norm_num) hh.ne') h2 (by positivity) (by positivity)
      _ = 38^h := by rw [← mul_pow]; norm_num
  have h678 : (339:ℝ)*h ≤ 678^h := by
    rw [show (678:ℝ) = 339*2 by norm_num,mul_pow]
    exact mul_le_mul (le_self_pow₀ (by norm_num) hh.ne') h2 (by positivity) (by positivity)
  have hg : ((2*Real.exp 1*29)^(12*h+6*A))^2 ≤ (((2*Real.exp 1*29)^18)^2)^h := by
    rw [← pow_mul,← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (by linarith [Real.add_one_le_exp 1]) (by omega)
  unfold cost
  calc
    _ ≤ 38^h * e * 678^h * (((2*Real.exp 1*29)^18)^2)^h := by gcongr
    _ = _ := by unfold interpolationBase; rw [mul_pow (38*678:ℝ),mul_pow (38:ℝ)];ring

lemma local_le {r T : ℕ} (hT : (T:ℝ) ≤ 4^(r+1)) {E δ : ℝ} (hE : 0 ≤ E) (hδ : 0 ≤ δ) :
    (2*(T:ℝ)+1)*(T*E*2^(r+1)) + 2^r*(12*E) + 2^(r+1)*δ ≤
      192^(r+1)*(E+δ) := by
  let h := r+1
  have ht : 2*(T:ℝ)+1 ≤ 12^h := by
    calc
      _ ≤ 3*(4:ℝ)^h := by
        have h4 : (1:ℝ) ≤ 4^h := one_le_pow₀ (by norm_num)
        change (T:ℝ) ≤ 4^h at hT
        linarith
      _ ≤ 3^h*(4:ℝ)^h :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by unfold h;omega)) (by positivity)
      _ = 12^h := by rw [← mul_pow];norm_num
  have h1 : (2*(T:ℝ)+1)*(T*E*2^(r+1)) ≤ 96^h*E := by
    calc
      _ ≤ 12^h*(4^h*E*2^h) := by gcongr
      _ = _ := by rw [show (96:ℝ) = 12*(4*2) by norm_num,mul_pow,mul_pow]; ring
  have h2 : (2:ℝ)^r*(12*E) ≤ 96^h*E := by
    rw [← mul_assoc,show (96:ℝ) = 2*48 by norm_num,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by unfold h;omega))
        (le_trans (by norm_num : (12:ℝ) ≤ 48) (le_self_pow₀ (by norm_num)
          (by unfold h;omega))) (by norm_num) (by positivity)) hE
  have h3 : (2:ℝ)^(r+1)*δ ≤ 192^h*δ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hδ
  rw [mul_add]
  refine add_le_add ((add_le_add h1 h2).trans ?_) h3
  rw [← two_mul,← mul_assoc,show (192:ℝ) = 2*96 by norm_num,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)) hE

lemma outer_le {H h T : ℕ} (hh : H+4 ≤ h) (hT : (T:ℝ) ≤ 4^h)
    {U c t : ℝ} (hU : 0 ≤ U) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    outerCost H T (2^H) U c t ≤ (4*U+c*(1+t))*growthBase^h := by
  have hb : 64 ≤ growthBase := by unfold growthBase;linarith [Real.add_one_le_exp 1]
  have h1 : (T:ℝ)^3 ≤ growthBase^h := by
    refine (pow_le_pow_left₀ (by positivity) hT 3).trans ?_
    rw [← pow_mul,pow_mul']
    exact pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) _
  have h2 : (2:ℝ)^H*(128*Real.exp 1)^(H+4)*2^(H+4) ≤ growthBase^h := by
    calc
      _ ≤ (2:ℝ)^h*(128*Real.exp 1)^h*2^h := by
        gcongr <;> first | omega | linarith [Real.add_one_le_exp 1]
      _ = _ := by
        rw [← mul_pow,← mul_pow]
        congr 1
        unfold growthBase
        ring
  have h3 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=h) (by linarith : 1 ≤ growthBase)) ht
  unfold outerCost
  push_cast
  rw [add_mul,mul_assoc c,add_mul (1:ℝ),one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add h2 (by simpa using h3)) hc)

#print axioms cost_le
#print axioms local_le
#print axioms outer_le
end Trinomial.RationalTail
