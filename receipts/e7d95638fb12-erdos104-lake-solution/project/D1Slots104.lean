import D1Step104

namespace Erdos104D1
open Finset
noncomputable section

def count4 (b : ℕ) := Fintype.card (Label b b)
def spanPrice (b : ℕ) : ℝ := (count4 b:ℝ)*scale 0 b 0
def factor (b : ℕ) := 6*(8*b+2)
def chunk (b : ℕ) : ℝ := 1+(spanPrice b+4*b)+(spanPrice b+4*b)
def boost (b : ℕ) : ℝ := 8*(8*(b:ℝ)+2)+32*(b+2)
def allowance (b : ℕ) : ℝ := 400 + 400 * boost b * factor b * chunk b

theorem chunk_one (b : ℕ) : 1 ≤ chunk b := by
  have h : 0 ≤ spanPrice b := mul_nonneg (Nat.cast_nonneg _) (scale_pos _ _ _).le
  unfold chunk
  linarith

theorem boost_pos (b : ℕ) : 0 < boost b := by unfold boost; positivity

theorem allowance_good (b : ℕ) : 400 ≤ allowance b := by
  have c : 0 < chunk b := lt_of_lt_of_le zero_lt_one (chunk_one b)
  exact le_add_of_nonneg_right (by have := boost_pos b;positivity)

theorem slots4 {r b : ℕ} (hr : 0<r) (a : b=20*r) :
    2*(r^2*(box (8*b)).card) ≤ Fintype.card (Label b b) := by
  simp only [box,card_product,card_range,Label,Fintype.card_prod,Fintype.card_fin]
  rw [a]
  have t : 8*(20*r)+1 ≤ 161*r := by omega
  calc
    _ ≤ 2*(r^2*((161*r)*(161*r))) := by gcongr
    _ = 51842*r^4 := by ring
    _ ≤ 160000*r^4 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem slots3 {r b d : ℕ} (hr : 0<r) (a : d=factor b*r) :
    2*(r^2*(strip (8*b) (depth (8*b) (8*d))).card) ≤ Fintype.card (Label d 1) := by
  simp only [Label,Fintype.card_prod,Fintype.card_fin]
  have dp : 0 < d := by rw [a];unfold factor;positivity
  have y : depth (8*b) (8*d)+1 ≤ 9*(8*b+2)*d := by
    unfold depth
    have t : 0 < (8*b+2)*d := by positivity
    linarith only [t]
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (strip_bound _ _))).trans ?_
  calc
    _ ≤ 2*(r^2*(2*(8*b+2)*(9*(8*b+2)*d))) := by gcongr;omega
    _ = _ := by rw [a];unfold factor;ring

theorem boost_scale {b d : ℕ} (hd : 0<d) :
    scale b d (depth (8*b) (8*d)) ≤ boost b * d := by
  unfold scale boost depth
  push_cast
  have r : (1:ℝ) ≤ d := by exact_mod_cast hd
  linarith only [mul_le_mul_of_nonneg_left r (show 0 ≤ (b:ℝ)+1 by positivity)]

theorem high_first {r b : ℕ} (hr : 0<r) (a : b=20*r) {B : ℝ} (p : 0 ≤ B) :
    400*(scale 0 b 0 * B) ≤ r*(300000*B) := by
  have r0 : (1:ℝ) ≤ r := by exact_mod_cast hr
  unfold scale
  rw [a]
  push_cast
  linarith only [p,mul_le_mul_of_nonneg_right r0 p]

theorem high_next {r b d : ℕ} (hr : 0<r) (a : d=factor b*r) {B : ℝ} (p : 0 ≤ B) :
    400*(scale b d (depth (8*b) (8*d)) * (chunk b * B)) ≤ r*(allowance b*B) := by
  have h := boost_scale (b:=b) (d:=d) (by rw [a];unfold factor;positivity)
  have c : 0 < chunk b := lt_of_lt_of_le zero_lt_one (chunk_one b)
  have t := mul_le_mul_of_nonneg_right h (mul_nonneg c.le p)
  rw [a,Nat.cast_mul] at t
  rw [a,allowance]
  linarith only [t,mul_nonneg (Nat.cast_nonneg r) p]

end
end Erdos104D1
#print axioms Erdos104D1.slots3
#print axioms Erdos104D1.high_next
