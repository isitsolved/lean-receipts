import BesselResult
import PackTerms

namespace Pack
open Finset BesselGeneral E
noncomputable section
set_option maxHeartbeats 1000000
variable (u v : ℝ)
@[simp] theorem vc (n : ℕ) : val u v (c n) = n := rfl
@[simp] theorem vx : val u v x = u := rfl
@[simp] theorem vy : val u v y = v := rfl
@[simp] theorem vadd (a b : E) : val u v (a+b) = val u v a + val u v b := rfl
@[simp] theorem vmul (a b : E) : val u v (a*b) = val u v a * val u v b := rfl
@[simp] theorem vneg (a : E) : val u v (-a) = -val u v a := rfl
theorem vpow (a : E) (n : ℕ) : val u v (pow a n) = val u v a ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => rw [pow,vmul,ih,pow_succ]
theorem vprod (f : ℕ → E) (n : ℕ) :
    val u v (Pack.prod f n) = ∏ j ∈ range n, val u v (f j) := by
  induction n with
  | zero => simp [Pack.prod]
  | succ n ih => rw [Pack.prod,vmul,ih,prod_range_succ]
theorem vsum (f : ℕ → E) (n : ℕ) :
    val u v (Pack.sum f n) = ∑ j ∈ range n, val u v (f j) := by
  induction n with
  | zero => simp [Pack.sum]
  | succ n ih => rw [Pack.sum,vadd,ih,sum_range_succ]
theorem vchoose (n i : ℕ) : choose n i = Nat.choose n i := by
  induction n generalizing i with
  | zero => cases i <;> simp [choose]
  | succ n ih =>
    cases i with
    | zero => simp [choose]
    | succ i => rw [choose,ih,ih,Nat.choose_succ_succ]
theorem vsign (i : ℕ) (a : E) : val u v (sign i a) = (-1:ℝ)^i * val u v a := by
  unfold sign
  by_cases h : i % 2 = 0
  · rw [if_pos h, (Nat.even_iff.mpr h).neg_one_pow,one_mul]
  · rw [if_neg h, (Nat.odd_iff.mpr (show i%2=1 by omega)).neg_one_pow,neg_one_mul,vneg]

def R (z : ℝ) (n : ℕ) := ∏ j ∈ range n, (z + j)
def D (z : ℝ) (n : ℕ) := (n.factorial:ℝ) * ∏ j ∈ range n, (z+j)^(n/(j+1))

theorem pp {f : ℕ → ℝ} {n : ℕ} (h : ∀ j, 0 < f j) : 0 < ∏ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ]; exact mul_pos ih (h n)
theorem rpos {z : ℝ} (h : 0 < z) (n : ℕ) : 0 < R z n :=
  by apply pp; intro j; positivity
theorem dpos {z : ℝ} (h : 0 < z) (n : ℕ) : 0 < D z n := by
  apply mul_pos (by exact_mod_cast Nat.factorial_pos n)
  exact by apply pp; intro j; positivity
theorem d_extend (z : ℝ) {i n : ℕ} (hi : i ≤ n) :
    D z i = (i.factorial:ℝ) * ∏ j ∈ range n, (z+j)^(i/(j+1)) := by
  unfold D
  congr 1
  apply prod_subset (range_subset_range.mpr hi)
  intro j _ hj
  rw [Nat.div_eq_of_lt (by simp only [mem_range] at hj; omega),pow_zero]
theorem r_extend (z : ℝ) {i n : ℕ} (hi : i ≤ n) :
    R z i = ∏ j ∈ range n, (z+j)^(if j < i then 1 else 0 : ℕ) := by
  have h := prod_subset (range_subset_range.mpr hi)
    (f:=fun j => (z+j)^(if j < i then 1 else 0 : ℕ))
    (fun j _ hj => by simp only [mem_range] at hj; simp [hj])
  rw [←h]
  exact prod_congr rfl (fun j hj => by simp [mem_range.mp hj])

theorem gap_val {a : E} {z : ℝ} (ha : val u v a = z) {n i l : ℕ}
    (hi : i ≤ n) (hl : l ≤ i) :
    val u v (gap a n i l) * i.factorial * D z (n-i) * R z l = D z n := by
  have hf : ((n.choose i:ℝ) * i.factorial) * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  simp only [gap,vmul,vc,vprod,vpow,vadd,ha,vchoose]
  rw [d_extend z (Nat.sub_le n i), r_extend z (hl.trans hi)]
  let g := fun j => (z+j)^(n/(j+1)-(n-i)/(j+1)-(if j < l then 1 else 0))
  let e := fun j => (z+j)^((n-i)/(j+1))
  let r := fun j => (z+j)^(if j < l then 1 else 0 : ℕ)
  have hprod : (∏ j ∈ range n, g j) * (∏ j ∈ range n, e j) * (∏ j ∈ range n, r j)
      = ∏ j ∈ range n, (z+j)^(n/(j+1)) := by
    rw [←prod_mul_distrib,←prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    dsimp only [g,e,r]
    rw [←pow_add,←pow_add]
    congr 1
    split
    · rename_i hj
      have h := Nat.div_le_div_right (c:=j+1) (show n-i+(j+1) ≤ n by omega)
      rw [Nat.add_div_right _ (by omega)] at h
      omega
    · have h := Nat.div_le_div_right (c:=j+1) (Nat.sub_le n i)
      omega
  unfold D
  rw [←hprod,←hf]
  dsimp only [g,e,r]
  ring
end
end Pack

