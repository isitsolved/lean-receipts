import PackDen
namespace Pack
open Finset BesselGeneral E
noncomputable section
set_option maxHeartbeats 1500000
variable (u v : ℝ) (p : Param)
local notation "A" => p.val

theorem ei_initial : ei p 0 = 1 := by
  have hh := fr_eq_sum p 0 0
  simpa [GammaULC.fr,kap_zero] using hh.symm

theorem ei_rec (n : ℕ) : ei p (n+1) =
    ∑ j ∈ range (n+1), -(kap p 0 (j+1)) * ei p (n-j) := by
  have hh := fr_eq_sum p (n+1) 0
  rw [GammaULC.fr_zero,sum_range_succ'] at hh
  simp only [kap_zero,one_mul,Nat.add_sub_add_right,Nat.sub_zero,neg_mul,sum_neg_distrib] at hh ⊢
  linarith

theorem kapR (k i : ℕ) :
    kap p k i * ((i.factorial:ℝ) * R (A+k) i) = (-1:ℝ)^i := by
  rw [kap_explicit]
  have h := positive p
  have hr := rpos (show 0 < A + (k:ℝ) by positivity) i
  exact div_mul_cancel₀ _ (mul_pos (by exact_mod_cast Nat.factorial_pos i) hr).ne'

theorem table_val {a : E} (ha : val u v a = A) (n j : ℕ) (hj : j ≤ n) :
    val u v (table a n j) = D A j * ei p j := by
  induction n generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp [table,D,ei_initial]
  | succ n ih =>
    rw [table]
    split
    · rename_i h; exact ih j h
    · obtain rfl : j = n+1 := by omega
      rw [vsum,ei_rec,mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [vsign,vmul,ih (n-i) (Nat.sub_le _ _)]
      have hg := gap_val u v ha (show i+1 ≤ n+1 from mem_range.mp hi) le_rfl
      rw [Nat.add_sub_add_right] at hg
      have hk := kapR p 0 (i+1)
      rw [Nat.cast_zero,add_zero,pow_succ] at hk
      rw [←hg]
      linear_combination (val u v (gap a (n+1) (i+1) (i+1)) * D A (n-i) * ei p (n-i)) * hk

theorem P_aux {a k : E} (ha : val u v a = A) {K : ℕ} (hk : val u v k = K)
    (n t : ℕ) (ht : t ≤ n) :
    val u v (P a k n t) = D A n * R (A+K) t *
        ∑ i ∈ range (t+1), kap p K i * ei p (n-i) := by
  induction t with
  | zero => simp [P,table_val u v p ha n n le_rfl,R,kap_zero]
  | succ t ih =>
    rw [P,vadd,vmul,vadd,vadd,vc,ha,hk,ih (by omega),vsign,vmul,
      table_val u v p ha n _ (Nat.sub_le _ _)]
    conv_rhs => rw [sum_range_succ,mul_add]
    apply congrArg₂ (· + ·)
    · rw [show R (A+K) (t+1) = R (A+K) t * (A+K+t) from prod_range_succ _ _]
      ring
    · have hg := gap_val u v ha ht (Nat.zero_le (t+1))
      rw [show R A 0 = 1 by simp [R],mul_one] at hg
      rw [←hg,←kapR p K (t+1)]
      ring

theorem P_val {a k : E} (ha : val u v a = A) {K : ℕ} (hk : val u v k = K)
    (n : ℕ) :
    val u v (P a k n n) = D A n * R (A+K) n * Bessel.r A n K := by
  rw [P_aux u v p ha hk n n le_rfl,←fr_eq_sum,fr_eq_r]

theorem ratio_val {a : E} (ha : val u v a = A) (n : ℕ) :
    val u v (gap a (n+1) 1 0) * D A n = D A (n+1) := by
  have hg := gap_val u v ha (show 1 ≤ n+1 by omega) (Nat.zero_le 1)
  simpa [R] using hg

end
end Pack
#print axioms Pack.P_val

