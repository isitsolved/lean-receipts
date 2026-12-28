import BesselKernel

/-!
General real parameter extension of the product argument in GuBessel.lean,
wray-lee/oeis-conjectures-lean, f3402ea3d1a6674f14602935add79be9bfc7abaf.
Copyright (c) 2026 wray-lee. MIT license included in Proofs/LICENSE.
Adaptation by ZMD Math Lab, 2026. See also Bessel.lean for the rational comparison.
-/
namespace BesselGeneral
open Finset Nat GammaULC
noncomputable section
set_option maxHeartbeats 4000000
variable (p : Param)
local notation "A" => p.val

def bb : ℕ → ℝ
  | 0 => 1
  | k+1 => bb k * (4*k+4*A-2) / ((k+1)*(k+A)*(k+2*A-1))

theorem bb_pos (k : ℕ) : 0 < bb p k := by
  have hp := positive p
  induction k with
  | zero => rw [bb]; norm_num
  | succ k ih =>
    have h : 0 < (k:ℝ)+2*A-1 := by linarith [p.property, Nat.cast_nonneg (α:=ℝ) k]
    have g : 0 < 4*(k:ℝ)+4*A-2 := by linarith [p.property, Nat.cast_nonneg (α:=ℝ) k]
    rw [bb]
    exact div_pos (mul_pos ih g) (mul_pos (by positivity) h)

theorem bb_succ (k : ℕ) :
    bb p (k+1) * ((k+1)*(k+A)*(k+2*A-1)) = bb p k * (4*k+4*A-2) := by
  have hp := positive p
  have h : 0 < (k:ℝ)+2*A-1 := by linarith [p.property, Nat.cast_nonneg (α:=ℝ) k]
  rw [bb,div_mul_cancel₀ _ (mul_ne_zero (by positivity) h.ne')]

theorem bb_zero : bb p 0 = 1 := rfl

theorem bb_one : bb p 1 = 2/A := by
  have hp := positive p
  have h : 0 < 2*A-1 := by linarith [p.property]
  rw [bb,bb_zero]
  push_cast
  simp only [zero_add,mul_zero,one_mul]
  rw [div_eq_div_iff (mul_ne_zero hp.ne' h.ne') hp.ne']
  ring

def tt (M a k : ℕ) : ℝ :=
  bb p k * kap p k (M - k) * (if k ≤ a then ((2 * M - 2 * k).choose (a - k) : ℝ) else 0)

theorem choose_step (n x : ℕ) : (n.choose (x + 1) : ℝ) * (x + 1) = n.choose x * (n - x) := by
  rcases Nat.lt_or_ge n x with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
  · have := Nat.choose_succ_right_eq n x
    rw [← Nat.cast_sub h]
    exact_mod_cast this

theorem choose_up (n x : ℕ) :
    ((n + 2).choose (x + 2) : ℝ) * ((x + 2) * (x + 1)) = n.choose x * ((n + 2) * (n + 1)) := by
  have h1 : ((n + 1 + 1 : ℕ) : ℝ) * (n + 1).choose (x + 1) = (n + 2).choose (x + 2) * (x + 1 + 1 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (n + 1) (x + 1)
  have h2 : ((n + 1 : ℕ) : ℝ) * n.choose x = (n + 1).choose (x + 1) * (x + 1 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n x
  push_cast at h1 h2
  calc _ = ((n + 2).choose (x + 2) * ((x : ℝ) + 1 + 1)) * (x + 1) := by ring
    _ = (n + 2) * ((n + 1).choose (x + 1) * ((x : ℝ) + 1)) := by rw [← h1]; ring
    _ = _ := by rw [← h2]; ring

theorem tt_cert {M a k : ℕ} (hk : k ≤ M) :
    (((a : ℝ) + 2) * (a + 2*A) - k * (k + 2*A-2)) * tt p (M + 1) (a + 2) k
      + (k + 1) * (k + 2*A-1) * tt p (M + 1) (a + 2) (k + 1) = -4 * tt p M a k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold tt
  rw [show k + m + 1 - k = m + 1 by omega, show k + m + 1 - (k + 1) = m by omega,
    show k + m - k = m by omega, show 2 * (k + m + 1) - 2 * k = 2 * m + 2 by omega,
    show 2 * (k + m + 1) - 2 * (k + 1) = 2 * m by omega,
    show 2 * (k + m) - 2 * k = 2 * m by omega]
  have hp := positive p
  have hb := bb_succ p k
  have h1 := kap_succ p k m
  have h2 := kap_index p k m
  have a1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have a2 : (k : ℝ) + A + m ≠ 0 := by positivity
  have a3 : (k : ℝ) + 1 ≠ 0 := by positivity
  have a4 : (k : ℝ) + A ≠ 0 := by positivity
  have a5 : (k : ℝ) + 2*A-1 ≠ 0 := by linarith [p.property,Nat.cast_nonneg (α:=ℝ) k]
  have e1 : kap p k (m + 1) = - kap p k m / ((m + 1) * (k + A + m)) := by
    rw [eq_div_iff (mul_ne_zero a1 a2)]; exact h1
  have e2 : kap p (k + 1) m = kap p k m * (k + A) / (k + A + m) := by rw [eq_div_iff a2]; exact h2
  have e3 : bb p (k + 1) = bb p k * (4*k+4*A-2) / ((k+1)*(k+A)*(k+2*A-1)) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero a3 a4) a5)]; exact hb
  rw [e1, e2, e3]
  rcases Nat.lt_or_ge a k with h | h
  · rcases Nat.lt_or_ge (a + 1) k with h' | h'
    · -- `k ≥ a + 2`
      rcases Nat.lt_or_ge (a + 2) k with h'' | h''
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
      · obtain rfl : k = a + 2 := by omega
        rw [if_neg (show ¬ a + 2 + 1 ≤ a + 2 by omega), if_neg (show ¬ a + 2 ≤ a by omega)]
        push_cast
        ring
    · obtain rfl : k = a + 1 := by omega
      rw [if_pos (by omega), if_pos (by omega), if_neg (by omega),
        show a + 2 - (a + 1) = 1 by omega, show a + 2 - (a + 1 + 1) = 0 by omega]
      simp only [Nat.choose_one_right, Nat.choose_zero_right]
      push_cast at *
      field_simp
      ring
  · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
      show k + x + 2 - k = x + 2 by omega, show k + x + 2 - (k + 1) = x + 1 by omega,
      show k + x - k = x by omega]
    have c1 := choose_step (2 * m) x
    have c2 := choose_up (2 * m) x
    have b1 : (x : ℝ) + 1 ≠ 0 := by positivity
    have b2 : (x : ℝ) + 2 ≠ 0 := by positivity
    have f1 : ((2 * m).choose (x + 1) : ℝ)
        = (2 * m).choose x * (((2 * m : ℕ) : ℝ) - x) / (x + 1) := by
      rw [eq_div_iff b1]; exact c1
    have f2 : ((2 * m + 2).choose (x + 2) : ℝ)
        = (2 * m).choose x * ((((2 * m : ℕ) : ℝ) + 2) * (((2 * m : ℕ) : ℝ) + 1))
          / ((x + 2) * (x + 1)) := by
      rw [eq_div_iff (mul_ne_zero b2 b1)]; exact c2
    rw [f1, f2]
    push_cast
    field_simp
    ring

/-- The right-hand side of the product formula, coefficient of `x ^ a`. -/
def FF (M a : ℕ) : ℝ := ∑ k ∈ range (M + 1), tt p M a k

/-- The left-hand side of the product formula, coefficient of `x ^ a`. -/
def DD (M a : ℕ) : ℝ :=
  ∑ i ∈ range (M + 1), kap p 0 i * kap p 0 (M - i) * (if a = 2 * i then 1 else 0)

theorem FF_rec (M a : ℕ) : ((a : ℝ) + 2) * (a + 2*A) * FF p (M + 1) (a + 2) = -4 * FF p M a := by
  have hs : ∑ k ∈ range (M + 1), ((k : ℝ) + 1) * (k + 2*A-1) * tt p (M + 1) (a + 2) (k + 1)
      = ∑ k ∈ range (M + 2), (k : ℝ) * (k + 2*A-2) * tt p (M + 1) (a + 2) k := by
    rw [sum_range_succ' _ (M + 1)]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact sum_congr rfl fun k _ => by push_cast; ring
  have htop : (((a : ℝ) + 2) * (a + 2*A) - (M + 1 : ℕ) * ((M + 1 : ℕ) + 2*A-2))
      * tt p (M + 1) (a + 2) (M + 1) = 0 := by
    rcases lt_trichotomy (a + 2) (M + 1) with h | h | h
    · unfold tt; rw [if_neg (by omega)]; ring
    · have : (a : ℝ) + 2 = (M + 1 : ℕ) := by exact_mod_cast h
      rw [← this]; ring
    · unfold tt
      rw [if_pos (by omega), show 2 * (M + 1) - 2 * (M + 1) = 0 by omega,
        Nat.choose_eq_zero_of_lt (show 0 < a + 2 - (M + 1) by omega)]
      simp
  have hc : ∑ k ∈ range (M + 1), ((((a : ℝ) + 2) * (a + 2*A) - k * (k + 2*A-2)) * tt p (M + 1) (a + 2) k
      + (k + 1) * (k + 2*A-1) * tt p (M + 1) (a + 2) (k + 1)) = -4 * FF p M a := by
    unfold FF
    rw [mul_sum]
    exact sum_congr rfl fun k hk => tt_cert p (by have := mem_range.1 hk; omega)
  rw [sum_add_distrib, hs] at hc
  have h2 : ∑ k ∈ range (M + 2), (((a : ℝ) + 2) * (a + 2*A) - k * (k + 2*A-2)) * tt p (M + 1) (a + 2) k
      = ∑ k ∈ range (M + 1), (((a : ℝ) + 2) * (a + 2*A) - k * (k + 2*A-2)) * tt p (M + 1) (a + 2) k := by
    rw [sum_range_succ _ (M + 1), htop, add_zero]
  rw [← h2, ← sum_add_distrib] at hc
  rw [← hc]
  unfold FF
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem DD_rec (M a : ℕ) : ((a : ℝ) + 2) * (a + 2*A) * DD p (M + 1) (a + 2) = -4 * DD p M a := by
  unfold DD
  rw [sum_range_succ' _ (M + 1), if_neg (by omega), mul_zero, add_zero, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show M + 1 - (i + 1) = M - i by omega]
  by_cases h : a = 2 * i
  · rw [if_pos (by omega), if_pos h, h]
    have := kap_succ p 0 i
    push_cast at this ⊢
    linear_combination (4 * kap p 0 (M - i)) * this
  · rw [if_neg (by omega), if_neg h]; ring

theorem FF_zero (M : ℕ) : FF p M 0 = kap p 0 M := by
  unfold FF
  rw [sum_range_succ']
  have : ∑ k ∈ range M, tt p M 0 (k + 1) = 0 := sum_eq_zero fun k _ => by simp [tt]
  rw [this]
  simp [tt, bb_zero p]

theorem DD_zero (M : ℕ) : DD p M 0 = kap p 0 M := by
  unfold DD
  rw [sum_range_succ']
  have : ∑ i ∈ range M, kap p 0 (i + 1) * kap p 0 (M - (i + 1)) * (if 0 = 2 * (i + 1) then (1 : ℝ) else 0)
      = 0 := sum_eq_zero fun i _ => by simp
  rw [this]
  simp [kap_zero p]

theorem DD_one (M : ℕ) : DD p M 1 = 0 :=
  sum_eq_zero fun i _ => by rw [if_neg (by omega)]; ring

theorem FF_one (M : ℕ) : FF p M 1 = 0 := by
  unfold FF
  rcases M with _ | M
  · simp [tt]
  rw [sum_range_succ', sum_range_succ']
  have : ∑ k ∈ range M, tt p (M + 1) 1 (k + 1 + 1) = 0 := sum_eq_zero fun k _ => by simp [tt]
  rw [this]
  have hp := positive p
  have h1 := kap_succ p 0 M
  have h2 := kap_index p 0 M
  have a2 : ((0 : ℕ) : ℝ) + A + M ≠ 0 := by positivity
  have a1 : (M : ℝ) + 1 ≠ 0 := by positivity
  have e1 : kap p 0 M = - kap p 0 (M + 1) * ((M + 1) * ((0 : ℕ) + A + M)) := by linarith
  have e2 : kap p (0 + 1) M = kap p 0 M * ((0 : ℕ) + A) / ((0 : ℕ) + A + M) := by
    rw [eq_div_iff a2]; exact h2
  simp only [tt, zero_add, bb_zero p, bb_one p, le_refl, if_true, Nat.sub_self, Nat.choose_zero_right,
    Nat.sub_zero, mul_zero, Nat.choose_one_right, Nat.add_sub_cancel, zero_le]
  rw [zero_add] at e2
  rw [e2, e1]
  push_cast
  field_simp
  ring

theorem product_formula (a : ℕ) : ∀ M, DD p M a = FF p M a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro M
    rcases a with _ | _ | a
    · rw [FF_zero p, DD_zero p]
    · rw [FF_one p, DD_one p]
    · rcases M with _ | M
      · simp [DD, FF, tt]
      · have h := ih a (by omega) M
        have h1 := FF_rec p M a
        have h2 := DD_rec p M a
        rw [h, ← h1] at h2
        have hp := positive p
        exact mul_left_cancel₀ (by positivity) h2


end
end BesselGeneral
