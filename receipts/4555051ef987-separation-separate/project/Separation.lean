import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Separation
def words (x y : ℕ) := (x+y).choose x

theorem swap (x y : ℕ) : words x y = words y x := by
  unfold words
  rw [Nat.add_comm y x, Nat.choose_symm_add]

theorem grow (x y : ℕ) :
    words x (y+1) * (y+1) = words x y * (x+y+1) := by
  have h := Nat.choose_mul_succ_eq (x+y) x
  rw [show x+y+1-x = y+1 by omega] at h
  unfold words
  rw [← Nat.add_assoc]
  exact h.symm

theorem triple {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    3 * words x y ≤ words (x+1) (y+1) := by
  have step : 3 * ((x+1)*(y+1)) ≤ (x+y+2)*(x+y+1) := by
    have hh : 1 ≤ x*y := Nat.mul_pos hx hy
    rcases le_total x y with h | h
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
  have pos : 0 < (x+1)*(y+1) := Nat.mul_pos (Nat.succ_pos x) (Nat.succ_pos y)
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = words x y * (3*((x+1)*(y+1))) := by ring
    _ ≤ words x y * ((x+y+2)*(x+y+1)) := Nat.mul_le_mul_left _ step
    _ = _ := by
      rw [← Nat.mul_assoc (words (x+1) (y+1)), swap (x+1), grow, swap (y+1)]
      rw [Nat.mul_right_comm (words x (y+1)), grow]
      ring

theorem mono {x y s t : ℕ} (h : x ≤ s) (k : y ≤ t) :
    words x y ≤ words s t := by
  calc
    _ ≤ words x t := Nat.choose_le_choose x (by omega : x + y ≤ x + t)
    _ ≤ _ := by
      rw [swap x, swap s]
      exact Nat.choose_le_choose t (by omega : t + x ≤ t + s)

def block (a b i : ℕ) : ℤ := words (a*i) (b*i)

theorem ratio {a b i : ℕ} (ha : 0 < a) (hb : 0 < b) (hi : 0 < i) :
    3 * block a b i ≤ block a b (i+1) := by
  have h := triple (Nat.mul_pos ha hi) (Nat.mul_pos hb hi)
  have h' := h.trans (mono (s := a*(i+1)) (t := b*(i+1))
    (by rw [Nat.mul_add, Nat.mul_one]; omega) (by rw [Nat.mul_add, Nat.mul_one]; omega))
  unfold block
  exact_mod_cast h'

def partialSum (a b : ℕ) (c : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => partialSum a b c i + c (i+1) * block a b (i+1)

theorem tailBound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {d : ℤ} (hd : 0 < d)
    (c : ℕ → ℤ) (hc : ∀ i : ℕ, 0 < i → (i : ℤ) * c i ≤ d) (k : ℕ) :
    ((k : ℤ)+1) * partialSum a b c k < d * block a b (k+1) := by
  induction k with
  | zero =>
    simp only [partialSum, mul_zero]
    exact mul_pos hd (by unfold block words; exact_mod_cast Nat.choose_pos (by omega : a*1 ≤ a*1+b*1))
  | succ k ih =>
    have p : 0 < block a b (k+1) := by
      unfold block words
      exact_mod_cast Nat.choose_pos (by omega : a*(k+1) ≤ a*(k+1)+b*(k+1))
    have step := mul_le_mul_of_nonneg_left (ratio ha hb (Nat.succ_pos k)) hd.le
    have h := mul_le_mul_of_nonneg_right (hc (k+1) (Nat.succ_pos k)) p.le
    rw [partialSum]
    push_cast at *
    cases k with
    | zero =>
      simp only [Nat.cast_zero, partialSum] at *
      nlinarith [mul_pos hd p]
    | succ k =>
      have lower : (2 : ℤ) ≤ (↑(k+1 : ℕ) : ℤ)+1 := by omega
      by_cases hs : 0 ≤ partialSum a b c (k+1) + c (k+1+1) * block a b (k+1+1)
      · linarith [mul_le_mul_of_nonneg_right lower hs]
      · have hk : 0 ≤ (↑(k+1 : ℕ) : ℤ)+1+1 := by omega
        linarith [mul_nonpos_of_nonneg_of_nonpos hk (le_of_not_ge hs), mul_pos hd p]

theorem separate {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {d : ℤ} (hd : 0 < d)
    (c : ℕ → ℤ) (hc : ∀ i : ℕ, 0 < i → (i : ℤ) * c i ≤ d)
    (k : ℕ) (lead : ((k : ℤ)+1) * c (k+1) = -d) :
    partialSum a b c (k+1) < 0 := by
  have h := tailBound ha hb hd c hc k
  rw [partialSum]
  have z : ((k : ℤ)+1) * (partialSum a b c k + c (k+1)*block a b (k+1)) < 0 := by
    rw [mul_add, ← mul_assoc, lead]
    linarith
  exact neg_of_mul_neg_right z (by omega)

end Separation
#print axioms Separation.separate
