import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Finite differences and the residues at positive indices and zero in (P18).

An order h+1 difference has step d. A positive-index coefficient sequence
is integer-valued after adding t. The reference sequence is its polynomial
continuation on each progression. It is specified by vanishing differences
and eventual agreement. The analytic estimates controlling the residues
are hypotheses here.
-/

noncomputable section
namespace Trinomial.Residues

def diff (d : ℕ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, n => f n
  | h + 1, f, n => diff d h f (n+d) - diff d h f n

theorem diff_congr (d h n : ℕ) (f g : ℕ → ℝ)
    (he : ∀ k, n ≤ k → f k = g k) :
    diff d h f n = diff d h g n := by
  induction h generalizing n with
  | zero => exact he n le_rfl
  | succ h ih =>
    rw [diff, diff, ih (n+d) (fun k hk => he k (by omega)), ih n he]

theorem diff_leading (d h n : ℕ) (hd : 0 < d) (f g : ℕ → ℝ)
    (he : ∀ k, n < k → f k = g k) :
    diff d h f n - diff d h g n = (-1 : ℝ)^h * (f n - g n) := by
  induction h with
  | zero => simp [diff]
  | succ h ih =>
    have aux := diff_congr d h (n+d) f g (fun k hk => he k (by omega))
    rw [diff, diff, aux, pow_succ]
    linear_combination -ih

theorem diff_integer (d h : ℕ) (t : ℝ) (f : ℕ → ℝ)
    (hint : ∀ n, 0 < n → ∃ z : ℤ, f n = (z : ℝ) - t)
    (n : ℕ) (hn : 0 < n) :
    ∃ z : ℤ, diff d (h+1) f n = (z : ℝ) := by
  induction h generalizing n with
  | zero =>
    obtain ⟨x,hx⟩ := hint (n+d) (by omega)
    obtain ⟨y,hy⟩ := hint n hn
    refine ⟨x-y, ?_⟩
    simp only [diff, hx, hy, Int.cast_sub]
    ring
  | succ h ih =>
    obtain ⟨x,hx⟩ := ih (n+d) (by omega)
    obtain ⟨y,hy⟩ := ih n hn
    exact ⟨x-y, by rw [diff, hx, hy, Int.cast_sub]⟩

theorem diff_vanish (d h : ℕ) (t : ℝ) (f : ℕ → ℝ)
    (hint : ∀ n, 0 < n → ∃ z : ℤ, f n = (z : ℝ) - t)
    (hpos : ∀ n, 0 < n → |diff d (h+1) f n / 2| < 1/2) :
    ∀ n, 0 < n → diff d (h+1) f n = 0 := by
  intro n hn
  obtain ⟨z,hz⟩ := diff_integer d h t f hint n hn
  have hh := abs_lt.mp (hpos n hn)
  rw [hz] at hh ⊢
  have hlo : (-1 : ℤ) < z := by
    apply (Int.cast_lt (R := ℝ)).mp
    norm_num
    linarith
  have hhi : z < (1 : ℤ) := by
    apply (Int.cast_lt (R := ℝ)).mp
    norm_num
    linarith
  rw [show z = 0 by omega, Int.cast_zero]

theorem propagate (d h : ℕ) (hd : 0 < d) (f g : ℕ → ℝ)
    (hf : ∀ n, 0 < n → diff d h f n = 0)
    (hg : ∀ n, diff d h g n = 0)
    (htail : ∃ N, ∀ n, N ≤ n → f n = g n) :
    ∀ n, 0 < n → f n = g n := by
  obtain ⟨N,hN⟩ := htail
  suffices ∀ j n : ℕ, 0 < n → N ≤ n+j → f n = g n by
    intro n hn
    exact this N n hn (by omega)
  intro j
  induction j with
  | zero => intro n _ he; exact hN n (by omega)
  | succ j ih =>
    intro n hn hj
    have H := diff_leading d h n hd f g (fun k hk => ih k (by omega) (by omega))
    rw [hf n hn, hg n, sub_self] at H
    exact sub_eq_zero.mp ((mul_eq_zero.mp H.symm).resolve_left (by simp))

def zeroResidue (d h : ℕ) (f : ℕ → ℝ) (p0 t : ℝ) : ℝ :=
  diff d (h+1) f 0 / 2 + (-1 : ℝ)^h * (p0 - t) / 2

theorem zero_residue_eq (d h : ℕ) (hd : 0 < d) (t : ℝ) (f g : ℕ → ℝ) (p0 : ℤ)
    (hf0 : f 0 = 0) (hg0 : g 0 = (p0 : ℝ) - t)
    (hint : ∀ n, 0 < n → ∃ z : ℤ, f n = (z : ℝ) - t)
    (hpos : ∀ n, 0 < n → |diff d (h+1) f n / 2| < 1/2)
    (hg : ∀ n, diff d (h+1) g n = 0)
    (htail : ∃ N, ∀ n, N ≤ n → f n = g n) :
    zeroResidue d h f p0 t = (-1 : ℝ)^h * ((p0 : ℝ) - t) := by
  have hf := diff_vanish d h t f hint hpos
  have he := propagate d (h+1) hd f g hf hg htail
  have hz := diff_leading d (h+1) 0 hd f g he
  rw [hg, hf0, hg0, pow_succ] at hz
  unfold zeroResidue
  linear_combination hz / 2

theorem zero_residue_bound (d h : ℕ) (hd : 0 < d) (t ε : ℝ)
    (f g : ℕ → ℝ) (p0 : ℤ)
    (hf0 : f 0 = 0) (hg0 : g 0 = (p0 : ℝ) - t)
    (hint : ∀ n, 0 < n → ∃ z : ℤ, f n = (z : ℝ) - t)
    (hpos : ∀ n, 0 < n → |diff d (h+1) f n / 2| < 1/2)
    (hg : ∀ n, diff d (h+1) g n = 0)
    (htail : ∃ N, ∀ n, N ≤ n → f n = g n)
    (hzero : |zeroResidue d h f p0 t| ≤ ε)
    (ht : 0 ≤ t) (hu : t ≤ 2/3) (hε : ε < 1/3) :
    p0 = 0 ∧ t ≤ ε := by
  rw [zero_residue_eq d h hd t f g p0 hf0 hg0 hint hpos hg htail, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_le] at hzero
  have hlo : (-1 : ℤ) < p0 := by
    apply (Int.cast_lt (R := ℝ)).mp
    norm_num
    linarith
  have hhi : p0 < (1 : ℤ) := by
    apply (Int.cast_lt (R := ℝ)).mp
    norm_num
    linarith
  have hp : p0 = 0 := by omega
  rw [hp, Int.cast_zero] at hzero
  exact ⟨hp, by linarith⟩

#print axioms zero_residue_eq
#print axioms zero_residue_bound


/- The finite sum form of the commutator in (P16). The first term on the
right is differentiated in the index. Moving the difference onto the data
by summation by parts, and passage to infinite sums, are separate steps. -/

def kernel (n : ℕ) (k : ℤ) : ℝ := 1 / (2 * |(n : ℝ) - k|)

def edge (n d : ℕ) (k : ℤ) : ℝ :=
  if k = (n : ℤ) ∨ k = ((n + d : ℕ) : ℤ) then 1/2
  else if (n : ℤ) < k ∧ k < ((n + d : ℕ) : ℤ) then 1 else 0

private lemma kernel_left {n : ℕ} {k : ℤ} (h : k < (n : ℤ)) :
    ((n : ℝ) - k) * kernel n k = 1/2 := by
  have hp : 0 < (n : ℝ) - k := by
    apply sub_pos.mpr
    simpa only [Int.cast_natCast] using (Int.cast_lt (R := ℝ)).mpr h
  unfold kernel
  rw [abs_of_pos hp, mul_one_div, mul_comm (2 : ℝ)]
  field_simp

private lemma kernel_right {n : ℕ} {k : ℤ} (h : (n : ℤ) < k) :
    ((n : ℝ) - k) * kernel n k = -(1/2) := by
  have hp : (n : ℝ) - k < 0 := by
    apply sub_neg.mpr
    simpa only [Int.cast_natCast] using (Int.cast_lt (R := ℝ)).mpr h
  unfold kernel
  rw [abs_of_neg hp, mul_one_div]
  field_simp
  rw [div_self hp.ne]

theorem kernel_commutator (n d : ℕ) (hd : 0 < d) (k : ℤ) :
    (((n+d : ℕ) : ℝ) - k) * kernel (n+d) k -
    ((n : ℝ) - k) * kernel n k = edge n d k := by
  unfold edge
  rcases lt_trichotomy k (n : ℤ) with hl|he|hr
  · rw [kernel_left (n := n+d) (k := k) (by omega), kernel_left hl,
      if_neg (by omega), if_neg (by omega)]
    ring
  · rw [kernel_left (n := n+d) (k := k) (by omega), if_pos (Or.inl he), he]
    simp
  · rw [kernel_right hr]
    rcases lt_trichotomy k ((n+d : ℕ) : ℤ) with h|h|h
    · rw [kernel_left (n := n+d) (k := k) h, if_neg (by omega), if_pos (by omega)]
      ring
    · rw [if_pos (Or.inr h), h]
      simp
    · rw [kernel_right (n := n+d) (k := k) h, if_neg (by omega), if_neg (by omega)]
      ring

def conv (s : Finset ℤ) (a : ℤ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ s, kernel n k * a k

def weighted (s : Finset ℤ) (a : ℤ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * conv s a n

def boundary (s : Finset ℤ) (a : ℤ → ℝ) (d n : ℕ) : ℝ :=
  ∑ k ∈ s, edge n d k * a k

private theorem diff_succ (d h : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    diff d (h+1) f n = diff d h f (n+d) - diff d h f n := rfl

theorem commutator_diff (s : Finset ℤ) (a : ℤ → ℝ) (d : ℕ) (hd : 0 < d)
    (h n : ℕ) :
    diff d (h+1) (weighted s a) n =
    diff d (h+1) (conv s (fun k => (k : ℝ) * a k)) n +
    diff d h (boundary s a d) n := by
  induction h generalizing n with
  | zero =>
    simp only [diff, weighted, conv, boundary, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← kernel_commutator n d hd k]
    ring
  | succ h ih =>
    rw [diff_succ d (h+1), ih, ih, diff_succ d (h+1), diff_succ d h (boundary s a d)]
    ring

#print axioms kernel_commutator
#print axioms commutator_diff

end Trinomial.Residues
