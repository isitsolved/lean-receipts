import Residues
import ShortRecurrence

/-! §10. An integer second-order recurrence on a finite interval.
The numerator and denominator need no height restriction here. All losses at
the endpoints are explicit. The input recurrence is the output of the
rank argument, not an assumption of periodicity. -/
namespace Trinomial.PeriodTwelve

def diff (d : ℕ) : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, Y, n => Y n
  | h+1, Y, n => diff d h Y (n+d) - diff d h Y n

lemma diff_add (d h k : ℕ) (Y : ℕ → ℤ) :
    diff d (h+k) Y = diff d k (diff d h Y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext n
    rw [Nat.add_succ,diff,ih,diff]

lemma diff_step (d t h : ℕ) (Y : ℕ → ℤ) :
    diff t h (diff d 1 Y) = diff d 1 (diff t h Y) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    funext n
    rw [diff,ih]
    simp only [diff]
    rw [Nat.add_right_comm n t d]
    ring

/-- Higher step differences vanish whenever the underlying smaller step
differences vanish. No control of the sequence outside the stencil is used. -/
theorem widen (d t h : ℕ) (Y : ℕ → ℤ) (n : ℕ)
    (hz : ∀ i, n ≤ i → i+d*h ≤ n+(d*t)*h → diff d h Y i = 0) :
    diff (d*t) h Y n = 0 := by
  induction h generalizing Y n with
  | zero => exact hz n le_rfl (by simp)
  | succ h ih =>
    suffices ∀ j, j ≤ t → diff (d*t) h Y (n+d*j) = diff (d*t) h Y n by
      rw [diff,this t le_rfl,sub_self]
    intro j hj
    induction j with
    | zero => simp
    | succ j ij =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      refine Eq.trans (sub_eq_zero.mp ?_) (ij (by omega))
      change diff d 1 (diff (d*t) h Y) (n+d*j) = 0
      rw [← diff_step]
      apply ih
      intro i hi hi'
      rw [← diff_add,Nat.add_comm 1]
      apply hz i (by omega)
      have := Nat.mul_le_mul_left d hj
      rw [Nat.mul_succ] at this ⊢
      rw [Nat.mul_succ (d*t)]
      omega

/-- The second-order equation is written at its left endpoint. -/
def row (f a : ℤ) (Y : ℕ → ℤ) (n : ℕ) :=
  f * (Y (n+2) + Y n) - a * Y (n+1)

lemma row_diff (f a : ℤ) (Y : ℕ → ℤ) (d h : ℕ) :
    row f a (diff d h Y) = diff d h (row f a Y) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    funext n
    conv_rhs => rw [diff,← ih]
    simp only [row,diff]
    rw [Nat.add_right_comm n d 2,Nat.add_right_comm n d 1]
    ring

lemma low_two (a : ℤ) (ha : a = 2 ∨ a = -2)
    (Y : ℕ → ℤ) (n : ℕ) (hr : ∀ i, n ≤ i → i+2 ≤ n+4 → row 1 a Y i = 0) :
    diff 2 2 Y n = 0 := by
  have h₁ := hr n le_rfl (by omega)
  have h₂ := hr (n+1) (by omega) (by omega)
  have h₃ := hr (n+2) (by omega) (by omega)
  rcases ha with rfl|rfl <;>
    norm_num [diff,row,Nat.add_assoc] at h₁ h₂ h₃ ⊢ <;> omega

lemma low_one (a : ℤ) (ha : a = 1 ∨ a = -1)
    (Y : ℕ → ℤ) (n : ℕ) (hr : ∀ i, n ≤ i → i+2 ≤ n+6 → row 1 a Y i = 0) :
    diff 6 1 Y n = 0 := by
  have h₁ := hr n le_rfl (by omega)
  have h₂ := hr (n+1) (by omega) (by omega)
  have h₃ := hr (n+3) (by omega) (by omega)
  have h₄ := hr (n+4) (by omega) (by omega)
  rcases ha with rfl|rfl <;>
    norm_num [diff,row,Nat.add_assoc] at h₁ h₂ h₃ h₄ ⊢ <;> omega

lemma low_zero (Y : ℕ → ℤ) (n : ℕ)
    (hr : ∀ i, n ≤ i → i+2 ≤ n+4 → row 1 0 Y i = 0) :
    diff 4 1 Y n = 0 := by
  have h₁ := hr n le_rfl (by omega)
  have h₂ := hr (n+2) (by omega) (by omega)
  norm_num [diff,row,Nat.add_assoc] at h₁ h₂ ⊢
  omega

theorem low (a : ℤ) (ha : a.natAbs ≤ 2) (Y : ℕ → ℤ) (n : ℕ)
    (hr : ∀ i, n ≤ i → i+2 ≤ n+24 → row 1 a Y i = 0) :
    diff 12 2 Y n = 0 := by
  by_cases h : a = 2 ∨ a = -2
  · apply widen 2 6
    intro i h1 h2
    exact low_two a h Y i fun j hj hj' => hr j (by omega) (by omega)
  suffices ∀ k, n ≤ k → k+12 ≤ n+24 → diff 12 1 Y k = 0 by
    rw [diff,this (n+12) (by omega) (by omega),this n le_rfl (by omega),sub_self]
  intro k hk hk'
  by_cases h0 : a = 0
  · subst a
    apply widen 4 3
    intro i h1 h2
    exact low_zero Y i fun j hj hj' => hr j (by omega) (by omega)
  · apply widen 6 2
    intro i h1 h2
    exact low_one a (by omega) Y i fun j hj hj' => hr j (by omega) (by omega)


variable {L U : ℕ} {Y : ℕ → ℤ} {a f : ℤ} {B r : ℕ}

/-- A nontrivial rational denominator divides the interior more and more
deeply. This is the exact interval statement, before the size bound. -/
theorem denominator (hc : IsCoprime f a)
    (hr : ∀ i, L ≤ i → i+2 ≤ U → row f a Y i = 0)
    (j n : ℕ) (hn : L+j ≤ n) (hu : n+j ≤ U) : f^j ∣ Y n := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    have h := sub_eq_zero.mp (hr (n-1) (by omega) (by omega))
    rw [show n-1+2 = n+1 by omega,show n-1+1 = n by omega] at h
    apply hc.pow_left.dvd_of_dvd_mul_left
    rw [← h,pow_succ']
    exact mul_dvd_mul_left _ (dvd_add (ih (n+1) (by omega) (by omega))
      (ih (n-1) (by omega) (by omega)))

theorem decay (ha : 3 ≤ a.natAbs)
    (hr : ∀ i, L ≤ i → i+2 ≤ U → row 1 a Y i = 0)
    (hb : ∀ i, L ≤ i → i ≤ U → (Y i).natAbs ≤ B)
    (j n : ℕ) (hn : L+j ≤ n) (hu : n+j ≤ U) :
    3^j * (Y n).natAbs ≤ 2^j * B := by
  induction j generalizing n with
  | zero => simpa using hb n (by omega) (by omega)
  | succ j ih =>
    have h := sub_eq_zero.mp (hr (n-1) (by omega) (by omega))
    rw [show n-1+2 = n+1 by omega,show n-1+1 = n by omega,one_mul] at h
    have h1 := ih (n+1) (by omega) (by omega)
    have h2 := ih (n-1) (by omega) (by omega)
    have hm : 3 * (Y n).natAbs ≤ (Y (n+1)).natAbs + (Y (n-1)).natAbs := by
      refine (Nat.mul_le_mul_right _ ha).trans ?_
      rw [← Int.natAbs_mul,← h]
      exact Int.natAbs_add_le _ _
    rw [pow_succ,mul_assoc,pow_succ',mul_assoc]
    refine (Nat.mul_le_mul_left _ hm).trans ?_
    rw [mul_add]
    omega

lemma vanish (d h : ℕ) (n : ℕ) (hz : ∀ i, n ≤ i → i ≤ n+d*h → Y i = 0) :
    diff d h Y n = 0 := by
  induction h generalizing n with
  | zero => exact hz n le_rfl (by omega)
  | succ h ih =>
    rw [Nat.mul_succ] at hz
    rw [diff,ih (n+d) (fun i hi hi' => hz i (by omega) (by omega)),
      ih n (fun i hi hi' => hz i hi (by omega)),sub_self]

/-- A single recurrence forces a vanishing second step-12 difference,
losing at most r indices at each end, with 3^r > 2^r B. -/
theorem row_to_diff (hf : 0 < f) (hc : IsCoprime f a)
    (hr : ∀ i, L ≤ i → i+2 ≤ U → row f a Y i = 0)
    (hb : ∀ i, L ≤ i → i ≤ U → (Y i).natAbs ≤ B)
    (hs : 2^r * B < 3^r) (n : ℕ) (hn : L+r ≤ n) (hu : n+24+r ≤ U) :
    diff 12 2 Y n = 0 := by
  by_cases h : f = 1
  · subst f
    by_cases ha : a.natAbs ≤ 2
    · exact low a ha Y n fun i hi hi' => hr i (by omega) (by omega)
    apply vanish
    intro i hi hi'
    by_contra hy
    have := decay (by omega) hr hb r i (by omega) (by omega)
    exact hs.not_ge ((Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hy)).trans this)
  · apply vanish
    intro i hi hi'
    by_contra hy
    have := Int.natAbs_le_of_dvd_ne_zero (denominator hc hr r i (by omega) (by omega)) hy
    rw [Int.natAbs_pow] at this
    have h2 := (Nat.pow_le_pow_left (show 2 ≤ f.natAbs by omega) r).trans
      (this.trans (hb i (by omega) (by omega)))
    apply hs.not_ge
    calc
      3^r ≤ (2*2)^r := Nat.pow_le_pow_left (by decide) r
      _ = 2^r * 2^r := mul_pow _ _ _
      _ ≤ 2^r * B := Nat.mul_le_mul_left _ h2

lemma row_height (hb : ∀ i, L ≤ i → i ≤ U → (Y i).natAbs ≤ B)
    (i : ℕ) (hi : L ≤ i) (hi' : i+2 ≤ U) :
    (row f a Y i).natAbs ≤ (2*f.natAbs + a.natAbs)*B := by
  unfold row
  rw [sub_eq_add_neg]
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul,add_mul,mul_assoc]
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ (hb _ (by omega) (by omega)))
  rw [mul_left_comm]
  apply Nat.mul_le_mul_left
  have := hb (i+2) (by omega) hi'
  have := hb i hi (by omega)
  have := Int.natAbs_add_le (Y (i+2)) (Y i)
  omega

/-- Lemma 2, recurrence step. The squared equation implies a fourth
step-12 difference vanishes on the interval with the stated margins. -/
theorem squared (hf : 0 < f) (hc : IsCoprime f a)
    (hr : ∀ i, L ≤ i → i+4 ≤ U → row f a (row f a Y) i = 0)
    (hb : ∀ i, L ≤ i → i ≤ U → (Y i).natAbs ≤ B)
    (hs : 2^r * ((2*f.natAbs + a.natAbs)*B) < 3^r) (n : ℕ)
    (hn : L+2*r ≤ n) (hu : n+48+2*r ≤ U) :
    diff 12 4 Y n = 0 := by
  have hb' : ∀ i, L ≤ i → i ≤ U-2 → (row f a Y i).natAbs ≤ (2*f.natAbs + a.natAbs)*B :=
    fun i hi hi' => row_height hb i hi (by omega)
  have h' := row_to_diff hf hc (fun i hi hi' => hr i hi (by omega)) hb' hs
  by_cases small : f = 1 ∧ a.natAbs ≤ 2
  · rw [show 4 = 2+2 by rfl,diff_add]
    obtain ⟨rfl,ha⟩ := small
    apply low a ha
    rw [row_diff]
    exact fun i hi hi' => h' i (by omega) (by omega)
  · have hvan : ∀ i, L+r ≤ i → i+r ≤ U-2 → row f a Y i = 0 := by
      intro i hi hi'
      by_contra hy
      by_cases h : f = 1
      · subst f
        have hh := decay (show 3 ≤ a.natAbs by omega)
          (fun j hj hj' => hr j hj (by omega)) hb' r i hi hi'
        exact hs.not_ge ((Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hy)).trans hh)
      · have hh := Int.natAbs_le_of_dvd_ne_zero (denominator hc
          (fun j hj hj' => hr j hj (show j+4 ≤ U by omega)) r i hi hi') hy
        rw [Int.natAbs_pow] at hh
        have h2 := (Nat.pow_le_pow_left (show 2 ≤ f.natAbs by omega) r).trans
          (hh.trans (hb' i (by omega) (by omega)))
        apply hs.not_ge
        refine (Nat.pow_le_pow_left (show 3 ≤ 2*2 by decide) r).trans ?_
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ h2
    have hs' : 2^r * B < 3^r :=
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*f.natAbs + a.natAbs))).trans_lt hs
    rw [show 4 = 2+2 by rfl,diff_add]
    apply vanish
    intro i hi hi'
    apply row_to_diff (L:=L+r) (U:=U-r) hf hc _ _ hs' i (by omega) (by omega)
    · exact fun j hj hj' => hvan j hj (by omega)
    · exact fun j hj hj' => hb j (by omega) (by omega)


lemma diff_comm (d t h k : ℕ) (D : ℕ → ℤ) :
    diff d h (diff t k D) = diff t k (diff d h D) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [diff_add,diff_add t k 1,diff_step,ih]

theorem period_twelve (D : ℕ → ℤ) (H : ℕ) (hf : 0 < f) (hc : IsCoprime f a)
    (hr : ∀ i, L ≤ i → i+4 ≤ U → row f a (row f a (diff 1 (H+1) D)) i = 0)
    (hb : ∀ i, L ≤ i → i ≤ U → (diff 1 (H+1) D i).natAbs ≤ B)
    (hs : 2^r * ((2*f.natAbs + a.natAbs)*B) < 3^r) (n : ℕ)
    (hn : L+2*r ≤ n) (hu : n+12*(H+5)+2*r ≤ U+(H+1)) :
    diff 12 (H+5) D n = 0 := by
  rw [show H+5 = 4+(H+1) by omega,diff_add]
  apply widen 1 12
  intro i hi hi'
  rw [diff_comm]
  exact squared hf hc hr hb hs i (by omega) (by omega)

lemma cast_diff (d h n : ℕ) (D : ℕ → ℤ) :
    Trinomial.Residues.diff d h (fun i => (D i : ℝ)) n = (diff d h D n : ℝ) := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih => rw [Trinomial.Residues.diff,ih,ih,diff,Int.cast_sub]


/-- Integer relation from the rank-two part of the proof. Here i is
m-2, and y/x is the rational parameter before reduction. -/
def relation (x y z : ℤ) (Y : ℕ → ℤ) (i : ℕ) :=
  x * (Y (i+4)+2*Y (i+2)+Y i) - 2*y*(Y (i+3)+Y (i+1)) + z*Y (i+2)

/-- The exact conic equation on an integral annihilator turns the
three-column relation into a squared second-order recurrence. -/
theorem row_of_conic {x y z : ℤ} (hx : x ≠ 0) (hq : y^2 = x*z) (hrat : a*x = f*y)
    {i : ℕ} (hr : relation x y z Y i = 0) :
    row f a (row f a Y) i = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  unfold relation at hr
  simp only [row,Nat.add_assoc]
  linear_combination x*f^2 * hr +
    ((a*x+f*y)*Y (i+2)-2*f*x*(Y (i+3)+Y (i+1))) * hrat +
    f^2*Y (i+2) * hq

/-- The rank-one alternative gives the squared recurrence directly. -/
theorem row_of_single (hr : ∀ i, L ≤ i → i+2 ≤ U → row f a Y i = 0)
    (i : ℕ) (hi : L ≤ i) (hi' : i+4 ≤ U) : row f a (row f a Y) i = 0 := by
  change f*(row f a Y (i+2) + row f a Y i) - a*row f a Y (i+1) = 0
  rw [hr _ (by omega) (by omega), hr _ hi (by omega), hr _ (by omega) (by omega)]
  ring

#print axioms row_of_conic
#print axioms period_twelve
#print axioms cast_diff
end Trinomial.PeriodTwelve
