import B26.ColorGram

/-!
# Exact checking of integer linear combinations

To compare two finite linear combinations, substitute a large power of
two for the indeterminate indexing their coefficient sequences. Also
track a bound for the absolute value of every coefficient. This second
check excludes carries, even for signed coefficients. No estimate on
the numbers to which the coefficients will eventually be applied is
needed.
-/

namespace B26.Color
open Finset

structure Packed where
  code : ℤ
  bound : ℕ
  deriving DecidableEq

namespace Packed

set_option exponentiation.threshold 1024

def bits := 512
def base : ℕ := 2^bits

instance : Zero Packed := ⟨⟨0,0⟩⟩
instance : Add Packed := ⟨fun x y => ⟨x.code+y.code,x.bound+y.bound⟩⟩
instance : Neg Packed := ⟨fun x => ⟨-x.code,x.bound⟩⟩

def term (i : ℕ) (z : ℤ) : Packed := ⟨z * ((2:ℕ) ^ (bits*i) : ℕ), z.natAbs⟩

/-- The same coefficient sequence represents a real linear form and
the integer substituted for it. -/
def Represents (w : ℕ → ℝ) (p : Packed) (x : ℝ) : Prop :=
  ∃ f : ℕ →₀ ℤ,
    (f.sum fun i z => z * (base : ℤ)^i) = p.code ∧
    (f.sum fun i z => (z : ℝ) * w i) = x ∧
    ∀ i, (f i).natAbs ≤ p.bound

variable {w : ℕ → ℝ} {p q : Packed} {x y : ℝ}

lemma term_rep (w : ℕ → ℝ) (i : ℕ) (z : ℤ) :
    Represents w (term i z) ((z : ℝ) * w i) := by
  refine ⟨Finsupp.single i z,?_,?_,?_⟩
  · rw [Finsupp.sum_single_index (zero_mul _)]
    change z * (↑base : ℤ) ^ i = z * ↑((2:ℕ)^(bits*i))
    rw [pow_mul, Nat.cast_pow]
    rfl
  · simp [Finsupp.sum_single_index]
  · intro j
    by_cases h : i = j <;> simp [h, term]

lemma zero_rep (w : ℕ → ℝ) : Represents w 0 0 :=
  ⟨0,by simp; rfl,by simp,by simp⟩

lemma Represents.add (h : Represents w p x) (k : Represents w q y) :
    Represents w (p+q) (x+y) := by
  obtain ⟨f,a,b,c⟩ := h
  obtain ⟨g,d,e,l⟩ := k
  refine ⟨f+g,?_,?_,fun i => (Int.natAbs_add_le _ _).trans (Nat.add_le_add (c i) (l i))⟩
  · rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]), a, d]
    rfl
  · rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]), b, e]

lemma Represents.neg (h : Represents w p x) : Represents w (-p) (-x) := by
  obtain ⟨f,a,b,c⟩ := h
  refine ⟨-f,?_,?_,fun i => ?_⟩
  · change _ = -p.code
    simp [Finsupp.sum, ← a]
  · simp [Finsupp.sum, ← b]
  · change ((-f) i).natAbs ≤ p.bound
    simpa using c i

lemma sumWith_rep {α : Type} {f : α → Packed} {g : α → ℝ} {l : List α}
    (h : ∀ i ∈ l, Represents w (f i) (g i)) :
    Represents w (sumWith (·+·) 0 l f) (sumWith (·+·) 0 l g) := by
  induction l with
  | nil => exact zero_rep _
  | cons i t ih =>
    exact (h i List.mem_cons_self).add (ih (fun j hj => h j (List.mem_cons_of_mem i hj)))

/-- A signed number of absolute value less than the base cannot cancel
against a nonzero multiple of the base. Apply this to the first
nonzero coefficient. -/
theorem Represents.eq_zero (h : Represents w p x) (hc : p.code = 0)
    (hb : p.bound < base) : x = 0 := by
  obtain ⟨f,a,b,c⟩ := h
  rw [hc] at a
  rw [← b, Finsupp.sum]
  by_cases hs : f.support.Nonempty
  · let i := f.support.min' hs
    have hi : i ∈ f.support := min'_mem _ _
    have hz : (↑base : ℤ)^i ≠ 0 := by
      have hpos : 0 < base := (Nat.zero_le _).trans_lt hb
      positivity
    have hd : (base : ℤ)^(i+1) ∣
        ∑ j ∈ f.support.erase i, f j * (base : ℤ)^j := by
      apply Finset.dvd_sum
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      exact dvd_mul_of_dvd_right (pow_dvd_pow _
        (show i+1 ≤ j from lt_of_le_of_ne (min'_le _ _ hj) (Ne.symm hne))) _
    rw [Finsupp.sum, ← add_sum_erase _ _ hi] at a
    have hdiv : (base : ℤ) ∣ f i := by
      rw [eq_neg_of_add_eq_zero_right a, dvd_neg, pow_succ, mul_comm (f i)] at hd
      obtain ⟨k,hk⟩ := hd
      exact ⟨k, mul_left_cancel₀ hz (hk.trans (mul_assoc ..))⟩
    have hfi := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
      (by simpa using (c i).trans_lt hb)
    exact ((Finsupp.mem_support_iff.mp hi) hfi).elim
  · simp [not_nonempty_iff_eq_empty.mp hs]

theorem Represents.eq (h : Represents w p x) (k : Represents w q y)
    (hc : p.code = q.code) (hb : p.bound + q.bound < base) : x = y := by
  exact eq_neg_of_add_eq_zero_left ((h.add k.neg).eq_zero
    (show p.code + -q.code = 0 by simp [hc]) hb) |>.trans (neg_neg _)

end Packed
end B26.Color
