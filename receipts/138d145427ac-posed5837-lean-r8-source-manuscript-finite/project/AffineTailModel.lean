import AffineTail

/-! §13. Both copies of the main term in (27). The polynomial tail
itself is never summed. Its first difference modulo constants is finite. -/
noncomputable section
open Finset Trinomial.Residues
namespace Trinomial.AffineTail

def model (u v : ℝ) (k : ℤ) : ℝ :=
  u*k + (if k = 0 then 0 else if k > 0 then v else -v)

def spike (v : ℝ) (k : ℤ) : ℝ := 2*v*edge 0 12 (-k)

lemma model_step (u v : ℝ) (k : ℤ) :
    model u v (k+12) - model u v k = 12*u + spike v k := by
  unfold model spike edge
  push_cast
  split_ifs <;> first | omega | ring

lemma after_step (u v : ℝ) {r : ℕ} (hr : 0 < r) :
    zDiff 12 (r+1) (model u v) = zDiff 12 r (spike v) := by
  induction r with
  | zero => omega
  | succ r ih =>
    funext k
    by_cases hr' : r = 0
    · subst r
      simp only [zDiff,Nat.cast_ofNat,model_step]
      ring
    · have h := ih (by omega)
      rw [zDiff,h,zDiff]

lemma spike_summable (v : ℝ) : Summable (spike v) := by
  apply summable_of_ne_finset_zero (s:=Icc (-12:ℤ) 0)
  intro k hk
  simp only [mem_Icc] at hk
  unfold spike edge
  split_ifs <;> first | omega | ring

def avg (v : ℝ) (n : ℕ) := ∑ i ∈ range 13, wt i * (v * (1/((n:ℝ)+i)))

lemma spike_conv (v : ℝ) (n : ℕ) :
    convolution (spike v) n = avg v n := by
  unfold convolution
  rw [← (Equiv.neg ℤ).tsum_eq (fun k => kernel n k*spike v k)]
  trans ∑' k : ℤ, edge 0 12 k * (v * (1/((n:ℝ)+k)))
  · apply tsum_congr
    intro k
    simp only [Equiv.neg_apply,spike,neg_neg,kernel,Int.cast_neg,sub_neg_eq_add]
    by_cases hk : 0 ≤ k
    · rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+k),one_div,one_div,mul_inv_rev]
      ring
    · have he : edge 0 12 k = 0 := by unfold edge; rw [if_neg (by omega), if_neg (by omega)]
      rw [he];ring
  · rw [edge_sum]
    simp [avg,strip,wt]

lemma diff_avg (v : ℝ) (n r : ℕ) :
    diff 12 r (avg v) n =
      v * ∑ i ∈ range 13, wt i * diff 12 r (fun m => 1/((m:ℝ)+i)) n := by
  induction r generalizing n with
  | zero =>
    simp only [avg,diff,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  | succ r ih =>
    rw [diff,ih,ih,← mul_sub,← sum_sub_distrib]
    simp only [diff,mul_sub]

theorem first_copy (u v : ℝ) {r : ℕ} (hr : 0 < r) :
    convolution (zDiff 12 (r+1) (model u v)) (100*(r+1)) = v*coeff r := by
  rw [after_step u v hr,← transfer_to_data (spike_summable v),
    show convolution (spike v) = avg v from funext (spike_conv v),diff_avg]
  rfl

def line (u v : ℝ) (n : ℕ) := 12*u + avg v n

lemma diff_line (u v : ℝ) {r : ℕ} (hr : 0 < r) (n : ℕ) :
    diff 12 r (line u v) n = diff 12 r (avg v) n := by
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
    by_cases hr' : r = 0
    · subst r; simp [diff,line]
    · rw [diff,ih (by omega),ih (by omega),diff]

theorem second_copy (u v : ℝ) {r : ℕ} (hr : 0 < r) :
    diff 12 r (line u v) (100*(r+1)) = v*coeff r := by
  rw [diff_line u v hr,diff_avg]
  rfl

lemma diff_error (d r n : ℕ) (f g : ℕ → ℝ) (E : ℝ)
    (h : ∀ m, n ≤ m → m ≤ n+d*r → |f m - g m| ≤ E) :
    |diff d r f n - diff d r g n| ≤ 2^r*E := by
  induction r generalizing n with
  | zero => simpa [diff] using h n le_rfl (by omega)
  | succ r ih =>
    simp only [Nat.mul_succ] at h
    have h1 := ih (n+d) (fun m hm hm' => h m (by omega) (by omega))
    have h2 := ih n (fun m hm hm' => h m hm (by omega))
    rw [diff,diff,sub_sub_sub_comm,pow_succ]
    apply (abs_sub _ _).trans
    linarith

lemma strip_error (u v E : ℝ) (a : ℤ → ℝ) (n : ℕ)
    (h : ∀ k : ℕ, n ≤ k → k ≤ n+12 → |a k - (u + v*(1/(k:ℝ)))| ≤ E) :
    |strip 12 a n - line u v n| ≤ 12*E := by
  have he : strip 12 a n - line u v n =
      ∑ i ∈ range 13, wt i * (a ↑(n+i) - (u + v*(1/(↑(n+i):ℝ)))) := by
    simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
    rw [← sum_mul,wt_sum]
    simp [strip,wt,line,avg]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  have hs : 12*E = ∑ i ∈ range 13, wt i * E := by rw [← sum_mul,wt_sum]
  rw [hs]
  apply sum_le_sum
  intro i hi
  rw [abs_mul,abs_of_pos (wt_pos i)]
  rw [mem_range] at hi
  apply mul_le_mul_of_nonneg_left _ (wt_pos i).le
  exact h (n+i) (by omega) (by omega)

/-- The finite quantitative form of (27). The first approximation is the
output needed from Lemma 3, the second from equation (17). -/
theorem formula27 {a : ℤ → ℝ} (ha : Summable a) (hb : Summable (moment a))
    (u v E F : ℝ) {r : ℕ} (hr : 0 < r) (n : ℕ) (hn : n = 100*(r+1))
    (h3 : |convolution (zDiff 12 (r+1) (moment a)) n -
      convolution (zDiff 12 (r+1) (model u v)) n| ≤ F)
    (h17 : ∀ k : ℕ, n ≤ k → k ≤ n+12*(r+1) → |a k - (u + v*(1/(k:ℝ)))| ≤ E) :
    |diff 12 (r+1) (fun m => (m:ℝ)*convolution a m) n - 2*v*coeff r| ≤
      F + 2^r*(12*E) := by
  have hd := diff_error 12 r n (strip 12 a) (line u v) (12*E)
    (fun m hm hm' => strip_error u v E a m
      (fun k hk hk' => h17 k (by omega) (by omega)))
  subst n
  rw [first_copy u v hr] at h3
  rw [second_copy u v hr] at hd
  rw [commutator_infinite ha hb 12 (by decide),show 2*v*coeff r = v*coeff r + v*coeff r by ring,
    add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h3 hd)

#print axioms first_copy
#print axioms second_copy
#print axioms formula27
end Trinomial.AffineTail
