import Residues
import Mathlib.NumberTheory.Chebyshev

/-! §11, equation (24). The kernel at the origin is zero. The differences on
the convolution are transferred to its data over all of ℤ by translation.
The order in (24) is h+1 in this module. -/
noncomputable section
open Finset
namespace Trinomial.Residues

def convolution (a : ℤ → ℝ) (n : ℕ) : ℝ := ∑' k : ℤ, kernel n k * a k
def moment (a : ℤ → ℝ) (k : ℤ) : ℝ := (k:ℝ)*a k
def zDiff (d : ℕ) : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, a, k => a k
  | h+1, a, k => zDiff d h a (k+d) - zDiff d h a k

def strip (d : ℕ) (a : ℤ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (d+1), (if i=0 ∨ i=d then (1:ℝ)/2 else 1)*a ((n:ℤ)+i)

theorem kernel_bound (n : ℕ) (k : ℤ) : ‖kernel n k‖ ≤ 1 := by
  by_cases he : (n:ℤ) = k
  · subst k; simp [kernel]
  have hi : 1 ≤ |(n:ℤ)-k| := by rw [← Int.natCast_natAbs];omega
  have hh : 1 ≤ |(n:ℝ)-k| := by exact_mod_cast hi
  rw [kernel,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (div_le_iff₀ (by linarith : 0 < 2*|(n:ℝ)-k|)).2 (by linarith)

theorem conv_summable {a : ℤ → ℝ} (ha : Summable a) (n : ℕ) :
    Summable (fun k => kernel n k*a k) := by
  apply Summable.of_norm_bounded ha.norm
  intro k
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (kernel_bound _ _)

lemma summable_zDiff {a : ℤ → ℝ} (ha : Summable a) (d h : ℕ) :
    Summable (zDiff d h a) := by
  induction h with
  | zero => exact ha
  | succ h ih => exact (((Equiv.addRight (d:ℤ)).summable_iff).2 ih).sub ih

lemma translate_conv {a : ℤ → ℝ} (ha : Summable a) (n d : ℕ) :
    convolution a (n+d) - convolution a n =
      convolution (fun k => a (k+d)-a k) n := by
  have hh : Summable (fun k : ℤ => a (k+d)) :=
    (Equiv.addRight (d:ℤ)).summable_iff.2 ha
  unfold convolution
  simp_rw [mul_sub]
  rw [(conv_summable hh n).tsum_sub (conv_summable ha n)]
  congr 1
  rw [← (Equiv.addRight (d:ℤ)).tsum_eq (fun k => kernel (n+d) k*a k)]
  apply tsum_congr
  intro k
  simp only [Equiv.coe_addRight,kernel,Nat.cast_add,Int.cast_add,Int.cast_natCast,
    add_sub_add_right_eq_sub]

theorem transfer_to_data {a : ℤ → ℝ} (ha : Summable a) (n d h : ℕ) :
    diff d h (convolution a) n = convolution (zDiff d h a) n := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    rw [diff,ih,ih,translate_conv (summable_zDiff ha d h)]
    rfl

lemma edge_sum (a : ℤ → ℝ) (d n : ℕ) :
    (∑' k : ℤ, edge n d k*a k) = strip d a n := by
  rw [tsum_eq_sum (s := Icc (n:ℤ) ((n:ℤ)+d)) (by
    intro k hk
    simp only [mem_Icc] at hk
    unfold edge
    split_ifs <;> first | omega | ring)]
  symm
  unfold strip
  refine sum_bij (fun i _ => (n:ℤ) + i) ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_range] at hi;rw [mem_Icc];omega
  · intro i _ j _ h;omega
  · intro k hk
    rw [mem_Icc] at hk
    exact ⟨(k-n).toNat,mem_range.mpr (by omega),by omega⟩
  · intro i hi
    rw [mem_range] at hi
    unfold edge
    split_ifs <;> first | rfl | omega

lemma basic_comm {a : ℤ → ℝ} (ha : Summable a) (hb : Summable (moment a))
    (n d : ℕ) (hd : 0 < d) :
    ((n+d:ℕ):ℝ)*convolution a (n+d) - (n:ℝ)*convolution a n =
    convolution (moment a) (n+d) - convolution (moment a) n + strip d a n := by
  let F (m : ℕ) (k : ℤ) := (m:ℝ)*(kernel m k * a k) - kernel m k*moment a k
  have hF (m : ℕ) : Summable (F m) :=
    ((conv_summable ha m).mul_left _).sub (conv_summable hb m)
  have hid (m : ℕ) : ∑' k, F m k = (m:ℝ)*convolution a m - convolution (moment a) m := by
    unfold F convolution
    rw [((conv_summable ha m).mul_left _).tsum_sub (conv_summable hb m),tsum_mul_left]
  have hdiff : (∑' k, (F (n+d) k - F n k)) = strip d a n := by
    rw [← edge_sum]
    apply tsum_congr
    intro k
    unfold F moment
    rw [← kernel_commutator n d hd k]
    ring
  rw [(hF _).tsum_sub (hF _),hid,hid] at hdiff
  linarith

theorem commutator_infinite {a : ℤ → ℝ} (ha : Summable a) (hb : Summable (moment a))
    (d : ℕ) (hd : 0 < d) (h n : ℕ) :
    diff d (h+1) (fun m => (m:ℝ)*convolution a m) n =
      convolution (zDiff d (h+1) (moment a)) n + diff d h (strip d a) n := by
  rw [← transfer_to_data hb]
  induction h generalizing n with
  | zero => exact basic_comm ha hb n d hd
  | succ h ih =>
    have ds (j : ℕ) (f : ℕ → ℝ) : diff d (j+1) f n = diff d j f (n+d) - diff d j f n := rfl
    rw [ds (h+1),ih,ih,ds (h+1),ds h (strip d a)]
    ring

#print axioms transfer_to_data
#print axioms commutator_infinite
end Trinomial.Residues
