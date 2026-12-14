import InfiniteCommutator
import Mathlib.Analysis.PSeries

/-! §11 Lemma 3. The denominator product and kernel estimates away
from the origin, together with the elementary near-field bound. -/
noncomputable section
open Finset Trinomial.Residues
namespace Trinomial.CommutatorError

def G (h n : ℕ) (k : ℤ) := diff 12 h (fun m => kernel m k) n
def P (h n : ℕ) (k : ℤ) := ∏ i ∈ range (h+1), |(n:ℝ)-k+i*12|

lemma near_bound (h n : ℕ) (k : ℤ) : |G h n k| ≤ (2:ℝ)^h := by
  induction h generalizing n with
  | zero => simpa [G,diff] using kernel_bound n k
  | succ h ih =>
    change |G h (n+12) k - G h n k| ≤ _
    rw [pow_succ,mul_two]
    exact (abs_sub _ _).trans (add_le_add (ih _) (ih _))

lemma p_left (h n : ℕ) (k : ℤ) :
    P (h+1) n k = P h (n+12) k * |(n:ℝ)-k| := by
  unfold P
  rw [prod_range_succ']
  simp only [Nat.cast_zero,zero_mul,add_zero]
  congr 1
  apply prod_congr rfl
  intro i _
  push_cast
  congr 1
  ring

lemma p_right (h n : ℕ) (k : ℤ) :
    P (h+1) n k = P h n k * |(n:ℝ)-k+((h:ℝ)+1)*12| := by
  unfold P
  rw [prod_range_succ]
  push_cast
  rfl

theorem kernel_formula (h n : ℕ) (k : ℤ) (hk : (n:ℝ)+h*12 < |(k:ℝ)|) :
    2*G h n k*P h n k = (if 0 < (k:ℝ) then 12 else -12)^h * h.factorial := by
  induction h generalizing n with
  | zero =>
    have hn : (n:ℝ)-k ≠ 0 := by
      intro he
      rw [← sub_eq_zero.mp he,abs_of_nonneg (by positivity)] at hk
      simp at hk
    simp [G,diff,kernel,P]
    field_simp
  | succ h ih =>
    push_cast at hk
    have hl := ih (n+12) (by push_cast;linarith)
    have hr := ih n (by linarith)
    change 2*(G h (n+12) k - G h n k)*P (h+1) n k = _
    rw [mul_sub,sub_mul,p_left,← mul_assoc,hl,← p_left,p_right,← mul_assoc,hr,
      pow_succ,Nat.factorial_succ]
    push_cast
    split
    · rename_i hp
      rw [abs_of_pos hp] at hk
      rw [abs_of_neg (by linarith),abs_of_neg (by linarith)]
      ring
    · rename_i hp
      rw [abs_of_nonpos (by linarith)] at hk
      rw [abs_of_pos (by linarith),abs_of_pos (by linarith)]
      ring

theorem kernel_decay (h n : ℕ) (k : ℤ) (hk : 2*((n:ℝ)+h*12) < |(k:ℝ)|) :
    |G h n k| * |(k:ℝ)|^(h+1) ≤ (24*(h:ℝ))^h := by
  have h0 : 0 ≤ (n:ℝ)+h*12 := by positivity
  have he := congrArg abs (kernel_formula h n k (by linarith))
  have hP : (|(k:ℝ)|/2)^(h+1) ≤ P h n k := by
    have hp : ∏ _i ∈ range (h+1), (|(k:ℝ)|/2) = (|(k:ℝ)|/2)^(h+1) := by simp [div_pow]
    rw [← hp]
    apply prod_le_prod (fun _ _ => by positivity)
    intro i hi
    have hi' : (i:ℝ) ≤ h := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    have ht := le_abs_self ((n:ℝ)-k+i*12)
    have ht' := neg_le_abs ((n:ℝ)-k+i*12)
    rcases le_total 0 (k:ℝ) with h|h
    · rw [abs_of_nonneg h] at hk ⊢; linarith
    · rw [abs_of_nonpos h] at hk ⊢; linarith
  have hc : |(if 0 < (k:ℝ) then 12 else -12 : ℝ)| = 12 := by split <;> norm_num
  simp only [abs_mul,abs_pow,hc,abs_of_nonneg (show (0:ℝ) ≤ h.factorial by positivity),
    abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] at he
  rw [abs_of_nonneg (show 0 ≤ P h n k from le_trans (by positivity) hP)] at he
  have hm := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 2*|G h n k|)
  rw [he,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),pow_succ (2:ℝ)] at hm
  have hf : (h.factorial:ℝ) ≤ (h:ℝ)^h := by exact_mod_cast Nat.factorial_le_pow h
  calc
    _ ≤ (12:ℝ)^h*h.factorial * 2^h := by linarith
    _ ≤ 12^h*(h:ℝ)^h * 2^h := by gcongr
    _ = _ := by rw [← mul_pow,← mul_pow];congr 1;ring


def tailScale (h T : ℕ) (B : ℝ) := B*(24*(h:ℝ))^h/(T:ℝ)^(h-1)

theorem tail_bound {h n D T : ℕ} {B : ℝ} {k : ℤ} {v : ℝ}
    (hD : D < h) (hT : 2*(n+h*12) ≤ T) (hB : 0 ≤ B)
    (hk : (T:ℝ) < |(k:ℝ)|) (hv : |v| ≤ B*(|(k:ℝ)|/T)^D) :
    ‖v * G h n k‖ ≤ tailScale h T B * (1/(k:ℝ)^2) := by
  obtain _|r := h
  · omega
  have ht : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hk0 : 0 < |(k:ℝ)| := ht.trans hk
  have hg := kernel_decay (r+1) n k
    (lt_of_le_of_lt (by exact_mod_cast hT : 2*((n:ℝ)+(↑(r+1:ℕ):ℝ)*12) ≤ T) hk)
  have hv' := hv.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ((one_le_div ht).mpr hk.le) (Nat.le_of_lt_succ hD)) hB)
  rw [Real.norm_eq_abs,abs_mul,← sq_abs (k:ℝ)]
  refine (mul_le_mul_of_nonneg_right hv' (abs_nonneg _)).trans ?_
  unfold tailScale
  rw [Nat.add_sub_cancel,div_pow]
  have hk2 : |(k:ℝ)|^(r+1+1) = |(k:ℝ)|^r * |(k:ℝ)|^2 := by rw [← pow_add]
  rw [hk2] at hg
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hg hB]

def squareMass := ∑' k : ℤ, 1/(k:ℝ)^2

/-- The right side of (25), with T the cutoff (floor J/4), W the
uniform inner error, and D the growth degree. The outer bound retains
just one factor T beyond the geometric ratio (24 h / T)^h. -/
theorem error_sum (c : ℤ → ℝ) {h n D T : ℕ} {W B : ℝ}
    (hD : D < h) (hT : 2*(n+h*12) ≤ T) (hB : 0 ≤ B)
    (hi : ∀ k : ℤ, |(k:ℝ)| ≤ T → |c k| ≤ W)
    (ho : ∀ k : ℤ, (T:ℝ) < |(k:ℝ)| → |c k| ≤ B*(|(k:ℝ)|/T)^D) :
    Summable (fun k => c k * G h n k) ∧
    ‖∑' k, c k * G h n k‖ ≤ (2*(T:ℝ)+1)*(W*2^h) + tailScale h T B * squareMass := by
  let I := Icc (-(T:ℤ)) (T:ℤ)
  let u (k : ℤ) : ℝ := if k ∈ I then W*2^h else 0
  let v (k : ℤ) : ℝ := 1/(k:ℝ)^2
  have hu (k : ℤ) (hk : k ∉ I) : u k = 0 := if_neg hk
  have su : Summable u := summable_of_ne_finset_zero hu
  have sv : Summable v := Real.summable_one_div_int_pow.mpr (by decide)
  have ha := sv.mul_left (tailScale h T B)
  have hsum := su.add ha
  have hbound (k : ℤ) : ‖c k * G h n k‖ ≤ u k + tailScale h T B * v k := by
    by_cases ht : k ∈ I
    · have hlt : |(k:ℝ)| ≤ T := by
        have : |k| ≤ (T:ℤ) := abs_le.mpr (mem_Icc.mp ht)
        exact_mod_cast this
      refine le_add_of_le_of_nonneg ?_ (by unfold tailScale v; positivity)
      rw [Real.norm_eq_abs,abs_mul]
      simp only [u,if_pos ht]
      exact mul_le_mul (hi k hlt) (near_bound h n k) (abs_nonneg _) ((abs_nonneg _).trans (hi k hlt))
    · have hgt : (T:ℝ) < |(k:ℝ)| := by
        have : (T:ℤ) < |k| := lt_of_not_ge (fun he => ht (mem_Icc.mpr (abs_le.mp he)))
        exact_mod_cast this
      rw [hu k ht,zero_add]
      exact tail_bound hD hT hB hgt (ho k hgt)
  have hs : Summable (fun k => c k * G h n k) := Summable.of_norm_bounded hsum hbound
  refine ⟨hs,(norm_tsum_le_tsum_norm hs.norm).trans ((hs.norm.tsum_le_tsum hbound hsum).trans ?_)⟩
  rw [su.tsum_add ha,sv.tsum_mul_left,tsum_eq_sum hu]
  have hu' : ∑ k ∈ I, u k = (2*(T:ℝ)+1)*(W*2^h) := by
    have he : I.card = 2*T+1 := by unfold I; rw [Int.card_Icc]; omega
    rw [sum_congr rfl (g:=fun _ => W*2^h) (fun k hk => if_pos hk),sum_const,
      he,nsmul_eq_mul]
    push_cast
    rfl
  rw [hu']
  exact le_rfl

#print axioms kernel_decay
#print axioms error_sum
end Trinomial.CommutatorError
