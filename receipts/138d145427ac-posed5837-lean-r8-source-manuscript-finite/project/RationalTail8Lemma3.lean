import RationalTail8Transfer
import RationalTail8Recovery

/-!
§11, Lemma 3. The highest difference of the patched odd moment has finite
support. The inner error comes directly from (17) and the polynomial fit.
Only the positive outer tail needs a growth estimate.
-/
noncomputable section
open Finset Polynomial Trinomial.Residues Trinomial.CommutatorError
namespace Trinomial.RationalTail

def lemma3Error (h T : ℕ) (E B : ℝ) :=
  (2*(T:ℝ)+1)*(((T:ℝ)*E)*2^h) + tailScale h T B * squareMass

lemma comparison {b g : ℤ → ℝ} {h n d T : ℕ} {B E : ℝ}
    (hb : Summable (zDiff 12 h b)) (hg : Summable (zDiff 12 h g))
    (hd : d < h) (hT : 2*(n+h*12) ≤ T) (hB : 0 ≤ B)
    (hi : ∀ k : ℤ, |(k:ℝ)| ≤ T → |b k-g k| ≤ T*E)
    (ho : ∀ k : ℤ, (T:ℝ) < |(k:ℝ)| → |b k-g k| ≤ B*(|(k:ℝ)|/T)^d) :
    |convolution (zDiff 12 h b) n - convolution (zDiff 12 h g) n| ≤ lemma3Error h T E B := by
  have sb : Summable (fun k => b k * G h n k) := summable_transfer hb n 0 h (by omega)
  have sg : Summable (fun k => g k * G h n k) := summable_transfer hg n 0 h (by omega)
  rw [transfer hb,transfer hg,← sb.tsum_sub sg]
  have er := (error_sum (fun k => b k-g k) hd hT hB hi ho).2
  simpa only [sub_mul,Real.norm_eq_abs,lemma3Error] using er

lemma reflect_error {a : ℤ → ℝ} (he : ∀ n : ℕ, a (-(n:ℤ)) = a n)
    (f : ℕ → ℝ) (c : ℝ) (k : ℤ) :
    |moment a k - oddMoment c f k| =
      |(k.natAbs:ℝ)*a (k.natAbs:ℤ) - c*f k.natAbs| := by
  cases k with
  | ofNat n => simp [moment,oddMoment]
  | negSucc n =>
    change |moment a (-(↑(n+1:ℕ):ℤ)) - oddMoment c f (-(↑(n+1:ℕ):ℤ))| = _
    have hn : ¬ 0 ≤ -(↑(n+1:ℕ):ℤ) := by omega
    rw [moment,oddMoment,if_neg hn,he,Int.cast_neg,neg_neg,Int.toNat_natCast,
      neg_mul,neg_sub_neg,abs_sub_comm,Int.cast_natCast]
    rfl

lemma inner {a : ℤ → ℝ} (D : ℕ → ℤ) (P : ℕ → ℝ[X])
    {A T : ℕ} {c t E : ℝ} (hE : 0 ≤ E)
    (hfit : ∀ n : ℕ, 3*A ≤ n → n ≤ T → (P (n%12)).eval (n:ℝ) = D n)
    (h17 : ∀ n : ℕ, 0 < n → n ≤ T → |a n - c*((D n:ℝ)-t)/n| ≤ E)
    (n : ℕ) (hn : n ≤ T) :
    |(n:ℝ)*a n - c*patch A D P t n| ≤ T*E := by
  by_cases hz : n = 0
  · subst n
    simpa [patch] using (mul_nonneg (Nat.cast_nonneg T) hE)
  have h : patch A D P t n = (D n:ℝ)-t := by
    rw [patch,if_neg hz]
    split
    · rfl
    · rw [cont,hfit n (by omega) hn]
  have hn' : 0 < (n:ℝ) := by positivity
  have hh := mul_le_mul_of_nonneg_left (h17 n (by omega) hn) hn'.le
  rw [h,show (n:ℝ)*a n - c*((D n:ℝ)-t) =
    n*(a n - c*((D n:ℝ)-t)/n) by rw [mul_sub (n:ℝ),mul_div_cancel₀ _ hn'.ne'],
    abs_mul,abs_of_pos hn']
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hE)

theorem lemma3 {a : ℤ → ℝ} (hb : Summable (moment a)) (he : ∀ n : ℕ, a (-(n:ℤ)) = a n)
    (D : ℕ → ℤ) (P : ℕ → ℝ[X]) {A T n r d : ℕ} {c t E B : ℝ}
    (hp : ∀ i < 12, (P i).natDegree ≤ r)
    (hfit : ∀ k : ℕ, 3*A ≤ k → k ≤ T → (P (k%12)).eval (k:ℝ) = D k)
    (hd : d ≤ r) (ha : 3*A ≤ T) (hT : 2*(n+(r+1)*12) ≤ T) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (h17 : ∀ k : ℕ, 0 < k → k ≤ T → |a k - c*((D k:ℝ)-t)/k| ≤ E)
    (ho : ∀ k : ℕ, T < k → |(k:ℝ)*a k-c*cont P t k| ≤ B*((k:ℝ)/T)^d) :
    |convolution (zDiff 12 (r+1) (moment a)) n -
      convolution (zDiff 12 (r+1) (oddMoment c (patch A D P t))) n| ≤
      lemma3Error (r+1) T E B := by
  have hg : Summable (zDiff 12 (r+1) (oddMoment c (patch A D P t))) :=
    summable_of_ne_finset_zero (supported A D P c t hp)
  refine comparison (summable_zDiff hb 12 (r+1)) hg (Nat.lt_succ_of_le hd) hT hB ?_ ?_
  · intro k hk
    rw [reflect_error he]
    have hk' : |k| ≤ (T:ℤ) := by exact_mod_cast hk
    rw [← Int.natCast_natAbs] at hk'
    exact inner D P hE hfit h17 _ (by exact_mod_cast hk')
  · intro k hk
    have hk' : (T:ℤ) < |k| := by exact_mod_cast hk
    rw [← Int.natCast_natAbs] at hk'
    have hlt : T < k.natAbs := by exact_mod_cast hk'
    have he' : |(k:ℝ)| = k.natAbs := by
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    rw [reflect_error he,tail _ _ _ _ (by omega),he']
    exact ho _ hlt

#print axioms comparison
#print axioms lemma3
end Trinomial.RationalTail
