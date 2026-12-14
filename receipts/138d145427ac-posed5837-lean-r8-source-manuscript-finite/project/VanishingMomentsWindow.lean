import VanishingMomentsSum
import RankWindowTrace

/-! §9. Applying the bilateral estimate to the even extension of (20).
The Fourier multiplier identity and its coefficient estimates are inputs. -/
noncomputable section
namespace Trinomial.VanishingMoments
open Trinomial.RankWindow
variable {m n J H : ℕ} {A B K E C D μ : ℝ} {h : ℤ → ℝ} {G U : ℕ → ℝ}

lemma inside_window (hn : 2 ≤ n) (hj : 2*n ≤ J) {j : ℤ}
    (h : 2*|(j:ℝ)| ≤ n) :
    1 ≤ ((n:ℤ)+j).natAbs ∧ ((n:ℤ)+j).natAbs ≤ J ∧
      (((n:ℤ)+j).natAbs:ℝ) = n+j := by
  have hz : 2*|j| ≤ (n:ℤ) := by exact_mod_cast h
  have hp : 0 ≤ (n:ℤ)+j := by linarith [neg_le_abs j]
  have hq : (n:ℤ)+j ≤ J := by
    have hn' : 2*(n:ℤ) ≤ J := by exact_mod_cast hj
    linarith [le_abs_self j]
  have hl : 1 ≤ (n:ℤ)+j := by
    have hn' : 2 ≤ (n:ℤ) := by exact_mod_cast hn
    linarith [neg_le_abs j]
  refine ⟨by omega,by omega,?_⟩
  rw [Nat.cast_natAbs,abs_of_nonneg hp,Int.cast_add,Int.cast_natCast]

def windowCost (m : ℕ) (K T : ℝ) := 9*K+((m:ℝ)+1)*T

/-- The displayed assumptions use the exact form of equation20 and
constants20. The point n+j is only tested in the short window in the near
range. Outside it the even extension is bounded using (15). -/
theorem window_estimate {T : ℝ} (hn : 2 ≤ n) (hj : 2*n ≤ J)
    (hm : moments h m) (hK : 0 ≤ K) (he : 0 ≤ E) (hD : 0 ≤ D)
    (h2 : ∀ j : ℤ, |h j| ≤ C/(1+|(j:ℝ)|)^2)
    (hd : ∀ j : ℤ, |h j| ≤ D/(1+|(j:ℝ)|)^(m+4))
    (h15 : ∀ i : ℕ, |G i| + |U i| ≤ K*(1+i)^2)
    (h20 : ∀ i : ℕ, 1 ≤ i → i ≤ J → |normalized G U μ i - (A+B/i)| ≤ E)
    (hc : |A|+|B| ≤ T) :
    |∑' j : ℤ, h j * normalized G U μ ((n:ℤ)+j).natAbs| ≤
      (E*C+windowCost m K T*(2/n)^m*D)*(∑' j, weight j) := by
  let R := fun j : ℤ => normalized G U μ ((n:ℤ)+j).natAbs
  have hu (j : ℤ) (hx : 2*|(j:ℝ)| ≤ n) : |R j-(A+B/(n+j))| ≤ E := by
    obtain ⟨h1,hj',eq⟩ := inside_window hn hj hx
    rw [← eq]
    exact h20 _ h1 hj'
  have hv (j : ℤ) : |R j| ≤ K*(1+|(n:ℝ)+j|)^2 := by
    have hz := (normalized_bound G U μ ((n:ℤ)+j).natAbs).trans (h15 _)
    simpa only [R,Nat.cast_natAbs,Int.cast_abs,Int.cast_add,Int.cast_natCast] using hz
  have hw : 0 ≤ ∑' j, weight j := tsum_nonneg (fun j => by unfold weight; positivity)
  have ht : cost m A B K ≤ windowCost m K T := by
    unfold cost windowCost
    nlinarith [Nat.cast_nonneg (α:=ℝ) m,mul_nonneg (abs_nonneg A) (Nat.cast_nonneg (α:=ℝ) m)]
  refine (convolution_estimate hm (by exact_mod_cast hn : (2:ℝ) ≤ n) hK he h2 hd R hu hv).2.trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht (by positivity)) hD)) hw

/-- The finite conclusion of §9 Lemma 1 with m₂=⌊H/2⌋−4.
Here D is the high derivative bound C^H (CH)^⌊H/2⌋. -/
theorem lemma1 {T : ℝ} {P : ℕ → ℝ} (hH : 8 ≤ H)
    (hn : H^2 ≤ n) (hj : 2*n ≤ J)
    (hm : moments h (H/2-4)) (hK : 0 ≤ K) (he : 0 ≤ E) (hD : 0 ≤ D)
    (h2 : ∀ j : ℤ, |h j| ≤ C/(1+|(j:ℝ)|)^2)
    (hd : ∀ j : ℤ, |h j| ≤ D/(1+|(j:ℝ)|)^(H/2))
    (h15 : ∀ i : ℕ, |G i| + |U i| ≤ K*(1+i)^2)
    (h20 : ∀ i : ℕ, 1 ≤ i → i ≤ J → |normalized G U μ i - (A+B/i)| ≤ E)
    (hc : |A|+|B| ≤ T)
    (hconv : P n = ∑' j : ℤ, h j * normalized G U μ ((n:ℤ)+j).natAbs) :
    |P n| ≤ (E*C+windowCost (H/2-4) K T*(2/n)^(H/2-4)*D)*(∑' j, weight j) := by
  rw [hconv]
  apply window_estimate (by nlinarith) hj hm hK he hD h2 _ h15 h20 hc
  rwa [Nat.sub_add_cancel (show 4 ≤ H/2 by omega)]

#print axioms window_estimate
#print axioms lemma1
end Trinomial.VanishingMoments
