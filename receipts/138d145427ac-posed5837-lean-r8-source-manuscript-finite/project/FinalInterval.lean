import PrimeMultiples
import FiniteRank
import Mathlib.NumberTheory.Chebyshev

/-! §14. A quantitative last interval. All tolerances are absolute. An
even interval of length 2m suffices once 2^m exceeds the intercept bound.
No assumption of affineness, divisibility of an intercept or zero traces. -/
noncomputable section
open Finset
namespace Trinomial.FinalInterval

lemma linear_lt_pow {m : ℕ} (hm : 3 ≤ m) : 2*m+1 ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m h ih => rw [pow_succ];omega

lemma lcm_lower {m : ℕ} (hm : 3 ≤ m) : 2^m ≤ Nat.lcmUpto (2*m) := by
  have hl := Chebyshev.two_pow_le_mul_lcmUpto (2*m)
  rw [two_mul m,pow_add] at hl
  have hu := Nat.mul_le_mul_right (Nat.lcmUpto (m+m)) (linear_lt_pow hm)
  rw [two_mul m] at hu ⊢
  exact le_of_mul_le_mul_left (hl.trans hu) (by positivity)

lemma intercept_zero (S : ℕ → ℤ) {m : ℕ} (hm : 3 ≤ m) (a b ε : ℝ)
    (he : ε < 1/4) (hb : |b| + 3*ε < (2:ℝ)^m)
    (hfit : ∀ n : ℕ, 1 ≤ n → n ≤ 2*m →
       |(n:ℝ)*S n - (a*n + b)| ≤ ε) : S 1 = S 2 := by
  let U (n : ℕ) := (n:ℤ)*S n
  have affine (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 2*m) :
      U n - U 1 = ((n:ℤ)-1)*(U 2-U 1) := by
    refine PrimeMultiples.affine_by_congruence U (2*m) 1 (by decide) a b
      (fun _ _ _ => one_dvd _) ?_ n h1 h2
    intro i hi hi'
    dsimp [U]
    push_cast
    exact (hfit i hi hi').trans_lt he
  let z := 2*U 1-U 2
  have hd : Nat.lcmUpto (2*m) ∣ z.natAbs := by
    apply Finset.lcm_dvd
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    apply Int.natCast_dvd.mp
    change (n:ℤ) ∣ z
    refine ⟨S n - (U 2 - U 1),?_⟩
    have eq := affine n h1 h2
    change (n:ℤ)*S n - U 1 = _ at eq
    dsimp only [z]
    linear_combination -eq
  have hs : z.natAbs < 2^m := by
    have h1 := abs_le.mp (hfit 1 le_rfl (by omega))
    have h2 := abs_le.mp (hfit 2 (by decide) (by omega))
    have ht : |(z:ℝ)| < 2^m := by
      dsimp [z,U]
      norm_num at h1 h2 ⊢
      apply abs_lt.mpr
      constructor <;> linarith [le_abs_self b,neg_le_abs b]
    rw [← Int.cast_abs,← Int.natCast_natAbs] at ht
    exact_mod_cast ht
  have heq := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hd (hs.trans_le (lcm_lower hm)))
  dsimp [z,U] at heq
  norm_num at heq
  omega

/-- If the intercept exceeds three errors, equality at 1 and 2 is impossible. -/
theorem no_fit (S : ℕ → ℤ) {m : ℕ} (hm : 3 ≤ m) (a b ε : ℝ)
    (he : ε < 1/4) (hb : |b| + 3*ε < (2:ℝ)^m) (hbig : 3*ε < |b|)
    (hfit : ∀ n : ℕ, 1 ≤ n → n ≤ 2*m →
       |(n:ℝ)*S n - (a*n + b)| ≤ ε) : False := by
  have heq := intercept_zero S hm a b ε he hb hfit
  have h1 := abs_le.mp (hfit 1 le_rfl (by omega))
  have h2 := abs_le.mp (hfit 2 (by decide) (by omega))
  rw [heq] at h1
  norm_num at h1 h2
  exact hbig.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

/-- Equations (8)–(10) after the bounds on ct, t and K/L.
Here a = 2/γ, g n = G_n/(Lℓ), g₀ = u/L-δ. -/
theorem last_interval (S D : ℕ → ℤ) (g : ℕ → ℝ) {m : ℕ} (hm : 3 ≤ m)
    (a t g₀ ε : ℝ) (he : ε < 1/4) (ht : |t| < 1/2)
    (hb : |a*t/2| + 3*ε < (2:ℝ)^m) (hbig : 3*ε < |a*t/2|)
    (h10 : ∀ n : ℕ, 1 ≤ n → n ≤ 2*m → |(D n:ℝ) - t| ≤ 1/2)
    (h9 : ∀ n : ℕ, 1 ≤ n → n ≤ 2*m → |2*n*(g n - g₀)| ≤ ε)
    (h8 : ∀ n : ℕ, 1 ≤ n → n ≤ 2*m →
       |(n:ℝ)*(2*S n-D n) - (a*(D n-t)+n*t-2*n*g n)| ≤ ε) : False := by
  apply no_fit S hm (t/2-g₀) (-(a*t/2)) ε he (by rwa [abs_neg]) (by rwa [abs_neg])
  intro n h1 h2
  have hd := abs_le.mp (h10 n h1 h2)
  have ht' := abs_lt.mp ht
  have hd0 : D n = 0 := FiniteRank.int_small (abs_lt.mpr ⟨by linarith,by linarith⟩)
  have hu := abs_le.mp (h8 n h1 h2)
  have hv := abs_le.mp (h9 n h1 h2)
  rw [hd0,Int.cast_zero] at hu
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms lcm_lower
#print axioms intercept_zero
#print axioms no_fit
#print axioms last_interval
end Trinomial.FinalInterval
