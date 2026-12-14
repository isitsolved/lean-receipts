import AffineTailZero

/-! §13 in the variables of (16), (17), and Lemma 3. The only
smallness tests are numerical inequalities in the error bounds, scales,
and affine parameters. No assumption about high differences of Y or
the value of the intercept is needed. -/
noncomputable section
open Trinomial.Residues
namespace Trinomial.AffineTail

theorem affine_case {a : ℤ → ℝ} (ha : Summable a) (hb : Summable (moment a))
    (Y D : ℕ → ℤ) (μ ν : ℤ) (c t γ ℓ e E F : ℝ)
    (r : ℕ) (hr : 0 < r) (n : ℕ) (hn : n = 100*(r+1))
    (hc : 0 < c) (ht : 0 ≤ t) (ht' : t ≤ 2/3) (hl : 0 < ℓ)
    (hd : ∀ m : ℕ, n ≤ m → m ≤ n+12*(r+1) → D m = μ*m+ν)
    (h16 : ∀ m : ℕ, n ≤ m → m ≤ n+12*(r+1) →
      |(Y m:ℝ) - (2/γ*((D m:ℝ)-t)+m*t-2*m/ℓ*convolution a m)| ≤ e)
    (h17 : ∀ m : ℕ, n ≤ m → m ≤ n+12*(r+1) → |a m - c*((D m:ℝ)-t)/m| ≤ E)
    (h3 : |convolution (zDiff 12 (r+1) (moment a)) n -
      convolution (zDiff 12 (r+1) (model (c*μ) (c*((ν:ℝ)-t)))) n| ≤ F)
    (hsize : 2^(r+1)*e + 2/ℓ*(F + 2^r*(12*E) + 2*|c*((ν:ℝ)-t)| *(12*high r)) < 1)
    (hsmall : 3*tailBound r (2^(r+1)*e) (2/ℓ) (F + 2^r*(12*E)) < c) :
    diff 12 (r+1) (fun m => (Y m:ℝ)) n = 0 ∧
      ν = 0 ∧ c*t ≤ tailBound r (2^(r+1)*e) (2/ℓ) (F + 2^r*(12*E)) := by
  refine affine_conclusion Y (fun m => (m:ℝ)*convolution a m)
    (2/γ*μ + t) (2/γ*((ν:ℝ)-t)) (2/ℓ) e (F + 2^r*(12*E))
    c t ν r hr n (by omega) hc ht ht' (by positivity) ?_ ?_ hsize hsmall
  · intro m hm hm'
    have h := h16 m hm hm'
    rw [hd m hm hm',Int.cast_add,Int.cast_mul,Int.cast_natCast] at h
    convert h using 3
    ring
  · apply formula27 ha hb _ _ E F hr n hn h3
    intro m hm hm'
    have h := h17 m hm hm'
    rw [hd m hm hm',Int.cast_add,Int.cast_mul,Int.cast_natCast] at h
    have hp : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    convert h using 3
    field_simp
    ring
#print axioms affine_case
end Trinomial.AffineTail
