import E19.Gram
import E19.Certificate

/-!
# Last-pair test from matrix trace and norm data

The hypotheses specify the squared norms of the columns at the chosen
index, the spectral moments, the elementary norm bounds and the extremal
Rayleigh bounds. The proof extracts the two spectral identities,
interlacing, the Frobenius estimate, and the diagonal allocation.
-/
namespace E19.Certificate
open Matrix

theorem interlace {s t p l r w : ℝ} (hst : t ≤ s) (hp : 0 ≤ p) (hw : w ≤ l)
    (h₁ : p+r+w = s+t) (h₂ : s^2+t^2 = p^2+2*p*l+r^2+w^2) :
    t ≤ r ∧ r ≤ s := by
  have hs : (p+r+w)^2 = (s+t)^2 := by rw [h₁]
  have h : (s-r)*(r-t) = p*(l-w) := by
    have hm := congrArg (fun z : ℝ => z*r) h₁
    linarith only [hs, h₂, hm]
  have hn : 0 ≤ (s-r)*(r-t) := h.symm ▸ mul_nonneg hp (sub_nonneg.mpr hw)
  constructor
  · by_contra! hr
    exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  · by_contra! hr
    exact (not_lt_of_ge hn) (mul_neg_of_neg_of_pos (by linarith) (by linarith))

theorem matrix_certificate {n k : Type} [Fintype n] [Fintype k] [DecidableEq k]
    (A B : Matrix n k ℂ) (j : k) (M : Matrix k k ℂ) (hM : M = Aᴴ*A + Bᴴ*B)
    {s t p b d r w T c : ℝ} (hst : t ≤ s) (hp : 0 ≤ p) (hc : 0 < c)
    (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hA : ((Aᴴ*A) j j).re = b) (hB : ((Bᴴ*B) j j).re = d)
    (hs : p + (M j j).re ≤ s) (hw : w ≤ (M j j).re)
    (h₁ : (trace (M + single j j (p : ℂ))).re = s+t)
    (h₂ : (trace ((M + single j j (p : ℂ)) * (M + single j j (p : ℂ)))).re = s^2+t^2)
    (h₃ : (trace M).re = r+w) (h₄ : (trace (M*M)).re = r^2+w^2)
    (ho : 4*T^2 ≤ r^2) (hf : T^2 ≤ (trace ((A*Bᴴ)ᴴ*(A*Bᴴ))).re)
    (hc2 : 4*c^2 = s^2+t^2+K*(s-t)^2) :
    0 < c-p*b/c ∧ 0 < c-p*d/c ∧ T^2 ≤ (c-p*b/c)*(c-p*d/c) := by
  have hm : (M j j).re = b+d := by
    rw [hM, Matrix.add_apply, Complex.add_re, hA, hB]
  rw [Gram.first_moment, h₃, ← add_assoc] at h₁
  rw [Gram.second_moment, h₄, hm, ← add_assoc] at h₂
  rw [hm] at hs hw
  obtain ⟨ht, hr⟩ := interlace hst hp hw h₁ h₂.symm
  have h := Gram.frobenius A B j
  rw [← hM, h₄, hA, hB] at h
  exact last_pair h₁ h₂.symm (by linarith only [hs]) hp hb hd hc ht hr ho (by linarith only [h, hf]) hc2

end E19.Certificate
