import E19.Unequal

/-!
# Retaining the product of diagonal costs

C is four times the squared identity coefficient, F is the squared
Frobenius norm of X, B is four times the squared block norm, and
A = 2(s-r)(r-t). The proof uses the operator and Frobenius estimates
on B simultaneously. The matrix reductions are given in Unequal.md.
-/
namespace E19.Sharp

private theorem polynomial {k D z m : ℝ} (hk : 0 < k)
    (he : 1 ≤ 7*k^2+2*k) (hD : 0 ≤ D) (hz : z^2 ≤ D) :
    (D-z^2)*(m+z)^2 ≤ 4*k*D*(m^2+z^2+2*k*D) := by
  by_cases hd : D = 0
  · have hz0 : z = 0 := by nlinarith
    simp [hd, hz0]
  have hD' : 0 < D := lt_of_le_of_ne hD (Ne.symm hd)
  let L := z^2+2*k*D
  have hL : 0 < L := by unfold L; positivity
  have hf : 0 ≤ 7*k^2+2*k-1 := sub_nonneg.mpr he
  have hdiff : 0 ≤ D-z^2 := sub_nonneg.mpr hz
  have hid :
      2*L*(4*k*D*(m^2+z^2+2*k*D)-(D-z^2)*(m+z)^2) =
      ((2*z^2+(3*k-1)*D)^2+(7*k^2+2*k-1)*D^2)*(m^2+L)
      + 2*(D-z^2)*(m*z-L)^2 := by unfold L; ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*L by positivity)
  rw [hid]
  positivity

theorem envelope {s t r k : ℝ} (hk : 0 < k) (he : 1 ≤ 7*k^2+2*k)
    (ht : t ≤ r) (hs : r ≤ s) :
    2*(s-r)*(r-t)*r^2 ≤
      k*(s-t)^2*(s^2+t^2+k*(s-t)^2-2*(s-r)*(r-t)) := by
  have hz : (2*r-(s+t))^2 ≤ (s-t)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)]
  have h := polynomial (m := s+t) hk he (sq_nonneg (s-t)) hz
  linarith only [h]

theorem weighted {C F p L δ r w B : ℝ}
    (hF : F = p^2+2*p*L+r^2+w^2) (hC : F ≤ C) (hc : 0 ≤ C)
    (hδ : δ^2 ≤ L^2) (ho : B ≤ r^2) (hf : B ≤ r^2+w^2-δ^2)
    (hs : (F-r^2-(p+w)^2)*r^2 ≤ (C-F)*(C-(F-r^2-(p+w)^2))) :
    C*B ≤ C*(C-4*p*L)+4*p^2*(L^2-δ^2) := by
  by_cases h : 4*p^2 ≤ C
  · have hn : 0 ≤ C-(F-r^2-(p+w)^2) := by
      linarith only [hC, sq_nonneg r, sq_nonneg (p+w)]
    have hbase : 0 ≤ C*(C-4*p*L-r^2)+4*p^2*(L^2-w^2) := by
      have hid : C*(C-4*p*L-r^2)+4*p^2*(L^2-w^2) =
          (C-F)*(C-(F-r^2-(p+w)^2)) - (F-r^2-(p+w)^2)*r^2 +
          (C-(F-r^2-(p+w)^2))*(p-w)^2 := by rw [hF]; ring
      rw [hid]
      exact add_nonneg (sub_nonneg.mpr hs) (mul_nonneg hn (sq_nonneg _))
    linarith only [hbase, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ho),
      mul_nonneg (show 0 ≤ 4*p^2 by positivity) (sub_nonneg.mpr hf)]
  · have ht : 0 ≤ C-4*p*L-B+L^2-δ^2 := by
      linarith only [hF, hC, hf, sq_nonneg (p-L)]
    linarith only [mul_nonneg hc ht,
      mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hδ)]

theorem bound {s t p b d r w k T c : ℝ}
    (hk : 0 < k) (he : 1 ≤ 7*k^2+2*k)
    (h₁ : p+r+w = s+t)
    (h₂ : s^2+t^2 = p^2+2*p*(b+d)+r^2+w^2)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : 0 < c)
    (ht : t ≤ r) (hs : r ≤ s)
    (ho : 4*T^2 ≤ r^2) (hf : 4*T^2 ≤ r^2+w^2-(b-d)^2)
    (hc2 : 4*c^2 = s^2+t^2+k*(s-t)^2) :
    T^2 ≤ (c-p*b/c)*(c-p*d/c) := by
  have hA : s^2+t^2-r^2-(p+w)^2 = 2*(s-r)*(r-t) := by
    rw [show p+w = s+t-r by linarith only [h₁]]
    ring
  have hs' : (s^2+t^2-r^2-(p+w)^2)*r^2 ≤
      (4*c^2-(s^2+t^2))*(4*c^2-(s^2+t^2-r^2-(p+w)^2)) := by
    rw [hA, hc2, add_sub_cancel_left]
    exact envelope hk he ht hs
  have hC : s^2+t^2 ≤ 4*c^2 := by rw [hc2]; exact le_add_of_nonneg_right (by positivity)
  have hδ : (b-d)^2 ≤ (b+d)^2 := by nlinarith only [mul_nonneg hb hd]
  have h := weighted h₂ hC (by positivity) hδ ho hf hs'
  field_simp
  linarith only [h]

end E19.Sharp
