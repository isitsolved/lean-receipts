import FourierData

/-! §4. The first difference is separated from the relative degree of
the side with fewer blocks, even when it contains the simple lift. -/
noncomputable section
namespace Trinomial.Uniform

lemma half_distance {D : ℤ} {t : ℝ} (ht : t ≤ 2/3) :
    t/2 ≤ |(D:ℝ)-t| := by
  by_cases hd : D ≤ 0
  · have hd' : (D:ℝ) ≤ 0 := by exact_mod_cast hd
    by_cases h0 : 0 ≤ t
    · linarith [neg_le_abs ((D:ℝ)-t)]
    · linarith [abs_nonneg ((D:ℝ)-t)]
  · have hd' : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
    linarith [le_abs_self ((D:ℝ)-t)]

theorem lower_first {s N E L : ℕ} {D : ℤ} (hn : 3 ≤ N) (hN : N=L*E)
    (he : E ≤ s) (hs : 2*s ≤ N+2) :
    1/(4*(L:ℝ)) ≤ |(D:ℝ)-(s:ℝ)/(N+1)| := by
  have hL : 0 < L := by
    by_contra! hz
    rw [show L = 0 by omega,zero_mul] at hN
    omega
  have hn' : (3:ℝ) ≤ N := by exact_mod_cast hn
  have hns : (N:ℝ) ≤ L*(s:ℝ) := by
    exact_mod_cast (show N ≤ L*s from hN.trans_le (Nat.mul_le_mul_left L he))
  have ht : (s:ℝ)/(N+1) ≤ 2/3 := by
    have hs' : 2*(s:ℝ) ≤ N+2 := by exact_mod_cast hs
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  refine le_trans ?_ (half_distance ht)
  field_simp
  linarith

#print axioms lower_first
end Trinomial.Uniform
