import HOrthoDegree
import HOrthoMom
import HMatrixDefs

/-! First nonzero anti-diagonals of the reduced form. The first polynomial
of each block suffices, since the other basis elements are its shifts. -/
namespace Han
open Polynomial
noncomputable section

namespace Ortho

theorem Digits.first (d : ℕ → F) (hd : Digits d) (a : ℤ[X]) (n m : ℕ) (hn : n < m)
    (ha : X*(X+1)*rd a = op m + op n) (j : ℕ) (hj : j ≤ 2*n+1) :
    lm (cut d) (rd (dbl a) * X^j) = if j = 2*n+1 then 1 else 0 := by
  rw [rd_dbl]
  by_cases he : j%2 = 0
  · obtain ⟨i, rfl⟩ : ∃ i, j = 2*i := ⟨j/2, by omega⟩
    rw [Nat.mul_comm 2 i, pow_mul, ← mul_pow, hd.alternating, if_neg (by omega)]
  · obtain ⟨i, rfl⟩ : ∃ i, j = 2*i+1 := ⟨j/2, by omega⟩
    have h : rd a ^ 2 * X^(2*i+1) = X * (rd a * X^i)^2 := by
      rw [pow_succ' (X : R) (2*i), mul_left_comm, Nat.mul_comm 2 i, pow_mul, mul_pow]
    rw [h, hd.mixed, ← mul_assoc, ha, add_mul, map_add,
      hd.moment m i (by omega), hd.moment n i (by omega),
      if_neg (show m ≠ i by omega), zero_add]
    by_cases hni : n = i
    · rw [if_pos hni, if_pos (by omega)]
    · rw [if_neg hni, if_neg (by omega)]

theorem leading {d : ℕ → F} {p : R} {t : ℕ}
    (h : ∀ j ≤ t, lm d (p * X^j) = if j=t then 1 else 0)
    (r : R) (hr : r.natDegree ≤ t) :
    lm d (p*r) = r.coeff t := by
  have e : r = ∑ j ∈ Finset.range (t+1), r.coeff j • (X^j : R) := by
    simpa only [Polynomial.smul_eq_C_mul] using
      r.as_sum_range_C_mul_X_pow' (show r.natDegree < t+1 by omega)
  conv_lhs => rw [mul_comm, e]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem t (by simp)]
  · rw [mul_comm (X^t), h t le_rfl, if_pos rfl, mul_one]
  · intro j hj hne
    rw [mul_comm (X^j), h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), if_neg hne, mul_zero]

theorem pair_block {g : ℕ → ℤ} (hg : Model g)
    (a : ℤ[X]) (n m : ℕ) (hn : n < m)
    (ha : X*(X+1)*rd a = op m + op n) (s w : ℕ) (hs : s+w = 2*n+2)
    (hq : ∀ i < w, q (s+i) = X^i * dbl a) :
    Block (sm g q) s w := by
  intro i hi
  let t := s+w-1-i
  have htop : i+t = 2*n+1 := by dsimp [t]; omega
  have hd := dig_digits hg
  have he (j : ℕ) (hj : j ≤ t) :
      lm (cut (dig g)) (rd (q (s+i)) * X^j) = if j=t then 1 else 0 := by
    rw [hq i hi, _root_.map_mul rd, _root_.map_pow rd, rd_X, mul_comm (X^i), mul_assoc, ← pow_add,
      Digits.first _ hd a n m hn ha (i+j) (by omega)]
    simp only [← htop, Nat.add_left_cancel_iff]
  have ht (k : ℕ) (hk : k ≤ t) :
      (sm g q (s+i) k : F) = if k=t then 1 else 0 := by
    have hm : (rd (q k)).Monic := (q_monic k).map (Int.castRingHom F)
    have hdeg : (rd (q k)).natDegree = k :=
      ((q_monic k).natDegree_map (Int.castRingHom F)).trans (q_degree k)
    unfold sm
    rw [sch_cast hg, leading he _ (hdeg.trans_le hk)]
    by_cases hkt : k = t
    · rw [if_pos hkt, ← hkt]
      simpa only [hdeg] using hm.coeff_natDegree
    · rw [if_neg hkt, coeff_eq_zero_of_natDegree_lt (by omega)]
  constructor
  · intro k hk
    have hh : k < t := hk
    have h₀ := ht k hh.le
    rw [if_neg hh.ne] at h₀
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h₀
  · intro h
    have h₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd (sm g q (s+i) t) 2).mpr (by simpa using h)
    rw [ht t le_rfl, if_pos rfl] at h₀
    exact one_ne_zero h₀

end Ortho

theorem sm_diag (g : ℕ → ℤ) (hg : Model g) (i : ℕ) : 2 ∣ sm g q i i := by
  have h : (sm g q i i : Ortho.F) = 0 := by
    rw [sm, Ortho.sch_cast hg, ← sq, (Ortho.dig_digits hg).alternating]
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h

theorem sm_blockA (g : ℕ → ℤ) (hg : Model g) (l : ℕ) :
    Block (sm g q) (6*l) 2 :=
  Ortho.pair_block hg (P l + Q l) (3*l) (3*l+2) (by omega)
    (Ortho.first_pair l) _ _ (by omega) (q_a l)

theorem sm_blockB (g : ℕ → ℤ) (hg : Model g) (l : ℕ) :
    Block (sm g q) (6*l+2) 4 :=
  Ortho.pair_block hg (X*P l) (3*l+2) (3*l+3) (by omega)
    (Ortho.second_pair l) _ _ (by omega) (q_b l)

end
end Han
