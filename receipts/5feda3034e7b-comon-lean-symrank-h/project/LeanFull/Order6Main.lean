import LeanFull.Order6

/-!
# Theorem 1 of the note (order 6, `δ₆`): Step 1 of Section 4 and the conclusion `s(H6) = 12`
-/

open MvPolynomial Finset

namespace Comon

variable {S : Finset Pt} {γ : Pt → ℝ}

/-- The ten cubic monomials `X (ia j) * X (ib j) * X (ic j)`: `a³, a²b, a²c, ab², abc, ac², b³, b²c, bc², c³`. -/
def ia : Fin 10 → Fin 3 := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 2]
def ib : Fin 10 → Fin 3 := ![0, 0, 0, 1, 1, 2, 1, 1, 2, 2]
def ic : Fin 10 → Fin 3 := ![0, 1, 2, 1, 2, 2, 1, 2, 2, 2]

noncomputable def mon3 (j : Fin 10) : MvPolynomial (Fin 3) ℝ := X (ia j) * X (ib j) * X (ic j)

lemma res_X_gen (i : Fin 3) : res (X i) = Polynomial.X ^ (i : ℕ) := by
  fin_cases i <;> simp

lemma res_mon3 (j : Fin 10) :
    res (mon3 j) = Polynomial.X ^ ((ia j : ℕ) + (ib j : ℕ) + (ic j : ℕ)) := by
  simp only [mon3, map_mul, res_X_gen, ← pow_add]

/-- The cubic form with coefficients `e`. -/
noncomputable def cubP (e : Fin 10 → ℝ) : MvPolynomial (Fin 3) ℝ := ∑ j, C (e j) * mon3 j

lemma cubP_isHomogeneous (e : Fin 10 → ℝ) : (cubP e).IsHomogeneous 3 := by
  apply IsHomogeneous.sum
  intro j _
  exact (((isHomogeneous_X ℝ (ia j)).mul (isHomogeneous_X ℝ (ib j))).mul
    (isHomogeneous_X ℝ (ic j))).C_mul (e j)

lemma eval_cubP (e : Fin 10 → ℝ) (v : Pt) :
    eval v (cubP e) = ∑ j, e j * (v (ia j) * v (ib j) * v (ic j)) := by
  simp [cubP, mon3]

lemma coeff_res_cubP (e : Fin 10 → ℝ) (n : ℕ) :
    (res (cubP e)).coeff n = ∑ j, e j * (if n = (ia j : ℕ) + (ib j : ℕ) + (ic j : ℕ) then 1 else 0) := by
  simp only [cubP, map_sum, map_mul, res_mon3, Polynomial.finsetSum_coeff]
  apply sum_congr rfl; intro j _
  rw [show res (C (e j)) = Polynomial.C (e j) by simp [res, Polynomial.C_eq_algebraMap],
    Polynomial.coeff_C_mul_X_pow]
  split_ifs <;> simp

/-- Step 1 of Section 4, in contrapositive form: if the off-conic points span `ℝ³`, then `|S| ≥ 13`. -/
theorem thirteen_le_card (hS : RepresentsG 6 6 S γ) (hc : IsClean S γ)
    (hspan : ∀ l : Fin 3 → ℝ, (∀ v ∈ offC S, lin l v = 0) → l = 0) : 13 ≤ S.card := by
  have hQlin : ∀ (c : Fin 3 → ℝ) (v : Pt), ∑ j, c j * (Qf v * v j) = Qf v * lin c v := by
    intro c v; simp only [Fin.sum_univ_three, lin]; ring
  have := card_ge_of_perp S γ hc.2.1 (n := 10) (r := 3)
    (fun j v => v (ia j) * v (ib j) * v (ic j)) (fun j v => Qf v * v j) ?_ ?_ ?_
  · omega
  · -- quadric... cubic evaluation is injective
    intro e he
    have key : ∀ s, s ≤ 6 → (res (cubP e)).coeff (6 - s) = 0 := by
      intro s hs
      have hvan : ∀ v ∈ S, eval v (cubP e * sec 3 (Polynomial.X ^ s)) = 0 := by
        intro v hv; rw [map_mul, eval_cubP, he v hv, zero_mul]
      have h := coeff_eq_zero_of_vanish hS ((cubP_isHomogeneous e).mul (sec_isHomogeneous 3 _)) hvan
      rw [map_mul, res_sec 3 _ (by rw [Polynomial.natDegree_X_pow]; omega),
        Polynomial.coeff_mul_X_pow', if_pos hs] at h
      exact h
    have k0 := key 6 (by norm_num); have k1 := key 5 (by norm_num); have k2 := key 4 (by norm_num)
    have k3 := key 3 (by norm_num); have k4 := key 2 (by norm_num); have k5 := key 1 (by norm_num)
    have k6 := key 0 (by norm_num)
    simp only [coeff_res_cubP, Fin.sum_univ_succ, Fin.sum_univ_zero] at k0 k1 k2 k3 k4 k5 k6
    simp [ia, ib, ic] at k0 k1 k2 k3 k4 k5 k6
    have hG : ∀ v, ∑ j, e j * (v (ia j) * v (ib j) * v (ic j)) = Qf v * lin ![e 2, e 4, e 5] v := by
      intro v
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ia, ib, ic, Qf, lin]
      simp
      linear_combination (v 0 * v 1 ^ 2) * k2 + (v 1 ^ 3) * k3 + (v 1 ^ 2 * v 2) * k4 +
        (v 0 ^ 3) * k0 + (v 0 ^ 2 * v 1) * k1 + (v 1 * v 2 ^ 2) * k5 + (v 2 ^ 3) * k6
    have hl := hspan ![e 2, e 4, e 5] (fun v hv => by
      have h1 := he v (mem_filter.mp hv).1
      rw [hG] at h1
      exact (mul_eq_zero.mp h1).resolve_left (mem_filter.mp hv).2)
    have l0 : e 2 = 0 := by simpa using congrFun hl 0
    have l1 : e 4 = 0 := by simpa using congrFun hl 1
    have l2 : e 5 = 0 := by simpa using congrFun hl 2
    funext j
    fin_cases j <;> simp <;> linarith
  · intro e c
    rw [← sum_eval_eq_zero_of_res (m := 6) (k := 6) hS
      ((cubP_isHomogeneous e).mul (Qp_isHomogeneous.mul (linP_isHomogeneous c)))
      (by rw [map_mul, map_mul, res_Qp]; simp)]
    apply sum_congr rfl; intro v _
    rw [hQlin, map_mul, map_mul, eval_cubP, eval_Qp, eval_linP]; ring
  · intro c hc0
    apply hspan c
    intro v hv
    have h1 := hc0 v (mem_filter.mp hv).1
    rw [hQlin] at h1
    exact (mul_eq_zero.mp h1).resolve_left (mem_filter.mp hv).2

/-- No clean decomposition of `H6` with at most 11 terms (Section 4, Steps 1-4). -/
theorem no_clean6 (hS : RepresentsG 6 6 S γ) (hc : IsClean S γ) (hcard : S.card ≤ 11) : False := by
  by_cases hO : offC S = ∅
  · exact step2 hS hc hcard hO
  · have hO' : (offC S).Nonempty := nonempty_iff_ne_empty.mpr hO
    by_cases hplane : ∃ l : Fin 3 → ℝ, l ≠ 0 ∧ ∀ v ∈ offC S, lin l v = 0
    · obtain ⟨l, hl, hlO⟩ := hplane
      exact step4 hS hc hcard hO' l hl hlO
    · push Not at hplane
      have := thirteen_le_card hS hc fun l hl => by
        by_contra hne
        obtain ⟨v, hv, hlv⟩ := hplane l hne
        exact hlv (hl v hv)
      omega

/-- Section 4 of the note: `H6` has no real symmetric decomposition with `k ≤ 11` terms. -/
theorem sym_lower6 (k : ℕ) (hk : k ≤ 11) : ¬ HasSymDecomp H6 k := by
  rintro ⟨lam, v, h⟩
  obtain ⟨S, γ, hcard, hc, hS⟩ := exists_clean (by norm_num) H6 k lam v h
  exact no_clean6 (represents_of_entries S γ hS) hc (hcard.trans hk)

/-- Theorem 1, symmetric half: `s(H6) = 12`. -/
theorem symRank_H6 : symRank H6 = 12 := by
  apply le_antisymm (Nat.sInf_le sym_upper6)
  apply le_csInf ⟨12, sym_upper6⟩
  intro k hk
  by_contra hlt
  exact sym_lower6 k (by omega) hk

/-- Theorem 1, CP half (upper bound): `r(H6) ≤ 11`. -/
theorem cpRank_H6_le : cpRank H6 ≤ 11 := Nat.sInf_le cp_upper6

/-- Comon's equality fails for `H6`: `r(H6) ≤ 11 < 12 = s(H6)`. -/
theorem comon_fails6 : cpRank H6 < symRank H6 := by
  rw [symRank_H6]; exact lt_of_le_of_lt cpRank_H6_le (by norm_num)

end Comon
