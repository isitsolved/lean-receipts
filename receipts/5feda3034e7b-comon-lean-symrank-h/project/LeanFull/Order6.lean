import LeanFull.DimCount
import LeanFull.Upper6

/-!
# Theorem 1 of the note: order 6, generating sequence `δ₆` (Section 4)

`Λ = [x⁶y⁶]` becomes `p ↦ p.coeff 6` in the chart. A clean decomposition with at most 11 terms is excluded by
* Step 1 (`thirteen_le_card`): if the off-conic points span `ℝ³`, then `|S| ≥ 10 + 3`;
* Step 2 (`step2`): not all points are nodes;
* Step 3 (`sep_offC`): at least six points are off the conic;
* Step 4 (`step4`): a plane through the off-conic points gives a contradiction.
-/

open MvPolynomial Finset

namespace Comon

variable {S : Finset Pt} {γ : Pt → ℝ}

/-- Lemma 4 (with `j = m - 2`) applied to the defect identity, order `m`: if some point is off the conic, at
least `m` points are. -/
theorem sep_offC {m k : ℕ} (hm : 2 ≤ m) (hS : RepresentsG m k S γ) (hc : IsClean S γ)
    (hO : (offC S).Nonempty) : m ≤ (offC S).card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨w₀, hw₀⟩ := hO
  have hw₀S : w₀ ∈ S := (mem_filter.mp hw₀).1
  have hw₀Q : Qf w₀ ≠ 0 := (mem_filter.mp hw₀).2
  have hcard1 : 1 ≤ (offC S).card := card_pos.mpr ⟨w₀, hw₀⟩
  set G : MvPolynomial (Fin 3) ℝ :=
    (∏ w ∈ (offC S).erase w₀, linP (sepVec w₀ w)) * linP w₀ ^ (m - 1 - (offC S).card) with hG
  have hGh : G.IsHomogeneous (m - 2) := by
    have h1 := (IsHomogeneous.prod ((offC S).erase w₀) (fun w => linP (sepVec w₀ w)) (fun _ => 1)
      (fun w _ => linP_isHomogeneous _)).mul ((linP_isHomogeneous w₀).pow (m - 1 - (offC S).card))
    have e : ∑ _w ∈ (offC S).erase w₀, (1 : ℕ) + 1 * (m - 1 - (offC S).card) = m - 2 := by
      rw [sum_const, card_erase_of_mem hw₀, smul_eq_mul, mul_one]; omega
    rw [e] at h1; exact h1
  have hFh : (Qp * G).IsHomogeneous m := by
    have := Qp_isHomogeneous.mul hGh
    rwa [show 2 + (m - 2) = m by omega] at this
  have hres : (res (Qp * G)).coeff k = 0 := by rw [map_mul, res_Qp, zero_mul]; simp
  rw [← hS _ hFh] at hres
  rw [sum_eq_single w₀] at hres
  · rw [map_mul, eval_Qp] at hres
    have hGw : eval w₀ G ≠ 0 := by
      rw [hG, map_mul, map_pow, map_prod]
      refine mul_ne_zero (prod_ne_zero_iff.mpr fun w hw => ?_) (pow_ne_zero _ ?_)
      · rw [eval_linP]
        exact lin_sepVec_ne hc hw₀S (mem_filter.mp (mem_of_mem_erase hw)).1 (ne_of_mem_erase hw)
      · rw [eval_linP]
        intro h0
        have : dot w₀ w₀ = 0 := by simpa [lin, dot] using h0
        apply hc.1 w₀ hw₀S
        funext k
        have : w₀ 0 ^ 2 + w₀ 1 ^ 2 + w₀ 2 ^ 2 = 0 := by simp [dot] at this; nlinarith
        fin_cases k <;> simp <;> nlinarith [sq_nonneg (w₀ 0), sq_nonneg (w₀ 1), sq_nonneg (w₀ 2)]
    exact mul_ne_zero (hc.2.1 w₀ hw₀S) (mul_ne_zero hw₀Q hGw) hres
  · intro v hv hne
    rw [map_mul, eval_Qp]
    by_cases hQ : Qf v = 0
    · simp [hQ]
    · have hvO : v ∈ (offC S).erase w₀ := mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hv, hQ⟩⟩
      have : eval v G = 0 := by
        rw [hG, map_mul, map_prod]
        rw [prod_eq_zero hvO (by rw [eval_linP]; exact lin_sepVec_self w₀ v), zero_mul]
      simp [this]
  · intro h; exact absurd hw₀S h

/-! ### Step 2: not all points are nodes -/

theorem step2 (hS : RepresentsG 6 6 S γ) (hc : IsClean S γ) (hcard : S.card ≤ 11)
    (hO : offC S = ∅) : False := by
  have hsplit := card_split S
  rw [hO, card_empty, zero_add, ← card_params hc] at hsplit
  have hI := card_nodesI_le_one hc
  set d := (params S).card with hd
  set N := S.card with hN
  have hallQ : ∀ v ∈ S, Qf v = 0 := by
    intro v hv; by_contra h
    have : v ∈ offC S := mem_filter.mpr ⟨hv, h⟩
    rw [hO] at this; simp at this
  have key : ∀ s, s ≤ 12 - N → s ≤ 6 → (nodePoly S).coeff (6 - s) = 0 := by
    intro s hs hs6
    set p := nodePoly S * Polynomial.X ^ s with hp
    have hpdeg : p.natDegree = d + s := natDegree_nodePoly_mul_X_pow s
    have hvan : ∀ v ∈ S, eval v (sec 6 p) = 0 := by
      intro v hv
      apply sec_vanish_nodes 6 p (by omega) (fun τ hτ => eval_nodePoly_mul hτ _) _ v hv (hallQ v hv)
      intro hne
      have : (nodesI S).card = 1 := by have := card_pos.mpr hne; omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h6 := coeff_eq_zero_of_vanish hS (sec_isHomogeneous 6 p) hvan
    rw [res_sec 6 p (by omega), hp, Polynomial.coeff_mul_X_pow', if_pos hs6] at h6
    exact h6
  by_cases hd6 : d ≤ 6
  · have := key (6 - d) (by omega) (by omega)
    rw [show 6 - (6 - d) = d by omega] at this
    have hlead : (nodePoly S).coeff d = 1 := by
      have := (nodePoly_monic (S := S)).leadingCoeff
      rwa [Polynomial.leadingCoeff, nodePoly_natDegree] at this
    rw [hlead] at this; exact one_ne_zero this
  · have h0 := key (6 - (N - 6)) (by omega) (by omega)
    have h1 := key (5 - (N - 6)) (by omega) (by omega)
    rw [show 6 - (6 - (N - 6)) = N - 6 by omega] at h0
    rw [show 6 - (5 - (N - 6)) = N - 6 + 1 by omega] at h1
    exact rolle_coeff (nodePoly S) nodePoly_roots_card (N - 6)
      (by rw [nodePoly_natDegree]; omega) h0 h1

/-! ### Step 4: a plane through the off-conic points -/

theorem step4 (hS : RepresentsG 6 6 S γ) (hc : IsClean S γ) (hcard : S.card ≤ 11)
    (hO : (offC S).Nonempty) (l : Fin 3 → ℝ) (hl : l ≠ 0) (hlO : ∀ v ∈ offC S, lin l v = 0) :
    False := by
  have h6 := sep_offC (by norm_num) hS hc hO
  have hsplit := card_split S
  rw [← card_params hc] at hsplit
  have hI := card_nodesI_le_one hc
  set d := (params S).card with hd
  set i := (nodesI S).card with hi
  set q := res (linP l) with hq
  set P := q * nodePoly S with hP
  have key : ∀ s, s ≤ 6 → d + i + s ≤ 10 → P.coeff (6 - s) = 0 := by
    intro s hs6 hs
    set p := nodePoly S * Polynomial.X ^ s with hp
    have hpdeg : p.natDegree = d + s := natDegree_nodePoly_mul_X_pow s
    have hvan : ∀ v ∈ S, eval v (linP l * sec 5 p) = 0 := by
      intro v hv
      rw [map_mul]
      by_cases hQ : Qf v = 0
      · rw [sec_vanish_nodes 5 p (by omega) (fun τ hτ => eval_nodePoly_mul hτ _) _ v hv hQ, mul_zero]
        intro hne
        have : i = 1 := by have := card_pos.mpr hne; omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · rw [eval_linP, hlO v (mem_filter.mpr ⟨hv, hQ⟩), zero_mul]
    have h := coeff_eq_zero_of_vanish hS ((linP_isHomogeneous l).mul (sec_isHomogeneous 5 p)) hvan
    rw [map_mul, res_sec 5 p (by omega), hp, ← mul_assoc, Polynomial.coeff_mul_X_pow',
      if_pos hs6] at h
    exact h
  have hq0 : q ≠ 0 := by
    intro h0
    apply hl
    obtain ⟨c0, c1, c2⟩ := coeff_res_linP l
    rw [← hq, h0] at c0 c1 c2
    simp at c0 c1 c2
    funext k; fin_cases k <;> simp [← c0, ← c1, ← c2]
  have hne : P ≠ 0 := mul_ne_zero hq0 nodePoly_monic.ne_zero
  have hPdeg : P.natDegree ≤ 2 + d := by
    rw [hP, Polynomial.natDegree_mul hq0 nodePoly_monic.ne_zero, nodePoly_natDegree]
    have := natDegree_res_linP l; rw [← hq] at this; omega
  have hdi : d + i ≤ 5 := by omega
  have hzero : ∀ j, 1 ≤ j → j ≤ 6 → P.coeff j = 0 := by
    intro j hj1 hj6
    have := key (6 - j) (by omega) (by omega)
    rwa [show 6 - (6 - j) = j by omega] at this
  have hbig : ∀ j, 2 + d < j → P.coeff j = 0 :=
    fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  by_cases hd1 : d ≤ 1
  · -- every coefficient up to `t⁶` vanishes, but `deg P ≤ 3`
    apply hne
    ext j
    rw [Polynomial.coeff_zero]
    by_cases hj : j ≤ 6
    · have := key (6 - j) (by omega) (by omega)
      rwa [show 6 - (6 - j) = j by omega] at this
    · exact hbig j (by omega)
  · -- `P = c₀ + c₇ t⁷` vanishes at two distinct real points
    have h2 : 1 < (params S).card := by omega
    obtain ⟨τ₁, hτ₁, τ₂, hτ₂, hne12⟩ := Finset.one_lt_card.mp h2
    have hev : ∀ τ ∈ params S, P.coeff 0 + P.coeff 7 * τ ^ 7 = 0 := by
      intro τ hτ
      have h0 : P.eval τ = 0 := by
        rw [hP, Polynomial.eval_mul, nodePoly_eval hτ, mul_zero]
      rw [Polynomial.eval_eq_sum_range' (n := 8) (by omega)] at h0
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h0
      rw [hzero 1 (by norm_num) (by norm_num), hzero 2 (by norm_num) (by norm_num),
        hzero 3 (by norm_num) (by norm_num), hzero 4 (by norm_num) (by norm_num),
        hzero 5 (by norm_num) (by norm_num), hzero 6 (by norm_num) (by norm_num)] at h0
      linarith [h0]
    have e1 := hev τ₁ hτ₁
    have e2 := hev τ₂ hτ₂
    have hpow : τ₁ ^ 7 ≠ τ₂ ^ 7 := fun h => hne12 ((Odd.pow_inj (by decide)).mp h)
    have c7 : P.coeff 7 = 0 := by
      have : P.coeff 7 * (τ₁ ^ 7 - τ₂ ^ 7) = 0 := by linear_combination e1 - e2
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hpow)
    have c0 : P.coeff 0 = 0 := by rw [c7, zero_mul, add_zero] at e1; exact e1
    apply hne
    ext j
    rw [Polynomial.coeff_zero]
    rcases Nat.lt_or_ge 7 j with hj | hj
    · exact hbig j (by omega)
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact c0
      · rcases Nat.lt_or_ge j 7 with hj7 | hj7
        · exact hzero j hj0 (by omega)
        · rw [show j = 7 by omega]; exact c7

end Comon
