import LeanFull.DimCount
import LeanFull.Order6

/-!
# Proposition 3 of the note (Section 6): the central quintic `δ₅` has `s = 9` and `r ≤ 9`

`Λ = [x⁵y⁵]` becomes `p ↦ p.coeff 5` in the chart. Upper bound: the explicit nine-term decomposition.
Lower bound: no clean decomposition with at most 8 terms (all nodes / planar off-conic points / spanning).
-/

open MvPolynomial Finset

namespace Comon

/-- The central order-5 tensor, generating sequence `δ₅`. -/
noncomputable abbrev H5c : (Fin 5 → Fin 3) → ℝ := hankel 5 5

noncomputable def cWeight : Fin 9 → ℝ :=
  ![21/4, 7/144, -7/144, -4/45, 4/45, 1/16, -1/16, -1/360, 1/360]

noncomputable def cA : Fin 9 → ℝ := ![0, 1, 1, 1, 1, 1, 1, 1, 1]
noncomputable def cB : Fin 9 → ℝ := ![1, 1, -1, 5/2, -5/2, 3, -3, 5, -5]
noncomputable def cT : Fin 9 → ℝ := ![0, -2, -2, 1, 1, 2, 2, 4, 4]

/-- Indicator exponent. -/
def ind (k k' : Fin 3) : ℕ := if k' = k then 1 else 0

/-- The vectors `(cA j, cB j, cT j)`, written as `cA^{[k=0]} cB^{[k=1]} cT^{[k=2]}` at coordinate `k`:
`(0,1,0)` and `(1, ±β, τ)` for `(β, τ) ∈ {(1,-2), (5/2,1), (3,2), (5,4)}`. -/
noncomputable def cVec (j : Fin 9) (k : Fin 3) : ℝ := cA j ^ ind 0 k * cB j ^ ind 1 k * cT j ^ ind 2 k

lemma cVec_eq (j : Fin 9) : cVec j = ![cA j, cB j, cT j] := by
  funext k; fin_cases k <;> simp [cVec, ind]

lemma count_eq (i : Fin 5 → Fin 3) :
    ∑ l, ind 0 (i l) + ∑ l, ind 1 (i l) + ∑ l, ind 2 (i l) = 5 ∧
      ∑ l, (i l : ℕ) = ∑ l, ind 1 (i l) + 2 * ∑ l, ind 2 (i l) := by
  constructor
  · rw [← sum_add_distrib, ← sum_add_distrib]
    rw [Finset.sum_congr rfl (g := fun _ => 1)]
    · simp
    intro l _; generalize i l = x; fin_cases x <;> simp [ind]
  · rw [Finset.mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro l _; generalize i l = x; fin_cases x <;> simp [ind]

theorem sym_upper_c : HasSymDecomp H5c 9 := by
  refine ⟨cWeight, cVec, fun i => ?_⟩
  have hprod : ∀ j, ∏ l, cVec j (i l) =
      cA j ^ (∑ l, ind 0 (i l)) * cB j ^ (∑ l, ind 1 (i l)) * cT j ^ (∑ l, ind 2 (i l)) := by
    intro j
    simp only [cVec, prod_mul_distrib, prod_pow_eq_pow_sum]
  simp only [hprod, H5c, hankel]
  obtain ⟨h5, hs⟩ := count_eq i
  rw [hs]
  generalize ∑ l, ind 0 (i l) = a at h5 ⊢
  generalize ∑ l, ind 1 (i l) = b at h5 ⊢
  generalize ∑ l, ind 2 (i l) = c at h5 ⊢
  obtain rfl : a = 5 - b - c := by omega
  have hb : b ≤ 5 := by omega
  have hc : c ≤ 5 - b := by omega
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cWeight, cA, cB, cT]
  interval_cases b <;> interval_cases c <;> simp <;> norm_num

variable {S : Finset Pt} {γ : Pt → ℝ}

theorem central_nodes (hS : RepresentsG 5 5 S γ) (hc : IsClean S γ) (hcard : S.card ≤ 8)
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
  have key : ∀ s, s ≤ 10 - N → s ≤ 5 → (nodePoly S).coeff (5 - s) = 0 := by
    intro s hs hs5
    set p := nodePoly S * Polynomial.X ^ s with hp
    have hpdeg : p.natDegree = d + s := natDegree_nodePoly_mul_X_pow s
    have hvan : ∀ v ∈ S, eval v (sec 5 p) = 0 := by
      intro v hv
      apply sec_vanish_nodes 5 p (by omega) (fun τ hτ => eval_nodePoly_mul hτ _) _ v hv (hallQ v hv)
      intro hne
      have : (nodesI S).card = 1 := by have := card_pos.mpr hne; omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h5 := coeff_eq_zero_of_vanish hS (sec_isHomogeneous 5 p) hvan
    rw [res_sec 5 p (by omega), hp, Polynomial.coeff_mul_X_pow', if_pos hs5] at h5
    exact h5
  by_cases hd5 : d ≤ 5
  · have := key (5 - d) (by omega) (by omega)
    rw [show 5 - (5 - d) = d by omega] at this
    have hlead : (nodePoly S).coeff d = 1 := by
      have := (nodePoly_monic (S := S)).leadingCoeff
      rwa [Polynomial.leadingCoeff, nodePoly_natDegree] at this
    rw [hlead] at this; exact one_ne_zero this
  · have h0 := key (5 - (N - 5)) (by omega) (by omega)
    have h1 := key (4 - (N - 5)) (by omega) (by omega)
    rw [show 5 - (5 - (N - 5)) = N - 5 by omega] at h0
    rw [show 5 - (4 - (N - 5)) = N - 5 + 1 by omega] at h1
    exact rolle_coeff (nodePoly S) nodePoly_roots_card (N - 5)
      (by rw [nodePoly_natDegree]; omega) h0 h1

theorem central_plane (hS : RepresentsG 5 5 S γ) (hc : IsClean S γ) (hcard : S.card ≤ 8)
    (hO : (offC S).Nonempty) (l : Fin 3 → ℝ) (hl : l ≠ 0) (hlO : ∀ v ∈ offC S, lin l v = 0) :
    False := by
  have h5 := sep_offC (by norm_num) hS hc hO
  have hsplit := card_split S
  rw [← card_params hc] at hsplit
  have hI := card_nodesI_le_one hc
  set d := (params S).card with hd
  set q := res (linP l) with hq
  have key : ∀ s, s ≤ 5 → (q * nodePoly S).coeff (5 - s) = 0 := by
    intro s hs5
    set p := nodePoly S * Polynomial.X ^ s with hp
    have hpdeg : p.natDegree = d + s := natDegree_nodePoly_mul_X_pow s
    have hvan : ∀ v ∈ S, eval v (linP l * sec 4 p) = 0 := by
      intro v hv
      rw [map_mul]
      by_cases hQ : Qf v = 0
      · rw [sec_vanish_nodes 4 p (by omega) (fun τ hτ => eval_nodePoly_mul hτ _) _ v hv hQ, mul_zero]
        intro hne
        have : (nodesI S).card = 1 := by have := card_pos.mpr hne; omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · rw [eval_linP, hlO v (mem_filter.mpr ⟨hv, hQ⟩), zero_mul]
    have h := coeff_eq_zero_of_vanish hS ((linP_isHomogeneous l).mul (sec_isHomogeneous 4 p)) hvan
    rw [map_mul, res_sec 4 p (by omega), hp, ← mul_assoc, Polynomial.coeff_mul_X_pow',
      if_pos hs5] at h
    exact h
  have hdvd : (Polynomial.X : Polynomial ℝ) ^ 6 ∣ q * nodePoly S := by
    rw [Polynomial.X_pow_dvd_iff]
    intro j hj
    have := key (5 - j) (by omega)
    rwa [show 5 - (5 - j) = j by omega] at this
  have hq0 : q ≠ 0 := by
    intro h0
    apply hl
    obtain ⟨c0, c1, c2⟩ := coeff_res_linP l
    rw [← hq, h0] at c0 c1 c2
    simp at c0 c1 c2
    funext k; fin_cases k <;> simp [← c0, ← c1, ← c2]
  have hne : q * nodePoly S ≠ 0 := mul_ne_zero hq0 nodePoly_monic.ne_zero
  have hmult : 6 ≤ Polynomial.rootMultiplicity 0 (q * nodePoly S) := by
    rw [Polynomial.le_rootMultiplicity_iff hne]
    simpa using hdvd
  rw [Polynomial.rootMultiplicity_mul hne] at hmult
  have h1 := rootMultiplicity_le_natDegree q hq0 0
  have h2 := rootMultiplicity_zero_prod_le_one (params S)
  have h3 := natDegree_res_linP l
  rw [← hq] at h3
  unfold nodePoly at hmult
  omega

/-- The spanning case: `|S| ≥ 6 + 3`. -/
theorem central_span (hS : RepresentsG 5 5 S γ) (hc : IsClean S γ) (hO : (offC S).Nonempty)
    (hspan : ∀ l : Fin 3 → ℝ, (∀ v ∈ offC S, lin l v = 0) → l = 0) : 9 ≤ S.card := by
  have hQlin : ∀ (c : Fin 3 → ℝ) (v : Pt), ∑ j, c j * (Qf v * v j) = Qf v * lin c v := by
    intro c v; simp only [Fin.sum_univ_three, lin]; ring
  have hquad : ∀ (e : Fin 6 → ℝ) (v : Pt), ∑ i, e i * quad (Pi.single i 1) v = quad e v := by
    intro e v; simp [Fin.sum_univ_succ, quad, Pi.single_apply]; ring
  have := card_ge_of_perp S γ hc.2.1 (n := 6) (r := 3)
    (fun i v => quad (Pi.single i 1) v) (fun j v => Qf v * v j) ?_ ?_ ?_
  · omega
  · intro e he
    simp only [hquad] at he
    refine quad_inj_of_key hO e he ?_
    intro s hs
    have hvan : ∀ v ∈ S, eval v (quadP e * sec 3 (Polynomial.X ^ (s + 1))) = 0 := by
      intro v hv; rw [map_mul, eval_quadP, he v hv, zero_mul]
    have h := coeff_eq_zero_of_vanish hS ((quadP_isHomogeneous e).mul (sec_isHomogeneous 3 _)) hvan
    rw [map_mul, res_sec 3 _ (by rw [Polynomial.natDegree_X_pow]; omega),
      Polynomial.coeff_mul_X_pow', if_pos (by omega), show 5 - (s + 1) = 4 - s by omega] at h
    exact h
  · intro e c
    simp only [hquad]
    rw [← sum_eval_eq_zero_of_res (m := 5) (k := 5) hS
      ((quadP_isHomogeneous e).mul (Qp_isHomogeneous.mul (linP_isHomogeneous c)))
      (by rw [map_mul, map_mul, res_Qp]; simp)]
    apply sum_congr rfl; intro v _
    rw [hQlin, map_mul, map_mul, eval_quadP, eval_Qp, eval_linP]; ring
  · intro c hc0
    apply hspan c
    intro v hv
    have h1 := hc0 v (mem_filter.mp hv).1
    rw [hQlin] at h1
    exact (mul_eq_zero.mp h1).resolve_left (mem_filter.mp hv).2

theorem no_clean_c (hS : RepresentsG 5 5 S γ) (hc : IsClean S γ) (hcard : S.card ≤ 8) : False := by
  by_cases hO : offC S = ∅
  · exact central_nodes hS hc hcard hO
  · have hO' : (offC S).Nonempty := nonempty_iff_ne_empty.mpr hO
    by_cases hplane : ∃ l : Fin 3 → ℝ, l ≠ 0 ∧ ∀ v ∈ offC S, lin l v = 0
    · obtain ⟨l, hl, hlO⟩ := hplane
      exact central_plane hS hc hcard hO' l hl hlO
    · push Not at hplane
      have := central_span hS hc hO' fun l hl => by
        by_contra hne
        obtain ⟨v, hv, hlv⟩ := hplane l hne
        exact hlv (hl v hv)
      omega

/-- Section 6: no real symmetric decomposition of `H5c` with `k ≤ 8` terms. -/
theorem sym_lower_c (k : ℕ) (hk : k ≤ 8) : ¬ HasSymDecomp H5c k := by
  rintro ⟨lam, v, h⟩
  obtain ⟨S, γ, hcard, hc, hS⟩ := exists_clean (by norm_num) H5c k lam v h
  exact no_clean_c (represents_of_entries S γ hS) hc (hcard.trans hk)

/-- Proposition 3: `s(H5c) = 9`. -/
theorem symRank_H5c : symRank H5c = 9 := by
  apply le_antisymm (Nat.sInf_le sym_upper_c)
  apply le_csInf ⟨9, sym_upper_c⟩
  intro k hk
  by_contra hlt
  exact sym_lower_c k (by omega) hk

/-- A symmetric decomposition is a CP decomposition (absorb the weight into the first factor). -/
theorem HasSymDecomp.toCP {m k : ℕ} {T : (Fin m → Fin 3) → ℝ} (hm : m ≠ 0) (h : HasSymDecomp T k) :
    HasCPDecomp T k := by
  obtain ⟨lam, v, h⟩ := h
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  refine ⟨fun j l x => if l = 0 then lam j * v j x else v j x, fun i => ?_⟩
  rw [h i]
  apply sum_congr rfl; intro j _
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.succ_ne_zero, if_false, if_true]
  ring

/-- Proposition 3, CP part proved here: `r(H5c) ≤ 9`. (`r ≥ 9` is Li's Theorem 2.2, not formalised.) -/
theorem cpRank_H5c_le : cpRank H5c ≤ 9 := Nat.sInf_le (sym_upper_c.toCP (by norm_num))

end Comon
