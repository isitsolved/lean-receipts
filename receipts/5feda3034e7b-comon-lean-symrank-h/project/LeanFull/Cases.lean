import LeanFull.Clean

/-!
# The three cases of the proof of Theorem 2 (order 5, `δ₄`), Section 5 of the note

Throughout: `S` with weights `γ` represents `Λ = [x⁶y⁴]` (in the chart: `p ↦ p.coeff 4`), the decomposition is
clean, and `|S| ≤ 9`.
* `caseA`: every point is a node.
* `caseB`: some point is off the conic and the off-conic points lie in a plane `λ = 0`.
* Case C (the off-conic points span `ℝ³`) is assembled in `LeanFull.CaseC` from the facts proved here:
  `quad_inj` (Case C (i)), `perp_Q`, `perp_c3`, `perp_bc2` (Case C (ii)-(iii) inputs).
-/

open MvPolynomial Finset

namespace Comon

variable {S : Finset Pt} {γ : Pt → ℝ}

lemma natDegree_nodePoly_mul_X_pow (s : ℕ) :
    (nodePoly S * Polynomial.X ^ s).natDegree = (params S).card + s := by
  rw [Polynomial.natDegree_mul_X_pow s (nodePoly_monic (S := S)).ne_zero, nodePoly_natDegree]

lemma eval_nodePoly_mul {τ : ℝ} (hτ : τ ∈ params S) (q : Polynomial ℝ) :
    (nodePoly S * q).eval τ = 0 := by
  rw [Polynomial.eval_mul, nodePoly_eval hτ, zero_mul]

lemma nodePoly_roots_card : (nodePoly S).natDegree ≤ (nodePoly S).roots.toFinset.card := by
  rw [nodePoly_roots, nodePoly_natDegree]

/-- Case A of Section 5: no clean decomposition with `≤ 9` terms has all its points on the conic. -/
theorem caseA (hS : Represents S γ) (hc : IsClean S γ) (hcard : S.card ≤ 9) (hO : offC S = ∅) :
    False := by
  have hsplit := card_split S
  rw [hO, card_empty, zero_add, ← card_params hc] at hsplit
  have hI := card_nodesI_le_one hc
  set d := (params S).card with hd
  set N := S.card with hN
  have hallQ : ∀ v ∈ S, Qf v = 0 := by
    intro v hv; by_contra h
    have : v ∈ offC S := mem_filter.mpr ⟨hv, h⟩
    rw [hO] at this; simp at this
  have key : ∀ s, s ≤ 10 - N → s ≤ 4 → (nodePoly S).coeff (4 - s) = 0 := by
    intro s hs hs4
    set p := nodePoly S * Polynomial.X ^ s with hp
    have hpdeg : p.natDegree = d + s := natDegree_nodePoly_mul_X_pow s
    have hvan : ∀ v ∈ S, eval v (sec 5 p) = 0 := by
      intro v hv
      apply sec_vanish_nodes 5 p (by omega) (fun τ hτ => eval_nodePoly_mul hτ _) _ v hv (hallQ v hv)
      intro hne
      have : (nodesI S).card = 1 := by have := card_pos.mpr hne; omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h4 := coeff_four_eq_zero hS (sec_isHomogeneous 5 p) hvan
    rw [res_sec 5 p (by omega), hp, Polynomial.coeff_mul_X_pow', if_pos hs4] at h4
    exact h4
  by_cases hd4 : d ≤ 4
  · have := key (4 - d) (by omega) (by omega)
    rw [show 4 - (4 - d) = d by omega] at this
    have hlead : (nodePoly S).coeff d = 1 := by
      have := (nodePoly_monic (S := S)).leadingCoeff
      rwa [Polynomial.leadingCoeff, nodePoly_natDegree] at this
    rw [hlead] at this; exact one_ne_zero this
  · have h0 := key (4 - (N - 6)) (by omega) (by omega)
    have h1 := key (3 - (N - 6)) (by omega) (by omega)
    rw [show 4 - (4 - (N - 6)) = N - 6 by omega] at h0
    rw [show 4 - (3 - (N - 6)) = N - 6 + 1 by omega] at h1
    exact rolle_coeff (nodePoly S) nodePoly_roots_card (N - 6)
      (by rw [nodePoly_natDegree]; omega) h0 h1

lemma coeff_res_linP (l : Fin 3 → ℝ) :
    (res (linP l)).coeff 0 = l 0 ∧ (res (linP l)).coeff 1 = l 1 ∧ (res (linP l)).coeff 2 = l 2 := by
  rw [res_linP]
  refine ⟨?_, ?_, ?_⟩ <;> simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]

lemma natDegree_res_linP (l : Fin 3 → ℝ) : (res (linP l)).natDegree ≤ 2 := by
  rw [res_linP]
  have : Polynomial.C (l 0) + Polynomial.C (l 1) * Polynomial.X + Polynomial.C (l 2) * Polynomial.X ^ 2
      = Polynomial.C (l 2) * Polynomial.X ^ 2 + Polynomial.C (l 1) * Polynomial.X + Polynomial.C (l 0) := by
    ring
  rw [this]
  exact Polynomial.natDegree_quadratic_le

/-- Case B of Section 5: the off-conic points (at least one) lie in a plane `λ = 0`. -/
theorem caseB (hS : Represents S γ) (hc : IsClean S γ) (hcard : S.card ≤ 9)
    (hO : (offC S).Nonempty) (l : Fin 3 → ℝ) (hl : l ≠ 0) (hlO : ∀ v ∈ offC S, lin l v = 0) :
    False := by
  have h5 := five_le_offC hS hc hO
  have hsplit := card_split S
  rw [← card_params hc] at hsplit
  have hI := card_nodesI_le_one hc
  set d := (params S).card with hd
  set q := res (linP l) with hq
  have key : ∀ s, s ≤ 4 → (q * nodePoly S).coeff (4 - s) = 0 := by
    intro s hs4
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
    have h4 := coeff_four_eq_zero hS ((linP_isHomogeneous l).mul (sec_isHomogeneous 4 p)) hvan
    rw [map_mul, res_sec 4 p (by omega), hp, ← mul_assoc, Polynomial.coeff_mul_X_pow',
      if_pos hs4] at h4
    exact h4
  have hdvd : (Polynomial.X : Polynomial ℝ) ^ 5 ∣ q * nodePoly S := by
    rw [Polynomial.X_pow_dvd_iff]
    intro j hj
    have := key (4 - j) (by omega)
    rwa [show 4 - (4 - j) = j by omega] at this
  have hq0 : q ≠ 0 := by
    intro h0
    apply hl
    obtain ⟨c0, c1, c2⟩ := coeff_res_linP l
    rw [← hq, h0] at c0 c1 c2
    simp at c0 c1 c2
    funext k; fin_cases k <;> simp [← c0, ← c1, ← c2]
  have hne : q * nodePoly S ≠ 0 := mul_ne_zero hq0 nodePoly_monic.ne_zero
  have hmult : 5 ≤ Polynomial.rootMultiplicity 0 (q * nodePoly S) := by
    rw [Polynomial.le_rootMultiplicity_iff hne]
    simpa using hdvd
  rw [Polynomial.rootMultiplicity_mul hne] at hmult
  have h1 := rootMultiplicity_le_natDegree q hq0 0
  have h2 := rootMultiplicity_zero_prod_le_one (params S)
  have h3 := natDegree_res_linP l
  rw [← hq] at h3
  unfold nodePoly at hmult
  omega

/-! ### Inputs for Case C -/

/-- A ternary quadric with coefficient vector `e`, evaluated at `v`. -/
def quad (e : Fin 6 → ℝ) (v : Pt) : ℝ :=
  e 0 * v 0 ^ 2 + e 1 * (v 0 * v 1) + e 2 * (v 0 * v 2) + e 3 * v 1 ^ 2 + e 4 * (v 1 * v 2) +
    e 5 * v 2 ^ 2

noncomputable def quadP (e : Fin 6 → ℝ) : MvPolynomial (Fin 3) ℝ :=
  C (e 0) * X 0 ^ 2 + C (e 1) * (X 0 * X 1) + C (e 2) * (X 0 * X 2) + C (e 3) * X 1 ^ 2 +
    C (e 4) * (X 1 * X 2) + C (e 5) * X 2 ^ 2

lemma eval_quadP (e : Fin 6 → ℝ) (v : Pt) : eval v (quadP e) = quad e v := by
  simp [quadP, quad]

lemma quadP_isHomogeneous (e : Fin 6 → ℝ) : (quadP e).IsHomogeneous 2 := by
  have hxx : ∀ i j : Fin 3, (X i * X j : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 :=
    fun i j => (isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ j)
  unfold quadP
  refine ((((( (isHomogeneous_X_pow 0 2).C_mul _).add ((hxx 0 1).C_mul _)).add
    ((hxx 0 2).C_mul _)).add ((isHomogeneous_X_pow 1 2).C_mul _)).add ((hxx 1 2).C_mul _)).add
    ((isHomogeneous_X_pow 2 2).C_mul _)

lemma res_quadP (e : Fin 6 → ℝ) :
    res (quadP e) = Polynomial.C (e 0) + Polynomial.C (e 1) * Polynomial.X ^ 1 +
      Polynomial.C (e 2 + e 3) * Polynomial.X ^ 2 + Polynomial.C (e 4) * Polynomial.X ^ 3 +
      Polynomial.C (e 5) * Polynomial.X ^ 4 := by
  simp [quadP, res, Polynomial.C_eq_algebraMap]
  simp only [← Polynomial.C_eq_algebraMap, map_add]
  ring

/-- Case C (i), the algebra: a quadric whose restriction to the conic vanishes, and which vanishes at an
off-conic point of `S` and on all of `S`, is zero. -/
theorem quad_inj_of_key (hO : (offC S).Nonempty) (e : Fin 6 → ℝ) (he : ∀ v ∈ S, quad e v = 0)
    (key : ∀ s, s ≤ 4 → (res (quadP e)).coeff (4 - s) = 0) : e = 0 := by
  have c0 := key 4 (by omega)
  have c1 := key 3 (by omega)
  have c2 := key 2 (by omega)
  have c3 := key 1 (by omega)
  have c4 := key 0 (by omega)
  simp only [res_quadP] at c0 c1 c2 c3 c4
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C] at c0 c1 c2 c3 c4
  norm_num at c0 c1 c2 c3 c4
  obtain ⟨w, hw⟩ := hO
  have hwS := (mem_filter.mp hw).1
  have hwQ : Qf w ≠ 0 := (mem_filter.mp hw).2
  have hq := he w hwS
  have e3 : e 3 = -e 2 := by linarith
  have e2 : e 2 = 0 := by
    have : e 2 * Qf w = 0 := by
      simp only [quad, Qf] at hq ⊢; rw [c0, c1, c3, c4, e3] at hq; linarith
    exact (mul_eq_zero.mp this).resolve_right hwQ
  funext k
  fin_cases k <;> simp [c0, c1, c3, c4, e2, e3]

/-- Case C (i): if some point is off the conic, evaluation of quadrics on `S` is injective. -/
theorem quad_inj (hS : Represents S γ) (hO : (offC S).Nonempty) (e : Fin 6 → ℝ)
    (he : ∀ v ∈ S, quad e v = 0) : e = 0 := by
  refine quad_inj_of_key hO e he ?_
  intro s hs
  have hvan : ∀ v ∈ S, eval v (quadP e * sec 3 (Polynomial.X ^ s)) = 0 := by
    intro v hv; rw [map_mul, eval_quadP, he v hv, zero_mul]
  have h4 := coeff_four_eq_zero hS ((quadP_isHomogeneous e).mul (sec_isHomogeneous 3 _)) hvan
  rw [map_mul, res_sec 3 _ (by rw [Polynomial.natDegree_X_pow]; omega),
    Polynomial.coeff_mul_X_pow', if_pos hs] at h4
  exact h4

lemma sum_eval_eq_zero_of_res {m k : ℕ} (hS : RepresentsG m k S γ) {F : MvPolynomial (Fin 3) ℝ}
    (hF : F.IsHomogeneous m) (hres : (res F).coeff k = 0) : ∑ v ∈ S, γ v * eval v F = 0 := by
  rw [hS F hF, hres]

theorem perp_Q (hS : Represents S γ) (e : Fin 6 → ℝ) (l : Fin 3 → ℝ) :
    ∑ v ∈ S, γ v * quad e v * (Qf v * lin l v) = 0 := by
  have h := sum_eval_eq_zero_of_res hS
    ((quadP_isHomogeneous e).mul (Qp_isHomogeneous.mul (linP_isHomogeneous l)))
    (by rw [map_mul, map_mul, res_Qp]; simp)
  rw [← h]
  apply sum_congr rfl; intro v _
  rw [map_mul, map_mul, eval_quadP, eval_Qp, eval_linP]; ring

theorem perp_c3 (hS : Represents S γ) (e : Fin 6 → ℝ) :
    ∑ v ∈ S, γ v * quad e v * v 2 ^ 3 = 0 := by
  have h := sum_eval_eq_zero_of_res hS
    ((quadP_isHomogeneous e).mul (isHomogeneous_X_pow (R := ℝ) (2 : Fin 3) 3))
    (by rw [map_mul, map_pow, res_X2, ← pow_mul, Polynomial.coeff_mul_X_pow', if_neg (by omega)])
  rw [← h]
  apply sum_congr rfl; intro v _
  rw [map_mul, map_pow, eval_quadP, eval_X]; ring

theorem perp_bc2 (hS : Represents S γ) (e : Fin 6 → ℝ) :
    ∑ v ∈ S, γ v * quad e v * (v 1 * v 2 ^ 2) = 0 := by
  have hh : (X 1 * X 2 ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 3 :=
    (isHomogeneous_X ℝ (1 : Fin 3)).mul (isHomogeneous_X_pow (R := ℝ) (2 : Fin 3) 2)
  have h := sum_eval_eq_zero_of_res hS ((quadP_isHomogeneous e).mul hh)
    (by
      rw [map_mul, map_mul, map_pow, res_X1, res_X2, ← pow_mul, ← pow_succ',
        Polynomial.coeff_mul_X_pow', if_neg (by omega)])
  rw [← h]
  apply sum_congr rfl; intro v _
  rw [map_mul, map_mul, map_pow, eval_quadP, eval_X, eval_X]; ring

end Comon
