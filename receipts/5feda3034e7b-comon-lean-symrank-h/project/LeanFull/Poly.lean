import Mathlib

/-!
# Real polynomials with many distinct real roots (Lemma 5 of the note, in dehomogenised form)

`rolle_coeff`: if a nonzero real polynomial of degree `d` has at least `d` distinct real roots, then for
`r < d` the coefficients of `t^r` and `t^{r+1}` do not both vanish.
-/

open Polynomial

namespace Comon

lemma card_roots_le_iterate_derivative (p : ℝ[X]) (k : ℕ) :
    p.roots.toFinset.card ≤ (derivative^[k] p).roots.toFinset.card + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := card_roots_toFinset_le_derivative (derivative^[k] p)
    omega

/-- Lemma 5 (Real-rooted polynomials), dehomogenised. -/
theorem rolle_coeff (p : ℝ[X]) (hroots : p.natDegree ≤ p.roots.toFinset.card) (r : ℕ)
    (hr : r < p.natDegree) (h0 : p.coeff r = 0) (h1 : p.coeff (r + 1) = 0) : False := by
  set q := derivative^[r] p with hq
  have hcard : p.roots.toFinset.card ≤ q.roots.toFinset.card + r :=
    card_roots_le_iterate_derivative p r
  have hq0 : q.coeff 0 = 0 := by
    rw [hq, coeff_iterate_derivative]; simp [h0]
  have hq1 : q.coeff 1 = 0 := by
    rw [hq, coeff_iterate_derivative, add_comm 1 r]; simp [h1]
  have hdeg : q.natDegree ≤ p.natDegree - r := natDegree_iterate_derivative p r
  have hX2 : (X : ℝ[X]) ^ 2 ∣ q := by
    rw [X_pow_dvd_iff]
    intro d hd
    interval_cases d <;> assumption
  obtain ⟨u, hu⟩ := hX2
  have hqne : q ≠ 0 := by
    intro hzero
    rw [hzero] at hcard
    simp at hcard
    omega
  have hune : u ≠ 0 := by
    rintro rfl; simp at hu; exact hqne hu
  have hroots_q : q.roots = 2 • ({0} : Multiset ℝ) + u.roots := by
    rw [hu, roots_mul (hu ▸ hqne), roots_X_pow]
  have hudeg : u.natDegree + 2 = q.natDegree := by
    rw [hu, natDegree_mul (pow_ne_zero 2 X_ne_zero) hune, natDegree_X_pow]; ring
  have hfin : q.roots.toFinset.card ≤ u.roots.toFinset.card + 1 := by
    rw [hroots_q, Multiset.toFinset_add]
    calc ((2 • ({0} : Multiset ℝ)).toFinset ∪ u.roots.toFinset).card
        ≤ (2 • ({0} : Multiset ℝ)).toFinset.card + u.roots.toFinset.card := Finset.card_union_le _ _
      _ ≤ 1 + u.roots.toFinset.card := by
          gcongr
          simp [Multiset.toFinset_nsmul]
      _ = u.roots.toFinset.card + 1 := by ring
  have hu_roots : u.roots.toFinset.card ≤ u.natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots' u)
  omega

/-- The multiplicity of `0` as a root of `∏_{τ ∈ T} (t - τ)` is at most one. -/
lemma rootMultiplicity_zero_prod_le_one (T : Finset ℝ) :
    rootMultiplicity 0 (∏ τ ∈ T, (X - C τ)) ≤ 1 := by
  classical
  rw [← count_roots, roots_prod_X_sub_C]
  exact Multiset.nodup_iff_count_le_one.mp T.nodup 0

lemma rootMultiplicity_le_natDegree (p : ℝ[X]) (hp : p ≠ 0) (a : ℝ) :
    rootMultiplicity a p ≤ p.natDegree := by
  classical
  rw [← count_roots]
  exact (Multiset.count_le_card _ _).trans (card_roots' p)

end Comon
