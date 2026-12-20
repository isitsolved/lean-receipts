import Mathlib
import ATGBreakthroughs.ATGInputs
import ATGBreakthroughs.Path1_SquarefreeValues

/-!
# Path 1 (Part 2): General Squarefree Polynomials — Range-3 Power-Saving Bound

Extends `Path1_SquarefreeValues.largeSqDivSet_power_saving` from irreducible polynomials to
**all** `ℚ`-squarefree integer polynomials `f ∈ ℤ[X]` of degree `d ≥ 2`:
1. Proves `exists_max_bad_shift`: for any `ℚ`-squarefree `f ∈ ℤ[X]`, there are only finitely
   many shifts `h ≥ 1` for which `G_h(X) = f(X) · f(X + h)` fails to be squarefree over `ℚ`,
   using irreducible factorization over `ℚ` and the exact `(deg - 1)`-th trace shift
   (`Path1.coeff_comp_X_add_C_pred`).
2. Proves `pigeonhole_close_pair_min_gap`: pigeonhole with minimum spacing `h > h₀` and
   maximum spacing `h ≤ H`.
3. Proves `largeSqDivSetNonzero_power_saving`: conditional ONLY on `ATGTheoremB_Affine`,
   for every `ℚ`-squarefree `f ∈ ℤ[X]` of degree `d ≥ 2`,
   `#{1 ≤ n ≤ X : f(n) ≠ 0 ∧ ∃ q > X^{7/8} prime, q² ∣ |f(n)|} ≤ C_f · X^{1 - γ_d}`.
-/

open scoped BigOperators
open Polynomial

namespace ATGBreakthroughs.Path1

open Classical in
/-- Nonzero evaluations `1 ≤ n ≤ X` for which `f(n)` is divisible by `q²` for some prime
`q > X^{1 - δ}`. -/
noncomputable def largeSqDivSetNonzero (f : Polynomial ℤ) (X : ℕ) (δ : ℝ) : Finset ℕ :=
  (Finset.Icc 1 X).filter fun n =>
    f.eval (n : ℤ) ≠ 0 ∧
      ∃ q : ℕ, q.Prime ∧ (X : ℝ) ^ (1 - δ) < (q : ℝ) ∧ q ^ 2 ∣ (f.eval (n : ℤ)).natAbs

/-! ## Step 1: Finiteness of Bad Shifts for Any Squarefree Polynomial over `ℚ` -/

/-- Every nonzero squarefree polynomial over a field factors as `C c * L.prod`
for a nonzero scalar `c` and a list `L` of irreducible polynomials. -/
lemma exists_irred_factor_list {K : Type*} [Field K] :
    ∀ n : ℕ, ∀ g : Polynomial K, g.natDegree ≤ n → g ≠ 0 →
      ∃ (c : K) (L : List (Polynomial K)), c ≠ 0 ∧ (∀ p ∈ L, Irreducible p) ∧
        g = C c * L.prod := by
  intro n
  induction n with
  | zero =>
    intro g hdeg hg0
    have hd0 : g.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hconst : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hd0
    have hc0 : g.coeff 0 ≠ 0 := by
      intro h0; apply hg0; rw [hconst, h0, C_0]
    exact ⟨g.coeff 0, [], hc0, by simp, by simpa using hconst⟩
  | succ n ih =>
    intro g hdeg hg0
    by_cases hd0 : g.natDegree = 0
    · exact ih g (by omega) hg0
    · have hnu : ¬ IsUnit g := by
        intro hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg0
      rcases hp_dvd with ⟨q, hq⟩
      have hp0 : p ≠ 0 := hp_irr.ne_zero
      have hq0 : q ≠ 0 := by
        intro h0; apply hg0; rw [hq, h0, mul_zero]
      have hp_deg : 1 ≤ p.natDegree := by
        by_contra hlt
        have hp0' : p.natDegree = 0 := by omega
        have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hp0'
        have hc0 : p.coeff 0 ≠ 0 := by
          intro h0; apply hp0; rw [hpC, h0, C_0]
        exact hp_irr.not_isUnit (hpC ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
      have hdeg_add : g.natDegree = p.natDegree + q.natDegree := by
        rw [hq, natDegree_mul hp0 hq0]
      have hq_deg : q.natDegree ≤ n := by omega
      obtain ⟨c, L, hc0, hL_irr, hq_eq⟩ := ih q hq_deg hq0
      refine ⟨c, p :: L, hc0, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hrL
        · exact hp_irr
        · exact hL_irr r hrL
      · rw [hq, hq_eq, List.prod_cons]
        ring

/-- A prime element dividing `C c * L.prod` (with `c ≠ 0`) divides some factor in `L`. -/
lemma prime_dvd_list_prod_of_dvd_C_mul {K : Type*} [Field K] {u : Polynomial K}
    (hu : Prime u) {c : K} (hc : c ≠ 0) :
    ∀ L : List (Polynomial K), u ∣ C c * L.prod → ∃ p ∈ L, u ∣ p := by
  intro L
  induction L with
  | nil =>
    intro h
    simp only [List.prod_nil, mul_one] at h
    have hunit : IsUnit (C c) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
    exact absurd (isUnit_of_dvd_unit h hunit) hu.not_isUnit
  | cons p rest ih =>
    intro h
    rw [List.prod_cons, ← mul_assoc, mul_comm (C c) p, mul_assoc] at h
    rcases hu.dvd_or_dvd h with hup | hurest
    · exact ⟨p, List.mem_cons_self .., hup⟩
    · obtain ⟨q, hq_mem, huq⟩ := ih hurest
      exact ⟨q, List.mem_cons_of_mem p hq_mem, huq⟩

/-- If `p` and `q(X + h)` are associated nonzero polynomials over `ℚ` with `p.natDegree ≥ 1`,
then `h` is uniquely determined by the trace difference of `p` and `q`. -/
lemma shift_eq_of_associated_comp {p q : Polynomial ℚ} {h : ℕ}
    (hp_deg : 1 ≤ p.natDegree) (hass : Associated p (q.comp (X + C (h : ℚ)))) :
    (h : ℚ) =
      (p.coeff (p.natDegree - 1) / p.leadingCoeff -
        q.coeff (q.natDegree - 1) / q.leadingCoeff) / (q.natDegree : ℚ) := by
  rcases hass with ⟨u, hu⟩
  have hu_ne : (u : Polynomial ℚ) ≠ 0 := u.ne_zero
  have hu_deg : (u : Polynomial ℚ).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  set a : ℚ := (u : Polynomial ℚ).coeff 0
  have hu_eq : (u : Polynomial ℚ) = C a := eq_C_of_natDegree_eq_zero hu_deg
  have ha_ne : a ≠ 0 := by
    intro h0; apply hu_ne; rw [hu_eq, h0, C_0]
  have hp_ne : p ≠ 0 := by
    intro h0; subst h0; simp at hp_deg
  have hcomp_eq : q.comp (X + C (h : ℚ)) = C a * p := by
    rw [← hu, hu_eq, mul_comm]
  have hdeg_q : q.natDegree = p.natDegree := by
    have h1 : (q.comp (X + C (h : ℚ))).natDegree = q.natDegree := by
      rw [natDegree_comp, natDegree_X_add_C, mul_one]
    have h2 : (C a * p).natDegree = p.natDegree := natDegree_C_mul ha_ne
    rw [← h1, hcomp_eq, h2]
  have hq_deg1 : 1 ≤ q.natDegree := by omega
  have hq_ne : q ≠ 0 := by
    intro h0; subst h0; simp at hq_deg1
  have hlc_eq : q.leadingCoeff = a * p.leadingCoeff := by
    have h1 : (q.comp (X + C (h : ℚ))).leadingCoeff = q.leadingCoeff :=
      leadingCoeff_comp_X_add_C q (h : ℚ)
    have h2 : (C a * p).leadingCoeff = a * p.leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_C]
    rw [← h1, hcomp_eq, h2]
  have hpred_eq : q.coeff (q.natDegree - 1) + (q.natDegree : ℚ) * q.leadingCoeff * (h : ℚ) =
      a * p.coeff (p.natDegree - 1) := by
    have h1 := coeff_comp_X_add_C_pred q (h : ℚ) hq_deg1
    rw [hcomp_eq, coeff_C_mul] at h1
    conv_rhs => rw [← hdeg_q]
    exact h1.symm
  have hlc_p_ne : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp_ne
  have hlc_q_ne : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq_ne
  have hq_deg_ne : (q.natDegree : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hlc_eq] at hpred_eq ⊢
  field_simp at hpred_eq ⊢
  linarith

/-- If `p` and `q` are squarefree polynomials over a field `K` and no irreducible divides both,
then `p * q` is squarefree. -/
lemma squarefree_mul_of_no_common_irred {K : Type*} [Field K] {p q : Polynomial K}
    (hp : Squarefree p) (hq : Squarefree q)
    (hno : ∀ u : Polynomial K, Irreducible u → u ∣ p → u ∣ q → False) :
    Squarefree (p * q) := by
  intro r hr
  by_contra hnu
  have hr0 : r ≠ 0 := by
    intro h0; subst h0
    rw [zero_mul, zero_dvd_iff] at hr
    exact mul_ne_zero hp.ne_zero hq.ne_zero hr
  obtain ⟨u, hu_irr, hu_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hr0
  have hu_prime : Prime u := UniqueFactorizationMonoid.irreducible_iff_prime.mp hu_irr
  have hu2_dvd : u * u ∣ p * q := dvd_trans (mul_dvd_mul hu_dvd hu_dvd) hr
  have hu_dvd_pq : u ∣ p * q := dvd_trans (dvd_mul_right u u) hu2_dvd
  rcases hu_prime.dvd_or_dvd hu_dvd_pq with hup | huq
  · rcases hup with ⟨p', rfl⟩
    have h1 : u * u ∣ u * (p' * q) := by simpa [mul_assoc] using hu2_dvd
    have h2 : u ∣ p' * q := (mul_dvd_mul_iff_left hu_irr.ne_zero).mp h1
    rcases hu_prime.dvd_or_dvd h2 with hup' | huq'
    · exact hu_irr.not_isUnit (hp u (mul_dvd_mul_left u hup'))
    · exact hno u hu_irr (dvd_mul_right u p') huq'
  · rcases huq with ⟨q', rfl⟩
    have h1 : u * u ∣ u * (p * q') := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hu2_dvd
    have h2 : u ∣ p * q' := (mul_dvd_mul_iff_left hu_irr.ne_zero).mp h1
    rcases hu_prime.dvd_or_dvd h2 with hup' | huq'
    · exact hno u hu_irr hup' (dvd_mul_right u q')
    · exact hu_irr.not_isUnit (hq u (mul_dvd_mul_left u huq'))

/-- **Lemma 1G (Finiteness of Bad Shifts for Any `ℚ`-Squarefree Polynomial)**:
For any `f ∈ ℤ[X]` squarefree over `ℚ`, there exists `h₀ : ℕ` such that for EVERY
shift `h > h₀`, `G_h(X) = f(X) · f(X + h)` is squarefree over `ℚ`. -/
theorem exists_max_bad_shift {f : Polynomial ℤ}
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ))) :
    ∃ h₀ : ℕ, ∀ h : ℕ, h₀ < h → Squarefree ((pairPoly f h).map (Int.castRingHom ℚ)) := by
  set fQ := f.map (Int.castRingHom ℚ)
  have hfQ_ne : fQ ≠ 0 := hsqf.ne_zero
  obtain ⟨c, L, hc0, hL_irr, hfQ_eq⟩ := exists_irred_factor_list fQ.natDegree fQ le_rfl hfQ_ne
  -- Compute an explicit upper bound h₀ over all ordered pairs (p, q) ∈ L × L
  let boundPair : Polynomial ℚ → Polynomial ℚ → ℕ := fun p q =>
    ⌈|((p.coeff (p.natDegree - 1) / p.leadingCoeff -
        q.coeff (q.natDegree - 1) / q.leadingCoeff) / (q.natDegree : ℚ) : ℝ)|⌉₊
  let h₀ : ℕ := L.foldr (fun p acc => max acc (L.foldr (fun q acc2 => max acc2 (boundPair p q)) 0)) 0
  have hle_inner : ∀ (p : Polynomial ℚ) (M : List (Polynomial ℚ)) (q : Polynomial ℚ),
      q ∈ M → boundPair p q ≤ M.foldr (fun r acc => max acc (boundPair p r)) 0 := by
    intro p M
    induction M with
    | nil => intro q hq; simp at hq
    | cons r rest ih =>
      intro q hq
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hq with rfl | hrest
      · exact le_max_right _ _
      · exact le_trans (ih q hrest) (le_max_left _ _)
  have hle_outer : ∀ (M : List (Polynomial ℚ)) (p q : Polynomial ℚ),
      p ∈ M → q ∈ L →
      boundPair p q ≤
        M.foldr (fun r acc => max acc (L.foldr (fun s acc2 => max acc2 (boundPair r s)) 0)) 0 := by
    intro M
    induction M with
    | nil => intro p _ hp; simp at hp
    | cons r rest ih =>
      intro p q hp hq
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact le_trans (hle_inner p L q hq) (le_max_right _ _)
      · exact le_trans (ih p q hrest hq) (le_max_left _ _)
  refine ⟨h₀, fun h hh => ?_⟩
  have hmap : (pairPoly f h).map (Int.castRingHom ℚ) = fQ * fQ.comp (X + C (h : ℚ)) := by
    unfold pairPoly shiftPoly
    rw [Polynomial.map_mul, map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    simp [fQ]
  rw [hmap]
  have hsqf_shift : Squarefree (fQ.comp (X + C (h : ℚ))) := by
    intro r hr
    set e := translateEquiv (h : ℚ)
    have hpre : e.symm r * e.symm r ∣ fQ := by
      rcases hr with ⟨s, hs⟩
      refine ⟨e.symm s, ?_⟩
      have h1 := congrArg e.symm hs
      rw [map_mul, map_mul] at h1
      have hback : e.symm (fQ.comp (X + C (h : ℚ))) = fQ := e.symm_apply_apply fQ
      rwa [hback] at h1
    have hu : IsUnit (e.symm r) := hsqf (e.symm r) hpre
    have hback : e (e.symm r) = r := e.apply_symm_apply r
    exact hback ▸ hu.map e.toRingHom
  refine squarefree_mul_of_no_common_irred hsqf hsqf_shift fun u hu_irr hu_f hu_shift => ?_
  have hu_prime : Prime u := UniqueFactorizationMonoid.irreducible_iff_prime.mp hu_irr
  rw [hfQ_eq] at hu_f
  obtain ⟨p, hp_mem, hu_p⟩ := prime_dvd_list_prod_of_dvd_C_mul hu_prime hc0 L hu_f
  have hcomp_prod : fQ.comp (X + C (h : ℚ)) = C c * (L.map (fun q => q.comp (X + C (h : ℚ)))).prod := by
    rw [hfQ_eq]
    have he : ∀ M : List (Polynomial ℚ),
        (C c * M.prod).comp (X + C (h : ℚ)) = C c * (M.map (fun q => q.comp (X + C (h : ℚ)))).prod := by
      intro M
      induction M with
      | nil => simp
      | cons r rest ih =>
        rw [List.prod_cons, List.map_cons, List.prod_cons]
        have : C c * (r * rest.prod) = r * (C c * rest.prod) := by ring
        rw [this, mul_comp, ih]
        ring
    exact he L
  rw [hcomp_prod] at hu_shift
  obtain ⟨q', hq'_mem, hu_q'⟩ := prime_dvd_list_prod_of_dvd_C_mul hu_prime hc0 _ hu_shift
  obtain ⟨q, hq_mem, rfl⟩ := List.mem_map.mp hq'_mem
  have hp_irr : Irreducible p := hL_irr p hp_mem
  have hq_irr : Irreducible q := hL_irr q hq_mem
  have hq_shift_irr : Irreducible (q.comp (X + C (h : ℚ))) :=
    irreducible_comp_X_add_C hq_irr (h : ℚ)
  have ha_up : Associated u p := associated_of_irreducible_dvd hu_irr hp_irr hu_p
  have ha_uq : Associated u (q.comp (X + C (h : ℚ))) :=
    associated_of_irreducible_dvd hu_irr hq_shift_irr hu_q'
  have hass : Associated p (q.comp (X + C (h : ℚ))) := Associated.trans ha_up.symm ha_uq
  have hp_deg1 : 1 ≤ p.natDegree := by
    by_contra hlt
    have hp0 : p.natDegree = 0 := by omega
    have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hp0
    have hc0' : p.coeff 0 ≠ 0 := by
      intro h0; apply hp_irr.ne_zero; rw [hpC, h0, C_0]
    exact hp_irr.not_isUnit (hpC ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0'))
  have hval := shift_eq_of_associated_comp hp_deg1 hass
  have hbound : boundPair p q ≤ h₀ := hle_outer L p q hp_mem hq_mem
  have hh_le_bound : (h : ℝ) ≤ (boundPair p q : ℝ) := by
    have hvalR : (h : ℝ) =
        (((p.coeff (p.natDegree - 1) / p.leadingCoeff -
          q.coeff (q.natDegree - 1) / q.leadingCoeff) / (q.natDegree : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hval
    have h1 : (h : ℝ) ≤ |(((p.coeff (p.natDegree - 1) / p.leadingCoeff -
        q.coeff (q.natDegree - 1) / q.leadingCoeff) / (q.natDegree : ℚ) : ℚ) : ℝ)| := by
      rw [← hvalR]; exact le_abs_self _
    push_cast at h1
    dsimp only [boundPair]
    exact le_trans h1 (Nat.le_ceil _)
  have hboundR : (boundPair p q : ℝ) ≤ (h₀ : ℝ) := by exact_mod_cast hbound
  have hhR : (h₀ : ℝ) < (h : ℝ) := by exact_mod_cast hh
  linarith

/-! ## Step 2: Generalized Pigeonhole with Minimum Spacing `h > h₀` -/

/-- **Lemma 3G (Pigeonhole with Minimum Shift Gap `h₀`)**:
If `S ⊆ [L, X]` has cardinality `> (h₀ + 1) · ((X - L) / H + 1)`, then `S` contains a pair
`n, n + h ∈ S` with `h₀ < h ≤ H`. -/
theorem pigeonhole_close_pair_min_gap {S : Finset ℕ} {L X H h₀ : ℕ} (hH : 1 ≤ H)
    (hsub : ∀ n ∈ S, L ≤ n ∧ n ≤ X)
    (hcard : (h₀ + 1) * ((X - L) / H + 1) < S.card) :
    ∃ n h : ℕ, L ≤ n ∧ n + h ≤ X ∧ h₀ < h ∧ h ≤ H ∧ n ∈ S ∧ n + h ∈ S := by
  let B := (X - L) / H + 1
  let bucket : ℕ → ℕ := fun n => (n - L) / H
  have hmaps : ∀ n ∈ S, bucket n ∈ Finset.range B := by
    intro n hn
    rw [Finset.mem_range]
    have hle : n - L ≤ X - L := Nat.sub_le_sub_right (hsub n hn).2 L
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hle)
  have hcard' : (Finset.range B).card * (h₀ + 1) < S.card := by
    rw [Finset.card_range, mul_comm]
    exact hcard
  obtain ⟨k, _, hk_card⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard'
  set F := S.filter (fun n => bucket n = k)
  have hF_nonempty : F.Nonempty := Finset.card_pos.mp (by omega)
  set n := F.min' hF_nonempty
  set m := F.max' hF_nonempty
  have hnF : n ∈ F := Finset.min'_mem F hF_nonempty
  have hmF : m ∈ F := Finset.max'_mem F hF_nonempty
  have hnS : n ∈ S := (Finset.mem_filter.mp hnF).1
  have hmS : m ∈ S := (Finset.mem_filter.mp hmF).1
  have hbn : (n - L) / H = k := (Finset.mem_filter.mp hnF).2
  have hbm : (m - L) / H = k := (Finset.mem_filter.mp hmF).2
  have hF_sub : F ⊆ Finset.Icc n m := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le F x hx, Finset.le_max' F x hx⟩
  have hF_card_le : F.card ≤ m + 1 - n := by
    have h1 := Finset.card_le_card hF_sub
    simpa [Nat.card_Icc] using h1
  have hnm_le : n ≤ m := Finset.min'_le F m hmF
  have hn_div : H * k + (n - L) % H = n - L := by
    rw [← hbn]; exact Nat.div_add_mod (n - L) H
  have hm_div : H * k + (m - L) % H = m - L := by
    rw [← hbm]; exact Nat.div_add_mod (m - L) H
  have hn_mod : (n - L) % H < H := Nat.mod_lt _ (by omega)
  have hm_mod : (m - L) % H < H := Nat.mod_lt _ (by omega)
  have hnL : L ≤ n := (hsub n hnS).1
  have hmL : L ≤ m := (hsub m hmS).1
  have hmX : m ≤ X := (hsub m hmS).2
  refine ⟨n, m - n, hnL, by omega, by omega, by omega, hnS, ?_⟩
  have heq : n + (m - n) = m := by omega
  rwa [heq]

/-! ## Step 3: General Squarefree Range-3 Power-Saving Bound -/

/-- **General Range-3 Power-Saving Theorem (`largeSqDivSetNonzero_power_saving`)**:
Conditional ONLY on `ATGTheoremB_Affine`, for ANY `ℚ`-squarefree polynomial `f ∈ ℤ[X]`
of degree `d ≥ 2` (reducible or irreducible), letting `γ = range3Exponent hB d > 0`,
there exist `X₀ : ℕ` and `C₃ > 0` such that for all `X ≥ X₀`,
`#{1 ≤ n ≤ X : f(n) ≠ 0 ∧ ∃ q > X^{7/8} prime, q² ∣ |f(n)|} ≤ C₃ · X^{1 - γ}`. -/
theorem largeSqDivSetNonzero_power_saving (hB : ATGTheoremB_Affine) {f : Polynomial ℤ}
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ)))
    (hd : 2 ≤ f.natDegree) :
    ∃ (X₀ : ℕ) (C₃ : ℝ), 0 < C₃ ∧ ∀ X : ℕ, X₀ ≤ X →
      ((largeSqDivSetNonzero f X (1 / 8)).card : ℝ) ≤
        C₃ * (X : ℝ) ^ (1 - range3Exponent hB f.natDegree) := by
  classical
  obtain ⟨h₀, hh₀⟩ := exists_max_bad_shift hsqf
  set d := f.natDegree
  set C₀ := hB.C (2 * d) (1 / 8)
  set γ := range3Exponent hB d
  have hC₀_pos : 0 < C₀ := hB.C_pos (2 * d) (1 / 8) (by norm_num)
  have hγ_pos : 0 < γ := range3Exponent_pos hB hd
  have hγ_lt : γ < 1 / 2 := range3Exponent_lt_half hB hd
  have h1mγ_pos : 0 < 1 - γ := by linarith only [hγ_lt]
  have hf_ne : f ≠ 0 := by
    intro h0; subst h0; exact hsqf.ne_zero (by simp)
  set B_f : ℝ := ((d + 1) * (1 + polyMaxCoeff f) : ℝ)
  have hBf_ge1 : 1 ≤ B_f := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hp1 : (1 : ℝ) ≤ 1 + (polyMaxCoeff f : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (polyMaxCoeff f)]
    unfold B_f; nlinarith only [hd1, hp1]
  have hBf_pos : 0 < B_f := by linarith only [hBf_ge1]
  set M_f : ℝ := 1 + ((d + 1) ^ 2 * (polyMaxCoeff f) ^ 2 * 2 ^ d : ℝ)
  have hMf_pos : 0 < M_f := by positivity
  set K_f : ℝ :=
    2 * Real.log B_f + C₀ * (1 + Real.log M_f) + (2 * (d : ℝ) - 9 / 8) * Real.log 2
  set T₁ : ℝ := Real.exp (Real.log 2 / γ)
  set T₂ : ℝ := Real.exp (Real.log 2 / (1 - γ))
  set T₃ : ℝ := Real.exp ((8 / 3 : ℝ) * max 0 K_f + 1)
  refine ⟨max 4 (⌈max T₁ (max T₂ T₃)⌉₊ + 1), 1 + 3 * ((h₀ : ℝ) + 1), by positivity, fun X hX => ?_⟩
  have hX_ge4 : 4 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_gt_T : max T₁ (max T₂ T₃) < (X : ℝ) := by
    have h1 : ⌈max T₁ (max T₂ T₃)⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
    have h2 : max T₁ (max T₂ T₃) ≤ (⌈max T₁ (max T₂ T₃)⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈max T₁ (max T₂ T₃)⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
    linarith only [h2, h3]
  have hX_gt_T1 : T₁ < (X : ℝ) := lt_of_le_of_lt (le_max_left _ _) hX_gt_T
  have hX_gt_T2 : T₂ < (X : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hX_gt_T
  have hX_gt_T3 : T₃ < (X : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hX_gt_T
  have hXγ_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ γ := by
    have hlog : Real.log 2 / γ < Real.log (X : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) hX_gt_T1
      rwa [Real.log_exp] at this
    have hmul : Real.log 2 ≤ γ * Real.log (X : ℝ) := by
      have := (div_lt_iff₀ hγ_pos).mp hlog
      linarith only [this]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (γ * Real.log (X : ℝ)) := Real.exp_le_exp.mpr hmul
      _ = (X : ℝ) ^ γ := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]
  have hX1mγ_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ (1 - γ) := by
    have hlog : Real.log 2 / (1 - γ) < Real.log (X : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) hX_gt_T2
      rwa [Real.log_exp] at this
    have hmul : Real.log 2 ≤ (1 - γ) * Real.log (X : ℝ) := by
      have := (div_lt_iff₀ h1mγ_pos).mp hlog
      linarith only [this]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp ((1 - γ) * Real.log (X : ℝ)) := Real.exp_le_exp.mpr hmul
      _ = (X : ℝ) ^ (1 - γ) := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]
  have hlogX_large : K_f < (3 / 8 : ℝ) * Real.log (X : ℝ) := by
    have hlog := Real.log_lt_log (Real.exp_pos _) hX_gt_T3
    rw [Real.log_exp] at hlog
    have hK : K_f ≤ max 0 K_f := le_max_right _ _
    linarith only [hlog, hK]
  set L : ℕ := ⌊(X : ℝ) ^ (1 - γ)⌋₊
  set H : ℕ := ⌊(X : ℝ) ^ γ⌋₊
  have hL_ge2 : 2 ≤ L := Nat.le_floor hX1mγ_ge2
  have hH_ge2 : 2 ≤ H := Nat.le_floor hXγ_ge2
  have hL_le_rpow : (L : ℝ) ≤ (X : ℝ) ^ (1 - γ) := Nat.floor_le (by positivity)
  have hH_le_rpow : (H : ℝ) ≤ (X : ℝ) ^ γ := Nat.floor_le (by positivity)
  have hL_ge_half : (X : ℝ) ^ (1 - γ) / 2 ≤ (L : ℝ) := by
    have hlt : (X : ℝ) ^ (1 - γ) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge2
    linarith only [hlt, hL2]
  have hH_ge_half : (X : ℝ) ^ γ / 2 ≤ (H : ℝ) := by
    have hlt : (X : ℝ) ^ γ < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    have hH2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_ge2
    linarith only [hlt, hH2]
  set S := largeSqDivSetNonzero f X (1 / 8)
  set S_small := S.filter (fun n => n < L)
  set S_big := S.filter (fun n => L ≤ n)
  have hS_card : S.card ≤ S_small.card + S_big.card := by
    have hunion : S ⊆ S_small ∪ S_big := by
      intro n hn
      by_cases hlt : n < L
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, by omega⟩)
    exact le_trans (Finset.card_le_card hunion) (Finset.card_union_le _ _)
  have hSmall_le : S_small.card ≤ L := by
    have hsub : S_small ⊆ Finset.range L := fun n hn =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    simpa [Finset.card_range] using Finset.card_le_card hsub
  have hBig_le : S_big.card ≤ (h₀ + 1) * ((X - L) / H + 1) := by
    by_contra hgt
    push Not at hgt
    have hsub_big : ∀ n ∈ S_big, L ≤ n ∧ n ≤ X := by
      intro n hn
      have h1 : n ∈ largeSqDivSetNonzero f X (1 / 8) := (Finset.mem_filter.mp hn).1
      have h2 := (Finset.mem_filter.mp hn).2
      unfold largeSqDivSetNonzero at h1
      exact ⟨h2, (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2⟩
    obtain ⟨n, h, hnL, hnhX, hh_gt, hhH, hnS, hnhS⟩ :=
      pigeonhole_close_pair_min_gap (by omega : 1 ≤ H) hsub_big hgt
    have hh1 : 1 ≤ h := by omega
    have hn_mem : n ∈ largeSqDivSetNonzero f X (1 / 8) := (Finset.mem_filter.mp hnS).1
    have hnh_mem : n + h ∈ largeSqDivSetNonzero f X (1 / 8) := (Finset.mem_filter.mp hnhS).1
    unfold largeSqDivSetNonzero at hn_mem hnh_mem
    obtain ⟨hfn_ne, q₁, hq₁_prime, hq₁_gt, hq₁_dvd⟩ := (Finset.mem_filter.mp hn_mem).2
    obtain ⟨hfnh_ne, q₂, hq₂_prime, hq₂_gt, hq₂_dvd⟩ := (Finset.mem_filter.mp hnh_mem).2
    have hn_ge1 : 1 ≤ n := by omega
    have hnh_ge1 : 1 ≤ n + h := by omega
    have hn_le_X : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show n ≤ X by omega)
    have hnh_le_X : ((n + h : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnhX
    have hfn_pos : 0 < (f.eval (n : ℤ)).natAbs := Int.natAbs_pos.mpr hfn_ne
    have hfnh_pos : 0 < (f.eval ((n + h : ℕ) : ℤ)).natAbs := Int.natAbs_pos.mpr hfnh_ne
    have heval : (pairPoly f h).eval (n : ℤ) = f.eval (n : ℤ) * f.eval ((n + h : ℕ) : ℤ) := by
      unfold pairPoly shiftPoly
      rw [eval_mul, eval_comp, eval_add, eval_X, eval_C]
      push_cast; rfl
    have hpair_ne : (pairPoly f h).eval (n : ℤ) ≠ 0 := by
      rw [heval]; exact mul_ne_zero hfn_ne hfnh_ne
    have hrad1 : (intRadical (f.eval (n : ℤ)) : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) ≤
        B_f * (X : ℝ) ^ d := by
      have h1 : (intRadical (f.eval (n : ℤ)) : ℝ) * (q₁ : ℝ) ≤
          ((f.eval (n : ℤ)).natAbs : ℝ) := by
        exact_mod_cast radical_mul_le_of_sq_dvd hfn_pos hq₁_prime hq₁_dvd
      have h2 : ((f.eval (n : ℤ)).natAbs : ℝ) ≤ B_f * (X : ℝ) ^ d :=
        le_trans (eval_natAbs_le f hn_ge1)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_X d) hBf_pos.le)
      have hq1' : (X : ℝ) ^ (7 / 8 : ℝ) ≤ (q₁ : ℝ) := by
        have : (1 : ℝ) - 1 / 8 = 7 / 8 := by norm_num
        rw [← this]; exact hq₁_gt.le
      exact le_trans (mul_le_mul_of_nonneg_left hq1' (Nat.cast_nonneg _)) (le_trans h1 h2)
    have hrad2 : (intRadical (f.eval ((n + h : ℕ) : ℤ)) : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) ≤
        B_f * (X : ℝ) ^ d := by
      have h1 : (intRadical (f.eval ((n + h : ℕ) : ℤ)) : ℝ) * (q₂ : ℝ) ≤
          ((f.eval ((n + h : ℕ) : ℤ)).natAbs : ℝ) := by
        exact_mod_cast radical_mul_le_of_sq_dvd hfnh_pos hq₂_prime hq₂_dvd
      have h2 : ((f.eval ((n + h : ℕ) : ℤ)).natAbs : ℝ) ≤ B_f * (X : ℝ) ^ d :=
        le_trans (eval_natAbs_le f hnh_ge1)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hnh_le_X d) hBf_pos.le)
      have hq2' : (X : ℝ) ^ (7 / 8 : ℝ) ≤ (q₂ : ℝ) := by
        have : (1 : ℝ) - 1 / 8 = 7 / 8 := by norm_num
        rw [← this]; exact hq₂_gt.le
      exact le_trans (mul_le_mul_of_nonneg_left hq2' (Nat.cast_nonneg _)) (le_trans h1 h2)
    have hrad_pair : (intRadical ((pairPoly f h).eval (n : ℤ)) : ℝ) ≤
        B_f ^ 2 * (X : ℝ) ^ (2 * (d : ℝ) - 7 / 4) := by
      have hmul_rad : (intRadical ((pairPoly f h).eval (n : ℤ)) : ℝ) ≤
          (intRadical (f.eval (n : ℤ)) : ℝ) * (intRadical (f.eval ((n + h : ℕ) : ℤ)) : ℝ) := by
        unfold intRadical; rw [heval, Int.natAbs_mul]; exact_mod_cast radical_mul_le _ _
      have hprod :
          ((intRadical (f.eval (n : ℤ)) : ℝ) * (intRadical (f.eval ((n + h : ℕ) : ℤ)) : ℝ)) *
            ((X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ)) ≤
            (B_f * (X : ℝ) ^ d) * (B_f * (X : ℝ) ^ d) := by
        have hmul := mul_le_mul hrad1 hrad2 (by positivity) (by positivity)
        have hrearr :
            ((intRadical (f.eval (n : ℤ)) : ℝ) * (intRadical (f.eval ((n + h : ℕ) : ℤ)) : ℝ)) *
              ((X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ)) =
            ((intRadical (f.eval (n : ℤ)) : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ)) *
              ((intRadical (f.eval ((n + h : ℕ) : ℤ)) : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ)) := by ring
        rwa [hrearr]
      have hX74 : (X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) = (X : ℝ) ^ (7 / 4 : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      have hX2d : (X : ℝ) ^ d * (X : ℝ) ^ d = (X : ℝ) ^ (2 * (d : ℝ)) := by
        rw [← pow_add, ← two_mul, ← Real.rpow_natCast]; push_cast; rfl
      rw [hX74] at hprod
      have hrhs : (B_f * (X : ℝ) ^ d) * (B_f * (X : ℝ) ^ d) =
          B_f ^ 2 * (X : ℝ) ^ (2 * (d : ℝ)) := by
        calc (B_f * (X : ℝ) ^ d) * (B_f * (X : ℝ) ^ d)
            = B_f ^ 2 * ((X : ℝ) ^ d * (X : ℝ) ^ d) := by ring
          _ = B_f ^ 2 * (X : ℝ) ^ (2 * (d : ℝ)) := by rw [hX2d]
      rw [hrhs] at hprod
      have hX74_pos : (0 : ℝ) < (X : ℝ) ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hX_pos _
      have hdiv : (intRadical (f.eval (n : ℤ)) : ℝ) * (intRadical (f.eval ((n + h : ℕ) : ℤ)) : ℝ) ≤
          B_f ^ 2 * (X : ℝ) ^ (2 * (d : ℝ) - 7 / 4) := by
        rw [Real.rpow_sub hX_pos, ← mul_div_assoc]
        exact (le_div_iff₀ hX74_pos).mpr hprod
      exact le_trans hmul_rad hdiv
    have hlog_rad : Real.log (intRadical ((pairPoly f h).eval (n : ℤ)) : ℝ) ≤
        (2 * (d : ℝ) - 7 / 4) * Real.log (X : ℝ) + 2 * Real.log B_f := by
      have hrad_pos : (0 : ℝ) < (intRadical ((pairPoly f h).eval (n : ℤ)) : ℝ) :=
        Nat.cast_pos.mpr (radical_pos _)
      calc
        Real.log (intRadical ((pairPoly f h).eval (n : ℤ)) : ℝ)
            ≤ Real.log (B_f ^ 2 * (X : ℝ) ^ (2 * (d : ℝ) - 7 / 4)) :=
              Real.log_le_log hrad_pos hrad_pair
        _ = Real.log (B_f ^ 2) + Real.log ((X : ℝ) ^ (2 * (d : ℝ) - 7 / 4)) :=
              Real.log_mul (pow_pos hBf_pos 2).ne' (Real.rpow_pos_of_pos hX_pos _).ne'
        _ = (2 * (d : ℝ) - 7 / 4) * Real.log (X : ℝ) + 2 * Real.log B_f := by
              rw [Real.log_pow, Real.log_rpow hX_pos]; ring
    have hthmB := hB.bound (2 * d) (by omega) (1 / 8) (by norm_num) (pairPoly f h)
      (pairPoly_natDegree hf_ne h) (hh₀ h hh_gt) n hn_ge1 hpair_ne
    have hheight := polyCoeffHeight_pairPoly_le f hh1
    have hlog_h : Real.log (h : ℝ) ≤ γ * Real.log (X : ℝ) := by
      have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
      have hh_le : (h : ℝ) ≤ (X : ℝ) ^ γ := le_trans (by exact_mod_cast hhH) hH_le_rpow
      calc Real.log (h : ℝ) ≤ Real.log ((X : ℝ) ^ γ) := Real.log_le_log hh_pos hh_le
        _ = γ * Real.log (X : ℝ) := Real.log_rpow hX_pos _
    have hlog_n : (1 - γ) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (n : ℝ) := by
      have hn_ge : (X : ℝ) ^ (1 - γ) / 2 ≤ (n : ℝ) := le_trans hL_ge_half (by exact_mod_cast hnL)
      have hhalf_pos : (0 : ℝ) < (X : ℝ) ^ (1 - γ) / 2 := by positivity
      calc (1 - γ) * Real.log (X : ℝ) - Real.log 2
          = Real.log ((X : ℝ) ^ (1 - γ)) - Real.log 2 := by rw [Real.log_rpow hX_pos]
        _ = Real.log ((X : ℝ) ^ (1 - γ) / 2) :=
            (Real.log_div (Real.rpow_pos_of_pos hX_pos _).ne' (by norm_num)).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log hhalf_pos hn_ge
    have hcoeff_pos : (0 : ℝ) < 2 * (d : ℝ) - 9 / 8 := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith only [hd2]
    have h2d_cast : ((2 * d : ℕ) : ℝ) - 1 - 1 / 8 = 2 * (d : ℝ) - 9 / 8 := by push_cast; ring
    rw [h2d_cast] at hthmB
    have hstep1 : (2 * (d : ℝ) - 9 / 8) * ((1 - γ) * Real.log (X : ℝ) - Real.log 2) ≤
        ((2 * (d : ℝ) - 7 / 4) * Real.log (X : ℝ) + 2 * Real.log B_f) +
          C₀ * (1 + ((d : ℝ) * (γ * Real.log (X : ℝ)) + Real.log M_f)) := by
      have h1 : (2 * (d : ℝ) - 9 / 8) * ((1 - γ) * Real.log (X : ℝ) - Real.log 2) ≤
          (2 * (d : ℝ) - 9 / 8) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_n hcoeff_pos.le
      have h2 : polyCoeffHeight (pairPoly f h) ≤ (d : ℝ) * (γ * Real.log (X : ℝ)) + Real.log M_f :=
        le_trans hheight (add_le_add (mul_le_mul_of_nonneg_left hlog_h (Nat.cast_nonneg d)) le_rfl)
      have h3 : C₀ * (1 + polyCoeffHeight (pairPoly f h)) ≤
          C₀ * (1 + ((d : ℝ) * (γ * Real.log (X : ℝ)) + Real.log M_f)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) hC₀_pos.le
      linarith only [h1, hthmB, hlog_rad, h3]
    have hγ_prod : γ * ((d : ℝ) * (2 + C₀)) = 1 / 4 := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden_ne : 4 * (d : ℝ) * (2 + C₀) ≠ 0 := by positivity
      unfold γ range3Exponent
      change 1 / (4 * (d : ℝ) * (2 + C₀)) * ((d : ℝ) * (2 + C₀)) = 1 / 4
      field_simp
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hsurplus : (3 / 8 : ℝ) ≤
        (2 * (d : ℝ) - 9 / 8) * (1 - γ) - (2 * (d : ℝ) - 7 / 4) - C₀ * (d : ℝ) * γ := by
      have heq : (2 * (d : ℝ) - 9 / 8) * (1 - γ) - (2 * (d : ℝ) - 7 / 4) - C₀ * (d : ℝ) * γ =
          5 / 8 - γ * ((d : ℝ) * (2 + C₀)) + 9 / 8 * γ := by ring
      rw [heq, hγ_prod]
      linarith only [hγ_pos]
    have hfinal : (3 / 8 : ℝ) * Real.log (X : ℝ) ≤ K_f := by
      have h1 : ((2 * (d : ℝ) - 9 / 8) * (1 - γ) - (2 * (d : ℝ) - 7 / 4) - C₀ * (d : ℝ) * γ) *
          Real.log (X : ℝ) ≤ K_f := by
        have hrearr :
            ((2 * (d : ℝ) - 9 / 8) * (1 - γ) - (2 * (d : ℝ) - 7 / 4) - C₀ * (d : ℝ) * γ) *
              Real.log (X : ℝ) - K_f =
            (2 * (d : ℝ) - 9 / 8) * ((1 - γ) * Real.log (X : ℝ) - Real.log 2) -
              (((2 * (d : ℝ) - 7 / 4) * Real.log (X : ℝ) + 2 * Real.log B_f) +
                C₀ * (1 + ((d : ℝ) * (γ * Real.log (X : ℝ)) + Real.log M_f))) := by
          unfold K_f; ring
        linarith only [hstep1, hrearr]
      exact le_trans (mul_le_mul_of_nonneg_right hsurplus hlogX_pos.le) h1
    linarith only [hfinal, hlogX_large]
  have hdiv_le : (((X - L) / H : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ (1 - γ) := by
    have h1 : (((X - L) / H : ℕ) : ℝ) * (H : ℝ) ≤ (X : ℝ) := by
      have hnat : ((X - L) / H) * H ≤ X :=
        le_trans (by rw [mul_comm]; exact Nat.mul_div_le (X - L) H) (Nat.sub_le X L)
      exact_mod_cast hnat
    have hXγ_pos : (0 : ℝ) < (X : ℝ) ^ γ := Real.rpow_pos_of_pos hX_pos _
    have h2 : (((X - L) / H : ℕ) : ℝ) * ((X : ℝ) ^ γ / 2) ≤ (X : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hH_ge_half (Nat.cast_nonneg _)) h1
    have hsplit : (X : ℝ) = (X : ℝ) ^ (1 - γ) * (X : ℝ) ^ γ := by
      rw [← Real.rpow_add hX_pos, sub_add_cancel, Real.rpow_one]
    have h2' : (((X - L) / H : ℕ) : ℝ) * ((X : ℝ) ^ γ / 2) ≤ (X : ℝ) ^ (1 - γ) * (X : ℝ) ^ γ :=
      le_trans h2 hsplit.le
    have h3 : ((((X - L) / H : ℕ) : ℝ) / 2) * (X : ℝ) ^ γ ≤ (X : ℝ) ^ (1 - γ) * (X : ℝ) ^ γ := by
      linarith only [h2']
    have h4 : (((X - L) / H : ℕ) : ℝ) / 2 ≤ (X : ℝ) ^ (1 - γ) :=
      le_of_mul_le_mul_right h3 hXγ_pos
    linarith only [h4]
  have hS_real : (S.card : ℝ) ≤ (L : ℝ) + ((h₀ : ℝ) + 1) * ((((X - L) / H : ℕ) : ℝ) + 1) := by
    have hnat : S.card ≤ L + (h₀ + 1) * ((X - L) / H + 1) :=
      le_trans hS_card (Nat.add_le_add hSmall_le hBig_le)
    have hcast : (S.card : ℝ) ≤ ((L + (h₀ + 1) * ((X - L) / H + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    linarith only [hcast]
  have hterm2 : ((h₀ : ℝ) + 1) * ((((X - L) / H : ℕ) : ℝ) + 1) ≤
      3 * ((h₀ : ℝ) + 1) * (X : ℝ) ^ (1 - γ) := by
    have h1 : (((X - L) / H : ℕ) : ℝ) + 1 ≤ 3 * (X : ℝ) ^ (1 - γ) := by
      linarith only [hdiv_le, hX1mγ_ge2]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (h₀ : ℝ) + 1)
    linarith only [h2]
  linarith only [hS_real, hL_le_rpow, hterm2]

end ATGBreakthroughs.Path1
