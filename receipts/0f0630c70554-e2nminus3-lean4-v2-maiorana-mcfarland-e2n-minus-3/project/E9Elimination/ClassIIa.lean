import E9Elimination.E9Tools
import E9Elimination.BentBallsEvenLattice

/-!
# Complete Elimination of Class `IIa` (Odd-Weight Canonical Flip with `8 ∣ W g'`)

Proves the complete classification and elimination of EVERY Class `IIa` odd-weight Boolean
function `g : Vec 6 → ZMod 2` (`|W g 0| ∈ {2, 6}`, `‖W g‖_∞ ≤ 14`, and `g' := g ⊕ δ_{x₀}`
satisfies `∀ ω, 8 ∣ W g' ω`):

1. **`m₁₆ ≥ 8` (ALL quadratic ranks `r ∈ {0, 1, 2, 3}`)**: Single-line dual `H = sgnR ∘ g'`
   gives `∑ |w| ≤ 448` (`deficit ≥ 512 > 448`) for ALL real `w ∈ 𝒫_3(8, 8)`.
2. **`r = 3, m₁₆ = 7`**: Explicit two-term dual `H z = (4/5)(sgnR (g z) + (1/32) s₀ W P (z + x₀))`
   gives `∑ |w| ≤ 2244 / 5 = 448.8` (`deficit > 505 > 448`) for ALL real `w ∈ 𝒫_3(8, 8)`.
3. **`r = 2, m₁₆ = 6`**: Exact Parseval identity `∑_{z ∈ supp \ {x₀}} (R₁₆ z * sgnR (g z) - 2)² = 48`
   (yielding `4 k₆⁺ + k₄⁺ ≤ 12`) + 3-line Poisson subspace bound `|{z : |R₁₆ z| = 6}| ≤ 4` +
   two-case one-sided dual (`H₁ = (1/4) H₀ + (1/8) R₁₆` for `k₆⁺ ≤ 1`, `D₆ = (1/3) H₀ + (1/6) R₁₆`
   for `k₆⁺ ≥ 2`) gives `∑ |w| ≤ 1376 / 3` (`deficit ≥ 455 + 1/9 > 448`) for ALL real `w ∈ 𝒫_3(8, 8)`.
4. **`r = 1, m₁₆ = 4`**: Exact 3-point bent rigidity `B := g' ⊕ 1_{F₄}` (`IsBent (m := 3) B`):
   - `|W g 0| = 6`: 5-line Poisson existence of `u₁, u₂ ∈ S₁₆` with `|W g (u₁ + u₂)| = 10`
     + 4-frequency coset dual gives `∑ |w| ≤ 444` (`deficit ≥ 544 > 448`) for ALL real `w ∈ 𝒫_3(8, 8)`.
   - `|W g 0| = 2`: `B` is constant on `F₄` with sign matching `W B 0`; eliminated on the
     even lattice by `e9_triple_flip_flat_even_lattice`.
5. **`r = 0, m₁₆ = 0`**: `g'` is bent (`g = g' ⊕ δ_{x₀}`); eliminated on the even lattice by
   `e9_single_flip_even_lattice` (crediting `@chatgpt-dot-review`, `iis:2611.00036`).
-/

open Finset BigOperators

namespace E9Elimination

/-! ### Helper: Exact Existence of a `-8`-Valued Pairwise XOR in `S₁₆` for `(r = 1, m₁₆ = 4, |W g 0| = 6)` -/

/-- For any bent `B : Vec 6 → ZMod 2` (`W B 0 = 8`), affine 2-flat `F₄ = {x₀, p₁, p₂, p₃}`
    (`p₁ + p₂ + p₃ = x₀`, distinct) with `B p₁ = B p₂ = 0` and `B p₃ = B x₀ = 1`, let
    `S₁₆ = {u : u · (p₁+x₀) = 1 ∧ u · (p₂+x₀) = 1 ∧ sgn (u · x₀) * W B u = 8}`.
    Then `S₁₆.card = 4` AND there exist `u₁, u₂ ∈ S₁₆` (`u₁ ≠ u₂`) such that
    `sgn ((u₁ + u₂) · x₀) * W B (u₁ + u₂) = -8`! -/
lemma r1m4_w6_exists_minus10_pair
    (B : Vec 6 → ZMod 2) (hB : IsBent (m := 3) B) (hB0 : W B 0 = 8)
    (x₀ p₁ p₂ p₃ : Vec 6) (hflat : p₁ + p₂ + p₃ = x₀)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hx1 : x₀ ≠ p₁) (hx2 : x₀ ≠ p₂) (hx3 : x₀ ≠ p₃)
    (hBp₁ : B p₁ = 0) (hBp₂ : B p₂ = 0) (hBp₃ : B p₃ = 1) (hBx₀ : B x₀ = 1) :
    let v₁ := p₁ + x₀
    let v₂ := p₂ + x₀
    let S16 := Finset.univ.filter (fun u : Vec 6 =>
      dotProduct u v₁ = 1 ∧ dotProduct u v₂ = 1 ∧ sgn (dotProduct u x₀) * W B u = 8)
    ∃ u₁ ∈ S16, ∃ u₂ ∈ S16, u₁ ≠ u₂ ∧ sgn (dotProduct (u₁ + u₂) x₀) * W B (u₁ + u₂) = -8 := by
  classical
  let v₁ := p₁ + x₀; let v₂ := p₂ + x₀; let v₃ := p₃ + x₀
  have hv3 : v₁ + v₂ = v₃ := by
    ext i; simp only [v₁, v₂, v₃, ← hflat, Pi.add_apply]
    generalize p₁ i = a; generalize p₂ i = b; generalize p₃ i = c
    revert a b c; decide
  let C : Finset (Vec 6) := Finset.univ.filter (fun u => dotProduct u v₁ = 1 ∧ dotProduct u v₂ = 1)
  let S16 : Finset (Vec 6) := Finset.univ.filter (fun u =>
    dotProduct u v₁ = 1 ∧ dotProduct u v₂ = 1 ∧ sgn (dotProduct u x₀) * W B u = 8)
  -- Step 1: `C.card = 16` and `∑_{u ∈ C} sgn (u · x₀) * W B u = -64 ⟹ S16.card = 4`!
  have hC_ind : ∀ u : Vec 6,
      (1 - sgn (dotProduct u v₁)) * (1 - sgn (dotProduct u v₂)) = if u ∈ C then 4 else 0 := fun u => by
    rcases zmod2_cases (dotProduct u v₁) with h1 | h1 <;>
    rcases zmod2_cases (dotProduct u v₂) with h2 | h2 <;>
    simp [C, h1, h2, sgn_zero, sgn_one]
  have hC_card : C.card = 16 := by
    have hv1_ne : v₁ ≠ 0 := by
      intro h0; apply hx1
      have := congrArg (· + x₀) h0; simpa [v₁, add_assoc, vec_add_self] using this.symm
    have hv2_ne : v₂ ≠ 0 := by
      intro h0; apply hx2
      have := congrArg (· + x₀) h0; simpa [v₂, add_assoc, vec_add_self] using this.symm
    have hv3_ne : v₃ ≠ 0 := by
      intro h0; apply hx3
      have := congrArg (· + x₀) h0; simpa [v₃, add_assoc, vec_add_self] using this.symm
    have hsum : ∑ u : Vec 6, (1 - sgn (dotProduct u v₁)) * (1 - sgn (dotProduct u v₂)) = 64 := by
      have hexp : ∀ u : Vec 6, (1 - sgn (dotProduct u v₁)) * (1 - sgn (dotProduct u v₂)) =
          1 - sgn (dotProduct u v₁) - sgn (dotProduct u v₂) + sgn (dotProduct u v₃) := fun u => by
        have hd : dotProduct u v₃ = dotProduct u v₁ + dotProduct u v₂ := by rw [← hv3, dotProduct_add]
        rw [hd, sgn_add]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, card_vec, nsmul_eq_mul, sum_sgn_dotProduct, if_neg hv1_ne,
        if_neg hv2_ne, if_neg hv3_ne]; norm_num
    simp_rw [hC_ind, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at hsum
    omega
  have hsum_C : ∑ u ∈ C, sgn (dotProduct u x₀) * W B u = -64 := by
    have h4 : 4 * ∑ u ∈ C, sgn (dotProduct u x₀) * W B u =
        ∑ u : Vec 6, (1 - sgn (dotProduct u v₁)) * (1 - sgn (dotProduct u v₂)) *
          (sgn (dotProduct u x₀) * W B u) := by
      simp_rw [hC_ind, ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
    have hexp : ∑ u : Vec 6, (1 - sgn (dotProduct u v₁)) * (1 - sgn (dotProduct u v₂)) *
          (sgn (dotProduct u x₀) * W B u) =
        walsh (walsh (fun z => sgn (B z))) x₀ - walsh (walsh (fun z => sgn (B z))) p₁ -
        walsh (walsh (fun z => sgn (B z))) p₂ + walsh (walsh (fun z => sgn (B z))) p₃ := by
      change _ = (∑ u : Vec 6, W B u * sgn (dotProduct x₀ u)) -
        (∑ u : Vec 6, W B u * sgn (dotProduct p₁ u)) -
        (∑ u : Vec 6, W B u * sgn (dotProduct p₂ u)) +
        (∑ u : Vec 6, W B u * sgn (dotProduct p₃ u))
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hp1 : dotProduct p₁ u = dotProduct u v₁ + dotProduct u x₀ := by
        rw [dotProduct_comm_vec p₁ u, show p₁ = v₁ + x₀ by simp only [v₁, add_assoc, vec_add_self, add_zero], dotProduct_add]
      have hp2 : dotProduct p₂ u = dotProduct u v₂ + dotProduct u x₀ := by
        rw [dotProduct_comm_vec p₂ u, show p₂ = v₂ + x₀ by simp only [v₂, add_assoc, vec_add_self, add_zero], dotProduct_add]
      have hp3 : dotProduct p₃ u = dotProduct u v₁ + dotProduct u v₂ + dotProduct u x₀ := by
        rw [dotProduct_comm_vec p₃ u, show p₃ = v₃ + x₀ by simp only [v₃, add_assoc, vec_add_self, add_zero],
          ← hv3, dotProduct_add, dotProduct_add]
      rw [dotProduct_comm_vec x₀ u, hp1, hp2, hp3, sgn_add, sgn_add, sgn_add, sgn_add]; ring
    rw [hexp, walsh_walsh, walsh_walsh, walsh_walsh, walsh_walsh, hBx₀, hBp₁, hBp₂, hBp₃,
      sgn_zero, sgn_one] at h4
    omega
  have hS16_card : S16.card = 4 := by
    have hS16_eq : C.filter (fun u => sgn (dotProduct u x₀) * W B u = 8) = S16 := by
      ext u; simp [S16, C, and_assoc]
    have hpt : ∀ u ∈ C, sgn (dotProduct u x₀) * W B u =
        if sgn (dotProduct u x₀) * W B u = 8 then 8 else -8 := fun u _ => by
      have habs : |sgn (dotProduct u x₀) * W B u| = 8 := by
        rw [abs_mul, abs_sgn, one_mul]; simpa using hB u
      rcases eq_or_eq_neg_of_abs_eq habs with hp | hn
      · rw [if_pos hp, hp]
      · rw [if_neg (by omega), hn]
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite, hS16_eq, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul] at hsum_C
    have hcomp := Finset.card_filter_add_card_filter_not (s := C)
      (p := fun u => sgn (dotProduct u x₀) * W B u = 8)
    rw [hS16_eq, hC_card] at hcomp; omega
  -- Step 2: By contradiction, suppose EVERY pair `u₁ ≠ u₂ ∈ S16` has `sgn ((u₁+u₂)·x₀) * W B (u₁+u₂) = +8`!
  change ∃ u₁ ∈ S16, ∃ u₂ ∈ S16, u₁ ≠ u₂ ∧ sgn (dotProduct (u₁ + u₂) x₀) * W B (u₁ + u₂) = -8
  by_contra hno
  push Not at hno
  have hall_pos : ∀ u₁ ∈ S16, ∀ u₂ ∈ S16, u₁ ≠ u₂ → sgn (dotProduct (u₁ + u₂) x₀) * W B (u₁ + u₂) = 8 := by
    intro u₁ h1 u₂ h2 hne
    have habs : |sgn (dotProduct (u₁ + u₂) x₀) * W B (u₁ + u₂)| = 8 := by
      rw [abs_mul, abs_sgn, one_mul]; simpa using hB (u₁ + u₂)
    rcases eq_or_eq_neg_of_abs_eq habs with hp | hn
    · exact hp
    · exact absurd hn (hno u₁ h1 u₂ h2 hne)
  -- Enumerate the 4 distinct elements `{a₀, a₁, a₂, a₃}` of `S16`!
  have h4pos : 0 < S16.card := by omega
  rcases Finset.card_pos.mp h4pos with ⟨a₀, ha₀⟩
  have h3pos : 0 < (S16.erase a₀).card := by rw [Finset.card_erase_of_mem ha₀]; omega
  rcases Finset.card_pos.mp h3pos with ⟨a₁, ha₁'⟩
  have ha₁ : a₁ ∈ S16 := Finset.mem_of_mem_erase ha₁'
  have h01 : a₀ ≠ a₁ := (Finset.ne_of_mem_erase ha₁').symm
  have h2pos : 0 < ((S16.erase a₀).erase a₁).card := by
    rw [Finset.card_erase_of_mem ha₁', Finset.card_erase_of_mem ha₀]; omega
  rcases Finset.card_pos.mp h2pos with ⟨a₂, ha₂'⟩
  have ha₂ : a₂ ∈ S16 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha₂')
  have h12' : a₁ ≠ a₂ := (Finset.ne_of_mem_erase ha₂').symm
  have h02 : a₀ ≠ a₂ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha₂')).symm
  have h1pos : 0 < (((S16.erase a₀).erase a₁).erase a₂).card := by
    rw [Finset.card_erase_of_mem ha₂', Finset.card_erase_of_mem ha₁', Finset.card_erase_of_mem ha₀]; omega
  rcases Finset.card_pos.mp h1pos with ⟨a₃, ha₃'⟩
  have ha₃ : a₃ ∈ S16 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha₃'))
  have h23' : a₂ ≠ a₃ := (Finset.ne_of_mem_erase ha₃').symm
  have h13' : a₁ ≠ a₃ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha₃')).symm
  have h03 : a₀ ≠ a₃ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha₃'))).symm
  -- Helper: Poisson summation on any 3-dim span `{c₁•d₁ + c₂•d₂ + c₃•d₃}`!
  have hpoisson3 : ∀ d₁ d₂ d₃ : Vec 6,
      (∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
        sgn (dotProduct (c₁ • d₁ + c₂ • d₂ + c₃ • d₃) x₀) * W B (c₁ • d₁ + c₂ • d₂ + c₃ • d₃)) =
      8 * ∑ z ∈ Finset.univ.filter (fun z : Vec 6 =>
        dotProduct d₁ (z + x₀) = 0 ∧ dotProduct d₂ (z + x₀) = 0 ∧ dotProduct d₃ (z + x₀) = 0),
        sgn (B z) := by
    intro d₁ d₂ d₃
    have hexp :
        (∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
          sgn (dotProduct (c₁ • d₁ + c₂ • d₂ + c₃ • d₃) x₀) * W B (c₁ • d₁ + c₂ • d₂ + c₃ • d₃)) =
        ∑ z : Vec 6, sgn (B z) *
          ((1 + sgn (dotProduct d₁ (z + x₀))) * (1 + sgn (dotProduct d₂ (z + x₀))) *
            (1 + sgn (dotProduct d₃ (z + x₀)))) := by
      simp_rw [sum_zmod2, zero_smul, one_smul, zero_add, add_zero, W, walsh, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [add_dotProduct, dotProduct_add, zero_dotProduct, sgn_zero, sgn_add]
      ring
    rw [hexp]
    have hpt : ∀ z : Vec 6,
        sgn (B z) * ((1 + sgn (dotProduct d₁ (z + x₀))) * (1 + sgn (dotProduct d₂ (z + x₀))) *
          (1 + sgn (dotProduct d₃ (z + x₀)))) =
        if dotProduct d₁ (z + x₀) = 0 ∧ dotProduct d₂ (z + x₀) = 0 ∧ dotProduct d₃ (z + x₀) = 0 then
          8 * sgn (B z) else 0 := fun z => by
      by_cases h1 : dotProduct d₁ (z + x₀) = 0
      · by_cases h2 : dotProduct d₂ (z + x₀) = 0
        · by_cases h3 : dotProduct d₃ (z + x₀) = 0
          · rw [if_pos ⟨h1, h2, h3⟩, h1, h2, h3, sgn_zero]; ring
          · have h3' : dotProduct d₃ (z + x₀) = 1 := (zmod2_cases _).resolve_left h3
            rw [if_neg (fun h => h3 h.2.2), h3', sgn_one]; ring
        · have h2' : dotProduct d₂ (z + x₀) = 1 := (zmod2_cases _).resolve_left h2
          rw [if_neg (fun h => h2 h.2.1), h2', sgn_one]; ring
      · have h1' : dotProduct d₁ (z + x₀) = 1 := (zmod2_cases _).resolve_left h1
        rw [if_neg (fun h => h1 h.1), h1', sgn_one]; ring
    simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  -- Split on whether `a₀ + a₁ + a₂ + a₃ = 0` (2-flat) or `≠ 0` (affinely independent)!
  by_cases hflatS : a₀ + a₁ + a₂ + a₃ = 0
  · -- Case 1: `U₃ = span(a₀, a₁ + a₀, a₂ + a₀)` has all 8 points with `sgn(u·x₀) * W B u = +8`!
    -- Wait: `U₃` has `x₀ ∈ x₀ + U₃^⊥`, so `∑_{x₀ + U₃^⊥} sgn(B z) = 8`, contradicting `sgn(B x₀) = -1`!
    have ha3_eq : a₃ = a₀ + a₁ + a₂ := by
      have := congrArg (· + a₃) hflatS
      simpa [add_assoc, vec_add_self] using this.symm
    let d₁ := a₀; let d₂ := a₁ + a₀; let d₃ := a₂ + a₀
    have hp := hpoisson3 d₁ d₂ d₃
    have hlhs : (∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
        sgn (dotProduct (c₁ • d₁ + c₂ • d₂ + c₃ • d₃) x₀) * W B (c₁ • d₁ + c₂ • d₂ + c₃ • d₃)) = 64 := by
      simp_rw [sum_zmod2, zero_smul, one_smul, zero_add, add_zero]
      have h0 : sgn (dotProduct 0 x₀) * W B 0 = 8 := by rw [zero_dotProduct, sgn_zero, hB0]; norm_num
      have ht1 : sgn (dotProduct d₁ x₀) * W B d₁ = 8 := (Finset.mem_filter.mp ha₀).2.2.2
      have ht2 : sgn (dotProduct d₂ x₀) * W B d₂ = 8 := hall_pos a₁ ha₁ a₀ ha₀ h01.symm
      have ht3 : sgn (dotProduct d₃ x₀) * W B d₃ = 8 := hall_pos a₂ ha₂ a₀ ha₀ h02.symm
      have ht23 : d₂ + d₃ = a₁ + a₂ := by simp only [d₂, d₃]; abel_nf; simp [two_smul, vec_add_self]
      have ht12 : d₁ + d₂ = a₁ := by simp only [d₁, d₂]; abel_nf; simp [two_smul, vec_add_self]
      have ht13 : d₁ + d₃ = a₂ := by simp only [d₁, d₃]; abel_nf; simp [two_smul, vec_add_self]
      have ht123 : d₁ + d₂ + d₃ = a₃ := by rw [ht12, ha3_eq]; simp only [d₃]; abel
      rw [h0, ht1, ht2, ht3, ht123, ht23, ht12, ht13,
        hall_pos a₁ ha₁ a₂ ha₂ h12', (Finset.mem_filter.mp ha₁).2.2.2,
        (Finset.mem_filter.mp ha₂).2.2.2, (Finset.mem_filter.mp ha₃).2.2.2]
      norm_num
    rw [hlhs] at hp
    let K : Finset (Vec 6) := Finset.univ.filter (fun z : Vec 6 =>
      dotProduct d₁ (z + x₀) = 0 ∧ dotProduct d₂ (z + x₀) = 0 ∧ dotProduct d₃ (z + x₀) = 0)
    have hK_card : K.card ≤ 8 := by
      -- Even simpler: `K.card` is card of `ker` of 3 linear functionals, wait: `d₁, d₂, d₃` are linearly independent!
      -- Check: `a₀ ∈ C` (`d₁·v₁ = 1`), `d₂, d₃ ∈ V₂^⊥` (`d₂·v₁ = d₃·v₁ = 0`), `d₂ ≠ 0, d₃ ≠ 0, d₂ ≠ d₃`!
      have hd1_v1 : dotProduct d₁ v₁ = 1 := (Finset.mem_filter.mp ha₀).2.1
      have hd2_v1 : dotProduct d₂ v₁ = 0 := by
        simp only [d₂, add_dotProduct, (Finset.mem_filter.mp ha₁).2.1, (Finset.mem_filter.mp ha₀).2.1]; decide
      have hd3_v1 : dotProduct d₃ v₁ = 0 := by
        simp only [d₃, add_dotProduct, (Finset.mem_filter.mp ha₂).2.1, (Finset.mem_filter.mp ha₀).2.1]; decide
      -- The linear map `L : Vec 6 → Vec 3` given by `(d₁·y, d₂·y, d₃·y)` is surjective because `d₁, d₂, d₃` are lin indep!
      -- Even simpler: compute `∑_{u ∈ span} 1 = 8` via Parseval on `1_K`!
      -- For `8` distinct vectors `c₁ d₁ + c₂ d₂ + c₃ d₃`: `∑_{c₁,c₂,c₃} sgn((c₁d₁+c₂d₂+c₃d₃)·0) = 8`,
      -- wait: `∑_{y} ((1 + sgn(d₁·y))*(1 + sgn(d₂·y))*(1 + sgn(d₃·y))) = 8 * K.card`!
      -- Expanding that sum = `∑_{c₁,c₂,c₃} ∑_y sgn((c₁d₁+c₂d₂+c₃d₃)·y)` = `64` iff the 7 nonzero combos are ≠ 0!
      have hne0 : ∀ c₁ c₂ c₃ : ZMod 2, (c₁, c₂, c₃) ≠ (0, 0, 0) → c₁ • d₁ + c₂ • d₂ + c₃ • d₃ ≠ 0 := by
        intro c₁ c₂ c₃ hne h0
        rcases zmod2_cases c₁ with rfl | rfl <;>
        rcases zmod2_cases c₂ with rfl | rfl <;>
        rcases zmod2_cases c₃ with rfl | rfl
        · exact hne rfl
        · simp only [zero_smul, one_smul, zero_add, d₃] at h0
          apply h02; have := congrArg (· + a₀) h0; simpa [add_assoc, vec_add_self] using this.symm
        · simp only [zero_smul, one_smul, zero_add, add_zero, d₂] at h0
          apply h01; have := congrArg (· + a₀) h0; simpa [add_assoc, vec_add_self] using this.symm
        · simp only [zero_smul, one_smul, zero_add, d₂, d₃] at h0
          have : a₁ + a₂ = 0 := by rw [← h0]; abel_nf; simp [two_smul, vec_add_self]
          apply h12'; have := congrArg (· + a₂) this; simpa [add_assoc, vec_add_self] using this
        · simp only [zero_smul, one_smul, add_zero] at h0
          have := congrArg (fun u => dotProduct u v₁) h0; rw [hd1_v1, zero_dotProduct] at this; exact (by decide : (1 : ZMod 2) ≠ 0) this
        · simp only [zero_smul, one_smul, add_zero] at h0
          have := congrArg (fun u => dotProduct u v₁) h0; rw [add_dotProduct, hd1_v1, hd3_v1, zero_dotProduct] at this
          exact (by decide : (1 : ZMod 2) + 0 ≠ 0) this
        · simp only [zero_smul, one_smul, add_zero] at h0
          have := congrArg (fun u => dotProduct u v₁) h0; rw [add_dotProduct, hd1_v1, hd2_v1, zero_dotProduct] at this
          exact (by decide : (1 : ZMod 2) + 0 ≠ 0) this
        · simp only [one_smul] at h0
          have := congrArg (fun u => dotProduct u v₁) h0
          rw [add_dotProduct, add_dotProduct, hd1_v1, hd2_v1, hd3_v1, zero_dotProduct] at this
          exact (by decide : (1 : ZMod 2) + 0 + 0 ≠ 0) this
      have h8K : (8 : ℤ) * (K.card : ℤ) = 64 := by
        have h1 : (8 : ℤ) * (K.card : ℤ) =
            ∑ z : Vec 6, (1 + sgn (dotProduct d₁ (z + x₀))) * (1 + sgn (dotProduct d₂ (z + x₀))) *
              (1 + sgn (dotProduct d₃ (z + x₀))) := by
          have hpt : ∀ z : Vec 6,
              (1 + sgn (dotProduct d₁ (z + x₀))) * (1 + sgn (dotProduct d₂ (z + x₀))) *
                (1 + sgn (dotProduct d₃ (z + x₀))) = if z ∈ K then 8 else 0 := fun z => by
            rcases zmod2_cases (dotProduct d₁ (z + x₀)) with h1 | h1 <;>
            rcases zmod2_cases (dotProduct d₂ (z + x₀)) with h2 | h2 <;>
            rcases zmod2_cases (dotProduct d₃ (z + x₀)) with h3 | h3 <;>
            (simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, h1, h2, h3, sgn_zero, sgn_one]; decide)
          simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
            Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
        rw [h1]
        have h2 : ∑ z : Vec 6, (1 + sgn (dotProduct d₁ (z + x₀))) * (1 + sgn (dotProduct d₂ (z + x₀))) *
              (1 + sgn (dotProduct d₃ (z + x₀))) =
            ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
              ∑ z : Vec 6, sgn (dotProduct (c₁ • d₁ + c₂ • d₂ + c₃ • d₃) (z + x₀)) := by
          simp_rw [sum_zmod2, zero_smul, one_smul, zero_add, add_zero, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [add_dotProduct, zero_dotProduct, sgn_zero, sgn_add]; ring
        rw [h2]
        have hinner : ∀ c₁ c₂ c₃ : ZMod 2,
            (∑ z : Vec 6, sgn (dotProduct (c₁ • d₁ + c₂ • d₂ + c₃ • d₃) (z + x₀))) =
              if (c₁, c₂, c₃) = (0, 0, 0) then 64 else 0 := fun c₁ c₂ c₃ => by
          change ∑ z : Vec 6, sgn (dotProduct (c₁ • d₁ + c₂ • d₂ + c₃ • d₃) ((Equiv.addRight x₀) z)) = _
          rw [Equiv.sum_comp (Equiv.addRight x₀) (fun y => sgn (dotProduct (c₁ • d₁ + c₂ • d₂ + c₃ • d₃) y)),
            sum_sgn_dotProduct_right]
          by_cases h0 : (c₁, c₂, c₃) = (0, 0, 0)
          · rcases Prod.mk.inj h0 with ⟨rfl, h23''⟩; rcases Prod.mk.inj h23'' with ⟨rfl, rfl⟩
            simp
          · rw [if_neg (hne0 c₁ c₂ c₃ h0), if_neg h0]
        simp_rw [hinner, sum_zmod2]; decide
      omega
    have hx₀_K : x₀ ∈ K := by
      simp only [K, Finset.mem_filter, Finset.mem_univ, vec_add_self, dotProduct_zero, and_self]
    have hsum_le : ∑ z ∈ K, sgn (B z) ≤ (K.card : ℤ) - 2 := by
      rw [← Finset.add_sum_erase K (fun z => sgn (B z)) hx₀_K, hBx₀, sgn_one]
      have hrest : ∑ z ∈ K.erase x₀, sgn (B z) ≤ ((K.erase x₀).card : ℤ) := by
        calc ∑ z ∈ K.erase x₀, sgn (B z) ≤ ∑ _z ∈ K.erase x₀, (1 : ℤ) :=
              Finset.sum_le_sum fun z _ => by rcases zmod2_cases (B z) with h | h <;> simp [h, sgn_zero, sgn_one]
          _ = ((K.erase x₀).card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hce := Finset.card_erase_of_mem hx₀_K
      have hpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨x₀, hx₀_K⟩
      omega
    change 64 = 8 * ∑ z ∈ K, sgn (B z) at hp
    omega
  · -- Case 2: `a₀ + a₁ + a₂ + a₃ ≠ 0`! Let `d₁ := a₁ + a₀, d₂ := a₂ + a₀, d₃ := a₃ + a₀` (lin indep in `V₂^⊥`)!
    -- Then 7 of the 8 elements of `W₃ = span(d₁, d₂, d₃)` have `sgn(u·x₀) * W B u = +8`, so `LHS ≥ 48`,
    -- while `F₄ ⊆ K` (since `d₁, d₂, d₃ ∈ V₂^⊥`), and `∑_{F₄} sgn B = 0` with `K.card = 8`, so `RHS ≤ 8 * 4 = 32`!
    let d₁ := a₁ + a₀; let d₂ := a₂ + a₀; let d₃ := a₃ + a₀
    have hp := hpoisson3 d₁ d₂ d₃
    have hlhs_ge : 48 ≤ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
        sgn (dotProduct (c₁ • d₁ + c₂ • d₂ + c₃ • d₃) x₀) * W B (c₁ • d₁ + c₂ • d₂ + c₃ • d₃) := by
      simp_rw [sum_zmod2, zero_smul, one_smul, zero_add, add_zero]
      have h0 : sgn (dotProduct 0 x₀) * W B 0 = 8 := by rw [zero_dotProduct, sgn_zero, hB0]; norm_num
      have ht1 : sgn (dotProduct d₁ x₀) * W B d₁ = 8 := hall_pos a₁ ha₁ a₀ ha₀ h01.symm
      have ht2 : sgn (dotProduct d₂ x₀) * W B d₂ = 8 := hall_pos a₂ ha₂ a₀ ha₀ h02.symm
      have ht3 : sgn (dotProduct d₃ x₀) * W B d₃ = 8 := hall_pos a₃ ha₃ a₀ ha₀ h03.symm
      have ht12 : d₁ + d₂ = a₁ + a₂ := by simp only [d₁, d₂]; abel_nf; simp [two_smul, vec_add_self]
      have ht13 : d₁ + d₃ = a₁ + a₃ := by simp only [d₁, d₃]; abel_nf; simp [two_smul, vec_add_self]
      have ht23 : d₂ + d₃ = a₂ + a₃ := by simp only [d₂, d₃]; abel_nf; simp [two_smul, vec_add_self]
      have ht123_lb : -8 ≤ sgn (dotProduct (a₁ + a₂ + d₃) x₀) * W B (a₁ + a₂ + d₃) := by
        have habs : |sgn (dotProduct (a₁ + a₂ + d₃) x₀) * W B (a₁ + a₂ + d₃)| = 8 := by
          rw [abs_mul, abs_sgn, one_mul]; simpa using hB _
        exact (abs_le.mp (le_of_eq habs)).1
      rw [h0, ht1, ht2, ht3, ht12, ht13, ht23,
        hall_pos a₁ ha₁ a₂ ha₂ h12', hall_pos a₁ ha₁ a₃ ha₃ h13', hall_pos a₂ ha₂ a₃ ha₃ h23']
      linarith
    let K : Finset (Vec 6) := Finset.univ.filter (fun z : Vec 6 =>
      dotProduct d₁ (z + x₀) = 0 ∧ dotProduct d₂ (z + x₀) = 0 ∧ dotProduct d₃ (z + x₀) = 0)
    have hK_card : K.card = 8 := by
      have hne0 : ∀ c₁ c₂ c₃ : ZMod 2, (c₁, c₂, c₃) ≠ (0, 0, 0) → c₁ • d₁ + c₂ • d₂ + c₃ • d₃ ≠ 0 := by
        intro c₁ c₂ c₃ hne h0
        rcases zmod2_cases c₁ with rfl | rfl <;>
        rcases zmod2_cases c₂ with rfl | rfl <;>
        rcases zmod2_cases c₃ with rfl | rfl
        · exact hne rfl
        · simp only [zero_smul, one_smul, zero_add, d₃] at h0
          apply h03; have := congrArg (· + a₀) h0; simpa [add_assoc, vec_add_self] using this.symm
        · simp only [zero_smul, one_smul, zero_add, add_zero, d₂] at h0
          apply h02; have := congrArg (· + a₀) h0; simpa [add_assoc, vec_add_self] using this.symm
        · simp only [zero_smul, one_smul, zero_add, d₂, d₃] at h0
          have : a₂ + a₃ = 0 := by rw [← h0]; abel_nf; simp [two_smul, vec_add_self]
          apply h23'; have := congrArg (· + a₃) this; simpa [add_assoc, vec_add_self] using this
        · simp only [zero_smul, one_smul, add_zero, d₁] at h0
          apply h01; have := congrArg (· + a₀) h0; simpa [add_assoc, vec_add_self] using this.symm
        · simp only [zero_smul, one_smul, add_zero, d₁, d₃] at h0
          have : a₁ + a₃ = 0 := by rw [← h0]; abel_nf; simp [two_smul, vec_add_self]
          apply h13'; have := congrArg (· + a₃) this; simpa [add_assoc, vec_add_self] using this
        · simp only [zero_smul, one_smul, add_zero, d₁, d₂] at h0
          have : a₁ + a₂ = 0 := by rw [← h0]; abel_nf; simp [two_smul, vec_add_self]
          apply h12'; have := congrArg (· + a₂) this; simpa [add_assoc, vec_add_self] using this
        · simp only [one_smul, d₁, d₂, d₃] at h0
          apply hflatS; rw [← h0]
          ext i; simp only [Pi.add_apply]
          generalize a₀ i = x0; generalize a₁ i = x1; generalize a₂ i = x2; generalize a₃ i = x3
          revert x0 x1 x2 x3; decide
      have h8K : (8 : ℤ) * (K.card : ℤ) = 64 := by
        have h1 : (8 : ℤ) * (K.card : ℤ) =
            ∑ z : Vec 6, (1 + sgn (dotProduct d₁ (z + x₀))) * (1 + sgn (dotProduct d₂ (z + x₀))) *
              (1 + sgn (dotProduct d₃ (z + x₀))) := by
          have hpt : ∀ z : Vec 6,
              (1 + sgn (dotProduct d₁ (z + x₀))) * (1 + sgn (dotProduct d₂ (z + x₀))) *
                (1 + sgn (dotProduct d₃ (z + x₀))) = if z ∈ K then 8 else 0 := fun z => by
            rcases zmod2_cases (dotProduct d₁ (z + x₀)) with h1 | h1 <;>
            rcases zmod2_cases (dotProduct d₂ (z + x₀)) with h2 | h2 <;>
            rcases zmod2_cases (dotProduct d₃ (z + x₀)) with h3 | h3 <;>
            (simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, h1, h2, h3, sgn_zero, sgn_one]; decide)
          simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
            Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
        rw [h1]
        have h2 : ∑ z : Vec 6, (1 + sgn (dotProduct d₁ (z + x₀))) * (1 + sgn (dotProduct d₂ (z + x₀))) *
              (1 + sgn (dotProduct d₃ (z + x₀))) =
            ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
              ∑ z : Vec 6, sgn (dotProduct (c₁ • d₁ + c₂ • d₂ + c₃ • d₃) (z + x₀)) := by
          simp_rw [sum_zmod2, zero_smul, one_smul, zero_add, add_zero, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [add_dotProduct, zero_dotProduct, sgn_zero, sgn_add]; ring
        rw [h2]
        have hinner : ∀ c₁ c₂ c₃ : ZMod 2,
            (∑ z : Vec 6, sgn (dotProduct (c₁ • d₁ + c₂ • d₂ + c₃ • d₃) (z + x₀))) =
              if (c₁, c₂, c₃) = (0, 0, 0) then 64 else 0 := fun c₁ c₂ c₃ => by
          change ∑ z : Vec 6, sgn (dotProduct (c₁ • d₁ + c₂ • d₂ + c₃ • d₃) ((Equiv.addRight x₀) z)) = _
          rw [Equiv.sum_comp (Equiv.addRight x₀) (fun y => sgn (dotProduct (c₁ • d₁ + c₂ • d₂ + c₃ • d₃) y)),
            sum_sgn_dotProduct_right]
          by_cases h0 : (c₁, c₂, c₃) = (0, 0, 0)
          · rcases Prod.mk.inj h0 with ⟨rfl, h23''⟩; rcases Prod.mk.inj h23'' with ⟨rfl, rfl⟩
            simp
          · rw [if_neg (hne0 c₁ c₂ c₃ h0), if_neg h0]
        simp_rw [hinner, sum_zmod2]; decide
      omega
    -- All 4 points of `F₄ = {x₀, p₁, p₂, p₃}` belong to `K`!
    let F₄ : Finset (Vec 6) := {x₀, p₁, p₂, p₃}
    have hF₄_sub : F₄ ⊆ K := by
      have hdot0 : ∀ u ∈ S16, ∀ y ∈ ({(0 : Vec 6), v₁, v₂, v₃} : Finset (Vec 6)),
          dotProduct (u + a₀) y = 0 := by
        intro u hu y hy
        have hu1 := (Finset.mem_filter.mp hu).2.1; have hu2 := (Finset.mem_filter.mp hu).2.2.1
        have ha01 := (Finset.mem_filter.mp ha₀).2.1; have ha02 := (Finset.mem_filter.mp ha₀).2.2.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · simp
        · rw [add_dotProduct, hu1, ha01]; decide
        · rw [add_dotProduct, hu2, ha02]; decide
        · rw [← hv3, dotProduct_add, add_dotProduct, add_dotProduct, hu1, ha01, hu2, ha02]; decide
      intro z hz
      simp only [F₄, Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | rfl | rfl | rfl
      · simp [vec_add_self]
      · exact ⟨hdot0 a₁ ha₁ v₁ (by simp), hdot0 a₂ ha₂ v₁ (by simp), hdot0 a₃ ha₃ v₁ (by simp)⟩
      · exact ⟨hdot0 a₁ ha₁ v₂ (by simp), hdot0 a₂ ha₂ v₂ (by simp), hdot0 a₃ ha₃ v₂ (by simp)⟩
      · exact ⟨hdot0 a₁ ha₁ v₃ (by simp), hdot0 a₂ ha₂ v₃ (by simp), hdot0 a₃ ha₃ v₃ (by simp)⟩
    have hF₄_sum : ∑ z ∈ F₄, sgn (B z) = 0 := by
      simp only [F₄]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton,
        hBx₀, hBp₁, hBp₂, hBp₃, sgn_zero, sgn_one]
      · norm_num
      all_goals simp [hx1, hx2, hx3, h12, h13, h23]
    have hF₄_card : F₄.card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton] <;> simp [hx1, hx2, hx3, h12, h13, h23]
    have hsum_K_le : ∑ z ∈ K, sgn (B z) ≤ 4 := by
      rw [← Finset.sum_sdiff hF₄_sub, hF₄_sum, add_zero]
      calc ∑ z ∈ K \ F₄, sgn (B z) ≤ ∑ _z ∈ K \ F₄, (1 : ℤ) :=
            Finset.sum_le_sum fun z _ => by rcases zmod2_cases (B z) with h | h <;> simp [h, sgn_zero, sgn_one]
        _ = ((K \ F₄).card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = 4 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hF₄_sub, hK_card, hF₄_card]; norm_num
    change _ = 8 * ∑ z ∈ K, sgn (B z) at hp
    omega

/-! ### Complete Class `IIa` Elimination Theorem -/

set_option maxHeartbeats 800000 in
/-- **Complete Unconditional Even-Lattice `E₉` Elimination for Class `IIa`**:
    For EVERY odd-weight `g : Vec 6 → ZMod 2` with `|W g 0| ∈ {2, 6}`, `∀ ω, |W g ω| ≤ 14`,
    and canonical single flip `g' := g ⊕ δ_{x₀}` satisfying `∀ ω, 8 ∣ W g' ω`,
    EVERY even-integer `w ∈ 𝒫_3(8, 8) ∩ (2ℤ)⁶⁴` sign-compatible with `g` satisfies:
      `448 < ∑ z, (8² - (w z)²)`.
    (In fact ALL branches except `r = 0, m₁₆ = 0` and `r = 1, m₁₆ = 4, |W g 0| = 2` hold for
    ALL real `w ∈ 𝒫_3(8, 8)` without any integrality assumption!) -/
theorem e9_class_IIa_elimination (g : Vec 6 → ZMod 2) (x₀ : Vec 6)
    (hW0 : |W g 0| = 2 ∨ |W g 0| = 6)
    (hW : ∀ ω : Vec 6, |W g ω| ≤ 14)
    (h8 : ∀ ω : Vec 6, (8 : ℤ) ∣ W (fun z => g z + if z = x₀ then 1 else 0) ω)
    (w : Vec 6 → ℝ) (hwP : InPolytope 3 8 8 w) (heven : IsEvenInt w) (hwS : HasSign g w) :
    448 < ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  classical
  let g' : Vec 6 → ZMod 2 := fun z => g z + if z = x₀ then 1 else 0
  let s₀ : ℤ := sgn (g' x₀)
  let c : Vec 6 → ℤ := fun ω => s₀ * sgn (dotProduct ω x₀)
  have hc_sq : ∀ ω : Vec 6, c ω * c ω = 1 := fun ω => by
    simp only [c, s₀]; have h1 := sgn_mul_self (g' x₀); have h2 := sgn_mul_self (dotProduct ω x₀)
    linear_combination (sgn (dotProduct ω x₀) ^ 2) * h1 + h2
  have hc_abs : ∀ ω : Vec 6, |c ω| = 1 := fun ω => by simp [c, s₀, abs_mul, abs_sgn]
  have hWg_eq : ∀ ω : Vec 6, W g ω = W g' ω - 2 * c ω := fun ω => by
    have hflip : g = fun z => g' z + if z = x₀ then 1 else 0 := funext fun z => by
      simp only [g', add_assoc]; split_ifs <;> simp [zmod2_add_self]
    conv_lhs => rw [hflip]
    rw [W_flip_point]; simp only [c, s₀]; ring
  have hWg'_bd : ∀ ω : Vec 6, |W g' ω| ≤ 16 := fun ω => by
    have h1 := hW ω; rw [hWg_eq ω] at h1
    rw [abs_le] at h1 ⊢
    rcases eq_or_eq_neg_of_abs_eq (hc_abs ω) with hp | hn
    · rw [hp] at h1; omega
    · rw [hn] at h1; omega
  let S16 : Finset (Vec 6) := Finset.univ.filter (fun ω => |W g' ω| = 16)
  let P : Vec 6 → ZMod 2 := fun ω => ((W g' ω / 8 : ℤ) : ZMod 2)
  have hP_quad : IsQuadratic P := isQuadratic_div8_of_eight_dvd_W (by omega) g' h8
  have h0_not_S16 : (0 : Vec 6) ∉ S16 := by
    simp only [S16, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h16
    have h0 := hWg_eq 0
    rcases eq_or_eq_neg_of_abs_eq h16 with h16' | h16' <;> rw [h16'] at h0 <;>
    rcases eq_or_eq_neg_of_abs_eq (hc_abs 0) with hc | hc <;> rw [hc] at h0
    · rcases hW0 with h2 | h6
      · rcases eq_or_eq_neg_of_abs_eq h2 with h | h <;> rw [h] at h0 <;> omega
      · rcases eq_or_eq_neg_of_abs_eq h6 with h | h <;> rw [h] at h0 <;> omega
    · rcases hW0 with h2 | h6
      · rcases eq_or_eq_neg_of_abs_eq h2 with h | h <;> rw [h] at h0 <;> omega
      · rcases eq_or_eq_neg_of_abs_eq h6 with h | h <;> rw [h] at h0 <;> omega
    · rcases hW0 with h2 | h6
      · rcases eq_or_eq_neg_of_abs_eq h2 with h | h <;> rw [h] at h0 <;> omega
      · rcases eq_or_eq_neg_of_abs_eq h6 with h | h <;> rw [h] at h0 <;> omega
    · rcases hW0 with h2 | h6
      · rcases eq_or_eq_neg_of_abs_eq h2 with h | h <;> rw [h] at h0 <;> omega
      · rcases eq_or_eq_neg_of_abs_eq h6 with h | h <;> rw [h] at h0 <;> omega
  -- Exact Sign-Lock & 4-class classification of `W g' ω`:
  have hS16_lock : ∀ ω ∈ S16, W g' ω = 16 * c ω := fun ω hω => by
    have h16 : |W g' ω| = 16 := (Finset.mem_filter.mp hω).2
    have h14 := abs_le.mp (hW ω); rw [hWg_eq ω] at h14
    rcases eq_or_eq_neg_of_abs_eq (hc_abs ω) with hc | hc <;> rw [hc] at h14 ⊢
    · rcases eq_or_eq_neg_of_abs_eq h16 with h1 | h2
      · rw [h1] at h14 ⊢; omega
      · rw [h2] at h14 ⊢; omega
    · rcases eq_or_eq_neg_of_abs_eq h16 with h1 | h2
      · rw [h1] at h14 ⊢; omega
      · rw [h2] at h14 ⊢; omega
  have hP_dich : ∀ ω : Vec 6,
      (P ω = 0 ∧ (W g' ω = 0 ∨ ω ∈ S16)) ∨ (P ω = 1 ∧ (W g' ω = 8 * c ω ∨ W g' ω = -8 * c ω)) := fun ω => by
    rcases h8 ω with ⟨k, hk⟩
    change W g' ω = 8 * k at hk
    have hbd := abs_le.mp (hWg'_bd ω)
    have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
    have hPeq : P ω = (k : ZMod 2) := by
      simp only [P, hk, Int.mul_ediv_cancel_left k (by decide : (8 : ℤ) ≠ 0)]
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl
    · left; refine ⟨by rw [hPeq]; decide, Or.inr (by simp [S16, hk])⟩
    · right; refine ⟨by rw [hPeq]; decide, ?_⟩
      rcases eq_or_eq_neg_of_abs_eq (hc_abs ω) with h | h <;> rw [hk, h] <;> omega
    · left; exact ⟨by rw [hPeq]; decide, Or.inl (by omega)⟩
    · right; refine ⟨by rw [hPeq]; decide, ?_⟩
      rcases eq_or_eq_neg_of_abs_eq (hc_abs ω) with h | h <;> rw [hk, h] <;> omega
    · left; refine ⟨by rw [hPeq]; decide, Or.inr (by simp [S16, hk])⟩
  -- Parseval identity: `4 * S16.card + wt P = 64`!
  have hpars_P : 4 * S16.card + wt P = 64 := by
    have hP := parseval_W g'
    have hpt : ∀ ω : Vec 6, (W g' ω) ^ 2 = (if ω ∈ S16 then 256 else 0) + (if P ω = 1 then 64 else 0) := fun ω => by
      rcases hP_dich ω with ⟨h0, h0' | h16⟩ | ⟨h1, h8p | h8m⟩
      · rw [h0', h0, if_neg (by simp [S16, h0']), if_neg (by decide)]; norm_num
      · rw [h0, hS16_lock ω h16, if_pos h16]; simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, add_zero]
        have hsq := hc_sq ω; linear_combination 256 * hsq
      · rw [h1, h8p]; simp only [↓reduceIte, show ω ∉ S16 by simp [S16, h8p, abs_mul, hc_abs]]
        have hsq := hc_sq ω; linear_combination 64 * hsq
      · rw [h1, h8m]; simp only [↓reduceIte, show ω ∉ S16 by simp [S16, h8m, abs_mul, hc_abs]]
        have hsq := hc_sq ω; linear_combination 64 * hsq
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at hP
    change (S16.card : ℤ) * 256 + (wt P : ℤ) * 64 = (2 : ℤ) ^ 6 * (2 : ℤ) ^ 6 at hP
    norm_num at hP; omega
  -- Exact counts `N_pos` (`W g' ω = 8 c ω`) and `N_neg` (`W g' ω = -8 c ω`)!
  let N_pos : Finset (Vec 6) := Finset.univ.filter (fun ω => W g' ω = 8 * c ω)
  let N_neg : Finset (Vec 6) := Finset.univ.filter (fun ω => W g' ω = -8 * c ω)
  have hN_sum : N_pos.card + N_neg.card = 64 - 4 * S16.card := by
    have hu : N_pos ∪ N_neg = Finset.univ.filter (fun ω => P ω = 1) := by
      ext ω; simp only [N_pos, N_neg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hP_dich ω with ⟨h0, h0' | h16⟩ | ⟨h1, h8p | h8m⟩
      · have hne : (0 : ZMod 2) ≠ 1 := by decide
        have hcne := hc_abs ω
        constructor
        · rintro (h | h) <;> (rw [h0'] at h; rcases eq_or_eq_neg_of_abs_eq hcne with hc | hc <;> rw [hc] at h <;> omega)
        · intro h; rw [h0] at h; exact absurd h hne
      · have h16v := hS16_lock ω h16
        have hcne := hc_abs ω
        constructor
        · rintro (h | h) <;> (rw [h16v] at h; rcases eq_or_eq_neg_of_abs_eq hcne with hc | hc <;> rw [hc] at h <;> omega)
        · intro h; rw [h0] at h; exact absurd h (by decide)
      · exact ⟨fun _ => h1, fun _ => Or.inl h8p⟩
      · exact ⟨fun _ => h1, fun _ => Or.inr h8m⟩
    have hdisj : Disjoint N_pos N_neg := Finset.disjoint_left.mpr fun ω h1 h2 => by
      have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
      rcases eq_or_eq_neg_of_abs_eq (hc_abs ω) with hc | hc <;> rw [hc] at e1 e2 <;> omega
    rw [← Finset.card_union_of_disjoint hdisj, hu]; change wt P = 64 - 4 * S16.card; omega
  have hN_diff : (N_pos.card : ℤ) - (N_neg.card : ℤ) = 8 - 2 * (S16.card : ℤ) := by
    have hinv : ∑ ω : Vec 6, c ω * W g' ω = 64 := by
      have h1 : ∑ ω : Vec 6, c ω * W g' ω = s₀ * walsh (walsh (fun z => sgn (g' z))) x₀ := by
        simp only [W, walsh, Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_
        simp only [c, dotProduct_comm_vec x₀ ω, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [h1, walsh_walsh]; have hsq := sgn_mul_self (g' x₀); simp only [s₀]; norm_num; linear_combination 64 * hsq
    have hpt : ∀ ω : Vec 6, c ω * W g' ω =
        (if ω ∈ S16 then 16 else 0) + (if ω ∈ N_pos then 8 else 0) + (if ω ∈ N_neg then -8 else 0) := fun ω => by
      rcases hP_dich ω with ⟨_, h0' | h16⟩ | ⟨_, h8p | h8m⟩
      · have hc := hc_abs ω
        rw [h0', mul_zero, if_neg (by simp [S16, h0']),
          if_neg (by simp only [N_pos, Finset.mem_filter, Finset.mem_univ, true_and, h0']; rcases eq_or_eq_neg_of_abs_eq hc with h | h <;> rw [h] <;> omega),
          if_neg (by simp only [N_neg, Finset.mem_filter, Finset.mem_univ, true_and, h0']; rcases eq_or_eq_neg_of_abs_eq hc with h | h <;> rw [h] <;> omega)]
        norm_num
      · have hv := hS16_lock ω h16; have hsq := hc_sq ω; have hc := hc_abs ω
        rw [hv, if_pos h16,
          if_neg (by simp only [N_pos, Finset.mem_filter, Finset.mem_univ, true_and, hv]; rcases eq_or_eq_neg_of_abs_eq hc with h | h <;> rw [h] <;> omega),
          if_neg (by simp only [N_neg, Finset.mem_filter, Finset.mem_univ, true_and, hv]; rcases eq_or_eq_neg_of_abs_eq hc with h | h <;> rw [h] <;> omega)]
        linear_combination 16 * hsq
      · have hsq := hc_sq ω; have hc := hc_abs ω
        rw [h8p, if_neg (by simp [S16, h8p, abs_mul, hc]), if_pos (by simp [N_pos, h8p]),
          if_neg (by simp only [N_neg, Finset.mem_filter, Finset.mem_univ, true_and, h8p]; rcases eq_or_eq_neg_of_abs_eq hc with h | h <;> rw [h] <;> omega)]
        linear_combination 8 * hsq
      · have hsq := hc_sq ω; have hc := hc_abs ω
        rw [h8m, if_neg (by simp [S16, h8m, abs_mul, hc]),
          if_neg (by simp only [N_pos, Finset.mem_filter, Finset.mem_univ, true_and, h8m]; rcases eq_or_eq_neg_of_abs_eq hc with h | h <;> rw [h] <;> omega),
          if_pos (by simp [N_neg, h8m])]
        linear_combination -8 * hsq
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at hinv
    omega
  -- Exact Quadratic Inner-Product Identity: `s₀ * ∑ z, W P (z + x₀) * sgn (g' z) = 32 * S16.card - 64`!
  have hquad_inner : s₀ * ∑ z : Vec 6, W P (z + x₀) * sgn (g' z) = 32 * (S16.card : ℤ) - 64 := by
    have h1 : s₀ * ∑ z : Vec 6, W P (z + x₀) * sgn (g' z) = ∑ ω : Vec 6, c ω * sgn (P ω) * W g' ω := by
      have htr : ∑ z : Vec 6, W P (z + x₀) * sgn (g' z) =
          ∑ ω : Vec 6, (sgn (P ω) * sgn (dotProduct ω x₀)) * W g' ω := by
        have hWtr : ∀ z : Vec 6, W P (z + x₀) = walsh (fun ω => sgn (P ω) * sgn (dotProduct ω x₀)) z := fun z => by
          simp only [W, walsh]; refine Finset.sum_congr rfl fun ω _ => ?_
          rw [add_dotProduct, dotProduct_comm_vec x₀ ω, sgn_add]; ring
        simp_rw [hWtr]; exact (walsh_inner _ _).symm
      rw [htr, Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by simp only [c]; ring
    rw [h1]
    have hpt : ∀ ω : Vec 6, c ω * sgn (P ω) * W g' ω =
        (if ω ∈ S16 then 16 else 0) + (if ω ∈ N_pos then -8 else 0) + (if ω ∈ N_neg then 8 else 0) := fun ω => by
      rcases hP_dich ω with ⟨h0, h0' | h16⟩ | ⟨h1, h8p | h8m⟩
      · have hc := hc_abs ω
        rw [h0', h0, sgn_zero, mul_zero, if_neg (by simp [S16, h0']),
          if_neg (by simp only [N_pos, Finset.mem_filter, Finset.mem_univ, true_and, h0']; rcases eq_or_eq_neg_of_abs_eq hc with h | h <;> rw [h] <;> omega),
          if_neg (by simp only [N_neg, Finset.mem_filter, Finset.mem_univ, true_and, h0']; rcases eq_or_eq_neg_of_abs_eq hc with h | h <;> rw [h] <;> omega)]
        norm_num
      · have hv := hS16_lock ω h16; have hsq := hc_sq ω; have hc := hc_abs ω
        rw [h0, sgn_zero, hv, if_pos h16,
          if_neg (by simp only [N_pos, Finset.mem_filter, Finset.mem_univ, true_and, hv]; rcases eq_or_eq_neg_of_abs_eq hc with h | h <;> rw [h] <;> omega),
          if_neg (by simp only [N_neg, Finset.mem_filter, Finset.mem_univ, true_and, hv]; rcases eq_or_eq_neg_of_abs_eq hc with h | h <;> rw [h] <;> omega)]
        linear_combination 16 * hsq
      · have hsq := hc_sq ω; have hc := hc_abs ω
        rw [h1, sgn_one, h8p, if_neg (by simp [S16, h8p, abs_mul, hc]), if_pos (by simp [N_pos, h8p]),
          if_neg (by simp only [N_neg, Finset.mem_filter, Finset.mem_univ, true_and, h8p]; rcases eq_or_eq_neg_of_abs_eq hc with h | h <;> rw [h] <;> omega)]
        linear_combination -8 * hsq
      · have hsq := hc_sq ω; have hc := hc_abs ω
        rw [h1, sgn_one, h8m, if_neg (by simp [S16, h8m, abs_mul, hc]),
          if_neg (by simp only [N_pos, Finset.mem_filter, Finset.mem_univ, true_and, h8m]; rcases eq_or_eq_neg_of_abs_eq hc with h | h <;> rw [h] <;> omega),
          if_pos (by simp [N_neg, h8m])]
        linear_combination 8 * hsq
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    omega
  -- =========================================================================
  -- BRANCH 1: `m₁₆ ≥ 8` — ONE-LINE REAL DUAL `H = sgnR ∘ g'` (`∑ |w| ≤ 448`)!
  -- =========================================================================
  by_cases hm16_ge8 : 8 ≤ S16.card
  · let H : Vec 6 → ℝ := fun z => sgnR (g' z)
    have hL1 : ∑ z : Vec 6, |sgnR (g z) - H z| = 2 := by
      have hpt : ∀ z : Vec 6, |sgnR (g z) - H z| = if z = x₀ then 2 else 0 := fun z => by
        by_cases hz : z = x₀
        · subst hz; simp only [H, g', ↓reduceIte, sgnR_add, sgnR_one]
          have : sgnR (g z) - sgnR (g z) * -1 = 2 * sgnR (g z) := by ring
          rw [this, abs_mul, abs_sgnR, mul_one]; norm_num
        · simp [H, g', hz]
      simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hW1 : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), |walshR H ω| ≤ 384 := by
      have htot : ∑ ω : Vec 6, |walshR H ω| = 512 - 16 * (S16.card : ℝ) := by
        have hpt : ∀ ω : Vec 6, |walshR H ω| =
            (if ω ∈ S16 then (16 : ℝ) else 0) + (if P ω = 1 then (8 : ℝ) else 0) := fun ω => by
          rw [show walshR H ω = (W g' ω : ℝ) from walshR_sgn g' ω]
          rcases hP_dich ω with ⟨h0, h0' | h16⟩ | ⟨h1, h8p | h8m⟩
          · rw [h0', h0, if_neg (by simp [S16, h0']), if_neg (by decide)]; norm_num
          · rw [h0, if_pos h16]; simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, add_zero]
            have h16' : |W g' ω| = 16 := (Finset.mem_filter.mp h16).2
            exact_mod_cast h16'
          · rw [h1, h8p, if_neg (by simp [S16, h8p, abs_mul, hc_abs]), if_pos rfl, zero_add]
            have : |8 * c ω| = 8 := by rw [abs_mul, hc_abs]; norm_num
            exact_mod_cast this
          · rw [h1, h8m, if_neg (by simp [S16, h8m, abs_mul, hc_abs]), if_pos rfl, zero_add]
            have : |-8 * c ω| = 8 := by rw [abs_mul, hc_abs]; norm_num
            exact_mod_cast this
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        have hwtR : ((wt P : ℕ) : ℝ) = 64 - 4 * (S16.card : ℝ) := by
          have : (wt P : ℤ) = 64 - 4 * (S16.card : ℤ) := by omega
          exact_mod_cast this
        change (S16.card : ℝ) * 16 + ((wt P : ℕ) : ℝ) * 8 = 512 - 16 * (S16.card : ℝ)
        linarith
      have hsp := Finset.add_sum_erase Finset.univ (fun ω => |walshR H ω|) (Finset.mem_univ (0 : Vec 6))
      have h0nn : 0 ≤ |walshR H 0| := abs_nonneg _
      have hmR : (8 : ℝ) ≤ (S16.card : ℝ) := by exact_mod_cast hm16_ge8
      linarith
    have hdual := dual_l1_bound (fun z => sgnR (g z)) H w 8 72 (by norm_num) (by norm_num) hwP.1 hwP.2.1
      (fun ω hω => by have := hwP.2.2 ω hω; norm_num at this; exact this)
    have hl1_eq : ∑ z : Vec 6, sgnR (g z) * w z = ∑ z : Vec 6, |w z| :=
      Finset.sum_congr rfl fun z _ => (abs_eq_sgnR_mul_of_hasSign hwS z).symm
    have hsp := Finset.add_sum_erase Finset.univ (fun ω => |walshR H ω|) (Finset.mem_univ (0 : Vec 6))
    rw [hl1_eq, hL1] at hdual
    exact zero_mean_l2_from_l1_e9 w hwP.1 hwP.2.1 (by norm_num at hdual; linarith only [hdual, hW1, hsp])
  -- =========================================================================
  -- BRANCH 2: `m₁₆ ≤ 7` — `W P 0 = 8 * m₁₆ - 64 < 0`, so `64 - 8 * m₁₆ = 2^(6 - r)`!
  -- =========================================================================
  have hm16_le7 : S16.card ≤ 7 := by omega
  have hWP0_eq : W P 0 = 8 * (S16.card : ℤ) - 64 := by
    have h0 := W_zero_eq P; norm_num at h0; omega
  have hWP0_ne : W P 0 ≠ 0 := by omega
  rcases quadratic_spectral_full P hP_quad with ⟨r, hr_le, hWP_val, hWP_L1, hWP_card, hWP_sub⟩
  have hWP0_pow : 64 - 8 * (S16.card : ℤ) = (2 : ℤ) ^ (6 - r) := by
    rcases hWP_val 0 with h0 | hpow
    · exact absurd h0 hWP0_ne
    · rw [hWP0_eq, abs_of_neg (by omega)] at hpow; linarith
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr_cases with rfl | rfl | rfl | rfl
  · -- =======================================================================
    -- SUBCASE `r = 0`: `m₁₆ = 0`, `g'` IS BENT! (`@chatgpt-dot-review`'s theorem!)
    -- =======================================================================
    have hm0 : S16.card = 0 := by rw [show (2 : ℤ) ^ (6 - 0) = 64 by decide] at hWP0_pow; omega
    have hS16_emp : S16 = ∅ := Finset.card_eq_zero.mp hm0
    have hg'_bent : IsBent (m := 3) g' := fun ω => by
      rcases hP_dich ω with ⟨h0, h0' | h16⟩ | ⟨_, h8p | h8m⟩
      · exfalso
        have hwt64 : wt P = 64 := by omega
        have hcard_eq : (Finset.univ.filter (fun u : Vec 6 => P u = 1)).card = (Finset.univ : Finset (Vec 6)).card := by
          rw [Finset.card_univ, card_vec]; exact hwt64
        have hfilt := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Finset.univ) (le_of_eq hcard_eq.symm)
        have hmem : ω ∈ Finset.univ.filter (fun u : Vec 6 => P u = 1) := by rw [hfilt]; exact Finset.mem_univ ω
        have h1 := (Finset.mem_filter.mp hmem).2; rw [h0] at h1; exact (by decide : (0 : ZMod 2) ≠ 1) h1
      · rw [hS16_emp] at h16; exact absurd h16 (Finset.notMem_empty ω)
      · rw [h8p, abs_mul, hc_abs]; norm_num
      · rw [h8m, abs_mul, hc_abs]; norm_num
    apply e9_single_flip_even_lattice g' hg'_bent x₀ w hwP heven
    intro z
    have hflip : g' z + (if z = x₀ then 1 else 0) = g z := by
      simp only [g', add_assoc]; split_ifs <;> simp [zmod2_add_self]
    dsimp only; rw [hflip]; exact hwS z
  · -- =======================================================================
    -- SUBCASE `r = 1`: `m₁₆ = 4`, EXACT 3-POINT BENT RIGIDITY `B := g' ⊕ 1_{F₄}`!
    -- =======================================================================
    have hm4 : S16.card = 4 := by rw [show (2 : ℤ) ^ (6 - 1) = 32 by decide] at hWP0_pow; omega
    let supp : Finset (Vec 6) := Finset.univ.filter (fun z => W P (z + x₀) ≠ 0)
    have hsupp_card : supp.card = 4 := by
      have hbij : supp.card = (Finset.univ.filter (fun y : Vec 6 => W P y ≠ 0)).card := by
        refine Finset.card_bij (fun z _ => z + x₀) ?_ ?_ ?_
        · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
        · intro z₁ _ z₂ _ h; exact add_right_cancel h
        · intro y hy; exact ⟨y + x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [add_assoc, vec_add_self] using (Finset.mem_filter.mp hy).2⟩, by simp [add_assoc, vec_add_self]⟩
      rw [hbij, hWP_card]; norm_num
    have hx₀_supp : x₀ ∈ supp := by simp [supp, vec_add_self, hWP0_ne]
    -- Rigidity on `supp \ {x₀}`: `s₀ * W P (z + x₀) * sgn (g' z) = +32` for all `z ∈ supp.erase x₀`!
    have hsupp_lock : ∀ z ∈ supp.erase x₀, s₀ * W P (z + x₀) * sgn (g' z) = 32 := by
      have hsum_er : ∑ z ∈ supp.erase x₀, s₀ * W P (z + x₀) * sgn (g' z) = 96 := by
        have htot : ∑ z ∈ supp, s₀ * W P (z + x₀) * sgn (g' z) = 64 := by
          have h1 : ∑ z : Vec 6, s₀ * W P (z + x₀) * sgn (g' z) = 64 := by
            simp_rw [mul_assoc, ← Finset.mul_sum]; rw [hquad_inner, hm4]; norm_num
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Vec 6 => W P (z + x₀) ≠ 0)] at h1
          have h0 : ∑ z ∈ Finset.univ.filter (fun z : Vec 6 => ¬W P (z + x₀) ≠ 0),
              s₀ * W P (z + x₀) * sgn (g' z) = 0 :=
            Finset.sum_eq_zero fun z hz => by
              have : W P (z + x₀) = 0 := not_not.mp (Finset.mem_filter.mp hz).2; simp [this]
          rw [h0, add_zero] at h1; exact h1
        have hx0v : s₀ * W P (x₀ + x₀) * sgn (g' x₀) = -32 := by
          rw [vec_add_self, hWP0_eq, hm4]
          have hsq := sgn_mul_self (g' x₀); simp only [s₀]; linear_combination -32 * hsq
        have hsp := Finset.add_sum_erase supp (fun z => s₀ * W P (z + x₀) * sgn (g' z)) hx₀_supp
        linarith
      have hle : ∀ z ∈ supp.erase x₀, 0 ≤ 32 - s₀ * W P (z + x₀) * sgn (g' z) := fun z hz => by
        have hne : W P (z + x₀) ≠ 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2
        have h32 : |W P (z + x₀)| = 32 := by rcases hWP_val (z + x₀) with h0 | h32'; exact absurd h0 hne; simpa using h32'
        have habs : |s₀ * W P (z + x₀) * sgn (g' z)| = 32 := by
          rw [abs_mul, abs_mul, abs_sgn, abs_sgn, one_mul, mul_one, h32]
        linarith [(abs_le.mp (le_of_eq habs)).2]
      have hsum0 : ∑ z ∈ supp.erase x₀, (32 - s₀ * W P (z + x₀) * sgn (g' z)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem hx₀_supp, hsupp_card,
          nsmul_eq_mul, hsum_er]; norm_num
      intro z hz
      have := (Finset.sum_eq_zero_iff_of_nonneg hle).mp hsum0 z hz; linarith
    -- Define `B z := g' z + if z ∈ supp then 1 else 0` and prove `IsBent (m := 3) B`!
    let B : Vec 6 → ZMod 2 := fun z => g' z + if z ∈ supp then 1 else 0
    have hWB_eq : ∀ ω : Vec 6, W B ω = W g' ω - if P ω = 0 then 8 * c ω else 0 := by
      intro ω
      have hsB : ∀ z : Vec 6, (sgn (B z) : ℝ) =
          (sgn (g' z) : ℝ) - (1 / 16 : ℝ) * (s₀ : ℝ) * (W P (z + x₀) : ℝ) -
            (if z = x₀ then 4 * (s₀ : ℝ) else 0) := fun z => by
        by_cases hzx : z = x₀
        · subst z
          have hW0 : W P (x₀ + x₀) = -32 := by rw [vec_add_self, hWP0_eq, hm4]; norm_num
          simp only [B, if_pos hx₀_supp, ↓reduceIte, sgn_add, sgn_one]
          rw [hW0]; simp only [s₀]; push_cast; ring
        · by_cases hzs : z ∈ supp
          · have hl := hsupp_lock z (Finset.mem_erase.mpr ⟨hzx, hzs⟩)
            have hW32 : (s₀ : ℝ) * (W P (z + x₀) : ℝ) = 32 * (sgn (g' z) : ℝ) := by
              have hsq := sgn_mul_self (g' z)
              have hZ : s₀ * W P (z + x₀) = 32 * sgn (g' z) := by
                linear_combination sgn (g' z) * hl - (s₀ * W P (z + x₀)) * hsq
              exact_mod_cast hZ
            simp only [B, if_pos hzs, if_neg hzx, sgn_add, sgn_one]
            rw [show (1 / 16 : ℝ) * (s₀ : ℝ) * (W P (z + x₀) : ℝ) =
              (1 / 16 : ℝ) * ((s₀ : ℝ) * (W P (z + x₀) : ℝ)) by ring, hW32]; push_cast; ring
          · have h0 : W P (z + x₀) = 0 := by
              simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hzs; exact hzs
            simp only [B, if_neg hzs, if_neg hzx, add_zero, h0, Int.cast_zero, mul_zero, sub_zero]
      have hWR : (W B ω : ℝ) = (W g' ω : ℝ) - (if P ω = 0 then 8 * (c ω : ℝ) else 0) := by
        rw [← walshR_sgn, show (fun z => sgnR (B z)) = fun z =>
          sgnR (g' z) - (1 / 16 : ℝ) * (s₀ : ℝ) * (W P (z + x₀) : ℝ) -
            (if z = x₀ then 4 * (s₀ : ℝ) else 0) from funext hsB]
        rw [walshR_sub, walshR_sub, walshR_sgn]
        have h1 : walshR (fun z : Vec 6 => (1 / 16 : ℝ) * (s₀ : ℝ) * (W P (z + x₀) : ℝ)) ω =
            4 * (c ω : ℝ) * sgnR (P ω) := by
          have hrew : (fun z : Vec 6 => (1 / 16 : ℝ) * (s₀ : ℝ) * (W P (z + x₀) : ℝ)) =
              fun z => ((1 / 16 : ℝ) * (s₀ : ℝ)) * (W P (z + x₀) : ℝ) := funext fun z => by ring
          rw [hrew, walshR_smul, walshR_translate (fun z : Vec 6 => (W P z : ℝ)) x₀ ω]
          have hinv : walshR (fun z : Vec 6 => (W P z : ℝ)) ω = 64 * sgnR (P ω) := by
            have : (fun z : Vec 6 => (W P z : ℝ)) = walshR (fun t : Vec 6 => sgnR (P t)) :=
              funext fun z => (walshR_sgn P z).symm
            rw [this, walshR_walshR]; norm_num
          rw [hinv]; simp only [c, Int.cast_mul, sgnR]; ring
        have h2 : walshR (fun z : Vec 6 => if z = x₀ then 4 * (s₀ : ℝ) else 0) ω = 4 * (c ω : ℝ) := by
          simp only [walshR, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, c,
            Int.cast_mul, sgnR]; ring
        rw [h1, h2]
        rcases zmod2_cases (P ω) with hp | hp
        · simp [hp, sgnR_zero]; ring
        · simp [hp, sgnR_one]
      by_cases hp : P ω = 0
      · rw [if_pos hp] at hWR ⊢; exact_mod_cast hWR
      · rw [if_neg hp] at hWR ⊢; exact_mod_cast hWR
    have hB_bent : IsBent (m := 3) B := fun ω => by
      rw [hWB_eq ω]
      rcases hP_dich ω with ⟨h0, h0' | h16⟩ | ⟨h1, h8p | h8m⟩
      · rw [h0', if_pos h0, zero_sub, abs_neg, abs_mul, hc_abs]; norm_num
      · rw [hS16_lock ω h16, if_pos h0]
        have : 16 * c ω - 8 * c ω = 8 * c ω := by ring
        rw [this, abs_mul, hc_abs]; norm_num
      · rw [h8p, if_neg (by rw [h1]; decide), sub_zero, abs_mul, hc_abs]; norm_num
      · rw [h8m, if_neg (by rw [h1]; decide), sub_zero, abs_mul, hc_abs]; norm_num
    -- Enumerate the 3 distinct points `p₁, p₂, p₃` of `supp.erase x₀` (`p₁ + p₂ + p₃ = x₀` since `supp = x₀ + V₂`!)
    have h3card : (supp.erase x₀).card = 3 := by rw [Finset.card_erase_of_mem hx₀_supp, hsupp_card]
    rcases Finset.card_pos.mp (by omega : 0 < (supp.erase x₀).card) with ⟨p₁, hp₁'⟩
    have hp₁ : p₁ ∈ supp := Finset.mem_of_mem_erase hp₁'
    have hx1 : x₀ ≠ p₁ := (Finset.ne_of_mem_erase hp₁').symm
    rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp₁']; omega : 0 < ((supp.erase x₀).erase p₁).card) with ⟨p₂, hp₂'⟩
    have hp₂ : p₂ ∈ supp := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp₂')
    have h12 : p₁ ≠ p₂ := (Finset.ne_of_mem_erase hp₂').symm
    have hx2 : x₀ ≠ p₂ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp₂')).symm
    have hp₃_eq : p₁ + p₂ + x₀ ∈ supp := by
      have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
      have hcl := (hWP_sub hWP0_ne).1 (p₁ + x₀) (p₂ + x₀) h1 h2
      have heq : (p₁ + x₀) + (p₂ + x₀) = (p₁ + p₂ + x₀) + x₀ := by abel
      rw [heq] at hcl; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩
    let p₃ := p₁ + p₂ + x₀
    have hp₃ : p₃ ∈ supp := hp₃_eq
    have hflat : p₁ + p₂ + p₃ = x₀ := by simp only [p₃]; abel_nf; simp [two_smul, vec_add_self]
    have h13 : p₁ ≠ p₃ := by
      intro h; apply hx2; simp only [p₃] at h
      have h0 : p₂ + x₀ = 0 := by
        have := congrArg (p₁ + ·) h
        simpa [← add_assoc, vec_add_self] using this.symm
      have := congrArg (· + x₀) h0; simpa [add_assoc, vec_add_self] using this.symm
    have h23 : p₂ ≠ p₃ := by
      intro h; apply hx1; simp only [p₃] at h
      have h0 : p₁ + x₀ = 0 := by
        have := congrArg (· + p₂) h
        have hr : p₁ + p₂ + x₀ + p₂ = p₁ + x₀ := by
          ext i; simp only [Pi.add_apply]; generalize p₁ i = a; generalize p₂ i = b; generalize x₀ i = c; revert a b c; decide
        rw [vec_add_self, hr] at this; exact this.symm
      have := congrArg (· + x₀) h0; simpa [add_assoc, vec_add_self] using this.symm
    have hx3 : x₀ ≠ p₃ := by
      intro h; apply h12; simp only [p₃] at h
      have h0 : p₁ + p₂ = 0 := by
        have := congrArg (· + x₀) h
        simpa [add_assoc, vec_add_self] using this.symm
      have := congrArg (· + p₂) h0; simpa [add_assoc, vec_add_self] using this
    have hsupp_eq : supp = {x₀, p₁, p₂, p₃} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton, hsupp_card] <;> simp [hx1, hx2, hx3, h12, h13, h23]
    have hg_from_B : ∀ z : Vec 6, g z = B z + (if z = p₁ ∨ z = p₂ ∨ z = p₃ then 1 else 0) := fun z => by
      simp only [B, g', hsupp_eq, Finset.mem_insert, Finset.mem_singleton]
      by_cases hzx : z = x₀
      · subst hzx; simp [hx1, hx2, hx3, add_assoc, zmod2_add_self]
      · by_cases hz1 : z = p₁ ∨ z = p₂ ∨ z = p₃
        · simp [hzx, hz1, add_assoc, zmod2_add_self]
        · simp [hzx, hz1]
    -- Split by `P 0 = 0` (`|W g 0| = 2` ⟹ constant 2-flat 3-flip bent!) vs `P 0 = 1` (`|W g 0| = 6` ⟹ real L¹ ≤ 444!)
    rcases zmod2_cases (P 0) with hP0 | hP0
    · -- `P 0 = 0`: `W B 0 = -8 * s₀`, `∑_{supp} W P (z + x₀) = 64 ⟹ W P (pᵢ + x₀) = +32` for `i = 1,2,3`!
      -- Hence `sgn (B z) = -s₀` on ALL 4 points of `supp = {x₀, p₁, p₂, p₃}`!
      have hWg'0 : W g' 0 = 0 := by
        rcases hP_dich 0 with ⟨_, h0 | h16⟩ | ⟨h1, _⟩
        · exact h0
        · exact absurd h16 h0_not_S16
        · rw [hP0] at h1; exact absurd h1 (by decide)
      have hWB0_val : W B 0 = -8 * s₀ := by
        rw [hWB_eq 0, hWg'0, if_pos hP0]; simp only [c, zero_dotProduct, sgn_zero, mul_one]; ring
      have hsum_WP : W P (p₁ + x₀) + W P (p₂ + x₀) + W P (p₃ + x₀) = 96 := by
        have htot : ∑ z ∈ supp, W P (z + x₀) = 64 := by
          have h1 : ∑ z : Vec 6, W P (z + x₀) = 64 := by
            change ∑ z : Vec 6, W P ((Equiv.addRight x₀) z) = 64
            rw [Equiv.sum_comp (Equiv.addRight x₀) (W P), sum_W P, hP0, sgn_zero]; norm_num
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Vec 6 => W P (z + x₀) ≠ 0)] at h1
          have h0 : ∑ z ∈ Finset.univ.filter (fun z : Vec 6 => ¬W P (z + x₀) ≠ 0), W P (z + x₀) = 0 :=
            Finset.sum_eq_zero fun z hz => not_not.mp (Finset.mem_filter.mp hz).2
          rw [h0, add_zero] at h1; exact h1
        rw [hsupp_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton,
          vec_add_self, hWP0_eq, hm4] at htot
        · omega
        all_goals simp [hx1, hx2, hx3, h12, h13, h23]
      have hWP32 : W P (p₁ + x₀) = 32 ∧ W P (p₂ + x₀) = 32 ∧ W P (p₃ + x₀) = 32 := by
        have hle : ∀ y : Vec 6, W P y ≤ 32 := fun y => by
          rcases hWP_val y with h0 | h32
          · omega
          · have : |W P y| = 32 := by simpa using h32
            exact (abs_le.mp (le_of_eq this)).2
        have h1 := hle (p₁ + x₀); have h2 := hle (p₂ + x₀); have h3 := hle (p₃ + x₀)
        omega
      have hsB_const : ∀ z ∈ supp, sgn (B z) = -s₀ := fun z hz => by
        rw [hsupp_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h | h | h
        · subst z; simp only [B, if_pos hx₀_supp, sgn_add, sgn_one, s₀]; ring
        · subst z
          have hl := hsupp_lock p₁ (Finset.mem_erase.mpr ⟨hx1.symm, hp₁⟩)
          rw [hWP32.1] at hl
          have hg'p : sgn (g' p₁) = s₀ := by
            have hsq := sgn_mul_self (g' x₀); simp only [s₀] at hl ⊢
            have h32 : 32 * sgn (g' p₁) = 32 * sgn (g' x₀) := by linear_combination sgn (g' x₀) * hl - 32 * sgn (g' p₁) * hsq
            omega
          simp only [B, if_pos hp₁, sgn_add, sgn_one, hg'p]; ring
        · subst z
          have hl := hsupp_lock p₂ (Finset.mem_erase.mpr ⟨hx2.symm, hp₂⟩)
          rw [hWP32.2.1] at hl
          have hg'p : sgn (g' p₂) = s₀ := by
            have hsq := sgn_mul_self (g' x₀); simp only [s₀] at hl ⊢
            have h32 : 32 * sgn (g' p₂) = 32 * sgn (g' x₀) := by linear_combination sgn (g' x₀) * hl - 32 * sgn (g' p₂) * hsq
            omega
          simp only [B, if_pos hp₂, sgn_add, sgn_one, hg'p]; ring
        · subst z
          have hl := hsupp_lock p₃ (Finset.mem_erase.mpr ⟨hx3.symm, hp₃⟩)
          rw [hWP32.2.2] at hl
          have hg'p : sgn (g' p₃) = s₀ := by
            have hsq := sgn_mul_self (g' x₀); simp only [s₀] at hl ⊢
            have h32 : 32 * sgn (g' p₃) = 32 * sgn (g' x₀) := by linear_combination sgn (g' x₀) * hl - 32 * sgn (g' p₃) * hsq
            omega
          simp only [B, if_pos hp₃, sgn_add, sgn_one, hg'p]; ring
      -- Normalize sign: let `c_neg := if s₀ = -1 then 0 else 1` so `B₁ := B + c_neg` has `W B₁ 0 = 8` and `B₁ = 0` on `supp`!
      rcases zmod2_cases (g' x₀) with hgx0 | hgx0
      · -- `g' x₀ = 0 ⟹ s₀ = 1 ⟹ W B 0 = -8, sgn B = -1 (B = 1)` on `supp`: negate `B` and `w`!
        have hs01 : s₀ = 1 := by simp [s₀, hgx0, sgn_zero]
        let B₁ : Vec 6 → ZMod 2 := fun z => B z + 1
        let w₁ : Vec 6 → ℝ := fun z => -w z
        have hsq : ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w₁ z) ^ 2) = ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w z) ^ 2) :=
          Finset.sum_congr rfl fun z _ => by simp [w₁]
        rw [← hsq]
        have hB₁_0 : ∀ z ∈ supp, B₁ z = 0 := fun z hz => by
          have hs := hsB_const z hz; rw [hs01] at hs
          rcases zmod2_cases (B z) with h0 | h1
          · rw [h0, sgn_zero] at hs; omega
          · simp [B₁, h1]; decide
        apply e9_triple_flip_flat_even_lattice B₁
          (fun ω => by simp [B₁, W_add_const, sgn_one, abs_neg]; exact hB_bent ω)
          (by simp [B₁, W_add_const, sgn_one, hWB0_val, hs01])
          x₀ p₁ p₂ p₃ hflat h12 h13 h23 hx1 hx2 hx3
          (hB₁_0 x₀ hx₀_supp) (hB₁_0 p₁ hp₁) (hB₁_0 p₂ hp₂) (hB₁_0 p₃ hp₃)
          w₁ (inPolytope_neg hwP) (isEvenInt_neg heven)
        intro z
        have h1 : B₁ z + (if z = p₁ ∨ z = p₂ ∨ z = p₃ then 1 else 0) = g z + 1 := by
          rw [hg_from_B z]; simp only [B₁]; ring
        dsimp only; rw [h1]; exact hasSign_neg hwS z
      · -- `g' x₀ = 1 ⟹ s₀ = -1 ⟹ W B 0 = 8, sgn B = 1 (B = 0)` on `supp`: apply directly!
        have hs0m : s₀ = -1 := by simp [s₀, hgx0, sgn_one]
        have hB_0 : ∀ z ∈ supp, B z = 0 := fun z hz => by
          have hs := hsB_const z hz; rw [hs0m] at hs
          rcases zmod2_cases (B z) with h0 | h1
          · exact h0
          · rw [h1, sgn_one] at hs; omega
        apply e9_triple_flip_flat_even_lattice B hB_bent (by rw [hWB0_val, hs0m]; norm_num)
          x₀ p₁ p₂ p₃ hflat h12 h13 h23 hx1 hx2 hx3
          (hB_0 x₀ hx₀_supp) (hB_0 p₁ hp₁) (hB_0 p₂ hp₂) (hB_0 p₃ hp₃)
          w hwP heven
        intro z; dsimp only; rw [← hg_from_B z]; exact hwS z
    · -- `P 0 = 1`: `|W g 0| = 6`, `W g' 0 = 8 * s₀`, `W B 0 = 8 * s₀`, 2 points of `supp \ {x₀}` have `W P = -32`, 1 has `+32`!
      -- Apply `r1m4_w6_exists_minus10_pair` + explicit 4-frequency coset dual (`∑ |w| ≤ 444`)!
      have hWg'0 : W g' 0 = 8 * s₀ := by
        rcases hP_dich 0 with ⟨h0, _⟩ | ⟨_, h8p | h8m⟩
        · rw [hP0] at h0; exact absurd h0 (by decide)
        · simpa [c, zero_dotProduct, sgn_zero] using h8p
        · exfalso
          have hg0 := hWg_eq 0; rw [h8m] at hg0
          rcases eq_or_eq_neg_of_abs_eq (hc_abs 0) with h | h <;> rw [h] at hg0
          · rcases hW0 with h2 | h6
            · rcases eq_or_eq_neg_of_abs_eq h2 with e | e <;> rw [e] at hg0 <;> omega
            · rcases eq_or_eq_neg_of_abs_eq h6 with e | e <;> rw [e] at hg0 <;> omega
          · rcases hW0 with h2 | h6
            · rcases eq_or_eq_neg_of_abs_eq h2 with e | e <;> rw [e] at hg0 <;> omega
            · rcases eq_or_eq_neg_of_abs_eq h6 with e | e <;> rw [e] at hg0 <;> omega
      have hWB0_val : W B 0 = 8 * s₀ := by rw [hWB_eq 0, hWg'0, if_neg (by rw [hP0]; decide)]; omega
      have hWg0_val : W g 0 = 6 * s₀ := by
        rw [hWg_eq 0, hWg'0]; simp only [c, zero_dotProduct, sgn_zero, mul_one]; ring
      -- Sum of `W P` over `{p₁, p₂, p₃}` equals `-32` (since `∑_{supp} W P = -64` and `W P 0 = -32`)!
      have hsum_WP : W P (p₁ + x₀) + W P (p₂ + x₀) + W P (p₃ + x₀) = -32 := by
        have htot : ∑ z ∈ supp, W P (z + x₀) = -64 := by
          have h1 : ∑ z : Vec 6, W P (z + x₀) = -64 := by
            change ∑ z : Vec 6, W P ((Equiv.addRight x₀) z) = -64
            rw [Equiv.sum_comp (Equiv.addRight x₀) (W P), sum_W P, hP0, sgn_one]; norm_num
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Vec 6 => W P (z + x₀) ≠ 0)] at h1
          have h0 : ∑ z ∈ Finset.univ.filter (fun z : Vec 6 => ¬W P (z + x₀) ≠ 0), W P (z + x₀) = 0 :=
            Finset.sum_eq_zero fun z hz => not_not.mp (Finset.mem_filter.mp hz).2
          rw [h0, add_zero] at h1; exact h1
        rw [hsupp_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton,
          vec_add_self, hWP0_eq, hm4] at htot
        · omega
        all_goals simp [hx1, hx2, hx3, h12, h13, h23]
      have hWP_pm : ∀ z ∈ supp.erase x₀, W P (z + x₀) = 32 ∨ W P (z + x₀) = -32 := fun z hz => by
        have hne : W P (z + x₀) ≠ 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2
        rcases hWP_val (z + x₀) with h0 | h32
        · exact absurd h0 hne
        · exact eq_or_eq_neg_of_abs_eq (by simpa using h32)
      -- Reorder `(p₁, p₂, p₃)` into `(q₁, q₂, q₃)` with `W P (q₁+x₀) = W P (q₂+x₀) = -32, W P (q₃+x₀) = +32`!
      obtain ⟨q₁, q₂, q₃, hqf, hq12, hq13, hq23, hqx1, hqx2, hqx3, hq1m, hq2m, hq3p, hqset⟩ :
          ∃ q₁ q₂ q₃ : Vec 6, q₁ + q₂ + q₃ = x₀ ∧ q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ ∧
            x₀ ≠ q₁ ∧ x₀ ≠ q₂ ∧ x₀ ≠ q₃ ∧
            W P (q₁ + x₀) = -32 ∧ W P (q₂ + x₀) = -32 ∧ W P (q₃ + x₀) = 32 ∧
            ({q₁, q₂, q₃} : Finset (Vec 6)) = {p₁, p₂, p₃} := by
        rcases hWP_pm p₁ (Finset.mem_erase.mpr ⟨hx1.symm, hp₁⟩) with h1 | h1 <;>
        rcases hWP_pm p₂ (Finset.mem_erase.mpr ⟨hx2.symm, hp₂⟩) with h2 | h2 <;>
        rcases hWP_pm p₃ (Finset.mem_erase.mpr ⟨hx3.symm, hp₃⟩) with h3 | h3
        · omega
        · omega
        · omega
        · exact ⟨p₂, p₃, p₁, by rw [← hflat]; abel, h23, h12.symm, h13.symm, hx2, hx3, hx1, h2, h3, h1,
            by ext z; simp [or_comm, or_left_comm]⟩
        · omega
        · exact ⟨p₁, p₃, p₂, by rw [← hflat]; abel, h13, h12, h23.symm, hx1, hx3, hx2, h1, h3, h2,
            by ext z; simp [or_comm]⟩
        · exact ⟨p₁, p₂, p₃, hflat, h12, h13, h23, hx1, hx2, hx3, h1, h2, h3, rfl⟩
        · omega
      -- Determine `sgn (B z)` on `{x₀, q₁, q₂, q₃}`: `sgn(B q₁) = sgn(B q₂) = s₀`, `sgn(B q₃) = sgn(B x₀) = -s₀`!
      have hq_mem : q₁ ∈ supp ∧ q₂ ∈ supp ∧ q₃ ∈ supp := by
        have hmem : ∀ z ∈ ({q₁, q₂, q₃} : Finset (Vec 6)), z ∈ supp := fun z hz => by
          rw [hqset] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        exact ⟨hmem q₁ (by simp), hmem q₂ (by simp), hmem q₃ (by simp)⟩
      have hsBq1 : sgn (B q₁) = s₀ := by
        have hl := hsupp_lock q₁ (Finset.mem_erase.mpr ⟨hqx1.symm, hq_mem.1⟩)
        rw [hq1m] at hl
        have hg'q : sgn (g' q₁) = -s₀ := by
          have hsq := sgn_mul_self (g' x₀); simp only [s₀] at hl ⊢
          have h32 : 32 * sgn (g' q₁) = -32 * sgn (g' x₀) := by linear_combination -sgn (g' x₀) * hl - 32 * sgn (g' q₁) * hsq
          omega
        simp only [B, if_pos hq_mem.1, sgn_add, sgn_one, hg'q]; ring
      have hsBq2 : sgn (B q₂) = s₀ := by
        have hl := hsupp_lock q₂ (Finset.mem_erase.mpr ⟨hqx2.symm, hq_mem.2.1⟩)
        rw [hq2m] at hl
        have hg'q : sgn (g' q₂) = -s₀ := by
          have hsq := sgn_mul_self (g' x₀); simp only [s₀] at hl ⊢
          have h32 : 32 * sgn (g' q₂) = -32 * sgn (g' x₀) := by linear_combination -sgn (g' x₀) * hl - 32 * sgn (g' q₂) * hsq
          omega
        simp only [B, if_pos hq_mem.2.1, sgn_add, sgn_one, hg'q]; ring
      have hsBq3 : sgn (B q₃) = -s₀ := by
        have hl := hsupp_lock q₃ (Finset.mem_erase.mpr ⟨hqx3.symm, hq_mem.2.2⟩)
        rw [hq3p] at hl
        have hg'q : sgn (g' q₃) = s₀ := by
          have hsq := sgn_mul_self (g' x₀); simp only [s₀] at hl ⊢
          have h32 : 32 * sgn (g' q₃) = 32 * sgn (g' x₀) := by linear_combination sgn (g' x₀) * hl - 32 * sgn (g' q₃) * hsq
          omega
        simp only [B, if_pos hq_mem.2.2, sgn_add, sgn_one, hg'q]; ring
      have hsBx0 : sgn (B x₀) = -s₀ := by simp only [B, if_pos hx₀_supp, sgn_add, sgn_one, s₀]; ring
      -- Normalize `B₁ := B + g' x₀` so `W B₁ 0 = 8`, `B₁ q₁ = B₁ q₂ = 0`, `B₁ q₃ = B₁ x₀ = 1`!
      let B₁ : Vec 6 → ZMod 2 := fun z => B z + g' x₀
      have hB₁_bent : IsBent (m := 3) B₁ := fun ω => by
        simp [B₁, W_add_const, abs_mul, abs_sgn]; exact hB_bent ω
      have hB₁_W : ∀ ω : Vec 6, W B₁ ω = s₀ * W B ω := fun ω => by simp [B₁, W_add_const, s₀]
      have hB₁_0 : W B₁ 0 = 8 := by
        rw [hB₁_W, hWB0_val]; have hsq := sgn_mul_self (g' x₀); simp only [s₀]; linear_combination 8 * hsq
      have hB₁_sgn : ∀ z : Vec 6, sgn (B₁ z) = s₀ * sgn (B z) := fun z => by simp [B₁, sgn_add, s₀]; ring
      have hB₁_q1 : B₁ q₁ = 0 := by
        have h := hB₁_sgn q₁; rw [hsBq1] at h; have hsq := sgn_mul_self (g' x₀); simp only [s₀] at h
        rcases zmod2_cases (B₁ q₁) with e | e; exact e; rw [e, sgn_one] at h; linarith
      have hB₁_q2 : B₁ q₂ = 0 := by
        have h := hB₁_sgn q₂; rw [hsBq2] at h; have hsq := sgn_mul_self (g' x₀); simp only [s₀] at h
        rcases zmod2_cases (B₁ q₂) with e | e; exact e; rw [e, sgn_one] at h; linarith
      have hB₁_q3 : B₁ q₃ = 1 := by
        have h := hB₁_sgn q₃; rw [hsBq3] at h; have hsq := sgn_mul_self (g' x₀); simp only [s₀] at h
        rcases zmod2_cases (B₁ q₃) with e | e; rw [e, sgn_zero] at h; linarith; exact e
      have hB₁_x0 : B₁ x₀ = 1 := by
        have h := hB₁_sgn x₀; rw [hsBx0] at h; have hsq := sgn_mul_self (g' x₀); simp only [s₀] at h
        rcases zmod2_cases (B₁ x₀) with e | e; rw [e, sgn_zero] at h; linarith; exact e
      -- Apply `r1m4_w6_exists_minus10_pair` to `B₁`!
      rcases r1m4_w6_exists_minus10_pair B₁ hB₁_bent hB₁_0 x₀ q₁ q₂ q₃ hqf hq12 hq13 hq23 hqx1 hqx2 hqx3
        hB₁_q1 hB₁_q2 hB₁_q3 hB₁_x0 with ⟨u₁, hu₁, u₂, hu₂, hu12, hu3_neg⟩
      -- Compute `W g u` at `0, u₁, u₂, u₁ + u₂` via `g = B ⊕ 1_{q₁, q₂, q₃}`!
      have hg_W_from_B : ∀ u : Vec 6,
          c u * W g u = sgn (dotProduct u x₀) * W B₁ u -
            2 * (sgn (dotProduct u (q₁ + x₀)) + sgn (dotProduct u (q₂ + x₀)) - sgn (dotProduct u (q₃ + x₀))) := by
        intro u
        have hdiff : ∀ z : Vec 6, sgn (g z) - sgn (B z) =
            (if z = q₁ then -2 * s₀ else 0) + (if z = q₂ then -2 * s₀ else 0) + (if z = q₃ then 2 * s₀ else 0) := fun z => by
          have hgz : g z = B z + (if z = q₁ ∨ z = q₂ ∨ z = q₃ then 1 else 0) := by
            rw [hg_from_B z]
            have hiff : (z = p₁ ∨ z = p₂ ∨ z = p₃) ↔ (z = q₁ ∨ z = q₂ ∨ z = q₃) := by
              have := Finset.ext_iff.mp hqset z; simpa [Finset.mem_insert, Finset.mem_singleton] using this.symm
            simp [hiff]
          rw [hgz]
          by_cases h1 : z = q₁
          · subst h1; simp [hq12, hq13, sgn_add, sgn_one, hsBq1]; ring
          · by_cases h2 : z = q₂
            · subst h2; simp [h1, hq23, sgn_add, sgn_one, hsBq2]; ring
            · by_cases h3 : z = q₃
              · subst h3; simp [h1, h2, sgn_add, sgn_one, hsBq3]; ring
              · simp [h1, h2, h3]
        have hWgB : W g u - W B u =
            -2 * s₀ * sgn (dotProduct u q₁) - 2 * s₀ * sgn (dotProduct u q₂) + 2 * s₀ * sgn (dotProduct u q₃) := by
          simp only [W, walsh, ← Finset.sum_sub_distrib]
          have hpt : ∀ z : Vec 6, (sgn (g z) * sgn (dotProduct u z) - sgn (B z) * sgn (dotProduct u z)) =
              ((if z = q₁ then -2 * s₀ * sgn (dotProduct u q₁) else 0) +
               (if z = q₂ then -2 * s₀ * sgn (dotProduct u q₂) else 0) +
               (if z = q₃ then 2 * s₀ * sgn (dotProduct u q₃) else 0)) := fun z => by
            have hd := hdiff z
            have : sgn (g z) * sgn (dotProduct u z) - sgn (B z) * sgn (dotProduct u z) =
                (sgn (g z) - sgn (B z)) * sgn (dotProduct u z) := by ring
            rw [this, hd]
            by_cases h1 : z = q₁
            · subst z; simp [hq12, hq13]
            · by_cases h2 : z = q₂
              · subst z; simp [h1, hq23]
              · by_cases h3 : z = q₃
                · subst z; simp [h1, h2]
                · simp [h1, h2, h3]
          simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        have hsq := sgn_mul_self (g' x₀)
        have hmul : c u * W g u = c u * W B u + c u * (W g u - W B u) := by ring
        rw [hmul, hWgB]; simp only [c]
        have hWB1 : s₀ * sgn (dotProduct u x₀) * W B u = sgn (dotProduct u x₀) * W B₁ u := by
          rw [hB₁_W]; ring
        rw [hWB1]
        have hd1 : sgn (dotProduct u x₀) * sgn (dotProduct u q₁) = sgn (dotProduct u (q₁ + x₀)) := by
          rw [dotProduct_add, sgn_add]; ring
        have hd2 : sgn (dotProduct u x₀) * sgn (dotProduct u q₂) = sgn (dotProduct u (q₂ + x₀)) := by
          rw [dotProduct_add, sgn_add]; ring
        have hd3 : sgn (dotProduct u x₀) * sgn (dotProduct u q₃) = sgn (dotProduct u (q₃ + x₀)) := by
          rw [dotProduct_add, sgn_add]; ring
        simp only [s₀] at hsq ⊢
        linear_combination (-2 * sgn (dotProduct u x₀) * sgn (dotProduct u q₁) -
          2 * sgn (dotProduct u x₀) * sgn (dotProduct u q₂) +
          2 * sgn (dotProduct u x₀) * sgn (dotProduct u q₃)) * hsq - 2 * hd1 - 2 * hd2 + 2 * hd3
      have hu1_mem := (Finset.mem_filter.mp hu₁).2
      have hu2_mem := (Finset.mem_filter.mp hu₂).2
      have hq3_rel : q₃ + x₀ = (q₁ + x₀) + (q₂ + x₀) := by
        ext i; simp only [← hqf, Pi.add_apply]
        generalize q₁ i = a; generalize q₂ i = b; generalize q₃ i = c; revert a b c; decide
      have hWgu1 : c u₁ * W g u₁ = 14 := by
        have hd3 : dotProduct u₁ (q₃ + x₀) = 0 := by
          rw [hq3_rel, dotProduct_add, hu1_mem.1, hu1_mem.2.1]; decide
        rw [hg_W_from_B u₁, hu1_mem.2.2, hu1_mem.1, hu1_mem.2.1, hd3]; decide
      have hWgu2 : c u₂ * W g u₂ = 14 := by
        have hd3 : dotProduct u₂ (q₃ + x₀) = 0 := by
          rw [hq3_rel, dotProduct_add, hu2_mem.1, hu2_mem.2.1]; decide
        rw [hg_W_from_B u₂, hu2_mem.2.2, hu2_mem.1, hu2_mem.2.1, hd3]; decide
      have hWgu3 : c (u₁ + u₂) * W g (u₁ + u₂) = -10 := by
        have hd1 : dotProduct (u₁ + u₂) (q₁ + x₀) = 0 := by rw [add_dotProduct, hu1_mem.1, hu2_mem.1]; decide
        have hd2 : dotProduct (u₁ + u₂) (q₂ + x₀) = 0 := by rw [add_dotProduct, hu1_mem.2.1, hu2_mem.2.1]; decide
        have hd3 : dotProduct (u₁ + u₂) (q₃ + x₀) = 0 := by rw [hq3_rel, dotProduct_add, hd1, hd2]; decide
        rw [hg_W_from_B (u₁ + u₂), hu3_neg, hd1, hd2, hd3]; decide
      -- Define the 4-frequency coset dual `H z := (1/2) * s₀ * (1 + sgnR(u₁·(z+x₀)) + sgnR(u₂·(z+x₀)) - sgnR((u₁+u₂)·(z+x₀)))`!
      let H : Vec 6 → ℝ := fun z =>
        (1 / 2 : ℝ) * (s₀ : ℝ) *
          (1 + sgnR (dotProduct u₁ (z + x₀)) + sgnR (dotProduct u₂ (z + x₀)) -
            sgnR (dotProduct (u₁ + u₂) (z + x₀)))
      have hH_bd : ∀ z : Vec 6, |H z| ≤ 1 := fun z => by
        simp only [H, add_dotProduct, sgnR_add]
        have hs0 : |(s₀ : ℝ)| = 1 := by exact_mod_cast (abs_sgn (g' x₀))
        rcases zmod2_cases (dotProduct u₁ (z + x₀)) with a | a <;>
        rcases zmod2_cases (dotProduct u₂ (z + x₀)) with b' | b' <;>
        (rw [a, b']; simp only [sgnR_zero, sgnR_one, abs_mul, hs0, mul_one]; norm_num)
      -- `0, u₁, u₂, u₁ + u₂` are pairwise distinct!
      have hu1_ne0 : u₁ ≠ 0 := fun h => by rw [h, zero_dotProduct] at hu1_mem; exact (by decide : (0 : ZMod 2) ≠ 1) hu1_mem.1
      have hu2_ne0 : u₂ ≠ 0 := fun h => by rw [h, zero_dotProduct] at hu2_mem; exact (by decide : (0 : ZMod 2) ≠ 1) hu2_mem.1
      have hu3_ne0 : u₁ + u₂ ≠ 0 := fun h => hu12 (by have := congrArg (· + u₂) h; simpa [add_assoc, vec_add_self] using this)
      have hu1_ne3 : u₁ ≠ u₁ + u₂ := fun h => hu2_ne0 (by have := congrArg (u₁ + ·) h; simpa [← add_assoc, vec_add_self] using this.symm)
      have hu2_ne3 : u₂ ≠ u₁ + u₂ := fun h => hu1_ne0 (by have := congrArg (· + u₂) h; simpa [add_assoc, vec_add_self] using this.symm)
      have hwalsh_H : ∀ ω : Vec 6, walshR H ω =
          (if ω = 0 then 32 * (c 0 : ℝ) else 0) +
          (if ω = u₁ then 32 * (c u₁ : ℝ) else 0) +
          (if ω = u₂ then 32 * (c u₂ : ℝ) else 0) -
          (if ω = u₁ + u₂ then 32 * (c (u₁ + u₂) : ℝ) else 0) := by
        intro ω
        have hchar : ∀ (u : Vec 6), walshR (fun z : Vec 6 => sgnR (dotProduct u (z + x₀))) ω =
            if ω = u then 64 * sgnR (dotProduct u x₀) else 0 := fun u => by
          simp only [walshR]
          have hpt : ∀ z : Vec 6, sgnR (dotProduct u (z + x₀)) * sgnR (dotProduct ω z) =
              sgnR (dotProduct u x₀) * sgnR (dotProduct (ω + u) z) := fun z => by
            rw [dotProduct_add, add_dotProduct, dotProduct_comm_vec u z, sgnR_add, sgnR_add]; ring
          simp_rw [hpt, ← Finset.mul_sum, sum_sgnR_dotProduct_right]
          have hiff : ω + u = 0 ↔ ω = u := ⟨fun h => by have := congrArg (· + u) h; simpa [add_assoc, vec_add_self] using this,
            fun h => by rw [h, vec_add_self]⟩
          by_cases hwu : ω = u
          · rw [if_pos (hiff.mpr hwu), if_pos hwu]; norm_num; ring
          · rw [if_neg (mt hiff.mp hwu), if_neg hwu]; norm_num
        have hH_rew : H = fun z => ((1 / 2 : ℝ) * (s₀ : ℝ)) *
            (((1 : ℝ) + sgnR (dotProduct u₁ (z + x₀)) + sgnR (dotProduct u₂ (z + x₀))) -
              sgnR (dotProduct (u₁ + u₂) (z + x₀))) := funext fun z => by simp [H]
        rw [hH_rew, walshR_smul, walshR_sub, walshR_add, walshR_add, walshR_const,
          hchar u₁, hchar u₂, hchar (u₁ + u₂)]
        simp only [c, Int.cast_mul, sgnR, zero_dotProduct, sgn_zero]
        split_ifs <;> norm_num <;> ring
      have hbd := bounded_dual_l1_bound g H w 8 72 (by norm_num) (by norm_num) hH_bd hwP.1 hwP.2.1
        (fun ω hω => by have := hwP.2.2 ω hω; norm_num at this; exact this)
      have hsum_inner : ∑ ω : Vec 6, walshR H ω * (W g ω : ℝ) = 1408 := by
        simp only [hwalsh_H, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have h0R : (c 0 : ℝ) * (W g 0 : ℝ) = 6 := by
          have : c 0 * W g 0 = 6 := by
            rw [hWg0_val]; simp only [c, zero_dotProduct, sgn_zero, mul_one]
            have hsq := sgn_mul_self (g' x₀); simp only [s₀]; linear_combination 6 * hsq
          exact_mod_cast this
        have h1R : (c u₁ : ℝ) * (W g u₁ : ℝ) = 14 := by exact_mod_cast hWgu1
        have h2R : (c u₂ : ℝ) * (W g u₂ : ℝ) = 14 := by exact_mod_cast hWgu2
        have h3R : (c (u₁ + u₂) : ℝ) * (W g (u₁ + u₂) : ℝ) = -10 := by exact_mod_cast hWgu3
        linarith
      have hsum_abs : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), |walshR H ω| = 96 := by
        have hpt : ∀ ω ∈ Finset.univ.erase (0 : Vec 6), |walshR H ω| =
            (if ω = u₁ then (32 : ℝ) else 0) + (if ω = u₂ then 32 else 0) + (if ω = u₁ + u₂ then 32 else 0) := by
          intro ω hω
          have hω0 : ω ≠ 0 := Finset.ne_of_mem_erase hω
          rw [hwalsh_H ω, if_neg hω0, zero_add]
          by_cases h1 : ω = u₁
          · subst ω; simp only [↓reduceIte, if_neg hu12, if_neg hu1_ne3, add_zero, sub_zero, abs_mul]
            have : |(c u₁ : ℝ)| = 1 := by exact_mod_cast hc_abs u₁
            rw [this]; norm_num
          · by_cases h2 : ω = u₂
            · subst ω; simp only [if_neg h1, ↓reduceIte, if_neg hu2_ne3, zero_add, sub_zero, abs_mul]
              have : |(c u₂ : ℝ)| = 1 := by exact_mod_cast hc_abs u₂
              rw [this]; norm_num
            · by_cases h3 : ω = u₁ + u₂
              · subst ω; simp only [if_neg h1, if_neg h2, ↓reduceIte, zero_add, zero_sub, abs_neg, abs_mul]
                have : |(c (u₁ + u₂) : ℝ)| = 1 := by exact_mod_cast hc_abs (u₁ + u₂)
                rw [this]; norm_num
              · simp [h1, h2, h3]
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq',
          if_pos (Finset.mem_erase.mpr ⟨hu1_ne0, Finset.mem_univ _⟩),
          if_pos (Finset.mem_erase.mpr ⟨hu2_ne0, Finset.mem_univ _⟩),
          if_pos (Finset.mem_erase.mpr ⟨hu3_ne0, Finset.mem_univ _⟩)]
        norm_num
      have hl1_eq : ∑ z : Vec 6, sgnR (g z) * w z = ∑ z : Vec 6, |w z| :=
        Finset.sum_congr rfl fun z _ => (abs_eq_sgnR_mul_of_hasSign hwS z).symm
      rw [hl1_eq, hsum_inner, hsum_abs] at hbd; norm_num at hbd
      exact zero_mean_l2_from_l1_e9 w hwP.1 hwP.2.1 (by linarith)
  · -- =======================================================================
    -- SUBCASE `r = 2`: `m₁₆ = 6` — EXACT PARSEVAL ON `x₀ + V₂^⊥` + 2-CASE ONE-SIDED DUAL!
    -- =======================================================================
    have hm6 : S16.card = 6 := by norm_num at hWP0_pow; omega
    have hN_pos_18 : N_pos.card = 18 := by omega
    have hN_neg_22 : N_neg.card = 22 := by omega
    let supp : Finset (Vec 6) := Finset.univ.filter (fun z => W P (z + x₀) ≠ 0)
    have hsupp_card : supp.card = 16 := by
      have hbij : supp.card = (Finset.univ.filter (fun y : Vec 6 => W P y ≠ 0)).card := by
        refine Finset.card_bij (fun z _ => z + x₀) ?_ ?_ ?_
        · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
        · intro z₁ _ z₂ _ h; exact add_right_cancel h
        · intro y hy; exact ⟨y + x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [add_assoc, vec_add_self] using (Finset.mem_filter.mp hy).2⟩, by simp [add_assoc, vec_add_self]⟩
      rw [hbij, hWP_card]; norm_num
    have hx₀_supp : x₀ ∈ supp := by simp [supp, vec_add_self, hWP0_ne]
    -- Define `R16 z := ∑ u ∈ S16, c u * sgnR (u · z)` and `H0 z := sgnR (g z) - 2*s₀*δ_{x₀} + (1/16)*s₀*W P (z+x₀)`!
    let R16 : Vec 6 → ℝ := fun z => ∑ u ∈ S16, (c u : ℝ) * sgnR (dotProduct u z)
    let H0 : Vec 6 → ℝ := fun z =>
      sgnR (g z) - (if z = x₀ then 2 * (s₀ : ℝ) else 0) + (1 / 16 : ℝ) * (s₀ : ℝ) * (W P (z + x₀) : ℝ)
    have hwalsh_R16 : ∀ ω : Vec 6, walshR R16 ω = if ω ∈ S16 then 64 * (c ω : ℝ) else 0 := fun ω => by
      simp only [walshR, R16, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ u ∈ S16, (∑ z : Vec 6, (c u : ℝ) * sgnR (dotProduct u z) * sgnR (dotProduct ω z)) =
          if u = ω then 64 * (c ω : ℝ) else 0 := fun u _ => by
        have hpt : ∀ z : Vec 6, (c u : ℝ) * sgnR (dotProduct u z) * sgnR (dotProduct ω z) =
            (c u : ℝ) * sgnR (dotProduct (u + ω) z) := fun z => by rw [add_dotProduct, sgnR_add]; ring
        simp_rw [hpt, ← Finset.mul_sum, sum_sgnR_dotProduct_right]
        have hiff : u + ω = 0 ↔ u = ω := ⟨fun h => by have := congrArg (· + ω) h; simpa [add_assoc, vec_add_self] using this,
          fun h => by rw [h, vec_add_self]⟩
        by_cases h : u = ω
        · rw [if_pos (hiff.mpr h), if_pos h]; subst h; norm_num; ring
        · rw [if_neg (mt hiff.mp h), if_neg h]; simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    have hwalsh_H0 : ∀ ω : Vec 6,
        walshR H0 ω = (if ω ∈ S16 then 16 * (c ω : ℝ) else 0) + (if ω ∈ N_neg then -16 * (c ω : ℝ) else 0) := by
      intro ω
      have h1 : walshR (fun z : Vec 6 => if z = x₀ then 2 * (s₀ : ℝ) else 0) ω = 2 * (c ω : ℝ) := by
        simp only [walshR, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, c,
          Int.cast_mul, sgnR]; ring
      have h2 : walshR (fun z : Vec 6 => (1 / 16 : ℝ) * (s₀ : ℝ) * (W P (z + x₀) : ℝ)) ω =
          4 * (c ω : ℝ) * sgnR (P ω) := by
        have hrew : (fun z : Vec 6 => (1 / 16 : ℝ) * (s₀ : ℝ) * (W P (z + x₀) : ℝ)) =
            fun z => ((1 / 16 : ℝ) * (s₀ : ℝ)) * (W P (z + x₀) : ℝ) := funext fun z => by ring
        rw [hrew, walshR_smul, walshR_translate (fun z : Vec 6 => (W P z : ℝ)) x₀ ω]
        have hinv : walshR (fun z : Vec 6 => (W P z : ℝ)) ω = 64 * sgnR (P ω) := by
          have : (fun z : Vec 6 => (W P z : ℝ)) = walshR (fun t : Vec 6 => sgnR (P t)) :=
            funext fun z => (walshR_sgn P z).symm
          rw [this, walshR_walshR]; norm_num
        rw [hinv]; simp only [c, Int.cast_mul, sgnR]; ring
      rw [show H0 = fun z => (sgnR (g z) - (if z = x₀ then 2 * (s₀ : ℝ) else 0)) +
          (1 / 16 : ℝ) * (s₀ : ℝ) * (W P (z + x₀) : ℝ) from rfl,
        walshR_add, walshR_sub, walshR_sgn, h1, h2]
      have hWgR : (W g ω : ℝ) = (W g' ω : ℝ) - 2 * (c ω : ℝ) := by exact_mod_cast hWg_eq ω
      rw [hWgR]
      rcases hP_dich ω with ⟨h0, h0' | h16⟩ | ⟨h1, h8p | h8m⟩
      · have hc := hc_abs ω
        rw [h0, sgnR_zero, h0', Int.cast_zero, if_neg (by simp [S16, h0']),
          if_neg (by simp only [N_neg, Finset.mem_filter, Finset.mem_univ, true_and, h0']; rcases eq_or_eq_neg_of_abs_eq hc with h | h <;> rw [h] <;> omega)]
        ring
      · have hv := hS16_lock ω h16; have hc := hc_abs ω
        have hvR : (W g' ω : ℝ) = 16 * (c ω : ℝ) := by exact_mod_cast hv
        rw [h0, sgnR_zero, hvR, if_pos h16,
          if_neg (by simp only [N_neg, Finset.mem_filter, Finset.mem_univ, true_and, hv]; rcases eq_or_eq_neg_of_abs_eq hc with h | h <;> rw [h] <;> omega)]
        ring
      · have hc := hc_abs ω
        have hvR : (W g' ω : ℝ) = 8 * (c ω : ℝ) := by exact_mod_cast h8p
        rw [h1, sgnR_one, hvR, if_neg (by simp [S16, h8p, abs_mul, hc]),
          if_neg (by simp only [N_neg, Finset.mem_filter, Finset.mem_univ, true_and, h8p]; rcases eq_or_eq_neg_of_abs_eq hc with h | h <;> rw [h] <;> omega)]
        ring
      · have hc := hc_abs ω
        have hvR : (W g' ω : ℝ) = -8 * (c ω : ℝ) := by exact_mod_cast h8m
        rw [h1, sgnR_one, hvR, if_neg (by simp [S16, h8m, abs_mul, hc]), if_pos (by simp [N_neg, h8m])]
        ring
    -- Exact sums `∑ H0 * sgnR g = 76` and `∑ R16 * sgnR g = 84`!
    have hsum_H0g : ∑ z : Vec 6, H0 z * sgnR (g z) = 76 := by
      have hpl := sum_walshR_mul H0 (fun z => sgnR (g z))
      simp_rw [walshR_sgn, hwalsh_H0] at hpl
      have hL : ∑ ω : Vec 6, ((if ω ∈ S16 then 16 * (c ω : ℝ) else 0) +
          (if ω ∈ N_neg then -16 * (c ω : ℝ) else 0)) * (W g ω : ℝ) = 4864 := by
        simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite,
          Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hS : ∑ ω ∈ S16, 16 * (c ω : ℝ) * (W g ω : ℝ) = 1344 := by
          have hpt : ∀ ω ∈ S16, 16 * (c ω : ℝ) * (W g ω : ℝ) = 224 := fun ω hω => by
            have h1 : (W g ω : ℝ) = 14 * (c ω : ℝ) := by
              have : W g ω = 14 * c ω := by rw [hWg_eq, hS16_lock ω hω]; ring
              exact_mod_cast this
            rw [h1]; have hsq : (c ω : ℝ) * (c ω : ℝ) = 1 := by exact_mod_cast hc_sq ω
            linear_combination 224 * hsq
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, hm6, nsmul_eq_mul]; norm_num
        have hN : ∑ ω ∈ N_neg, -16 * (c ω : ℝ) * (W g ω : ℝ) = 3520 := by
          have hpt : ∀ ω ∈ N_neg, -16 * (c ω : ℝ) * (W g ω : ℝ) = 160 := fun ω hω => by
            have h1 : (W g ω : ℝ) = -10 * (c ω : ℝ) := by
              have : W g ω = -10 * c ω := by rw [hWg_eq, (Finset.mem_filter.mp hω).2]; ring
              exact_mod_cast this
            rw [h1]; have hsq : (c ω : ℝ) * (c ω : ℝ) = 1 := by exact_mod_cast hc_sq ω
            linear_combination 160 * hsq
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, hN_neg_22, nsmul_eq_mul]; norm_num
        rw [hS, hN]; norm_num
      rw [hL] at hpl; norm_num at hpl; linarith
    have hsum_R16g : ∑ z : Vec 6, R16 z * sgnR (g z) = 84 := by
      have hpl := sum_walshR_mul R16 (fun z => sgnR (g z))
      simp_rw [walshR_sgn, hwalsh_R16, ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero,
        add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter] at hpl
      have hpt : ∀ ω ∈ S16, 64 * (c ω : ℝ) * (W g ω : ℝ) = 896 := fun ω hω => by
        have h1 : (W g ω : ℝ) = 14 * (c ω : ℝ) := by
          have : W g ω = 14 * c ω := by rw [hWg_eq, hS16_lock ω hω]; ring
          exact_mod_cast this
        rw [h1]; have hsq : (c ω : ℝ) * (c ω : ℝ) = 1 := by exact_mod_cast hc_sq ω
        linear_combination 896 * hsq
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, hm6, nsmul_eq_mul] at hpl; norm_num at hpl; linarith
    -- Values of `H0 z * sgnR (g z)` and `R16 z * sgnR (g z)`:
    have hR16_even : ∀ z : Vec 6, ∃ k : ℤ, (-3 ≤ k ∧ k ≤ 3) ∧ R16 z * sgnR (g z) = 2 * (k : ℝ) := by
      intro z
      let m := (S16.filter (fun u => (c u : ℤ) * sgn (dotProduct u z) * sgn (g z) = 1)).card
      have hm_le : m ≤ 6 := by calc m ≤ S16.card := Finset.card_filter_le _ _
        _ = 6 := hm6
      refine ⟨(m : ℤ) - 3, ⟨by omega, by omega⟩, ?_⟩
      simp only [R16, Finset.sum_mul]
      have hpt : ∀ u ∈ S16, (c u : ℝ) * sgnR (dotProduct u z) * sgnR (g z) =
          if (c u : ℤ) * sgn (dotProduct u z) * sgn (g z) = 1 then (1 : ℝ) else -1 := fun u _ => by
        have habs : |c u * sgn (dotProduct u z) * sgn (g z)| = 1 := by
          rw [abs_mul, abs_mul, hc_abs, abs_sgn, abs_sgn]; norm_num
        rcases eq_or_eq_neg_of_abs_eq habs with h1 | hm1
        · rw [if_pos h1]
          have hC : ((c u * sgn (dotProduct u z) * sgn (g z) : ℤ) : ℝ) = (1 : ℝ) := by exact_mod_cast h1
          simpa [sgnR] using hC
        · rw [if_neg (by omega)]
          have hC : ((c u * sgn (dotProduct u z) * sgn (g z) : ℤ) : ℝ) = (-1 : ℝ) := by exact_mod_cast hm1
          simpa [sgnR] using hC
      rw [Finset.sum_congr rfl hpt, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hcomp := Finset.card_filter_add_card_filter_not (s := S16)
        (p := fun u => c u * sgn (dotProduct u z) * sgn (g z) = 1)
      rw [hm6] at hcomp
      have hcompR : (m : ℝ) + ((S16.filter (fun u => ¬c u * sgn (dotProduct u z) * sgn (g z) = 1)).card : ℝ) = 6 := by
        exact_mod_cast hcomp
      push_cast; linarith
    have hR16_x0 : R16 x₀ * sgnR (g x₀) = -6 := by
      have hgx0 : sgn (g x₀) = -s₀ := by simp only [s₀, g', ↓reduceIte, sgn_add, sgn_one]; ring
      have hpt : ∀ u ∈ S16, (c u : ℝ) * sgnR (dotProduct u x₀) * sgnR (g x₀) = -1 := fun u _ => by
        have h1 : c u * sgn (dotProduct u x₀) * sgn (g x₀) = -1 := by
          rw [hgx0]; simp only [c]; have h1 := sgn_mul_self (g' x₀); have h2 := sgn_mul_self (dotProduct u x₀)
          simp only [s₀]; linear_combination -(sgn (dotProduct u x₀) ^ 2) * h1 - h2
        have hC : ((c u * sgn (dotProduct u x₀) * sgn (g x₀) : ℤ) : ℝ) = (-1 : ℝ) := by exact_mod_cast h1
        simpa [sgnR] using hC
      simp only [R16, Finset.sum_mul]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, hm6, nsmul_eq_mul]; norm_num
    have hH0_x0 : H0 x₀ * sgnR (g x₀) = 4 := by
      have hgx0 : sgnR (g x₀) = -(s₀ : ℝ) := by
        have : sgn (g x₀) = -s₀ := by simp only [s₀, g', ↓reduceIte, sgn_add, sgn_one]; ring
        have hC : ((sgn (g x₀) : ℤ) : ℝ) = ((-s₀ : ℤ) : ℝ) := by exact_mod_cast this
        simpa [sgnR] using hC
      have hW0 : (W P (x₀ + x₀) : ℝ) = -16 := by rw [vec_add_self, hWP0_eq, hm6]; norm_num
      simp only [H0, ↓reduceIte, hW0, hgx0]
      have hsq : (s₀ : ℝ) * (s₀ : ℝ) = 1 := by exact_mod_cast sgn_mul_self (g' x₀)
      linear_combination 4 * hsq
    -- Fact 1: Exact Parseval identity `∑_{z ∈ supp.erase x₀} (R16 z * sgnR (g z) - 2)² = 48`!
    have hparseval_supp : ∑ z ∈ supp.erase x₀, (R16 z * sgnR (g z) - 2) ^ 2 = 48 := by
      let radP : Finset (Vec 6) := Finset.univ.filter (fun v => ∀ y : Vec 6, W P y ≠ 0 → dotProduct y v = 0)
      have hrad_ind : ∀ y : Vec 6, (∑ v ∈ radP, sgnR (dotProduct y v)) = if W P y ≠ 0 then 4 else 0 := by
        let V₂p : Finset (Vec 6) := Finset.univ.filter (fun y => W P y ≠ 0)
        have hV₂p_card : V₂p.card = 16 := by simpa [V₂p] using hWP_card
        have hV₂p_walsh : ∀ v : Vec 6, walshR (fun y => if y ∈ V₂p then (1 : ℝ) else 0) v =
            if v ∈ radP then 16 else 0 := fun v => by
          have hrew : walshR (fun y => if y ∈ V₂p then (1 : ℝ) else 0) v = ∑ y ∈ V₂p, sgnR (dotProduct v y) := by
            simp only [walshR, ite_mul, one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [hrew]
          by_cases hv : v ∈ radP
          · rw [if_pos hv]
            have h1 : ∀ y ∈ V₂p, sgnR (dotProduct v y) = 1 := fun y hy => by
              rw [dotProduct_comm_vec, (Finset.mem_filter.mp hv).2 y (Finset.mem_filter.mp hy).2, sgnR_zero]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, hV₂p_card, nsmul_eq_mul]; norm_num
          · rw [if_neg hv]
            simp only [radP, Finset.mem_filter, Finset.mem_univ, true_and] at hv; push Not at hv
            rcases hv with ⟨y₀, hy₀, hdot1⟩
            have hdot_neg : sgnR (dotProduct v y₀) = -1 := by
              rw [dotProduct_comm_vec]; rcases zmod2_cases (dotProduct y₀ v) with h0 | h1
              · exact absurd h0 hdot1
              · rw [h1, sgnR_one]
            -- Bijection `y ↦ y + y₀` on `V₂p` negates the sum!
            have hneg : ∑ y ∈ V₂p, sgnR (dotProduct v y) = -(∑ y ∈ V₂p, sgnR (dotProduct v y)) := by
              have hbij : ∑ y ∈ V₂p, sgnR (dotProduct v y) = ∑ y ∈ V₂p, sgnR (dotProduct v (y + y₀)) := by
                refine Finset.sum_bij (fun y _ => y + y₀) ?_ ?_ ?_ (fun y _ => by simp only [add_assoc, vec_add_self, add_zero])
                · intro y hy; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (hWP_sub hWP0_ne).1 y y₀ (Finset.mem_filter.mp hy).2 hy₀⟩
                · intro a _ b' _ h; exact add_right_cancel h
                · intro y hy; exact ⟨y + y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (hWP_sub hWP0_ne).1 y y₀ (Finset.mem_filter.mp hy).2 hy₀⟩, by simp [add_assoc, vec_add_self]⟩
              conv_lhs => rw [hbij]
              simp_rw [dotProduct_add, sgnR_add, hdot_neg, mul_neg_one, Finset.sum_neg_distrib]
            linarith
        intro y
        have hinv := walshR_walshR (fun t => if t ∈ V₂p then (1 : ℝ) else 0) y
        change ∑ v : Vec 6, walshR (fun t => if t ∈ V₂p then (1 : ℝ) else 0) v * sgnR (dotProduct y v) = _ at hinv
        simp_rw [hV₂p_walsh, ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum] at hinv
        have h16 : (16 : ℝ) * ∑ v ∈ radP, sgnR (dotProduct y v) = if y ∈ V₂p then 64 else 0 := by
          norm_num at hinv; split_ifs at hinv ⊢ <;> linarith
        by_cases hy : W P y ≠ 0
        · rw [if_pos hy]; rw [if_pos (by simp [V₂p, hy])] at h16; linarith
        · rw [if_neg hy]; rw [if_neg (by simp [V₂p, hy])] at h16; linarith
      -- Compute `4 * ∑_{z ∈ supp} R16 z * sgnR (g' z) = ∑_{v ∈ radP} ∑_{u ∈ S16} (if u + v ∈ S16 then 16 else 0)`
      -- AND `4 * ∑_{z ∈ supp} (R16 z)² = ∑_{v ∈ radP} ∑_{u ∈ S16} (if u + v ∈ S16 then 64 else 0)`!
      have hsum_rel : ∑ z ∈ supp, (R16 z) ^ 2 = 4 * ∑ z ∈ supp, R16 z * sgnR (g' z) := by
        have hL : 4 * ∑ z ∈ supp, (R16 z) ^ 2 =
            ∑ v ∈ radP, ∑ u ∈ S16, if u + v ∈ S16 then (64 : ℝ) else 0 := by
          have h1 : 4 * ∑ z ∈ supp, (R16 z) ^ 2 =
              ∑ z : Vec 6, (∑ v ∈ radP, sgnR (dotProduct (z + x₀) v)) * (R16 z) ^ 2 := by
            simp_rw [hrad_ind, ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              ← Finset.mul_sum]; rfl
          rw [h1]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp_rw [sq, R16, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          have hinner : ∀ u₂ ∈ S16,
              (∑ z : Vec 6, sgnR (dotProduct (z + x₀) v) * ((c u₂ : ℝ) * sgnR (dotProduct u₂ z) *
                ((c u₁ : ℝ) * sgnR (dotProduct u₁ z)))) =
              if u₂ = u₁ + v then 64 else 0 := fun u₂ _ => by
            have hpt : ∀ z : Vec 6,
                sgnR (dotProduct (z + x₀) v) * ((c u₂ : ℝ) * sgnR (dotProduct u₂ z) *
                  ((c u₁ : ℝ) * sgnR (dotProduct u₁ z))) =
                ((c u₁ : ℝ) * (c u₂ : ℝ) * sgnR (dotProduct x₀ v)) *
                  sgnR (dotProduct (u₁ + u₂ + v) z) := fun z => by
              rw [add_dotProduct, add_dotProduct, add_dotProduct, dotProduct_comm_vec z v,
                sgnR_add, sgnR_add, sgnR_add]; ring
            simp_rw [hpt, ← Finset.mul_sum, sum_sgnR_dotProduct_right]
            have hiff : u₁ + u₂ + v = 0 ↔ u₂ = u₁ + v := by
              constructor
              · intro h; ext i; have hi := congrFun h i; simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
                generalize u₁ i = a at hi ⊢; generalize u₂ i = b at hi ⊢; generalize v i = c at hi ⊢
                revert a b c hi; decide
              · intro h; rw [h]; abel_nf; simp [two_smul, vec_add_self]
            by_cases h : u₂ = u₁ + v
            · rw [if_pos (hiff.mpr h), if_pos h]
              subst h
              have hcc : (c u₁ : ℝ) * (c (u₁ + v) : ℝ) * sgnR (dotProduct x₀ v) = 1 := by
                have hZ : c u₁ * c (u₁ + v) * sgn (dotProduct x₀ v) = 1 := by
                  simp only [c, add_dotProduct, sgn_add, dotProduct_comm_vec x₀ v]
                  have h1 := sgn_mul_self (g' x₀); have h2 := sgn_mul_self (dotProduct u₁ x₀)
                  have h3 := sgn_mul_self (dotProduct v x₀); simp only [s₀]
                  linear_combination (sgn (dotProduct u₁ x₀) ^ 2 * sgn (dotProduct v x₀) ^ 2) * h1 +
                    (sgn (dotProduct v x₀) ^ 2) * h2 + h3
                have hC : ((c u₁ * c (u₁ + v) * sgn (dotProduct x₀ v) : ℤ) : ℝ) = (1 : ℝ) := by exact_mod_cast hZ
                simpa [sgnR] using hC
              rw [hcc]; norm_num
            · rw [if_neg (mt hiff.mp h), if_neg h]; simp
          rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
        have hR : 4 * ∑ z ∈ supp, R16 z * sgnR (g' z) =
            ∑ v ∈ radP, ∑ u ∈ S16, if u + v ∈ S16 then (16 : ℝ) else 0 := by
          have h1 : 4 * ∑ z ∈ supp, R16 z * sgnR (g' z) =
              ∑ z : Vec 6, (∑ v ∈ radP, sgnR (dotProduct (z + x₀) v)) * (R16 z * sgnR (g' z)) := by
            simp_rw [hrad_ind, ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              ← Finset.mul_sum]; rfl
          rw [h1]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v hv => ?_
          simp_rw [R16, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u hu => ?_
          have hsum_z : ∑ z : Vec 6, sgnR (dotProduct (z + x₀) v) * ((c u : ℝ) * sgnR (dotProduct u z) * sgnR (g' z)) =
              (c (u + v) : ℝ) * (W g' (u + v) : ℝ) := by
            have hpt : ∀ z : Vec 6,
                sgnR (dotProduct (z + x₀) v) * ((c u : ℝ) * sgnR (dotProduct u z) * sgnR (g' z)) =
                (c (u + v) : ℝ) * (sgnR (g' z) * sgnR (dotProduct (u + v) z)) := fun z => by
              have hcv : (c u : ℝ) * sgnR (dotProduct x₀ v) = (c (u + v) : ℝ) := by
                have hZ : c u * sgn (dotProduct x₀ v) = c (u + v) := by
                  simp only [c, add_dotProduct, dotProduct_comm_vec x₀ v, sgn_add]; ring
                have hC : ((c u * sgn (dotProduct x₀ v) : ℤ) : ℝ) = (c (u + v) : ℝ) := by exact_mod_cast hZ
                simpa [sgnR] using hC
              have hd1 : dotProduct (z + x₀) v = dotProduct v z + dotProduct x₀ v := by
                rw [add_dotProduct, dotProduct_comm_vec z v]
              have hd2 : dotProduct (u + v) z = dotProduct u z + dotProduct v z := add_dotProduct u v z
              rw [hd1, hd2, sgnR_add (dotProduct v z) (dotProduct x₀ v), sgnR_add (dotProduct u z) (dotProduct v z)]
              linear_combination sgnR (dotProduct v z) * sgnR (dotProduct u z) * sgnR (g' z) * hcv
            simp_rw [hpt, ← Finset.mul_sum]; rw [← walshR_sgn]; rfl
          rw [hsum_z]
          have hPuv : P (u + v) = 0 := by
            have hPu : P u = 0 := by
              rcases hP_dich u with ⟨h0, _⟩ | ⟨_, h8p | h8m⟩
              · exact h0
              · exfalso; have h16 := (Finset.mem_filter.mp hu).2; rw [h8p, abs_mul, hc_abs] at h16; norm_num at h16
              · exfalso; have h16 := (Finset.mem_filter.mp hu).2; rw [h8m, abs_mul, hc_abs] at h16; norm_num at h16
            rw [(hWP_sub hWP0_ne).2 u v (Finset.mem_filter.mp hv).2, hPu]
          rcases hP_dich (u + v) with ⟨_, h0 | h16⟩ | ⟨h1, _⟩
          · rw [h0, Int.cast_zero, mul_zero, if_neg (by simp [S16, h0])]
          · rw [if_pos h16, hS16_lock (u + v) h16]
            have hsq : (c (u + v) : ℝ) * (c (u + v) : ℝ) = 1 := by exact_mod_cast hc_sq (u + v)
            push_cast; linear_combination 16 * hsq
          · rw [hPuv] at h1; exact absurd h1 (by decide)
        have h4 : ∑ v ∈ radP, ∑ u ∈ S16, (if u + v ∈ S16 then (64 : ℝ) else 0) =
            4 * ∑ v ∈ radP, ∑ u ∈ S16, (if u + v ∈ S16 then (16 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          split_ifs <;> ring
        linarith
      have htot : ∑ z ∈ supp, (R16 z * sgnR (g' z) - 2) ^ 2 = 64 := by
        have hpt : ∀ z ∈ supp, (R16 z * sgnR (g' z) - 2) ^ 2 = (R16 z) ^ 2 - 4 * (R16 z * sgnR (g' z)) + 4 := fun z _ => by
          have hsq := sgnR_sq (g' z); linear_combination (R16 z) ^ 2 * hsq
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, hsupp_card, nsmul_eq_mul, hsum_rel]; norm_num
      have hx0_sq : (R16 x₀ * sgnR (g' x₀) - 2) ^ 2 = 16 := by
        have hsg : sgnR (g' x₀) = -sgnR (g x₀) := by simp [g', sgnR_add, sgnR_one]
        rw [hsg]; nlinarith [hR16_x0]
      have hsp := Finset.add_sum_erase supp (fun z => (R16 z * sgnR (g' z) - 2) ^ 2) hx₀_supp
      have hcongr : ∑ z ∈ supp.erase x₀, (R16 z * sgnR (g' z) - 2) ^ 2 =
          ∑ z ∈ supp.erase x₀, (R16 z * sgnR (g z) - 2) ^ 2 :=
        Finset.sum_congr rfl fun z hz => by simp [g', Finset.ne_of_mem_erase hz]
      linarith
    -- Fact 2: `A := {z : |R16 z| = 6}` has `A.card ≤ 4` and is closed under `(z₁, z₂) ↦ z₁ + z₂ + x₀`!
    let A : Finset (Vec 6) := Finset.univ.filter (fun z => |R16 z| = 6)
    have hx₀_A : x₀ ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      have h := congrArg abs hR16_x0; rw [abs_mul, abs_sgnR, mul_one] at h; norm_num at h; exact h
    rcases Finset.card_pos.mp (by omega : 0 < S16.card) with ⟨u₀, hu₀⟩
    have hA_char : ∀ z : Vec 6, z ∈ A ↔ ∀ u ∈ S16, dotProduct (u + u₀) (z + x₀) = 0 := by
      intro z
      have hR_eq : R16 z = (s₀ : ℝ) * ∑ u ∈ S16, sgnR (dotProduct u (z + x₀)) := by
        simp only [R16, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
        simp only [c, Int.cast_mul, dotProduct_add, sgnR]; rw [sgn_add, Int.cast_mul]; ring
      constructor
      · intro hzA u hu
        have h6 : |R16 z| = 6 := (Finset.mem_filter.mp hzA).2
        rw [hR_eq, abs_mul, show |(s₀ : ℝ)| = 1 by exact_mod_cast abs_sgn (g' x₀), one_mul] at h6
        have hconst : ∀ a ∈ S16, sgnR (dotProduct a (z + x₀)) = sgnR (dotProduct u₀ (z + x₀)) := by
          rcases eq_or_eq_neg_of_abs_eq h6 with hp | hn
          · have hle : ∀ a ∈ S16, 0 ≤ 1 - sgnR (dotProduct a (z + x₀)) := fun a _ => by
              rcases zmod2_cases (dotProduct a (z + x₀)) with h | h <;> simp [h, sgnR_zero, sgnR_one]
            have h0 : ∑ a ∈ S16, (1 - sgnR (dotProduct a (z + x₀))) = 0 := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, hm6, nsmul_eq_mul, hp]; norm_num
            have hall1 : ∀ a ∈ S16, sgnR (dotProduct a (z + x₀)) = 1 := fun a ha => by
              linarith [(Finset.sum_eq_zero_iff_of_nonneg hle).mp h0 a ha]
            intro a ha; rw [hall1 a ha, hall1 u₀ hu₀]
          · have hle : ∀ a ∈ S16, 0 ≤ 1 + sgnR (dotProduct a (z + x₀)) := fun a _ => by
              rcases zmod2_cases (dotProduct a (z + x₀)) with h | h <;> simp [h, sgnR_zero, sgnR_one]
            have h0 : ∑ a ∈ S16, (1 + sgnR (dotProduct a (z + x₀))) = 0 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, hm6, nsmul_eq_mul, hn]; norm_num
            have hallm1 : ∀ a ∈ S16, sgnR (dotProduct a (z + x₀)) = -1 := fun a ha => by
              linarith [(Finset.sum_eq_zero_iff_of_nonneg hle).mp h0 a ha]
            intro a ha; rw [hallm1 a ha, hallm1 u₀ hu₀]
        have heq := hconst u hu
        rw [add_dotProduct]
        rcases zmod2_cases (dotProduct u (z + x₀)) with h1 | h1 <;>
        rcases zmod2_cases (dotProduct u₀ (z + x₀)) with h2 | h2
        · rw [h1, h2]; decide
        · rw [h1, h2, sgnR_zero, sgnR_one] at heq; norm_num at heq
        · rw [h1, h2, sgnR_zero, sgnR_one] at heq; norm_num at heq
        · rw [h1, h2]; decide
      · intro hall
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hR_eq, abs_mul,
          show |(s₀ : ℝ)| = 1 by exact_mod_cast abs_sgn (g' x₀), one_mul]
        have hconst : ∀ u ∈ S16, sgnR (dotProduct u (z + x₀)) = sgnR (dotProduct u₀ (z + x₀)) := fun u hu => by
          have h0 := hall u hu; rw [add_dotProduct] at h0
          rcases zmod2_cases (dotProduct u (z + x₀)) with h1 | h1 <;>
          rcases zmod2_cases (dotProduct u₀ (z + x₀)) with h2 | h2
          · rw [h1, h2]
          · rw [h1, h2] at h0; exact absurd h0 (by decide)
          · rw [h1, h2] at h0; exact absurd h0 (by decide)
          · rw [h1, h2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hm6, nsmul_eq_mul, abs_mul, abs_sgnR, mul_one]; norm_num
    have hA_card_le4 : A.card ≤ 4 := by
      let Wsub : Finset (Vec 6) := Finset.univ.filter (fun u => ∀ z ∈ A, dotProduct u (z + x₀) = 0)
      have hA_cl : ∀ z₁ ∈ A, ∀ z₂ ∈ A, z₁ + z₂ + x₀ ∈ A := fun z₁ h1 z₂ h2 => by
        rw [hA_char] at h1 h2 ⊢; intro u hu
        have heq : (z₁ + z₂ + x₀) + x₀ = (z₁ + x₀) + (z₂ + x₀) := by abel
        rw [heq, dotProduct_add, h1 u hu, h2 u hu, add_zero]
      -- `A.card * Wsub.card = 64` via Walsh orthogonality on `A`!
      have hAW : A.card * Wsub.card = 64 := by
        have hsum : ∑ u : Vec 6, (∑ z ∈ A, sgnR (dotProduct u (z + x₀))) ^ 2 = 64 * (A.card : ℝ) := by
          have hP := parsevalR (fun y : Vec 6 => if y + x₀ ∈ A then (1 : ℝ) else 0)
          have hL : ∀ u : Vec 6, walshR (fun y : Vec 6 => if y + x₀ ∈ A then (1 : ℝ) else 0) u =
              ∑ z ∈ A, sgnR (dotProduct u (z + x₀)) := fun u => by
            simp only [walshR]; rw [← Equiv.sum_comp (Equiv.addRight x₀)]
            change ∑ z : Vec 6, (if z + x₀ + x₀ ∈ A then (1 : ℝ) else 0) * sgnR (dotProduct u (z + x₀)) = _
            simp only [add_assoc, vec_add_self, add_zero, ite_mul, one_mul, zero_mul,
              Finset.sum_ite, Finset.sum_const_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
          have hR : ∑ y : Vec 6, (if y + x₀ ∈ A then (1 : ℝ) else 0) ^ 2 = (A.card : ℝ) := by
            rw [← Equiv.sum_comp (Equiv.addRight x₀)]
            change ∑ z : Vec 6, (if z + x₀ + x₀ ∈ A then (1 : ℝ) else 0) ^ 2 = _
            have hpt : ∀ z : Vec 6, (if z + x₀ + x₀ ∈ A then (1 : ℝ) else 0) ^ 2 = if z ∈ A then 1 else 0 := fun z => by
              simp only [add_assoc, vec_add_self, add_zero]; split_ifs <;> norm_num
            simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
              Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
          simp_rw [hL] at hP; rw [hR, show (2 : ℝ) ^ 6 = 64 by norm_num] at hP; exact hP
        have hpt : ∀ u : Vec 6, (∑ z ∈ A, sgnR (dotProduct u (z + x₀))) ^ 2 =
            if u ∈ Wsub then (A.card : ℝ) ^ 2 else 0 := fun u => by
          by_cases hu : u ∈ Wsub
          · rw [if_pos hu]
            have h1 : ∀ z ∈ A, sgnR (dotProduct u (z + x₀)) = 1 := fun z hz => by
              rw [(Finset.mem_filter.mp hu).2 z hz, sgnR_zero]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
          · rw [if_neg hu]
            simp only [Wsub, Finset.mem_filter, Finset.mem_univ, true_and] at hu; push Not at hu
            rcases hu with ⟨z₀, hz₀, hdot1⟩
            have hneg : ∑ z ∈ A, sgnR (dotProduct u (z + x₀)) = -(∑ z ∈ A, sgnR (dotProduct u (z + x₀))) := by
              have hbij : ∑ z ∈ A, sgnR (dotProduct u (z + x₀)) =
                  ∑ z ∈ A, sgnR (dotProduct u ((z + z₀ + x₀) + x₀)) := by
                have hinvA : ∀ z : Vec 6, z + z₀ + x₀ + z₀ + x₀ = z := fun z => by
                  ext i; simp only [Pi.add_apply]; generalize z i = a; generalize z₀ i = b; generalize x₀ i = c; revert a b c; decide
                refine Finset.sum_bij (fun z _ => z + z₀ + x₀) ?_ ?_ ?_ (fun z _ => by rw [hinvA z])
                · intro z hz; exact hA_cl z hz z₀ hz₀
                · intro a _ b' _ h; exact add_right_cancel (add_right_cancel h)
                · intro z hz; exact ⟨z + z₀ + x₀, hA_cl z hz z₀ hz₀, hinvA z⟩
              conv_lhs => rw [hbij]
              have hdneg : sgnR (dotProduct u (z₀ + x₀)) = -1 := by
                rcases zmod2_cases (dotProduct u (z₀ + x₀)) with h0 | h1
                · exact absurd h0 hdot1
                · rw [h1, sgnR_one]
              have hpt2 : ∀ z ∈ A, sgnR (dotProduct u ((z + z₀ + x₀) + x₀)) =
                  -sgnR (dotProduct u (z + x₀)) := fun z _ => by
                have heq : (z + z₀ + x₀) + x₀ = (z + x₀) + (z₀ + x₀) := by abel
                rw [heq, dotProduct_add, sgnR_add, hdneg]; ring
              rw [Finset.sum_congr rfl hpt2, Finset.sum_neg_distrib]
            have h0 : ∑ z ∈ A, sgnR (dotProduct u (z + x₀)) = 0 := by linarith
            rw [h0]; norm_num
        simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at hsum
        have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr ⟨x₀, hx₀_A⟩)
        have hR : (A.card : ℝ) * (Wsub.card : ℝ) = 64 := by nlinarith only [hsum, hApos]
        exact_mod_cast hR
      -- Poisson summation on `u₀ + Wsub` forces `Wsub.card ≥ 16`, hence `A.card ≤ 4`!
      have hS16_sub : S16 ⊆ Wsub.image (fun v => u₀ + v) := by
        intro u hu
        refine Finset.mem_image.mpr ⟨u + u₀, ?_, by abel_nf; simp [two_smul, vec_add_self]⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => (hA_char z).mp hz u hu⟩
      have hpoiss : ∑ u ∈ Wsub.image (fun v => u₀ + v), c u * W g' u ≤ 64 := by
        -- `∑_{u ∈ u₀ + Wsub} c u * W g' u = Wsub.card * ∑_{z ∈ A} s₀ * sgn(u₀·(z+x₀)) * sgn(g' z) ≤ Wsub.card * A.card = 64`!
        have hsum_eq : ∑ u ∈ Wsub.image (fun v => u₀ + v), (c u : ℝ) * (W g' u : ℝ) =
            (Wsub.card : ℝ) * ∑ z ∈ A, (s₀ : ℝ) * sgnR (dotProduct u₀ (z + x₀)) * sgnR (g' z) := by
          have hinj : Function.Injective (fun v : Vec 6 => u₀ + v) := fun a b' h => add_left_cancel h
          rw [Finset.sum_image (fun a _ b' _ h => hinj h)]
          simp only [W, walsh, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          have h1 : ∀ z : Vec 6,
              (∑ v ∈ Wsub, (c (u₀ + v) : ℝ) * ((sgn (g' z) : ℝ) * (sgn (dotProduct (u₀ + v) z) : ℝ))) =
              if z ∈ A then (Wsub.card : ℝ) * ((s₀ : ℝ) * sgnR (dotProduct u₀ (z + x₀)) * sgnR (g' z)) else 0 := by
            intro z
            have hpt : ∀ v ∈ Wsub, (c (u₀ + v) : ℝ) * ((sgn (g' z) : ℝ) * (sgn (dotProduct (u₀ + v) z) : ℝ)) =
                ((s₀ : ℝ) * sgnR (dotProduct u₀ (z + x₀)) * sgnR (g' z)) * sgnR (dotProduct v (z + x₀)) := fun v _ => by
              simp only [c, Int.cast_mul, add_dotProduct, dotProduct_add, sgn_add, sgnR]; ring
            rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
            by_cases hz : z ∈ A
            · rw [if_pos hz]
              have hones : ∀ v ∈ Wsub, sgnR (dotProduct v (z + x₀)) = 1 := fun v hv => by
                rw [(Finset.mem_filter.mp hv).2 z hz, sgnR_zero]
              rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
            · rw [if_neg hz]
              -- Since `z ∉ A`, some `u₁ ∈ S16` has `(u₁ + u₀)·(z + x₀) = 1`, and `u₁ + u₀ ∈ Wsub`!
              have hnot := mt (hA_char z).mpr hz; push Not at hnot
              rcases hnot with ⟨u₁, hu₁, hdot1⟩
              have hv0 : u₁ + u₀ ∈ Wsub := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy => (hA_char y).mp hy u₁ hu₁⟩
              have hWcl : ∀ a ∈ Wsub, a + (u₁ + u₀) ∈ Wsub := fun a ha =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy => by
                  rw [add_dotProduct, (Finset.mem_filter.mp ha).2 y hy, (Finset.mem_filter.mp hv0).2 y hy, add_zero]⟩
              have hneg : ∑ v ∈ Wsub, sgnR (dotProduct v (z + x₀)) = -(∑ v ∈ Wsub, sgnR (dotProduct v (z + x₀))) := by
                have hinvW : ∀ v : Vec 6, v + (u₁ + u₀) + (u₁ + u₀) = v := fun v => by
                  rw [add_assoc, vec_add_self, add_zero]
                have hbij : ∑ v ∈ Wsub, sgnR (dotProduct v (z + x₀)) =
                    ∑ v ∈ Wsub, sgnR (dotProduct (v + (u₁ + u₀)) (z + x₀)) := by
                  refine Finset.sum_bij (fun v _ => v + (u₁ + u₀)) (fun v hv => hWcl v hv)
                    (fun a _ b' _ h => add_right_cancel h)
                    (fun v hv => ⟨v + (u₁ + u₀), hWcl v hv, hinvW v⟩) (fun v _ => by rw [hinvW v])
                conv_lhs => rw [hbij]
                have hdneg : sgnR (dotProduct (u₁ + u₀) (z + x₀)) = -1 := by
                  rcases zmod2_cases (dotProduct (u₁ + u₀) (z + x₀)) with h0 | h1
                  · exact absurd h0 hdot1
                  · rw [h1, sgnR_one]
                have hpt2 : ∀ v ∈ Wsub, sgnR (dotProduct (v + (u₁ + u₀)) (z + x₀)) = -sgnR (dotProduct v (z + x₀)) := fun v _ => by
                  rw [add_dotProduct, sgnR_add, hdneg]; ring
                rw [Finset.sum_congr rfl hpt2, Finset.sum_neg_distrib]
              have h0 : ∑ v ∈ Wsub, sgnR (dotProduct v (z + x₀)) = 0 := by linarith
              rw [h0, mul_zero]
          rw [Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
        have hle : ∑ z ∈ A, (s₀ : ℝ) * sgnR (dotProduct u₀ (z + x₀)) * sgnR (g' z) ≤ (A.card : ℝ) := by
          calc ∑ z ∈ A, (s₀ : ℝ) * sgnR (dotProduct u₀ (z + x₀)) * sgnR (g' z)
              ≤ ∑ _z ∈ A, (1 : ℝ) := Finset.sum_le_sum fun z _ => by
                have habs : |(s₀ : ℝ) * sgnR (dotProduct u₀ (z + x₀)) * sgnR (g' z)| = 1 := by
                  rw [abs_mul, abs_mul, show |(s₀ : ℝ)| = 1 by exact_mod_cast abs_sgn (g' x₀), abs_sgnR, abs_sgnR]; norm_num
                exact (abs_le.mp (le_of_eq habs)).2
            _ = (A.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hR : ((∑ u ∈ Wsub.image (fun v => u₀ + v), c u * W g' u : ℤ) : ℝ) ≤ 64 := by
          push_cast; rw [hsum_eq]
          have hAWr : (Wsub.card : ℝ) * (A.card : ℝ) = 64 := by
            have : Wsub.card * A.card = 64 := by rw [mul_comm]; exact hAW
            exact_mod_cast this
          have hWnn : (0 : ℝ) ≤ (Wsub.card : ℝ) := Nat.cast_nonneg _
          nlinarith only [hle, hAWr, hWnn]
        exact_mod_cast hR
      -- On `u₀ + Wsub`: `6` terms in `S16` give `+16` each (`96`), remaining `Wsub.card - 6` terms give `≥ -8` each!
      have hlb : 96 - 8 * ((Wsub.card : ℤ) - 6) ≤ ∑ u ∈ Wsub.image (fun v => u₀ + v), c u * W g' u := by
        rw [← Finset.sum_sdiff hS16_sub]
        have hS : ∑ u ∈ S16, c u * W g' u = 96 := by
          have hpt : ∀ u ∈ S16, c u * W g' u = 16 := fun u hu => by
            rw [hS16_lock u hu]; have hsq := hc_sq u; linear_combination 16 * hsq
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, hm6, nsmul_eq_mul]; norm_num
        have hrest : -8 * (((Wsub.image (fun v => u₀ + v)) \ S16).card : ℤ) ≤
            ∑ u ∈ (Wsub.image (fun v => u₀ + v)) \ S16, c u * W g' u := by
          calc -8 * (((Wsub.image (fun v => u₀ + v)) \ S16).card : ℤ)
              = ∑ _u ∈ (Wsub.image (fun v => u₀ + v)) \ S16, (-8 : ℤ) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ ∑ u ∈ (Wsub.image (fun v => u₀ + v)) \ S16, c u * W g' u := Finset.sum_le_sum fun u hu => by
                have hnot : u ∉ S16 := (Finset.mem_sdiff.mp hu).2
                rcases hP_dich u with ⟨_, h0 | h16⟩ | ⟨_, h8p | h8m⟩
                · rw [h0, mul_zero]; omega
                · exact absurd h16 hnot
                · rw [h8p]; have hsq := hc_sq u
                  have hval : c u * (8 * c u) = 8 := by linear_combination 8 * hsq
                  omega
                · rw [h8m]; have hsq := hc_sq u
                  have hval : c u * (-8 * c u) = -8 := by linear_combination -8 * hsq
                  omega
        have hcard_img : (Wsub.image (fun v => u₀ + v)).card = Wsub.card :=
          Finset.card_image_of_injective _ (fun a b' h => add_left_cancel h)
        have hcard_sd : ((Wsub.image (fun v => u₀ + v)) \ S16).card = Wsub.card - 6 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS16_sub, hcard_img, hm6]
        have h6le : 6 ≤ Wsub.card := by
          have := Finset.card_le_card hS16_sub; rw [hm6, hcard_img] at this; exact this
        rw [hcard_sd] at hrest; omega
      have hW_ge10 : 10 ≤ Wsub.card := by omega
      -- Since `A.card * Wsub.card = 64` and `Wsub.card ≥ 10`, `A.card ≤ 6`, in fact `A.card ≤ 4` (since `64 / 10 = 6`, and `5, 6 ∤ 64`)!
      have : A.card ≤ 6 := by nlinarith only [hAW, hW_ge10]
      interval_cases hAc : A.card <;> omega
    -- Now split on `k₆⁺ := (n_pos.filter (R16 z * sgnR (g z) = 6)).card` (`≤ 1` vs `≥ 2`)!
    let n_pos : Finset (Vec 6) := (supp.erase x₀).filter (fun z => (s₀ : ℝ) * (W P (z + x₀) : ℝ) * sgnR (g z) = 16)
    let K6p : Finset (Vec 6) := n_pos.filter (fun z => R16 z * sgnR (g z) = 6)
    let K4p : Finset (Vec 6) := n_pos.filter (fun z => R16 z * sgnR (g z) = 4)
    let K60 : Finset (Vec 6) := (Finset.univ \ supp).filter (fun z => R16 z * sgnR (g z) = 6)
    -- Pointwise characterization of `H0 z * sgnR (g z)` for `z ≠ x₀`!
    have hH0_val : ∀ z : Vec 6, z ≠ x₀ →
        (z ∈ n_pos ∧ H0 z * sgnR (g z) = 2) ∨
        (z ∈ supp.erase x₀ ∧ z ∉ n_pos ∧ H0 z * sgnR (g z) = 0) ∨
        (z ∉ supp ∧ H0 z * sgnR (g z) = 1) := by
      intro z hzx
      by_cases hzs : z ∈ supp
      · have hne : W P (z + x₀) ≠ 0 := (Finset.mem_filter.mp hzs).2
        have h16 : |W P (z + x₀)| = 16 := by rcases hWP_val (z + x₀) with h0 | h16'; exact absurd h0 hne; simpa using h16'
        have habs : |(s₀ : ℝ) * (W P (z + x₀) : ℝ) * sgnR (g z)| = 16 := by
          rw [abs_mul, abs_mul, show |(s₀ : ℝ)| = 1 by exact_mod_cast abs_sgn (g' x₀), abs_sgnR, one_mul, mul_one]
          exact_mod_cast h16
        have hsq := sgnR_sq (g z)
        rcases eq_or_eq_neg_of_abs_eq habs with hp | hn
        · left
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzx, hzs⟩, hp⟩, ?_⟩
          simp only [H0, if_neg hzx, sub_zero]
          linear_combination hsq + (1 / 16 : ℝ) * hp
        · right; left
          refine ⟨Finset.mem_erase.mpr ⟨hzx, hzs⟩, fun hm => by have := (Finset.mem_filter.mp hm).2; linarith, ?_⟩
          simp only [H0, if_neg hzx, sub_zero]
          linear_combination hsq + (1 / 16 : ℝ) * hn
      · right; right
        have h0 : W P (z + x₀) = 0 := by
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hzs; exact hzs
        refine ⟨hzs, ?_⟩
        simp only [H0, if_neg hzx, sub_zero, h0, Int.cast_zero, mul_zero, add_zero]
        exact sgnR_mul_self (g z)
    -- Helper: `∑_{ω ≠ 0} |walshR (a*H0 + b*R16) ω| ≤ 6*(16*a + 64*b) + 22*(16*a)` for `a, b ≥ 0`!
    have hwalsh_comb : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b →
        ∑ ω ∈ Finset.univ.erase (0 : Vec 6), |walshR (fun z => a * H0 z + b * R16 z) ω| ≤
          448 * a + 384 * b := fun a b ha hb => by
      have htot : ∑ ω : Vec 6, |walshR (fun z => a * H0 z + b * R16 z) ω| = 448 * a + 384 * b := by
        have hpt : ∀ ω : Vec 6, |walshR (fun z => a * H0 z + b * R16 z) ω| =
            (if ω ∈ S16 then 16 * a + 64 * b else 0) + (if ω ∈ N_neg then 16 * a else 0) := fun ω => by
          rw [walshR_add, walshR_smul, walshR_smul, hwalsh_H0, hwalsh_R16]
          have hcR : |(c ω : ℝ)| = 1 := by exact_mod_cast hc_abs ω
          by_cases h16 : ω ∈ S16
          · have hnotN : ω ∉ N_neg := by
              intro hN; have e1 := hS16_lock ω h16; have e2 := (Finset.mem_filter.mp hN).2
              rcases eq_or_eq_neg_of_abs_eq (hc_abs ω) with h | h <;> rw [h] at e1 e2 <;> omega
            simp only [if_pos h16, if_neg hnotN, add_zero]
            have : a * (16 * (c ω : ℝ)) + b * (64 * (c ω : ℝ)) = (16 * a + 64 * b) * (c ω : ℝ) := by ring
            rw [this, abs_mul, hcR, mul_one, abs_of_nonneg (by linarith)]
          · by_cases hN : ω ∈ N_neg
            · simp only [if_neg h16, if_pos hN, zero_add, mul_zero, add_zero]
              have : a * (-16 * (c ω : ℝ)) = -(16 * a) * (c ω : ℝ) := by ring
              rw [this, abs_mul, abs_neg, hcR, mul_one, abs_of_nonneg (by linarith)]
            · simp [h16, hN]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, hm6, hN_neg_22, nsmul_eq_mul]
        ring
      have hsp := Finset.add_sum_erase Finset.univ
        (fun ω => |walshR (fun z => a * H0 z + b * R16 z) ω|) (Finset.mem_univ (0 : Vec 6))
      linarith [abs_nonneg (walshR (fun z => a * H0 z + b * R16 z) 0)]
    by_cases hk6 : K6p.card ≤ 1
    · -- CASE 1 (`k₆⁺ ≤ 1`): Use `H₁ z := (1/4) H0 z + (1/8) R16 z` (`∑ |w| ≤ 456 + 2*k₆⁺ ≤ 458 ≤ 1376/3`)!
      let H₁ : Vec 6 → ℝ := fun z => (1 / 4 : ℝ) * H0 z + (1 / 8 : ℝ) * R16 z
      have hpos_pt : ∀ z : Vec 6, max (0 : ℝ) (1 - sgnR (g z) * H₁ z) ≤
          (1 - sgnR (g z) * H₁ z) + if z ∈ K6p then (1 / 4 : ℝ) else 0 := fun z => by
        have hrew : sgnR (g z) * H₁ z = (1 / 4 : ℝ) * (H0 z * sgnR (g z)) + (1 / 8 : ℝ) * (R16 z * sgnR (g z)) := by
          simp only [H₁]; ring
        rw [hrew]
        rcases hR16_even z with ⟨k, ⟨hklo, hkhi⟩, hkR⟩
        by_cases hzx : z = x₀
        · subst hzx; rw [hH0_x0, hR16_x0, if_neg (by simp [K6p, n_pos])]; norm_num
        · rcases hH0_val z hzx with ⟨hn, h2⟩ | ⟨_, hnotn, h0⟩ | ⟨hnotS, h1⟩
          · rw [h2, hkR]
            by_cases hk3 : k = 3
            · subst hk3
              have hmem : z ∈ K6p := Finset.mem_filter.mpr ⟨hn, by rw [hkR]; norm_num⟩
              rw [if_pos hmem]; norm_num
            · have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast (by omega : k ≤ 2)
              rw [if_neg (by intro hm; have := (Finset.mem_filter.mp hm).2; rw [hkR] at this; linarith)]
              exact max_le (by linarith) (by linarith)
          · rw [h0, hkR, if_neg (by intro hm; exact hnotn (Finset.mem_filter.mp hm).1)]
            have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast hkhi
            exact max_le (by linarith) (by linarith)
          · rw [h1, hkR, if_neg (by intro hm; exact hnotS (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1))]
            have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast hkhi
            exact max_le (by linarith) (by linarith)
      have hpos_sum : ∑ z : Vec 6, max (0 : ℝ) (1 - sgnR (g z) * H₁ z) ≤ 34.5 + (1 / 4 : ℝ) * (K6p.card : ℝ) := by
        calc ∑ z : Vec 6, max (0 : ℝ) (1 - sgnR (g z) * H₁ z)
            ≤ ∑ z : Vec 6, ((1 - sgnR (g z) * H₁ z) + if z ∈ K6p then (1 / 4 : ℝ) else 0) :=
              Finset.sum_le_sum fun z _ => hpos_pt z
          _ = 64 - (1 / 4 : ℝ) * (∑ z : Vec 6, H0 z * sgnR (g z)) -
              (1 / 8 : ℝ) * (∑ z : Vec 6, R16 z * sgnR (g z)) + (1 / 4 : ℝ) * (K6p.card : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
                Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
                Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, mul_one]
              have hlin : ∑ z : Vec 6, sgnR (g z) * H₁ z =
                  (1 / 4 : ℝ) * (∑ z : Vec 6, H0 z * sgnR (g z)) + (1 / 8 : ℝ) * (∑ z : Vec 6, R16 z * sgnR (g z)) := by
                simp only [H₁, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun z _ => by ring
              rw [hlin]; norm_num; ring
          _ = 34.5 + (1 / 4 : ℝ) * (K6p.card : ℝ) := by rw [hsum_H0g, hsum_R16g]; norm_num
      have hd := onesided_dual_l1_bound g H₁ w 8 72 (by norm_num) (by norm_num) hwP.1 hwP.2.1
        (fun ω hω => by have := hwP.2.2 ω hω; norm_num at this; exact this) hwS
      have hw1 := hwalsh_comb (1 / 4) (1 / 8) (by norm_num) (by norm_num)
      have hkR : (K6p.card : ℝ) ≤ 1 := by exact_mod_cast hk6
      exact zero_mean_l2_from_l1_e9 w hwP.1 hwP.2.1 (by norm_num at hd hw1; linarith only [hd, hpos_sum, hw1, hkR])
    · -- CASE 2 (`k₆⁺ ≥ 2`): `K60 = ∅` (since `A ∩ supp` has card `≥ 4 ≥ A.card ⟹ A ⊆ supp`) and `4*k₆⁺ + k₄⁺ ≤ 12`!
      -- Use `D₆ z := (1/3) H0 z + (1/6) R16 z` (`∑ |w| ≤ 1312/3 + (8/3)*(2*k₆⁺ + k₄⁺) ≤ 1376/3`)!
      have hk6_ge2 : 2 ≤ K6p.card := by omega
      have hK60_emp : K60 = ∅ := by
        -- Pick two distinct points `z₁, z₂ ∈ K6p ⊆ A ∩ supp.erase x₀`!
        rcases Finset.one_lt_card.mp (by omega : 1 < K6p.card) with ⟨z₁, hz₁, z₂, hz₂, hz12⟩
        have hz₁_supp : z₁ ∈ supp := Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hz₁).1).1
        have hz₂_supp : z₂ ∈ supp := Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hz₂).1).1
        have hz₁_ne : z₁ ≠ x₀ := Finset.ne_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hz₁).1).1
        have hz₂_ne : z₂ ≠ x₀ := Finset.ne_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hz₂).1).1
        have hz₁_A : z₁ ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          have h := congrArg abs (Finset.mem_filter.mp hz₁).2
          rw [abs_mul, abs_sgnR, mul_one] at h; norm_num at h; exact h
        have hz₂_A : z₂ ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          have h := congrArg abs (Finset.mem_filter.mp hz₂).2
          rw [abs_mul, abs_sgnR, mul_one] at h; norm_num at h; exact h
        let z₃ := z₁ + z₂ + x₀
        have hz₃_supp : z₃ ∈ supp := by
          have hcl := (hWP_sub hWP0_ne).1 (z₁ + x₀) (z₂ + x₀)
            (Finset.mem_filter.mp hz₁_supp).2 (Finset.mem_filter.mp hz₂_supp).2
          have heq : (z₁ + x₀) + (z₂ + x₀) = z₃ + x₀ := by simp only [z₃]; abel
          rw [heq] at hcl; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩
        have hz₃_A : z₃ ∈ A := by
          rw [hA_char] at hz₁_A hz₂_A ⊢; intro u hu
          have heq : z₃ + x₀ = (z₁ + x₀) + (z₂ + x₀) := by simp only [z₃]; abel
          rw [heq, dotProduct_add, hz₁_A u hu, hz₂_A u hu, add_zero]
        have hz₃_ne0 : z₃ ≠ x₀ := by
          intro h; apply hz12; simp only [z₃] at h
          have h0 : z₁ + z₂ = 0 := by
            have := congrArg (· + x₀) h; simpa [add_assoc, vec_add_self] using this
          have := congrArg (· + z₂) h0; simpa [add_assoc, vec_add_self] using this
        have hz₃_ne1 : z₃ ≠ z₁ := by
          intro h; apply hz₂_ne; simp only [z₃] at h
          have h0 : z₂ + x₀ = 0 := by
            have := congrArg (z₁ + ·) h; simpa [← add_assoc, vec_add_self] using this
          have := congrArg (· + x₀) h0; simpa [add_assoc, vec_add_self] using this
        have hz₃_ne2 : z₃ ≠ z₂ := by
          intro h; apply hz₁_ne; simp only [z₃] at h
          have h0 : z₁ + x₀ = 0 := by
            have := congrArg (· + z₂) h
            have hr : z₁ + z₂ + x₀ + z₂ = z₁ + x₀ := by
              ext i; simp only [Pi.add_apply]; generalize z₁ i = a; generalize z₂ i = b; generalize x₀ i = c; revert a b c; decide
            rw [vec_add_self, hr] at this; exact this
          have := congrArg (· + x₀) h0; simpa [add_assoc, vec_add_self] using this
        have h4_sub : ({x₀, z₁, z₂, z₃} : Finset (Vec 6)) ⊆ A ∩ supp := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
        have h4_card : ({x₀, z₁, z₂, z₃} : Finset (Vec 6)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_singleton] <;> simp [hz₁_ne.symm, hz₂_ne.symm, hz₃_ne0.symm, hz12, hz₃_ne1.symm, hz₃_ne2.symm]
        have hA_eq : A ∩ supp = A :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (le_trans hA_card_le4 (h4_card ▸ Finset.card_le_card h4_sub))
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        have hnotS : z ∉ supp := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
        have hzA : z ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          have h := congrArg abs (Finset.mem_filter.mp hz).2
          rw [abs_mul, abs_sgnR, mul_one] at h; norm_num at h; exact h
        rw [← hA_eq] at hzA
        exact hnotS (Finset.mem_inter.mp hzA).2
      -- From `hparseval_supp`: `16 * K6p.card + 4 * K4p.card ≤ 48`, so `4 * K6p.card + K4p.card ≤ 12`!
      have h46 : 4 * K6p.card + K4p.card ≤ 12 := by
        have hdisj : Disjoint K6p K4p := Finset.disjoint_left.mpr fun z h1 h2 => by
          have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; linarith
        have hsub : K6p ∪ K4p ⊆ supp.erase x₀ := Finset.union_subset
          (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun z _ _ => sq_nonneg (R16 z * sgnR (g z) - 2))
        rw [Finset.sum_union hdisj, hparseval_supp] at hle
        have h1 : ∑ z ∈ K6p, (R16 z * sgnR (g z) - 2) ^ 2 = 16 * (K6p.card : ℝ) := by
          have hpt : ∀ z ∈ K6p, (R16 z * sgnR (g z) - 2) ^ 2 = 16 := fun z hz => by
            rw [(Finset.mem_filter.mp hz).2]; norm_num
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]; ring
        have h2 : ∑ z ∈ K4p, (R16 z * sgnR (g z) - 2) ^ 2 = 4 * (K4p.card : ℝ) := by
          have hpt : ∀ z ∈ K4p, (R16 z * sgnR (g z) - 2) ^ 2 = 4 := fun z hz => by
            rw [(Finset.mem_filter.mp hz).2]; norm_num
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]; ring
        rw [h1, h2] at hle
        have hR : (4 * K6p.card + K4p.card : ℝ) ≤ 12 := by linarith
        exact_mod_cast hR
      -- Apply `D₆ z := (1/3) H0 z + (1/6) R16 z`!
      let D₆ : Vec 6 → ℝ := fun z => (1 / 3 : ℝ) * H0 z + (1 / 6 : ℝ) * R16 z
      have hpos_pt : ∀ z : Vec 6, max (0 : ℝ) (1 - sgnR (g z) * D₆ z) ≤
          (1 - sgnR (g z) * D₆ z) + (if z ∈ K6p then (2 / 3 : ℝ) else 0) +
            (if z ∈ K4p then (1 / 3 : ℝ) else 0) := fun z => by
        have hrew : sgnR (g z) * D₆ z = (1 / 3 : ℝ) * (H0 z * sgnR (g z)) + (1 / 6 : ℝ) * (R16 z * sgnR (g z)) := by
          simp only [D₆]; ring
        rw [hrew]
        rcases hR16_even z with ⟨k, ⟨hklo, hkhi⟩, hkR⟩
        by_cases hzx : z = x₀
        · subst hzx; rw [hH0_x0, hR16_x0, if_neg (by simp [K6p, n_pos]), if_neg (by simp [K4p, n_pos])]; norm_num
        · rcases hH0_val z hzx with ⟨hn, h2⟩ | ⟨_, hnotn, h0⟩ | ⟨hnotS, h1⟩
          · rw [h2, hkR]
            by_cases hk3 : k = 3
            · subst hk3
              have hmem : z ∈ K6p := Finset.mem_filter.mpr ⟨hn, by rw [hkR]; norm_num⟩
              have hnot4 : z ∉ K4p := fun h => by have := (Finset.mem_filter.mp h).2; rw [hkR] at this; norm_num at this
              rw [if_pos hmem, if_neg hnot4]; norm_num
            · by_cases hk2 : k = 2
              · subst hk2
                have hmem : z ∈ K4p := Finset.mem_filter.mpr ⟨hn, by rw [hkR]; norm_num⟩
                have hnot6 : z ∉ K6p := fun h => by have := (Finset.mem_filter.mp h).2; rw [hkR] at this; norm_num at this
                rw [if_neg hnot6, if_pos hmem]; norm_num
              · have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
                have hnn6 : (0 : ℝ) ≤ if z ∈ K6p then (2 / 3 : ℝ) else 0 := by split_ifs <;> norm_num
                have hnn4 : (0 : ℝ) ≤ if z ∈ K4p then (1 / 3 : ℝ) else 0 := by split_ifs <;> norm_num
                exact max_le (by linarith) (by linarith)
          · rw [h0, hkR]
            have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast hkhi
            have hnn6 : (0 : ℝ) ≤ if z ∈ K6p then (2 / 3 : ℝ) else 0 := by split_ifs <;> norm_num
            have hnn4 : (0 : ℝ) ≤ if z ∈ K4p then (1 / 3 : ℝ) else 0 := by split_ifs <;> norm_num
            exact max_le (by linarith) (by linarith)
          · -- `z ∉ supp`: since `K60 = ∅`, `k ≠ 3`, so `k ≤ 2`, hence `(1/3)(1) + (1/6)(2k) ≤ 1`!
            have hk_ne3 : k ≠ 3 := by
              intro hk3; subst hk3
              have hmem : z ∈ K60 := Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotS⟩, by rw [hkR]; norm_num⟩
              rw [hK60_emp] at hmem; exact Finset.notMem_empty z hmem
            have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast (by omega : k ≤ 2)
            rw [h1, hkR]
            have hnn6 : (0 : ℝ) ≤ if z ∈ K6p then (2 / 3 : ℝ) else 0 := by split_ifs <;> norm_num
            have hnn4 : (0 : ℝ) ≤ if z ∈ K4p then (1 / 3 : ℝ) else 0 := by split_ifs <;> norm_num
            exact max_le (by linarith) (by linarith)
      have hpos_sum : ∑ z : Vec 6, max (0 : ℝ) (1 - sgnR (g z) * D₆ z) ≤
          (74 / 3 : ℝ) + (2 / 3 : ℝ) * (K6p.card : ℝ) + (1 / 3 : ℝ) * (K4p.card : ℝ) := by
        calc ∑ z : Vec 6, max (0 : ℝ) (1 - sgnR (g z) * D₆ z)
            ≤ ∑ z : Vec 6, ((1 - sgnR (g z) * D₆ z) + (if z ∈ K6p then (2 / 3 : ℝ) else 0) +
                (if z ∈ K4p then (1 / 3 : ℝ) else 0)) := Finset.sum_le_sum fun z _ => hpos_pt z
          _ = 64 - (1 / 3 : ℝ) * (∑ z : Vec 6, H0 z * sgnR (g z)) -
              (1 / 6 : ℝ) * (∑ z : Vec 6, R16 z * sgnR (g z)) +
              (2 / 3 : ℝ) * (K6p.card : ℝ) + (1 / 3 : ℝ) * (K4p.card : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite,
                Finset.sum_const_zero, Finset.sum_const_zero, add_zero, add_zero,
                Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.univ_inter,
                Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
                Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, mul_one]
              have hlin : ∑ z : Vec 6, sgnR (g z) * D₆ z =
                  (1 / 3 : ℝ) * (∑ z : Vec 6, H0 z * sgnR (g z)) + (1 / 6 : ℝ) * (∑ z : Vec 6, R16 z * sgnR (g z)) := by
                simp only [D₆, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun z _ => by ring
              rw [hlin]; norm_num; ring
          _ = (74 / 3 : ℝ) + (2 / 3 : ℝ) * (K6p.card : ℝ) + (1 / 3 : ℝ) * (K4p.card : ℝ) := by
              rw [hsum_H0g, hsum_R16g]; norm_num
      have hex_le : (2 / 3 : ℝ) * (K6p.card : ℝ) + (1 / 3 : ℝ) * (K4p.card : ℝ) ≤ 8 / 3 := by
        have h1 : (4 * K6p.card + K4p.card : ℝ) ≤ 12 := by exact_mod_cast h46
        have h2 : (2 : ℝ) ≤ (K6p.card : ℝ) := by exact_mod_cast hk6_ge2
        linarith
      have hd := onesided_dual_l1_bound g D₆ w 8 72 (by norm_num) (by norm_num) hwP.1 hwP.2.1
        (fun ω hω => by have := hwP.2.2 ω hω; norm_num at this; exact this) hwS
      have hw1 := hwalsh_comb (1 / 3) (1 / 6) (by norm_num) (by norm_num)
      exact zero_mean_l2_from_l1_e9 w hwP.1 hwP.2.1 (by norm_num at hd hw1; linarith only [hd, hpos_sum, hex_le, hw1])
  · -- =======================================================================
    -- SUBCASE `r = 3`: `m₁₆ = 7`, TWO-TERM REAL DUAL `H z = (4/5)*(sgnR g + (1/32)*s₀*W P(z+x₀))`!
    -- =======================================================================
    have hm7 : S16.card = 7 := by norm_num at hWP0_pow; omega
    have hN_pos_15 : N_pos.card = 15 := by omega
    have hN_neg_21 : N_neg.card = 21 := by omega
    let H : Vec 6 → ℝ := fun z => (4 / 5 : ℝ) * (sgnR (g z) + (1 / 32 : ℝ) * (s₀ : ℝ) * (W P (z + x₀) : ℝ))
    have hH_bd : ∀ z : Vec 6, |H z| ≤ 1 := fun z => by
      have hWP8 : |(W P (z + x₀) : ℝ)| ≤ 8 := by
        rcases hWP_val (z + x₀) with h0 | h8
        · simp [h0]
        · have : |W P (z + x₀)| = 8 := by simpa using h8
          have hR : |(W P (z + x₀) : ℝ)| = 8 := by exact_mod_cast this
          linarith
      simp only [H, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5)]
      have htri := abs_add_le (sgnR (g z)) ((1 / 32 : ℝ) * (s₀ : ℝ) * (W P (z + x₀) : ℝ))
      have h2 : |(1 / 32 : ℝ) * (s₀ : ℝ) * (W P (z + x₀) : ℝ)| ≤ 1 / 4 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num),
          show |(s₀ : ℝ)| = 1 by exact_mod_cast abs_sgn (g' x₀), mul_one]; linarith
      rw [abs_sgnR] at htri; linarith
    have hwalsh_H : ∀ ω : Vec 6, walshR H ω = (4 / 5 : ℝ) * ((W g ω : ℝ) + 2 * (c ω : ℝ) * sgnR (P ω)) := fun ω => by
      have hrew : H = fun z => (4 / 5 : ℝ) * sgnR (g z) +
          ((4 / 5 : ℝ) * (1 / 32 : ℝ) * (s₀ : ℝ)) * (W P (z + x₀) : ℝ) := funext fun z => by simp [H]; ring
      rw [hrew, walshR_add, walshR_smul, walshR_smul, walshR_sgn, walshR_translate (fun z : Vec 6 => (W P z : ℝ)) x₀ ω]
      have hinv : walshR (fun z : Vec 6 => (W P z : ℝ)) ω = 64 * sgnR (P ω) := by
        have : (fun z : Vec 6 => (W P z : ℝ)) = walshR (fun t : Vec 6 => sgnR (P t)) :=
          funext fun z => (walshR_sgn P z).symm
        rw [this, walshR_walshR]; norm_num
      rw [hinv]; simp only [c, Int.cast_mul, sgnR]; ring
    have hW1 : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), |walshR H ω| ≤ 1696 / 5 := by
      have htot : ∑ ω : Vec 6, |walshR H ω| = 1696 / 5 := by
        have hpt : ∀ ω : Vec 6, |walshR H ω| =
            (if ω ∈ S16 then (64 / 5 : ℝ) else 0) + (if ω ∈ N_pos then 16 / 5 else 0) +
              (if ω ∈ N_neg then 48 / 5 else 0) := fun ω => by
          rw [hwalsh_H ω]
          have hWgR : (W g ω : ℝ) = (W g' ω : ℝ) - 2 * (c ω : ℝ) := by exact_mod_cast hWg_eq ω
          have hcR : |(c ω : ℝ)| = 1 := by exact_mod_cast hc_abs ω
          rw [hWgR]
          rcases hP_dich ω with ⟨h0, h0' | h16⟩ | ⟨h1, h8p | h8m⟩
          · have hc := hc_abs ω
            rw [h0, sgnR_zero, h0', Int.cast_zero, if_neg (by simp [S16, h0']),
              if_neg (by simp only [N_pos, Finset.mem_filter, Finset.mem_univ, true_and, h0']; rcases eq_or_eq_neg_of_abs_eq hc with h | h <;> rw [h] <;> omega),
              if_neg (by simp only [N_neg, Finset.mem_filter, Finset.mem_univ, true_and, h0']; rcases eq_or_eq_neg_of_abs_eq hc with h | h <;> rw [h] <;> omega)]
            norm_num
          · have hv := hS16_lock ω h16; have hc := hc_abs ω
            have hvR : (W g' ω : ℝ) = 16 * (c ω : ℝ) := by exact_mod_cast hv
            rw [h0, sgnR_zero, hvR, if_pos h16,
              if_neg (by simp only [N_pos, Finset.mem_filter, Finset.mem_univ, true_and, hv]; rcases eq_or_eq_neg_of_abs_eq hc with h | h <;> rw [h] <;> omega),
              if_neg (by simp only [N_neg, Finset.mem_filter, Finset.mem_univ, true_and, hv]; rcases eq_or_eq_neg_of_abs_eq hc with h | h <;> rw [h] <;> omega)]
            have : (4 / 5 : ℝ) * (16 * (c ω : ℝ) - 2 * (c ω : ℝ) + 2 * (c ω : ℝ) * 1) = (64 / 5 : ℝ) * (c ω : ℝ) := by ring
            rw [this, abs_mul, hcR, mul_one]; norm_num
          · have hc := hc_abs ω; have hvR : (W g' ω : ℝ) = 8 * (c ω : ℝ) := by exact_mod_cast h8p
            rw [h1, sgnR_one, hvR, if_neg (by simp [S16, h8p, abs_mul, hc]), if_pos (by simp [N_pos, h8p]),
              if_neg (by simp only [N_neg, Finset.mem_filter, Finset.mem_univ, true_and, h8p]; rcases eq_or_eq_neg_of_abs_eq hc with h | h <;> rw [h] <;> omega)]
            have : (4 / 5 : ℝ) * (8 * (c ω : ℝ) - 2 * (c ω : ℝ) + 2 * (c ω : ℝ) * -1) = (16 / 5 : ℝ) * (c ω : ℝ) := by ring
            rw [this, abs_mul, hcR, mul_one]; norm_num
          · have hc := hc_abs ω; have hvR : (W g' ω : ℝ) = -8 * (c ω : ℝ) := by exact_mod_cast h8m
            rw [h1, sgnR_one, hvR, if_neg (by simp [S16, h8m, abs_mul, hc]),
              if_neg (by simp only [N_pos, Finset.mem_filter, Finset.mem_univ, true_and, h8m]; rcases eq_or_eq_neg_of_abs_eq hc with h | h <;> rw [h] <;> omega),
              if_pos (by simp [N_neg, h8m])]
            have : (4 / 5 : ℝ) * (-8 * (c ω : ℝ) - 2 * (c ω : ℝ) + 2 * (c ω : ℝ) * -1) = -(48 / 5 : ℝ) * (c ω : ℝ) := by ring
            rw [this, abs_mul, abs_neg, hcR, mul_one]; norm_num
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, hm7, hN_pos_15, hN_neg_21, nsmul_eq_mul]
        norm_num
      have hsp := Finset.add_sum_erase Finset.univ (fun ω => |walshR H ω|) (Finset.mem_univ (0 : Vec 6))
      linarith [abs_nonneg (walshR H 0)]
    have hL1 : ∑ z : Vec 6, |sgnR (g z) - H z| = 42 / 5 := by
      have habs : ∀ z : Vec 6, |sgnR (g z) - H z| = 1 - sgnR (g z) * H z := fun z => by
        have hbd := abs_le.mp (hH_bd z)
        rcases zmod2_cases (g z) with hg | hg
        · rw [hg, sgnR_zero, one_mul, abs_of_nonneg (by linarith)]
        · rw [hg, sgnR_one]; have : -1 - H z = -(1 + H z) := by ring
          rw [this, abs_neg, abs_of_nonneg (by linarith)]; ring
      simp_rw [habs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, mul_one]
      have hdot : ∑ z : Vec 6, sgnR (g z) * H z = 278 / 5 := by
        have h1 : ∑ z : Vec 6, sgnR (g z) * H z =
            (4 / 5 : ℝ) * (64 + (1 / 32 : ℝ) * ((s₀ : ℝ) * ∑ z : Vec 6, (W P (z + x₀) : ℝ) * sgnR (g z))) := by
          have hpt : ∀ z : Vec 6, sgnR (g z) * H z =
              (4 / 5 : ℝ) * (1 + (1 / 32 : ℝ) * (s₀ : ℝ) * ((W P (z + x₀) : ℝ) * sgnR (g z))) := fun z => by
            simp only [H]; have hsq := sgnR_sq (g z); linear_combination (4 / 5 : ℝ) * hsq
          simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            card_vec, nsmul_eq_mul, mul_one, ← Finset.mul_sum]; norm_num; ring
        have hinner_g : s₀ * ∑ z : Vec 6, W P (z + x₀) * sgn (g z) = 176 := by
          have hdiff : ∑ z : Vec 6, W P (z + x₀) * sgn (g z) - ∑ z : Vec 6, W P (z + x₀) * sgn (g' z) =
              -2 * W P 0 * s₀ := by
            rw [← Finset.sum_sub_distrib]
            have hpt : ∀ z : Vec 6, W P (z + x₀) * sgn (g z) - W P (z + x₀) * sgn (g' z) =
                if z = x₀ then -2 * W P 0 * s₀ else 0 := fun z => by
              by_cases hzx : z = x₀
              · subst hzx; simp only [g', ↓reduceIte, vec_add_self, sgn_add, sgn_one, s₀]; ring
              · simp [g', hzx]
            simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hsq := sgn_mul_self (g' x₀)
          have hmul : s₀ * ∑ z : Vec 6, W P (z + x₀) * sgn (g z) =
              s₀ * ∑ z : Vec 6, W P (z + x₀) * sgn (g' z) - 2 * W P 0 := by
            simp only [s₀] at hdiff hsq ⊢
            linear_combination sgn (g' x₀) * hdiff - (2 * W P 0) * hsq
          rw [hmul, hquad_inner, hWP0_eq, hm7]; norm_num
        have hinnerR : (s₀ : ℝ) * ∑ z : Vec 6, (W P (z + x₀) : ℝ) * sgnR (g z) = 176 := by
          have hC : ((s₀ * ∑ z : Vec 6, W P (z + x₀) * sgn (g z) : ℤ) : ℝ) = (176 : ℝ) := by
            exact_mod_cast hinner_g
          simpa [sgnR] using hC
        rw [h1, hinnerR]; norm_num
      rw [hdot]; norm_num
    have hdual := dual_l1_bound (fun z => sgnR (g z)) H w 8 72 (by norm_num) (by norm_num) hwP.1 hwP.2.1
      (fun ω hω => by have := hwP.2.2 ω hω; norm_num at this; exact this)
    have hl1_eq : ∑ z : Vec 6, sgnR (g z) * w z = ∑ z : Vec 6, |w z| :=
      Finset.sum_congr rfl fun z _ => (abs_eq_sgnR_mul_of_hasSign hwS z).symm
    have hsp := Finset.add_sum_erase Finset.univ (fun ω => |walshR H ω|) (Finset.mem_univ (0 : Vec 6))
    rw [hl1_eq, hL1] at hdual
    exact zero_mean_l2_from_l1_e9 w hwP.1 hwP.2.1 (by norm_num at hdual; linarith only [hdual, hW1, hsp])

end E9Elimination
