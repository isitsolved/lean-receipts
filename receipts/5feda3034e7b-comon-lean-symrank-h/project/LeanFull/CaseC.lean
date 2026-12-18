import LeanFull.Cases
import LeanFull.LinAlg

/-!
# Case C of Section 5 (the off-conic points span `ℝ³`), and the lower bound `s(H) ≥ 10`
-/

open MvPolynomial Finset

namespace Comon

variable {S : Finset Pt} {γ : Pt → ℝ}

/-- Case C of Section 5. -/
theorem caseC (hS : Represents S γ) (hc : IsClean S γ) (hcard : S.card ≤ 9)
    (hO : (offC S).Nonempty) (hspan : ∀ l : Fin 3 → ℝ, (∀ v ∈ offC S, lin l v = 0) → l = 0) :
    False := by
  have hinj := quad_inj hS hO
  have hspan' : ∀ l : Fin 3 → ℝ, (∀ v ∈ S, Qf v ≠ 0 → lin l v = 0) → l = 0 :=
    fun l hl => hspan l fun v hv => hl v (mem_filter.mp hv).1 (mem_filter.mp hv).2
  -- (ii)-(iii): `c³ = Q L₁` and `bc² = Q L₂` at every point
  obtain ⟨l₁, h₁⟩ := exists_lin_of_perp S γ hcard hc.2.1 hinj (perp_Q hS) hspan'
    (fun v => v 2 ^ 3) (perp_c3 hS)
  obtain ⟨l₂, h₂⟩ := exists_lin_of_perp S γ hcard hc.2.1 hinj (perp_Q hS) hspan'
    (fun v => v 1 * v 2 ^ 2) (perp_bc2 hS)
  -- at a node, `b = c = 0`
  have hnode : ∀ v ∈ S, Qf v = 0 → v 1 = 0 ∧ v 2 = 0 := by
    intro v hv hQ
    have h := h₁ v hv
    simp only [hQ, zero_mul] at h
    have hv2 : v 2 = 0 := pow_eq_zero_iff (by norm_num) |>.mp h
    refine ⟨?_, hv2⟩
    simp only [Qf, hv2, mul_zero, zero_sub, neg_eq_zero] at hQ
    exact pow_eq_zero_iff (by norm_num) |>.mp hQ
  -- (iv): the quadric `b L₁ - c L₂` vanishes on `S`, hence is zero
  set e : Fin 6 → ℝ := ![0, l₁ 0, -l₂ 0, l₁ 1, l₁ 2 - l₂ 1, -l₂ 2] with he
  have hquad : ∀ v, quad e v = v 1 * lin l₁ v - v 2 * lin l₂ v := by
    intro v; simp [he, quad, lin]; ring
  have he0 : e = 0 := by
    apply hinj
    intro v hv
    rw [hquad]
    by_cases hQ : Qf v = 0
    · obtain ⟨h1, h2⟩ := hnode v hv hQ; simp [h1, h2]
    · have : Qf v * (v 1 * lin l₁ v - v 2 * lin l₂ v) = 0 := by
        have a := h₁ v hv; have b := h₂ v hv
        linear_combination (-v 1) * a + v 2 * b
      exact (mul_eq_zero.mp this).resolve_left hQ
  have c1 : l₁ 0 = 0 := by simpa [he] using congrFun he0 1
  have c2 : l₂ 0 = 0 := by simpa [he] using congrFun he0 2
  have c3 : l₁ 1 = 0 := by simpa [he] using congrFun he0 3
  have c4 : l₁ 2 = l₂ 1 := by have := congrFun he0 4; simp [he] at this; linarith
  have c5 : l₂ 2 = 0 := by simpa [he] using congrFun he0 5
  -- then `E = c² - μ Q` vanishes on `S`, a contradiction
  set μ := l₁ 2
  set e' : Fin 6 → ℝ := ![0, 0, -μ, μ, 0, 1] with he'
  have hquad' : ∀ v, quad e' v = v 2 ^ 2 - μ * Qf v := by
    intro v; simp [he', quad, Qf]; ring
  have hl₁ : ∀ v, lin l₁ v = μ * v 2 := by intro v; simp only [lin, c1, c3]; ring
  have hl₂ : ∀ v, lin l₂ v = μ * v 1 := by intro v; simp only [lin, c2, c5, ← c4]; ring
  have he'0 : e' = 0 := by
    apply hinj
    intro v hv
    rw [hquad']
    have a := h₁ v hv; have b := h₂ v hv
    simp only [hl₁, hl₂] at a b
    by_cases hv2 : v 2 = 0
    · by_cases hv1 : v 1 = 0
      · simp [Qf, hv1, hv2]
      · have : v 1 * (v 2 ^ 2 - μ * Qf v) = 0 := by linear_combination b
        exact (mul_eq_zero.mp this).resolve_left hv1
    · have : v 2 * (v 2 ^ 2 - μ * Qf v) = 0 := by linear_combination a
      exact (mul_eq_zero.mp this).resolve_left hv2
  have := congrFun he'0 5
  simp [he'] at this

/-- No clean decomposition of `H` with at most 9 terms (Section 5: Cases A, B, C). -/
theorem no_clean (hS : Represents S γ) (hc : IsClean S γ) (hcard : S.card ≤ 9) : False := by
  by_cases hO : offC S = ∅
  · exact caseA hS hc hcard hO
  · have hO' : (offC S).Nonempty := nonempty_iff_ne_empty.mpr hO
    by_cases hplane : ∃ l : Fin 3 → ℝ, l ≠ 0 ∧ ∀ v ∈ offC S, lin l v = 0
    · obtain ⟨l, hl, hlO⟩ := hplane
      exact caseB hS hc hcard hO' l hl hlO
    · push Not at hplane
      refine caseC hS hc hcard hO' fun l hl => ?_
      by_contra hne
      obtain ⟨v, hv, hlv⟩ := hplane l hne
      exact hlv (hl v hv)

end Comon
