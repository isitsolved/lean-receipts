import Jaffe72.Basic
import Jaffe72.Table

/-!
# Jaffe's Conjecture 7.2: `g(a,b) ≥ 4 f(a,b)` for all coprime `a, b ≥ 2`

Cases (with `a < b`, by symmetry):
* `a = 2`: `4b - 2` (`case_two`);
* `3 ≤ a ≤ 24`, `b ≥ M_a`: Lemma 1 with the certificate `cert a` (`certOK_all`);
* `a ≥ 25`, `b ≥ 30`: Lemma 2 (`lemma_ge25`);
* everything else has `b ≤ 109`: the kernel-checked table (`finite_case`).
-/

namespace Jaffe

/-- Certificates `(M, m, y₀)` for Lemma 1, `3 ≤ a ≤ 24` (Table 1 of the report). -/
def cert : ℕ → ℕ × ℕ × ℕ
  | 3 => (10, 4, 8) | 4 => (42, 6, 18) | 5 => (30, 2, 20) | 6 => (110, 32, 28)
  | 7 => (42, 32, 28) | 8 => (42, 6, 36) | 9 => (30, 2, 42) | 10 => (30, 2, 40)
  | 11 => (66, 8, 44) | 12 => (42, 6, 54) | 13 => (30, 2, 64) | 14 => (30, 2, 62)
  | 15 => (30, 2, 60) | 16 => (30, 24, 66) | 17 => (30, 24, 72) | 18 => (30, 2, 84)
  | 19 => (30, 2, 82) | 20 => (30, 2, 80) | 21 => (30, 24, 96) | 22 => (30, 2, 106)
  | 23 => (30, 2, 104) | 24 => (30, 2, 102)
  | _ => (1, 0, 0)

/-- The hypotheses of `lemmaA` for `cert a`, as a Boolean. -/
def certOK (a : ℕ) : Bool :=
  let M := (cert a).1; let m := (cert a).2.1; let y0 := (cert a).2.2
  decide (0 < M) && decide (M ≤ 110) && decide (4 * a - 4 ≤ y0) && (y0 + a * m) % M == 0 &&
    (List.range (y0 / a + 1)).all fun t => decide (1 < Nat.gcd (m + t) M) || a * t == y0

theorem certOK_all : ∀ a ∈ Finset.Icc 3 24, certOK a = true := by decide

theorem case_cert {a b : ℕ} (ha : 3 ≤ a) (ha' : a ≤ 24) (hb : (cert a).1 ≤ b)
    (hcop : Nat.Coprime a b) : ∃ N : ℕ, ¬ Expressible a b N ∧ 4 * f a b ≤ N := by
  have h := certOK_all a (Finset.mem_Icc.2 ⟨ha, ha'⟩)
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨hM, hM110⟩, hy0⟩, hy⟩, hrun⟩ := h
  have hb2 : 2 ≤ b := by
    have : 10 ≤ (cert a).1 := by interval_cases a <;> decide
    omega
  exact ⟨_, lemmaA (by omega) hb2 hcop hM hb hy0 hy
    (fun t ht => hrun t (by omega))⟩

theorem cert_le (a : ℕ) (ha : 3 ≤ a) (ha' : a ≤ 24) : (cert a).1 ≤ 110 := by
  interval_cases a <;> decide

theorem finite_case {a b : ℕ} (ha : 3 ≤ a) (hab : a < b) (hb : b ≤ 109)
    (hcop : Nat.Coprime a b) : ∃ N : ℕ, ¬ Expressible a b N ∧ 4 * (a * b - a - b) ≤ N := by
  have hmem : (a, b) ∈ pairsList := by
    simp only [pairsList, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter]
    refine ⟨b, by omega, a, ⟨by omega, ?_⟩, rfl⟩
    simp [ha, Nat.Coprime.gcd_eq_one hcop]
  have hT := tableOK_eq_true
  simp only [tableOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hT
  obtain ⟨hlen, hall⟩ := hT
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hmem
  have hi2 : i < (pairsList.zip NTable).length := by simp [List.length_zip, hlen, hi]
  have hz := hall _ (List.getElem_mem hi2)
  rw [List.getElem_zip] at hz
  simp only [hget, decide_eq_true_eq] at hz
  exact ⟨_, not_expressible_of_checkN (by omega) (by omega) hz.1, hz.2⟩

theorem four_f_le {a b N : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : 4 * (a * b - a - b) ≤ N) :
    4 * f a b ≤ N := by
  have hab : a + b ≤ a * b := by nlinarith
  unfold f
  rw [show (a : ℤ) * b = ((a * b : ℕ) : ℤ) by push_cast; ring]
  generalize a * b = P at *
  omega

theorem main_lt {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hcop : Nat.Coprime a b) :
    ∃ N : ℕ, ¬ Expressible a b N ∧ 4 * f a b ≤ N := by
  rcases Nat.lt_or_ge a 3 with h2 | h3
  · obtain rfl : a = 2 := by omega
    exact case_two (by omega) hcop
  rcases Nat.lt_or_ge a 25 with hs | hl
  · by_cases hM : (cert a).1 ≤ b
    · exact case_cert h3 (by omega) hM hcop
    · have := cert_le a h3 (by omega)
      obtain ⟨N, hN, hle⟩ := finite_case h3 hab (by omega) hcop
      exact ⟨N, hN, four_f_le ha (by omega) hle⟩
  · by_cases hb : 30 ≤ b
    · exact lemma_ge25 hl hb hcop
    · obtain ⟨N, hN, hle⟩ := finite_case h3 hab (by omega) hcop
      exact ⟨N, hN, four_f_le ha (by omega) hle⟩

/-- **Jaffe's Conjecture 7.2**, witness form: for coprime `a, b ≥ 2` there is a non-expressible
`N ≥ 4 (ab - a - b)`. -/
theorem conjecture_7_2_witness (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b) :
    ∃ N : ℕ, ¬ Expressible a b N ∧ 4 * f a b ≤ N := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact main_lt ha h hcop
  · exfalso
    have : Nat.gcd a a = 1 := hcop
    rw [Nat.gcd_self] at this; omega
  · obtain ⟨N, hN, hle⟩ := main_lt hb h hcop.symm
    exact ⟨N, fun h' => hN (expressible_comm.1 h'), by rwa [f_comm]⟩

/-- **Jaffe's Conjecture 7.2** (arXiv:2610.17267): `g(a,b) ≥ 4 f(a,b)` for all coprime
`a, b ≥ 2`.  (`ab ≥ a + b` here, so the natural-number subtraction is exact.) -/
theorem conjecture_7_2 (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b) :
    ((4 * (a * b - a - b) : ℕ) : ℕ∞) ≤ g a b := by
  obtain ⟨N, hN, hle⟩ := conjecture_7_2_witness a b ha hb hcop
  refine le_trans ?_ (le_g hN)
  have hab : a + b ≤ a * b := by nlinarith
  have : 4 * (a * b - a - b) ≤ N := by
    unfold f at hle
    rw [show (a : ℤ) * b = ((a * b : ℕ) : ℤ) by push_cast; ring] at hle
    generalize a * b = P at *
    omega
  exact_mod_cast this

end Jaffe
