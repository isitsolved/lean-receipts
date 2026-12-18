import LeanFull.Upper
import LeanFull.CaseC

/-!
# Theorem 2 of the note: the order-5 Hankel tensor with generating sequence `δ₄`

* `sym_lower`: no real symmetric decomposition with at most 9 terms (Section 5).
* `symRank_H`: the real symmetric rank is exactly 10 (with `sym_upper`, Proposition 7).
* `cpRank_H_le`: the real CP rank is at most 9 (Proposition 6).
* `comon_fails`: `r(H) ≤ 9 < 10 = s(H)`, so Comon's equality `s = r` fails for this real Hankel tensor.

Not formalised: the equality `r(H) = 9`, which the note takes from Li's Theorem 2.2 (arXiv:2611.13823).
-/

namespace Comon

/-- Section 5 of the note: `H` has no real symmetric decomposition with `k ≤ 9` terms. -/
theorem sym_lower (k : ℕ) (hk : k ≤ 9) : ¬ HasSymDecomp H k := by
  rintro ⟨lam, v, h⟩
  obtain ⟨S, γ, hcard, hc, hS⟩ := exists_clean (by norm_num) H k lam v h
  exact no_clean (represents_of_entries S γ hS) hc (hcard.trans hk)

/-- Theorem 2, symmetric half: `s(H) = 10`. -/
theorem symRank_H : symRank H = 10 := by
  apply le_antisymm (Nat.sInf_le sym_upper)
  apply le_csInf ⟨10, sym_upper⟩
  intro k hk
  by_contra hlt
  exact sym_lower k (by omega) hk

/-- Theorem 2, CP half (upper bound): `r(H) ≤ 9`. -/
theorem cpRank_H_le : cpRank H ≤ 9 := Nat.sInf_le cp_upper

/-- Comon's equality fails for `H`: `r(H) ≤ 9 < 10 = s(H)`. -/
theorem comon_fails : cpRank H < symRank H := by
  rw [symRank_H]; exact lt_of_le_of_lt cpRank_H_le (by norm_num)

end Comon
