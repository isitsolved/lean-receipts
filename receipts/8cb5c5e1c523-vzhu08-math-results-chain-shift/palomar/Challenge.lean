module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 8cb5c5e1c523; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Subdiag.chain_shift :
    ∀ {R : Type u_1} [inst : Ring R] [inst_1 : StarRing R] (n : ℕ) (p : R) (v : ℕ → R),
      (∀ i ≤ n, v i * p = v i) →
        (∀ i ≤ n, ∀ j ≤ n, star (v i) * v j = if i = j then p else 0) →
          v n ≠ 0 →
            have S := ∑ i ∈ Finset.range n, v (i + 1) * star (v i);
            S * star S * S = S ∧ (∀ i ≤ n, S ^ i * v 0 = v i) ∧ S ^ n ≠ 0 ∧ S ^ (n + 1) = 0 := by
  sorry

theorem Subdiag.power_vanishes :
    ∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : NormedSpace ℝ H] (X : H → H) (m : ℕ),
      ∀ c < 1,
        (∀ (r : ℝ),
            1 ≤ r →
              ∃ B Y,
                (∀ (x : H), Y (B x) = r • B (X x)) ∧
                  (∀ (x : H), ‖B x‖ ^ 2 = ‖x‖ ^ 2 + ‖Y (B x)‖ ^ 2) ∧ ∀ (z : H), ‖(⇑Y)^[m] z‖ ^ 2 ≤ c * ‖z‖ ^ 2) →
          ∀ (x : H), X^[m] x = 0 := by
  sorry

end