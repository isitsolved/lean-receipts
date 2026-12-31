module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3819350308d1; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Vacancy.Row
--   Vacancy.Z
--   Vacancy.Row.ban
--   Vacancy.bound

theorem Vacancy.zero_free :
    ∀ {α : Type u_1} {Ω : Type u_2} [inst : DecidableEq α] [inst_1 : Fintype Ω] {B : ℕ},
      1 ≤ B →
        ∀ (w : α → ℂ),
          (∀ (i : α), ‖w i‖ ≤ 1 / (100 * ↑B)) →
            ∀ (rs : List (Vacancy.Row α Ω B)),
              (∀ r ∈ rs, ∑ a, r.p a = 1) →
                ∀ (J : Finset α),
                  Vacancy.Z w rs J ≠ 0 ∧
                    ∀ i ∉ J, ‖Vacancy.Z w (List.map (Vacancy.Row.ban i) rs) J / Vacancy.Z w rs J‖ ≤ Vacancy.bound i rs := by
  sorry

end