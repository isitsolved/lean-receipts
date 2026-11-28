module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5f2077e827a8; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   GlasbyPeak.row

theorem GlasbyPeak.necessary_tie_congruence :
    ∀ (m l x r : ℕ),
      x ≠ 0 →
        GlasbyPeak.row m l x (r + 1) * GlasbyPeak.row (r + 2) l x (r + 2) =
            GlasbyPeak.row m l x (r + 2) * GlasbyPeak.row (r + 1) l x (r + 1) →
          (r + 2) ^ l ≡ (r + 1) ^ l [MOD x] := by
  sorry

theorem GlasbyPeak.even_weight_no_tie :
    ∀ (m l a r : ℕ),
      a ≠ 0 →
        2 ∣ a →
          GlasbyPeak.row m (l + 1) (a ^ (l + 1)) (r + 1) * GlasbyPeak.row (r + 2) (l + 1) (a ^ (l + 1)) (r + 2) ≠
            GlasbyPeak.row m (l + 1) (a ^ (l + 1)) (r + 2) * GlasbyPeak.row (r + 1) (l + 1) (a ^ (l + 1)) (r + 1) := by
  sorry

end