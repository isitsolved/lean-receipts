module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt f324ee6f701a; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   TolerantRadon.binomialVolume
--   TolerantRadon.pointHull
--   TolerantRadon.tolerantTverbergThreshold
--   TolerantRadon.Orientation
--   TolerantRadon.IsUniformOfRank
--   TolerantRadon.IsNeighborlyAfter
--   TolerantRadon.neighborlyCapacity
--   TolerantRadon.realNeighborlyCapacity
--   TolerantRadon.GeneralizedMcMullenFormula
--   TolerantRadon.HasRealRealization

theorem TolerantRadon.exists_tolerant_radon_partition :
    ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] {d : ℕ}
      (P : ι → Fin d → ℝ) (t : ℕ),
      2 * TolerantRadon.binomialVolume (Fintype.card ι - 1) d * TolerantRadon.binomialVolume (Fintype.card ι) t <
          2 ^ Fintype.card ι →
        ∃ z,
          ∀ (D : Finset ι), D.card ≤ t → (TolerantRadon.pointHull P (z \ D) ∩ TolerantRadon.pointHull P (zᶜ \ D)).Nonempty := by
  sorry

theorem TolerantRadon.tolerantRadonThreshold_le :
    ∀ {n d t : ℕ},
      2 * TolerantRadon.binomialVolume (n - 1) d * TolerantRadon.binomialVolume n t < 2 ^ n →
        TolerantRadon.tolerantTverbergThreshold d 2 t ≤ ↑n := by
  sorry

theorem TolerantRadon.tolerant_radon_117 :
    ∀ (P : Fin 117 → Fin 38 → ℝ),
      ∃ z,
        ∀ (D : Finset (Fin 117)),
          D.card ≤ 2 → (TolerantRadon.pointHull P (z \ D) ∩ TolerantRadon.pointHull P (zᶜ \ D)).Nonempty := by
  sorry

theorem TolerantRadon.tolerantRadonThreshold_15_3_le :
    TolerantRadon.tolerantTverbergThreshold 15 2 3 ≤ 64 := by
  sorry

theorem TolerantRadon.tolerantRadonThreshold_38_2_le :
    TolerantRadon.tolerantTverbergThreshold 38 2 2 ≤ 117 := by
  sorry

theorem TolerantRadon.tolerantRadonThreshold_1000_2_le :
    TolerantRadon.tolerantTverbergThreshold 1000 2 2 ≤ 2236 := by
  sorry

theorem TolerantRadon.tolerantRadonThreshold_1000_5_le :
    TolerantRadon.tolerantTverbergThreshold 1000 2 5 ≤ 2387 := by
  sorry

theorem TolerantRadon.exists_neighborly_reorientation :
    ∀ {n r : ℕ} {M : Matroid (Fin n)} (O : TolerantRadon.Orientation M),
      TolerantRadon.IsUniformOfRank M r →
        0 < r →
          r < n →
            ∀ (t : ℕ),
              2 * TolerantRadon.binomialVolume (n - 1) (n - r - 1) * TolerantRadon.binomialVolume n t < 2 ^ n →
                ∃ z, TolerantRadon.IsNeighborlyAfter O t z := by
  sorry

theorem TolerantRadon.le_neighborlyCapacity :
    ∀ {n r : ℕ},
      0 < r →
        r < n →
          ∀ (k : ℕ),
            2 * TolerantRadon.binomialVolume (n - 1) (n - r - 1) * TolerantRadon.binomialVolume n k < 2 ^ n →
              ↑n ≤ TolerantRadon.neighborlyCapacity r k := by
  sorry

theorem TolerantRadon.neighborlyCapacity_le_real :
    ∀ (r k : ℕ),
      TolerantRadon.neighborlyCapacity r k ≤ TolerantRadon.realNeighborlyCapacity r k := by
  sorry

theorem TolerantRadon.neighborlyCapacity_zero :
    ∀ {r : ℕ}, 0 < r → TolerantRadon.neighborlyCapacity r 0 = ⊤ := by
  sorry

theorem TolerantRadon.neighborlyCapacity_48_3_ge :
    64 ≤ TolerantRadon.neighborlyCapacity 48 3 := by
  sorry

theorem TolerantRadon.neighborlyCapacity_78_2_ge :
    117 ≤ TolerantRadon.neighborlyCapacity 78 2 := by
  sorry

theorem TolerantRadon.not_generalizedMcMullenFormula :
    ¬TolerantRadon.GeneralizedMcMullenFormula := by
  sorry

theorem TolerantRadon.exists_realizable_uniform_orientation :
    ∀ {n r : ℕ},
      r ≤ n → ∃ M O, M.E = Set.univ ∧ TolerantRadon.IsUniformOfRank M r ∧ TolerantRadon.HasRealRealization O r := by
  sorry

end